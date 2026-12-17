//! Raw keys with caller-managed leaf usage, and the pieces `solana-xmss`
//! builds its tree signer from.
//!
//! Prefer [`SigningKey`]. A raw key signs any leaf as often as asked: the
//! caller must enforce one attempt per leaf and persist it before releasing a
//! signature.
//!
//! Every key is derived from a 32-byte seed, so the seed alone restores it.
//! The derivation runs on the scheme's hash and names its encoding and tree
//! height, so one seed's keys under two schemes share no chain.

use core::marker::PhantomData;
use std::{boxed::Box, vec::Vec};

pub use crate::signer::SigningKey;
use crate::{
    Encoding, Hash, MESSAGE_LEN, PARAMETER_LEN, PUBLIC_KEY_LEN, SigningError,
    generic::VerifyingKey,
    primitives::{Chain, ELEMENT_LEN, Node, leaf_hash},
};

/// `K` of Construction 3. Lemma 3 bounds failure by encoding error raised to `K`.
pub const MAX_TRIALS: u32 = 1 << 25;

/// The length of the seed every key is derived from.
pub const SEED_LEN: usize = 32;

/// Prefixes every derivation input after the seed.
const DERIVE: &[u8] = b"solana-winternitz/derive";

/// Raw Construction 3 operations behind a key file, implemented by this
/// crate's one-time key and `solana-xmss`'s tree. They do not enforce one use
/// per leaf; sign through [`SigningKey`].
pub trait RawKey: Sized {
    /// The hash the instance is built on.
    type Hash: Hash;
    /// The encoding of its one-time signatures.
    type Encoding: Encoding;
    /// The instance's public key type.
    type VerifyingKey;
    /// `2^HEIGHT` leaves; below 32.
    const HEIGHT: u8;
    /// Construction 3 Gen from a seed. Records no usage state.
    fn from_seed(seed: &[u8; SEED_LEN]) -> Self;
    /// The seed the key was derived from.
    fn seed(&self) -> &[u8; SEED_LEN];
    /// The public parameter `P`.
    fn parameter(&self) -> &[u8; PARAMETER_LEN];
    /// The public key.
    fn verifying_key(&self) -> Self::VerifyingKey;
    /// The signature at `leaf` with an accepted salt; `None` for an invalid
    /// leaf or salt. Never sign a spent leaf with another message or salt.
    fn sign_with_salt(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        salt: &[u8],
    ) -> Option<Vec<u8>>;

    /// Draw salts from `fill`, which must fill every byte with fresh CSPRNG
    /// output or fail, and sign at the caller-reserved `leaf`. Reserve and
    /// persist the leaf first: a failure still spends it.
    fn sign(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        fill: impl FnMut(&mut [u8]) -> Result<(), SigningError>,
    ) -> Result<Vec<u8>, SigningError> {
        if u64::from(leaf) >> Self::HEIGHT != 0 {
            return Err(SigningError::InvalidLeaf);
        }
        let salt =
            sample_salt::<Self::Hash, Self::Encoding>(self.parameter(), leaf, message, fill)?;
        Ok(self
            .sign_with_salt(leaf, message, &salt)
            .expect("an accepted salt at a valid leaf signs"))
    }
}

/// Draw salts until the encoding accepts one, at most [`MAX_TRIALS`] times.
/// A deterministic encoding takes its empty salt at once.
pub fn sample_salt<H: Hash, E: Encoding>(
    parameter: &[u8; PARAMETER_LEN],
    leaf: u32,
    message: &[u8; MESSAGE_LEN],
    mut fill: impl FnMut(&mut [u8]) -> Result<(), SigningError>,
) -> Result<Vec<u8>, SigningError> {
    let mut salt = std::vec![0; E::SALT_LEN];
    for _ in 0..MAX_TRIALS {
        fill(&mut salt)?;
        if E::encode::<H>(parameter, leaf, &salt, message).is_some() {
            return Ok(salt);
        }
    }
    Err(SigningError::SaltsExhausted)
}

/// The one-time keys of a `2^height`-leaf instance, derived from a seed:
/// `P` from `H(seed ‖ tag ‖ E::DOMAIN ‖ height)` and chain `i` of leaf `l`
/// from `H(seed ‖ tag ‖ E::DOMAIN ‖ height ‖ l ‖ i)`. Wipes the seed on drop.
pub struct Leaves<H, E> {
    /// Boxed, so moving the key moves no copy of the seed.
    seed: Box<[u8; SEED_LEN]>,
    height: u8,
    parameter: [u8; PARAMETER_LEN],
    scheme: PhantomData<(H, E)>,
}

impl<H, E> Drop for Leaves<H, E> {
    fn drop(&mut self) {
        wipe(&mut self.seed[..]);
    }
}

impl<H: Hash, E: Encoding> Leaves<H, E> {
    /// Derive the instance's `P`; chain starts are derived as they are used.
    ///
    /// # Panics
    ///
    /// Unless `height` is below 32.
    pub fn new(seed: &[u8; SEED_LEN], height: u8) -> Self {
        assert!(height < 32, "leaf indices are u32");
        let mut leaves = Self {
            seed: Box::new(*seed),
            height,
            parameter: [0; PARAMETER_LEN],
            scheme: PhantomData,
        };
        leaves.parameter = leaves.derive(&[])[..PARAMETER_LEN].try_into().unwrap();
        leaves
    }

    /// The seed.
    pub fn seed(&self) -> &[u8; SEED_LEN] {
        &self.seed
    }

    /// The public parameter `P`.
    pub fn parameter(&self) -> &[u8; PARAMETER_LEN] {
        &self.parameter
    }

    fn derive(&self, input: &[u8]) -> [u8; 32] {
        H::hashv(&[&self.seed[..], DERIVE, &E::DOMAIN, &[self.height], input])
    }

    /// The chains of `leaf`, each walked from its start to `to(i)`, end to end.
    pub(crate) fn walk(&self, leaf: u32, to: impl Fn(usize) -> u8) -> Vec<u8> {
        const { assert!(E::CHAINS <= 256, "chain indices are one byte") };
        let mut chain = Chain::<H>::new(&self.parameter, leaf);
        let mut input = [0; 5];
        input[..4].copy_from_slice(&leaf.to_be_bytes());
        let mut elements = Vec::with_capacity(E::ELEMENTS_LEN);
        for i in 0..E::CHAINS {
            input[4] = i as u8;
            let mut start = self.derive(&input);
            elements.extend(chain.walk(i as u8, 0, to(i), &start));
            wipe(&mut start);
        }
        elements
    }

    /// The public leaf of `leaf`: the hash of its chain ends.
    ///
    /// # Panics
    ///
    /// If `leaf` is out of range.
    pub fn leaf(&self, leaf: u32) -> Node {
        assert!(leaf >> self.height == 0, "leaf out of range");
        leaf_hash::<H>(&self.parameter, leaf, &self.walk(leaf, |_| E::TOP))
    }

    /// The one-time signature `salt ‖ elements` at `leaf` with an accepted
    /// salt; `None` for an out-of-range leaf or a salt the encoding refuses.
    pub fn sign(&self, leaf: u32, message: &[u8; MESSAGE_LEN], salt: &[u8]) -> Option<Vec<u8>> {
        if leaf >> self.height != 0 || salt.len() != E::SALT_LEN {
            return None;
        }
        let x = E::encode::<H>(&self.parameter, leaf, salt, message)?;
        let mut signature = salt.to_vec();
        signature.extend(self.walk(leaf, |i| x.as_ref()[i]));
        Some(signature)
    }
}

/// A one-time key: the single leaf of a height-0 instance.
pub struct SecretKey<H, E>(Leaves<H, E>);

impl<H: Hash, E: Encoding> RawKey for SecretKey<H, E> {
    type Hash = H;
    type Encoding = E;
    type VerifyingKey = VerifyingKey<H, E>;
    const HEIGHT: u8 = 0;

    fn from_seed(seed: &[u8; SEED_LEN]) -> Self {
        Self(Leaves::new(seed, 0))
    }

    fn seed(&self) -> &[u8; SEED_LEN] {
        self.0.seed()
    }

    fn parameter(&self) -> &[u8; PARAMETER_LEN] {
        self.0.parameter()
    }

    /// `leaf ‖ P`.
    fn verifying_key(&self) -> VerifyingKey<H, E> {
        let mut pk = [0; PUBLIC_KEY_LEN];
        pk[..ELEMENT_LEN].copy_from_slice(&self.0.leaf(0));
        pk[ELEMENT_LEN..].copy_from_slice(self.0.parameter());
        pk.into()
    }

    fn sign_with_salt(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        salt: &[u8],
    ) -> Option<Vec<u8>> {
        self.0.sign(leaf, message, salt)
    }
}

/// Overwrite this buffer without dead-store elimination; other copies may remain.
pub(crate) fn wipe(bytes: &mut [u8]) {
    for byte in bytes {
        // SAFETY: `byte` is a valid, aligned, exclusively borrowed `u8`.
        unsafe { core::ptr::write_volatile(byte, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}
