//! Raw signing operations with caller-managed leaf usage, and the pieces
//! `solana-xmss` builds its tree signer from.
//!
//! Prefer [`crate::SigningKey`]. These raw keys permit signing the same leaf
//! repeatedly. The caller must enforce one attempt per leaf and persist its
//! allocation before releasing a signature; importing secrets does not
//! restore that usage state.
//!
//! [`RawKey::generate`] is Construction 3 Gen; [`RawKey::sign_at`] samples a
//! salt and signs. [`RawKey::sign_at_with_salt`] only reproduces a signature
//! from an already accepted salt, as stored in a retry record.

use std::vec::Vec;

pub use crate::signer::SigningKey;
use crate::{
    Encoding, Error, Hash, Keccak256, MESSAGE_LEN, PARAMETER_LEN, SigningError, TARGET_SUM,
    TargetSum,
    generic::VerifyingKey,
    primitives::{Chain, ELEMENT_LEN, Node, leaf_hash},
};

/// `K` of Construction 3. Lemma 3 bounds failure by encoding error raised to `K`.
pub const MAX_TRIALS: u32 = 1 << 25;

/// Raw Construction 3 operations behind a key file. These do not enforce one
/// use per leaf; sign through [`SigningKey`]. Never reuse chain starts across keys.
///
/// Implemented by this crate's one-time key and `solana-xmss`'s tree. The key
/// file stores `HEIGHT` as its instance tag, so `LEAVES` must be `2^HEIGHT`.
pub trait RawKey: Sized {
    /// The hash the instance is built on.
    type Hash: Hash;
    /// The encoding of its one-time signatures.
    type Encoding: Encoding;
    /// The instance's signature type.
    type Signature;
    /// The instance's public key type.
    type VerifyingKey: Copy + Eq + core::fmt::Debug + AsRef<[u8]>;
    /// Leaves per key.
    const LEAVES: u32;
    /// Tree height; also the key-file instance tag.
    const HEIGHT: u8;
    /// Copy independently sampled chain starts in leaf-major, chain-major
    /// order (32 bytes per chain), and the independently sampled `P`.
    /// Returns `Error::InvalidLength` for the wrong secret length. Records no usage state.
    fn from_secrets(secrets: &[u8], parameter: [u8; PARAMETER_LEN]) -> Result<Self, Error>;
    /// Raw secret bytes for persistence. These alone cannot restore usage state.
    fn secrets(&self) -> &[u8];
    /// The public parameter `P`.
    fn parameter(&self) -> &[u8; PARAMETER_LEN];
    /// The public key.
    fn verifying_key(&self) -> Self::VerifyingKey;
    /// Sign with an accepted salt. `None` for an invalid leaf or encoding.
    /// Never use a spent leaf with a different message or salt.
    fn sign_at_with_salt(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        salt: &[u8],
    ) -> Option<Self::Signature>;

    /// Construction 3 Gen without a file: chain starts one leaf at a time,
    /// then `P`, each request at most 2,144 bytes so it also fits browser
    /// CSPRNG limits. `fill` must fill every byte with CSPRNG output or fail.
    /// The caller owns leaf allocation and persistence. Wipes the temporary
    /// secrets on every exit.
    fn generate(
        mut fill: impl FnMut(&mut [u8]) -> Result<(), SigningError>,
    ) -> Result<Self, SigningError> {
        let mut secrets = std::vec![0; Self::LEAVES as usize * Self::Encoding::ELEMENTS_LEN];
        let result = (|| {
            for leaf in secrets.chunks_mut(Self::Encoding::ELEMENTS_LEN) {
                fill(leaf)?;
            }
            let mut parameter = [0; PARAMETER_LEN];
            fill(&mut parameter)?;
            Ok(Self::from_secrets(&secrets, parameter).expect("secrets of the key's length"))
        })();
        crate::wipe(&mut secrets);
        result
    }

    /// Sample a salt and sign at the caller-reserved `leaf`. Records no usage
    /// state: reserve and persist the leaf before calling; a sampling failure
    /// still spends it. `fill` must fill every byte with fresh CSPRNG output
    /// or fail.
    fn sign_at(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        fill: impl FnMut(&mut [u8]) -> Result<(), SigningError>,
    ) -> Result<Self::Signature, SigningError> {
        if leaf >= Self::LEAVES {
            return Err(SigningError::InvalidLeaf);
        }
        let salt =
            sample_salt::<Self::Hash, Self::Encoding>(self.parameter(), leaf, message, fill)?;
        Ok(self
            .sign_at_with_salt(leaf, message, &salt)
            .expect("an accepted salt at a valid leaf signs"))
    }
}

/// Chain starts for one or more leaves and the public parameter `P`, wiped
/// on drop. Signs one leaf's chains; the caller owns leaf allocation.
pub struct Secrets<E> {
    secrets: Vec<u8>,
    parameter: [u8; PARAMETER_LEN],
    encoding: core::marker::PhantomData<E>,
}

impl<E> Drop for Secrets<E> {
    fn drop(&mut self) {
        crate::wipe(&mut self.secrets);
    }
}

impl<E: Encoding> Secrets<E> {
    /// Copy `leaves` leaves of chain starts and `P`.
    /// Returns `Error::InvalidLength` unless `secrets` holds exactly that many.
    pub fn from_bytes(
        leaves: u32,
        secrets: &[u8],
        parameter: [u8; PARAMETER_LEN],
    ) -> Result<Self, Error> {
        if leaves == 0 || secrets.len() != leaves as usize * E::ELEMENTS_LEN {
            return Err(Error::InvalidLength);
        }
        Ok(Self {
            secrets: secrets.to_vec(),
            parameter,
            encoding: core::marker::PhantomData,
        })
    }

    /// The chain starts, for persistence.
    pub fn as_bytes(&self) -> &[u8] {
        &self.secrets
    }

    /// The public parameter `P`.
    pub fn parameter(&self) -> &[u8; PARAMETER_LEN] {
        &self.parameter
    }

    /// The number of leaves.
    pub fn leaves(&self) -> u32 {
        (self.secrets.len() / E::ELEMENTS_LEN) as u32
    }

    /// The chains of `leaf`, each walked from its start to `to(i)`.
    fn walk<H: Hash>(&self, leaf: u32, to: impl Fn(usize) -> u8) -> Vec<u8> {
        const { assert!(E::CHAINS <= 256, "chain indices are one byte") };
        let mut chain = Chain::<H>::new(&self.parameter, leaf);
        let mut elements =
            self.secrets[leaf as usize * E::ELEMENTS_LEN..][..E::ELEMENTS_LEN].to_vec();
        for (i, element) in elements
            .as_chunks_mut::<ELEMENT_LEN>()
            .0
            .iter_mut()
            .enumerate()
        {
            *element = chain.walk(i as u8, 0, to(i), element);
        }
        elements
    }

    /// The public leaf of `leaf`, from its chain ends.
    ///
    /// # Panics
    ///
    /// If `leaf` is out of range.
    pub fn leaf<H: Hash>(&self, leaf: u32) -> Node {
        assert!(leaf < self.leaves(), "leaf out of range");
        let mut ends = self.walk::<H>(leaf, |_| E::TOP);
        let node = leaf_hash::<H>(&self.parameter, leaf, &ends);
        crate::wipe(&mut ends);
        node
    }

    /// The one-time signature `salt ‖ elements` at `leaf` with an accepted
    /// salt. `None` for an out-of-range leaf or a salt the encoding refuses.
    /// Never use a spent leaf with a different message or salt.
    pub fn sign<H: Hash>(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        salt: &[u8],
    ) -> Option<Vec<u8>> {
        if leaf >= self.leaves() || salt.len() != E::SALT_LEN {
            return None;
        }
        let x = E::encode::<H>(&self.parameter, leaf, salt, message)?;
        let mut signature = salt.to_vec();
        signature.extend(self.walk::<H>(leaf, |i| x.as_ref()[i]));
        Some(signature)
    }
}

/// The raw key of the default scheme: Keccak-256 with target sum 388.
pub type SecretKey = key::SecretKey<Keccak256, TargetSum<TARGET_SUM>>;

pub(crate) mod key {
    use super::*;

    /// Construction 3 key generation and signing with caller-managed leaf
    /// allocation, through [`RawKey`]. Use [`crate::SigningKey`] for durable
    /// usage state.
    pub struct SecretKey<H, E>(Secrets<E>, core::marker::PhantomData<H>);

    impl<H: Hash, E: Encoding> RawKey for SecretKey<H, E> {
        type Hash = H;
        type Encoding = E;
        type Signature = E::Signature;
        type VerifyingKey = VerifyingKey<H, E>;
        const LEAVES: u32 = 1;
        const HEIGHT: u8 = 0;

        fn from_secrets(secrets: &[u8], parameter: [u8; PARAMETER_LEN]) -> Result<Self, Error> {
            Secrets::from_bytes(Self::LEAVES, secrets, parameter)
                .map(|secrets| Self(secrets, core::marker::PhantomData))
        }

        fn secrets(&self) -> &[u8] {
            self.0.as_bytes()
        }

        fn parameter(&self) -> &[u8; PARAMETER_LEN] {
            self.0.parameter()
        }

        /// `leaf ‖ P`.
        fn verifying_key(&self) -> VerifyingKey<H, E> {
            VerifyingKey::new(&self.0.leaf::<H>(0), self.0.parameter())
        }

        fn sign_at_with_salt(
            &self,
            leaf: u32,
            message: &[u8; MESSAGE_LEN],
            salt: &[u8],
        ) -> Option<E::Signature> {
            E::Signature::try_from(&self.0.sign::<H>(leaf, message, salt)?).ok()
        }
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
