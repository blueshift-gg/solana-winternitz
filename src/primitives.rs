//! DKKW25 building blocks shared with `solana-xmss`: the leaf a one-time
//! signature commits to, and the Merkle nodes above it.
//!
//! Every hash input starts with `P` and a role byte, except the target-sum
//! message hash, which starts with its salt: chain steps are role 0, leaves
//! and Merkle nodes role 1 (leaves at level 0, nodes at levels 1 and up), and
//! the message hash, role 2, is 82 bytes, a length no other input has.
//! [`node`] refuses level 0, so no node can be confused with a leaf.

use core::marker::PhantomData;

use crate::{Encoding, Hash, MESSAGE_LEN, PARAMETER_LEN};

/// Chain elements, leaves and nodes are whole 256-bit hashes; eq. (15) at
/// L = 2^8 needs ≥ 183 bits.
pub const ELEMENT_LEN: usize = 32;

/// A leaf or Merkle node.
pub type Node = [u8; ELEMENT_LEN];

/// §7.1 domain bytes, eqs. (17)–(19), first in each tweak.
pub(crate) const ROLE_CHAIN: u8 = 0;
pub(crate) const ROLE_TREE: u8 = 1;
pub(crate) const ROLE_MESSAGE: u8 = 2;
/// `tweak(ep, i, k)` of eq. (17): `role ‖ leaf ‖ chain ‖ position`.
const CHAIN_TWEAK_LENGTH: usize = 7;
/// `tweakmt(l, i)` of eq. (18): `role ‖ level ‖ index`.
const TREE_TWEAK_LENGTH: usize = 6;

/// The largest encoding's chain elements: `Checksum<4>`'s 67.
const MAX_ELEMENTS_LEN: usize = 67 * ELEMENT_LEN;

/// The leaf that a one-time signature `(salt, elements)` at `index` commits to
/// for `message`, or `None` if the encoding refuses the salt (Construction 3,
/// Ver, steps 1–6). A valid signature's leaf equals the signer's; anything
/// else gives an unrelated value.
///
/// # Panics
///
/// Unless `salt` and `elements` have the encoding's lengths.
#[inline]
pub fn leaf<H: Hash, E: Encoding>(
    parameter: &[u8; PARAMETER_LEN],
    index: u32,
    salt: &[u8],
    elements: &[u8],
    message: &[u8; MESSAGE_LEN],
) -> Option<Node> {
    const { assert!(E::CHAINS <= 256 && E::ELEMENTS_LEN <= MAX_ELEMENTS_LEN) };
    assert!(salt.len() == E::SALT_LEN && elements.len() == E::ELEMENTS_LEN);
    let x = E::encode::<H>(parameter, index, salt, message)?;
    let x = x.as_ref();
    let mut chain = Chain::<H>::new(parameter, index);
    let mut ends = [0u8; MAX_ELEMENTS_LEN];
    for i in 0..E::CHAINS {
        let element = &elements[i * ELEMENT_LEN..][..ELEMENT_LEN];
        let end = chain.walk(i as u8, x[i], E::TOP, element.try_into().unwrap());
        ends[i * ELEMENT_LEN..][..ELEMENT_LEN].copy_from_slice(&end);
    }
    Some(leaf_hash::<H>(parameter, index, &ends[..E::ELEMENTS_LEN]))
}

/// Construction 1 node at `level` ≥ 1, `Th(P, tweakmt(level, index), (left, right))`.
///
/// # Panics
///
/// At level 0, which belongs to leaves.
#[inline]
pub fn node<H: Hash>(
    parameter: &[u8; PARAMETER_LEN],
    level: u8,
    index: u32,
    left: &Node,
    right: &Node,
) -> Node {
    assert!(level != 0, "level 0 holds leaves");
    H::hashv(&[parameter, &tree_tweak(level, index), left, right])
}

/// Construction 2 over `H(P ‖ t ‖ x)` (§7.2.2).
/// One 57-byte buffer keeps each chain syscall to a single slice.
const CHAIN_VALUE: usize = PARAMETER_LEN + CHAIN_TWEAK_LENGTH;

pub(crate) struct Chain<H>([u8; CHAIN_VALUE + ELEMENT_LEN], PhantomData<H>);

impl<H: Hash> Chain<H> {
    const TWEAK: usize = PARAMETER_LEN;
    /// `role ‖ leaf`, then the chain index and the position.
    const INDEX: usize = Self::TWEAK + 1 + 4;
    const POSITION: usize = Self::INDEX + 1;

    pub(crate) fn new(parameter: &[u8; PARAMETER_LEN], leaf: u32) -> Self {
        let mut buf = [0u8; CHAIN_VALUE + ELEMENT_LEN];
        buf[..Self::TWEAK].copy_from_slice(parameter);
        buf[Self::TWEAK] = ROLE_CHAIN;
        buf[Self::TWEAK + 1..Self::INDEX].copy_from_slice(&leaf.to_be_bytes());
        Self(buf, PhantomData)
    }

    /// The step entering position `k` uses tweak `k` (Construction 2).
    /// Lemma 2 permits splitting the walk at the signed position `x_i`.
    pub(crate) fn walk(&mut self, i: u8, from: u8, to: u8, x: &[u8; ELEMENT_LEN]) -> Node {
        self.0[Self::INDEX] = i;
        self.0[CHAIN_VALUE..].copy_from_slice(x);
        for k in from..to {
            self.0[Self::POSITION] = k + 1;
            let h = H::hashv(&[&self.0]);
            self.0[CHAIN_VALUE..].copy_from_slice(&h);
        }
        self.0[CHAIN_VALUE..].try_into().unwrap()
    }
}

/// `tweakmt(l, i)`, eq. (18).
fn tree_tweak(level: u8, index: u32) -> [u8; TREE_TWEAK_LENGTH] {
    let mut tweak = [ROLE_TREE, level, 0, 0, 0, 0];
    tweak[2..].copy_from_slice(&index.to_be_bytes());
    tweak
}

/// Construction 1 leaf: the hash of the chain ends, end to end.
pub(crate) fn leaf_hash<H: Hash>(parameter: &[u8; PARAMETER_LEN], leaf: u32, ends: &[u8]) -> Node {
    H::hashv(&[parameter, &tree_tweak(0, leaf), ends])
}
