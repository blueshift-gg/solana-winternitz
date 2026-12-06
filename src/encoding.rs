//! How a message becomes the positions the chains are opened at.

use crate::{
    Hash, MESSAGE_LEN, PARAMETER_LEN,
    generic::Signature,
    primitives::{ELEMENT_LEN, ROLE_MESSAGE},
};

/// An incomparable encoding (DKKW25, Definition 9): how a message becomes the
/// codeword whose digits say where each chain is opened. No two codewords may
/// dominate one another digit by digit, or one signature yields another.
///
/// [`TargetSum`] is Construction 6, the default; [`Checksum`] is classical
/// Winternitz. The scheme's signature is `salt ‖ elements`, one 32-byte
/// element per digit.
///
/// Sealed: the verifier relies on every digit being at most [`Self::TOP`], on
/// the lengths below, on incomparability, and on the message hash's length
/// keeping it apart from the tree's hashes. These three encodings are proven
/// to meet them (`formal/`); another would need the same.
pub trait Encoding: sealed::Sealed {
    /// The codeword: one digit per chain, each at most [`Self::TOP`].
    type Codeword: AsRef<[u8]>;
    /// `(ρ, σ_OTS)` of Construction 3: [`Signature`] at [`Self::SIGNATURE_LEN`].
    type Signature: Copy + AsRef<[u8]> + AsMut<[u8]> + for<'a> TryFrom<&'a [u8]>;
    /// `v`: the number of chains.
    const CHAINS: usize;
    /// `2^w − 1`: the last position of a chain.
    const TOP: u8;
    /// The length of the salt `ρ`; zero for a deterministic encoding.
    const SALT_LEN: usize;
    /// The chain elements of a signature.
    const ELEMENTS_LEN: usize = Self::CHAINS * ELEMENT_LEN;
    /// The signature's length.
    const SIGNATURE_LEN: usize = Self::SALT_LEN + Self::ELEMENTS_LEN;

    /// The codeword of `message` at `leaf` under `salt`, or `None` when this
    /// salt gives none and the signer must draw another.
    fn encode<H: Hash>(
        parameter: &[u8; PARAMETER_LEN],
        leaf: u32,
        salt: &[u8],
        message: &[u8; MESSAGE_LEN],
    ) -> Option<Self::Codeword>;
}

/// `ρ` of the target-sum encoding: eq. (14) at L = 2^8, K = 2^25 needs ≥ 194 bits.
pub const SALT_LEN: usize = 25;
/// `T` of the default scheme: the largest sum a signer reaches in 2^20 expected
/// salts, well above §8's `⌈1.1·v(2^w − 1)/2⌉`. It leaves the verifier 152
/// chain steps: §8 trades signing time for verifier hashing, and salts are
/// cheap to try.
pub const TARGET_SUM: u16 = 388;

/// Construction 6: the 36 low-first four-bit digits of the salted message
/// hash, accepted iff they sum to `T`. Equal-sum codewords are incomparable
/// (Lemma 7). The target sum is hashed with the message, so the codewords of
/// one `T` are not those of another; the message tweak alone uses a
/// little-endian leaf index, as in hash-sig.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetSum<const T: u16>;

impl<const T: u16> Encoding for TargetSum<T> {
    /// 36 four-bit digits from an 18-byte hash; ≥ 138 bits, eq. (13).
    type Codeword = [u8; 36];
    type Signature = Signature<{ SALT_LEN + 36 * ELEMENT_LEN }>;
    const CHAINS: usize = 36;
    const TOP: u8 = 15;
    const SALT_LEN: usize = SALT_LEN;

    #[inline]
    fn encode<H: Hash>(
        parameter: &[u8; PARAMETER_LEN],
        leaf: u32,
        salt: &[u8],
        message: &[u8; MESSAGE_LEN],
    ) -> Option<Self::Codeword> {
        // No codeword sums higher, so no salt could ever be accepted.
        const { assert!(T <= 36 * 15, "target sum out of range") };
        let mut tweak = [ROLE_MESSAGE, 0, 0, 0, 0, 0, 0];
        tweak[1..5].copy_from_slice(&leaf.to_le_bytes());
        tweak[5..].copy_from_slice(&T.to_le_bytes());
        let digest = H::hashv(&[salt, parameter, &tweak, message]);
        let mut x = [0u8; 36];
        let mut sum = 0u16;
        for i in 0..36 {
            x[i] = digest[i / 2] >> (4 * (i % 2)) & 0x0f;
            sum += u16::from(x[i]);
        }
        (sum == T).then_some(x)
    }
}

/// Classical Winternitz: the message's own digits, `W` bits each and low
/// first, then the digits of `Σ (2^W − 1 − digit)`, low first. Raising a
/// message digit lowers the checksum, so codewords are incomparable. `W` is 4
/// or 8. `len₁` and `len₂` are RFC 8391 §3.1.5's, but the digit order is not:
/// signatures do not interoperate with WOTS+.
///
/// It has no salt and never retries, and it signs the digest as given: two
/// messages with one digest share a signature, so the digest must come from a
/// collision-resistant hash. Verification cost depends on the digest.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Checksum<const W: u8>;

impl Encoding for Checksum<4> {
    /// `len_1 = 64`, `len_2 = 3`: the checksum is at most 64 · 15 < 16³.
    type Codeword = [u8; 67];
    type Signature = Signature<{ <Checksum<4> as Encoding>::SIGNATURE_LEN }>;
    const CHAINS: usize = 67;
    const TOP: u8 = 15;
    const SALT_LEN: usize = 0;

    #[inline]
    fn encode<H: Hash>(
        _: &[u8; PARAMETER_LEN],
        _: u32,
        _: &[u8],
        message: &[u8; MESSAGE_LEN],
    ) -> Option<Self::Codeword> {
        let mut x = [0u8; 67];
        let mut checksum = 0u16;
        for i in 0..64 {
            x[i] = message[i / 2] >> (4 * (i % 2)) & 0x0f;
            checksum += u16::from(15 - x[i]);
        }
        for i in 0..3 {
            x[64 + i] = (checksum >> (4 * i)) as u8 & 0x0f;
        }
        Some(x)
    }
}

impl Encoding for Checksum<8> {
    /// `len_1 = 32`, `len_2 = 2`: the checksum is at most 32 · 255 < 256².
    type Codeword = [u8; 34];
    type Signature = Signature<{ <Checksum<8> as Encoding>::SIGNATURE_LEN }>;
    const CHAINS: usize = 34;
    const TOP: u8 = 255;
    const SALT_LEN: usize = 0;

    #[inline]
    fn encode<H: Hash>(
        _: &[u8; PARAMETER_LEN],
        _: u32,
        _: &[u8],
        message: &[u8; MESSAGE_LEN],
    ) -> Option<Self::Codeword> {
        let mut x = [0u8; 34];
        let mut checksum = 0u16;
        for i in 0..32 {
            x[i] = message[i];
            checksum += u16::from(255 - x[i]);
        }
        x[32..].copy_from_slice(&checksum.to_le_bytes());
        Some(x)
    }
}

mod sealed {
    pub trait Sealed {}
    impl<const T: u16> Sealed for super::TargetSum<T> {}
    impl Sealed for super::Checksum<4> {}
    impl Sealed for super::Checksum<8> {}
}
