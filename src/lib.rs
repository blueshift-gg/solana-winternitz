#![doc = include_str!("../README.md")]
#![no_std]
#![deny(missing_docs, clippy::undocumented_unsafe_blocks)]

mod encoding;
pub use encoding::{Checksum, Encoding, SALT_LEN, TARGET_SUM, TargetSum};
mod hash;
pub use hash::{Hash, Keccak256, Sha256};
pub mod primitives;
mod syscalls;

#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
extern crate std;
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub mod hazmat;
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
mod signer;
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub use signer::SigningError;

#[cfg(test)]
mod tests;

use core::marker::PhantomData;

use primitives::ELEMENT_LEN;

/// `P`: eq. (16) needs ≥ 142 bits.
pub const PARAMETER_LEN: usize = 18;
/// `pk = (leaf, P)` of Construction 3 with one leaf.
pub const PUBLIC_KEY_LEN: usize = ELEMENT_LEN + PARAMETER_LEN;
/// Application-supplied digest length in bytes (Remark 1).
pub const MESSAGE_LEN: usize = 32;
/// The default scheme's signature length, 1,177 bytes.
pub const SIGNATURE_LEN: usize = <TargetSum<TARGET_SUM> as Encoding>::SIGNATURE_LEN;

/// The default scheme's key file: Definition 8 signing state, exclusively locked.
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub type SigningKey = hazmat::SigningKey<hazmat::SecretKey<Keccak256, TargetSum<TARGET_SUM>>>;

/// The public key of the default scheme: Keccak-256 with target sum 388.
pub type VerifyingKey = generic::VerifyingKey<Keccak256, TargetSum<TARGET_SUM>>;

/// Signature verification failure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The encoding refuses the salt, the leaf is out of range, or the chains
    /// do not close on the public key.
    InvalidSignature,
    /// An encoded value has the wrong length.
    InvalidLength,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidLength => "an encoded value has the wrong length",
            Self::InvalidSignature => "invalid signature",
        })
    }
}
impl core::error::Error for Error {}

/// The scheme over any [`Hash`] and [`Encoding`]. A key of one scheme is a
/// different type from a key of another, and neither a key nor a signature
/// carries over.
pub mod generic {
    use super::*;

    /// `leaf ‖ P`, 50 bytes, of the scheme over hash `H` and encoding `E`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct VerifyingKey<H, E>([u8; PUBLIC_KEY_LEN], PhantomData<(H, E)>);

    impl<H, E> VerifyingKey<H, E> {
        /// The encoded bytes.
        pub const fn as_bytes(&self) -> &[u8; PUBLIC_KEY_LEN] {
            &self.0
        }
    }

    impl<H, E> From<[u8; PUBLIC_KEY_LEN]> for VerifyingKey<H, E> {
        /// Wrap an encoding. Validity is checked by verification.
        fn from(bytes: [u8; PUBLIC_KEY_LEN]) -> Self {
            Self(bytes, PhantomData)
        }
    }

    impl<H, E> TryFrom<&[u8]> for VerifyingKey<H, E> {
        type Error = Error;
        /// Copy an encoding, after checking its exact length.
        fn try_from(bytes: &[u8]) -> Result<Self, Error> {
            Ok(Self(
                bytes.try_into().map_err(|_| Error::InvalidLength)?,
                PhantomData,
            ))
        }
    }

    impl<H: Hash, E: Encoding> VerifyingKey<H, E> {
        /// Verify a one-time signature, `salt ‖ elements` of
        /// [`Encoding::SIGNATURE_LEN`] bytes, over an application-supplied
        /// 32-byte digest (Construction 3, Ver, at leaf zero). Records no usage state.
        #[inline]
        pub fn verify(&self, digest: &[u8; MESSAGE_LEN], signature: &[u8]) -> Result<(), Error> {
            if signature.len() != E::SIGNATURE_LEN {
                return Err(Error::InvalidLength);
            }
            let (salt, elements) = signature.split_at(E::SALT_LEN);
            match primitives::leaf::<H, E>(self.parameter(), 0, salt, elements, digest) {
                Some(leaf) if leaf == self.0[..ELEMENT_LEN] => Ok(()),
                _ => Err(Error::InvalidSignature),
            }
        }

        /// The public parameter `P`.
        #[inline(always)]
        pub fn parameter(&self) -> &[u8; PARAMETER_LEN] {
            self.0[ELEMENT_LEN..].try_into().unwrap()
        }
    }
}
