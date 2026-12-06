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
/// The default scheme's signature length.
pub const SIGNATURE_LEN: usize = <TargetSum<TARGET_SUM> as Encoding>::SIGNATURE_LEN;

/// Definition 8 signing state made durable in an exclusively locked key file.
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
pub type SigningKey = hazmat::SigningKey<hazmat::SecretKey>;

/// The public key of the default scheme: Keccak-256 with target sum 388.
pub type VerifyingKey = generic::VerifyingKey<Keccak256, TargetSum<TARGET_SUM>>;

/// A one-time signature of the default scheme, 1,177 bytes.
pub type Signature = <TargetSum<TARGET_SUM> as Encoding>::Signature;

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

/// The byte encoding of a fixed-size wrapper: `from_bytes`, `ref_from_bytes`,
/// `as_bytes`, `TryFrom<&[u8]>`, `AsRef<[u8]>`, `From<Self> for [u8; N]` and
/// `Hash`. The `marker` form is for a wrapper with a trailing `PhantomData` of
/// marker types; its `Clone`, `Copy`, `Eq` and `Debug` are written out, as a
/// derive would ask each marker, which is never stored, for the trait.
macro_rules! fixed_bytes {
    ([$($generics:tt)*] $name:ty, $len:expr) => {
        fixed_bytes!(@ [$($generics)*] $name, $len, []);
    };
    (marker [$($generics:tt)*] $name:ty, $len:expr) => {
        fixed_bytes!(@ [$($generics)*] $name, $len, [, PhantomData]);

        impl<$($generics)*> Clone for $name {
            fn clone(&self) -> Self {
                *self
            }
        }
        impl<$($generics)*> Copy for $name {}
        impl<$($generics)*> PartialEq for $name {
            fn eq(&self, other: &Self) -> bool {
                self.0 == other.0
            }
        }
        impl<$($generics)*> Eq for $name {}
        impl<$($generics)*> core::fmt::Debug for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                self.0.fmt(f)
            }
        }
        impl<$($generics)*> core::hash::Hash for $name {
            fn hash<S: core::hash::Hasher>(&self, state: &mut S) {
                self.0.hash(state)
            }
        }
    };
    (@ [$($generics:tt)*] $name:ty, $len:expr, [$($marker:tt)*]) => {
        impl<$($generics)*> $name {
            /// Wrap an encoding. Validity is checked by verification.
            #[inline(always)]
            pub const fn from_bytes(bytes: &[u8; $len]) -> Self {
                Self(*bytes $($marker)*)
            }

            /// Borrow an encoding in place, after checking its exact length.
            pub fn ref_from_bytes(bytes: &[u8]) -> Result<&Self, Error> {
                let bytes: &[u8; $len] = bytes.try_into().map_err(|_| Error::InvalidLength)?;
                // SAFETY: `Self` is a `repr(transparent)` wrapper of this byte
                // array (a trailing `PhantomData` is zero-sized), alignment one.
                Ok(unsafe { &*(bytes as *const [u8; $len] as *const Self) })
            }

            /// The encoded bytes.
            pub const fn as_bytes(&self) -> &[u8; $len] {
                &self.0
            }
        }

        impl<$($generics)*> TryFrom<&[u8]> for $name {
            type Error = Error;
            /// Copy an encoding, after checking its exact length.
            fn try_from(bytes: &[u8]) -> Result<Self, Error> {
                Ok(Self::from_bytes(bytes.try_into().map_err(|_| Error::InvalidLength)?))
            }
        }

        impl<$($generics)*> AsRef<[u8]> for $name {
            fn as_ref(&self) -> &[u8] {
                &self.0
            }
        }

        impl<$($generics)*> From<$name> for [u8; $len] {
            fn from(value: $name) -> Self {
                value.0
            }
        }
    };
}

/// The scheme over any [`Hash`] and [`Encoding`]. A key of one scheme is a
/// different type from a key of another, and neither a key nor a signature
/// carries over.
pub mod generic {
    use super::*;

    #[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
    pub use crate::hazmat::key::SecretKey;

    /// `leaf ‖ P`, 50 bytes, of the scheme over hash `H` and encoding `E`.
    #[repr(transparent)]
    pub struct VerifyingKey<H, E>(pub(crate) [u8; PUBLIC_KEY_LEN], PhantomData<(H, E)>);

    fixed_bytes!(marker [H, E] VerifyingKey<H, E>, PUBLIC_KEY_LEN);

    impl<H: Hash, E: Encoding> VerifyingKey<H, E> {
        /// Verify a one-time signature over an application-supplied 32-byte digest
        /// (Construction 3, Ver, at leaf zero). Records no usage state.
        #[inline]
        pub fn verify(
            &self,
            digest: &[u8; MESSAGE_LEN],
            signature: &E::Signature,
        ) -> Result<(), Error> {
            let mut signature = *signature;
            let (salt, elements) = signature.as_mut().split_at_mut(E::SALT_LEN);
            let leaf = primitives::leaf::<H, E>(self.parameter(), 0, salt, elements, digest)
                .ok_or(Error::InvalidSignature)?;
            if leaf == self.0[..ELEMENT_LEN] {
                Ok(())
            } else {
                Err(Error::InvalidSignature)
            }
        }

        #[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
        pub(crate) fn new(leaf: &primitives::Node, parameter: &[u8; PARAMETER_LEN]) -> Self {
            let mut pk = [0; PUBLIC_KEY_LEN];
            pk[..ELEMENT_LEN].copy_from_slice(leaf);
            pk[ELEMENT_LEN..].copy_from_slice(parameter);
            Self(pk, PhantomData)
        }

        /// The public parameter `P`.
        #[inline(always)]
        pub fn parameter(&self) -> &[u8; PARAMETER_LEN] {
            self.0[ELEMENT_LEN..].try_into().unwrap()
        }
    }

    /// A signature of `N` bytes: a one-time signature `salt ‖ elements`, an
    /// encoding's [`Encoding::Signature`], or `solana-xmss`'s tree signature.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    #[repr(transparent)]
    pub struct Signature<const N: usize>(pub(crate) [u8; N]);

    fixed_bytes!([const N: usize] Signature<N>, N);

    impl<const N: usize> AsMut<[u8]> for Signature<N> {
        fn as_mut(&mut self) -> &mut [u8] {
            &mut self.0
        }
    }
}

/// Overwrite this buffer without dead-store elimination; other copies may remain.
#[cfg(all(any(feature = "sign", test), not(target_os = "solana")))]
fn wipe(bytes: &mut [u8]) {
    for byte in bytes {
        // SAFETY: `byte` is a valid, aligned, exclusively borrowed `u8`.
        unsafe { core::ptr::write_volatile(byte, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}
