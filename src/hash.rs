//! The hash a scheme is built on. Keccak-256 and SHA-256 are syscalls on chain
//! and RustCrypto on the host. SHA3-256 is neither: its suffix differs from Keccak's.

/// A 256-bit hash of concatenated slices.
pub trait Hash {
    /// Hash the concatenation of `data`, without concatenating.
    fn hashv(data: &[&[u8]]) -> [u8; 32];
}

/// Keccak-256.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Keccak256;

/// SHA-256.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Sha256;

/// `$name` hashes with `$syscall` on chain and RustCrypto's `$host` elsewhere.
macro_rules! hash {
    ($name:ident, $syscall:ident, $host:ty) => {
        impl Hash for $name {
            #[cfg(target_os = "solana")]
            #[inline(always)]
            fn hashv(data: &[&[u8]]) -> [u8; 32] {
                let mut out = core::mem::MaybeUninit::<[u8; 32]>::uninit();
                // SAFETY: the syscall reads `data.len()` (pointer, length) pairs from
                // `data`, which is how `&[&[u8]]` is laid out on this target, and writes
                // exactly 32 bytes to `out` before returning, so `out` is initialized.
                unsafe {
                    solana_define_syscall::definitions::$syscall(
                        data as *const _ as *const u8,
                        data.len() as u64,
                        out.as_mut_ptr() as *mut u8,
                    );
                    out.assume_init()
                }
            }

            #[cfg(not(target_os = "solana"))]
            fn hashv(data: &[&[u8]]) -> [u8; 32] {
                use sha3::Digest;
                let mut h = <$host>::new();
                for d in data {
                    h.update(d);
                }
                h.finalize().into()
            }
        }
    };
}

hash!(Keccak256, sol_keccak256, sha3::Keccak256);
hash!(Sha256, sol_sha256, sha2::Sha256);
