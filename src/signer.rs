//! Persistent leaf allocation for DKKW25 Definition 8. Record each attempt
//! before returning; retries reproduce the recorded signature.

use std::fs::{self, File, TryLockError};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::vec::Vec;

use crate::{
    Encoding, MESSAGE_LEN,
    hazmat::{RawKey, SEED_LEN, sample_salt},
};

/// Key-file or signing failure. No signature is returned on error.
#[derive(Debug)]
pub enum SigningError {
    /// `create` on an existing key file.
    Exists,
    /// `open` with no key file.
    Missing,
    /// Another signer holds the file.
    Locked,
    /// Wrong length, version or retry state.
    Corrupt,
    /// The requested leaf is outside this instance.
    InvalidLeaf,
    /// Every leaf is spent.
    Exhausted,
    /// All `K` salts missed; the leaf is spent.
    SaltsExhausted,
    /// The operating system could not provide randomness.
    Random(getrandom::Error),
    /// A previous write failed. Drop the signer and reopen the file.
    Unusable,
    /// I/O failed; an attempted state update may or may not be durable.
    Io(io::Error),
}

impl From<io::Error> for SigningError {
    fn from(error: io::Error) -> Self {
        Self::Io(error)
    }
}

impl core::fmt::Display for SigningError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Exists => f.write_str("a key file already exists at this path: open it instead"),
            Self::Missing => f.write_str("no key file at this path: usage state is required"),
            Self::Locked => f.write_str("the key file is held by another signer"),
            Self::Corrupt => f.write_str("the key file is not a record of this instance"),
            Self::InvalidLeaf => f.write_str("leaf index is outside this instance"),
            Self::Exhausted => f.write_str("every leaf is spent"),
            Self::SaltsExhausted => {
                f.write_str("every salt missed the encoding; the leaf is spent")
            }
            Self::Random(error) => write!(f, "randomness unavailable: {error}"),
            Self::Unusable => {
                f.write_str("a write failed: drop the signer and reopen the key file")
            }
            Self::Io(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for SigningError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Io(error) => Some(error),
            _ => None,
        }
    }
}

// v4: version ‖ seed ‖ next leaf BE ‖ message flag ‖ message ‖ accepted salt.
const VERSION: u8 = 4;
const SEED: usize = 1;
const NEXT_LEAF: usize = SEED + SEED_LEN;
const HAS_MESSAGE: usize = NEXT_LEAF + 4;
const MESSAGE: usize = HAS_MESSAGE + 1;
const SALT: usize = MESSAGE + MESSAGE_LEN;

/// Makes Definition 8's signing state durable in an exclusively locked key
/// file: the seed and the next unused leaf. Retries of the recorded message
/// return the same signature.
pub struct SigningKey<K> {
    key: K,
    path: PathBuf,
    _lock: File,
    next_leaf: u32,
    last_message: Option<[u8; MESSAGE_LEN]>,
    last_salt: Vec<u8>,
    failed: bool,
}

impl<K: RawKey> SigningKey<K> {
    const LEAVES: u32 = {
        assert!(K::HEIGHT < 32, "leaf indices are u32");
        1 << K::HEIGHT
    };
    const LEN: usize = SALT + K::Encoding::SALT_LEN;

    /// Write a new key file for the key derived from `seed`, starting at
    /// `next_leaf`: 0 for a fresh seed. One seed, one key file: two files of
    /// one seed sign the same leaves. A seed restored after its file was lost
    /// must start past every leaf it may have signed, including signatures in
    /// transactions that never landed. Refuses an existing file.
    pub fn create(
        path: impl AsRef<Path>,
        seed: &[u8; SEED_LEN],
        next_leaf: u32,
    ) -> Result<Self, SigningError> {
        if next_leaf > Self::LEAVES {
            return Err(SigningError::InvalidLeaf);
        }
        let path = path.as_ref().to_path_buf();
        let lock = lock(&path)?;
        let mut file = options()
            .write(true)
            .create_new(true)
            .open(&path)
            .map_err(|error| match error.kind() {
                io::ErrorKind::AlreadyExists => SigningError::Exists,
                _ => SigningError::Io(error),
            })?;
        let signer = Self {
            key: K::from_seed(seed),
            path,
            _lock: lock,
            next_leaf,
            last_message: None,
            last_salt: std::vec![0; K::Encoding::SALT_LEN],
            failed: false,
        };
        let mut record = signer.record();
        let written = file.write_all(&record).and_then(|()| file.sync_all());
        crate::hazmat::wipe(&mut record);
        written?;
        sync_dir(&signer.path)?;
        Ok(signer)
    }

    /// Open a v4 key file and hold its permanent sidecar lock.
    pub fn open(path: impl AsRef<Path>) -> Result<Self, SigningError> {
        let path = path.as_ref().to_path_buf();
        let lock = lock(&path)?;
        let mut file = File::open(&path).map_err(|error| match error.kind() {
            io::ErrorKind::NotFound => SigningError::Missing,
            _ => SigningError::Io(error),
        })?;
        let mut record = Vec::new();
        file.read_to_end(&mut record)?;
        if record.len() != Self::LEN || record[0] != VERSION {
            crate::hazmat::wipe(&mut record);
            return Err(SigningError::Corrupt);
        }
        let key = K::from_seed(record[SEED..NEXT_LEAF].try_into().unwrap());
        crate::hazmat::wipe(&mut record[SEED..NEXT_LEAF]);
        let next_leaf = u32::from_be_bytes(record[NEXT_LEAF..HAS_MESSAGE].try_into().unwrap());
        if next_leaf > Self::LEAVES {
            return Err(SigningError::Corrupt);
        }
        let message: [u8; MESSAGE_LEN] = record[MESSAGE..SALT].try_into().unwrap();
        let salt = &record[SALT..];
        let last_message = match (record[HAS_MESSAGE], next_leaf.checked_sub(1)) {
            // No retry record: the rest of the record is zero.
            (0, _) if record[MESSAGE..].iter().all(|&b| b == 0) => None,
            // A retry record names an accepted salt at the last spent leaf.
            (1, Some(leaf))
                if K::Encoding::encode::<K::Hash>(key.parameter(), leaf, salt, &message)
                    .is_some() =>
            {
                Some(message)
            }
            _ => return Err(SigningError::Corrupt),
        };
        Ok(Self {
            key,
            path,
            _lock: lock,
            next_leaf,
            last_message,
            last_salt: salt.to_vec(),
            failed: false,
        })
    }

    /// The public key.
    pub fn verifying_key(&self) -> K::VerifyingKey {
        self.key.verifying_key()
    }

    /// The leaf allocated by the next attempt; retries do not advance it.
    pub fn next_leaf(&self) -> u32 {
        self.next_leaf
    }

    /// Leaves not yet spent.
    pub fn remaining(&self) -> u32 {
        Self::LEAVES - self.next_leaf
    }

    /// Sample salts and persist the attempt before signing. Retrying the
    /// recorded message uses its salt. A new attempt replaces the record;
    /// salt exhaustion or randomness failure spends the leaf and clears it.
    pub fn sign(&mut self, message: &[u8; MESSAGE_LEN]) -> Result<Vec<u8>, SigningError> {
        self.sign_with(message, |salt| {
            getrandom::fill(salt).map_err(SigningError::Random)
        })
    }

    fn sign_with(
        &mut self,
        message: &[u8; MESSAGE_LEN],
        fill: impl FnMut(&mut [u8]) -> Result<(), SigningError>,
    ) -> Result<Vec<u8>, SigningError> {
        if self.failed {
            return Err(SigningError::Unusable);
        }
        if self.last_message.as_ref() == Some(message) {
            return self
                .key
                .sign_with_salt(self.next_leaf - 1, message, &self.last_salt)
                .ok_or(SigningError::Corrupt);
        }
        if self.next_leaf >= Self::LEAVES {
            return Err(SigningError::Exhausted);
        }
        let leaf = self.next_leaf;
        let sampled =
            sample_salt::<K::Hash, K::Encoding>(self.key.parameter(), leaf, message, fill);
        // Definition 8 permits one attempt per leaf, including failure.
        // Persist the attempt before returning either a signature or error.
        self.next_leaf = leaf + 1;
        self.last_message = sampled.is_ok().then_some(*message);
        self.last_salt = sampled
            .as_ref()
            .map_or_else(|_| std::vec![0; K::Encoding::SALT_LEN], Clone::clone);
        if let Err(error) = self.write() {
            self.failed = true;
            return Err(error);
        }
        self.key
            .sign_with_salt(leaf, message, &sampled?)
            .ok_or(SigningError::Corrupt)
    }

    fn record(&self) -> Vec<u8> {
        let mut record = std::vec![0; Self::LEN];
        record[0] = VERSION;
        record[SEED..NEXT_LEAF].copy_from_slice(self.key.seed());
        record[NEXT_LEAF..HAS_MESSAGE].copy_from_slice(&self.next_leaf.to_be_bytes());
        if let Some(message) = &self.last_message {
            record[HAS_MESSAGE] = 1;
            record[MESSAGE..SALT].copy_from_slice(message);
            record[SALT..].copy_from_slice(&self.last_salt);
        }
        record
    }

    fn write(&self) -> Result<(), SigningError> {
        let tmp = sibling(&self.path, ".tmp");
        let mut file = options()
            .write(true)
            .create(true)
            .truncate(true)
            .open(&tmp)?;
        let mut record = self.record();
        let written = file.write_all(&record).and_then(|()| file.sync_all());
        crate::hazmat::wipe(&mut record);
        written?;
        drop(file);
        fs::rename(&tmp, &self.path)?;
        sync_dir(&self.path)
    }
}

fn sibling(path: &Path, suffix: &str) -> PathBuf {
    let mut name = path.file_name().unwrap_or_default().to_os_string();
    name.push(suffix);
    path.with_file_name(name)
}

fn options() -> fs::OpenOptions {
    let mut options = File::options();
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    options
}

/// Lock a permanent sidecar: replacing the record must not replace its lock.
/// Never unlink the sidecar; another inode would allow a second holder.
/// On Unix, `try_lock` uses the same `flock` as the TypeScript signer.
fn lock(path: &Path) -> Result<File, SigningError> {
    let file = options()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(sibling(path, ".lock"))?;
    match file.try_lock() {
        Ok(()) => Ok(file),
        Err(TryLockError::WouldBlock) => Err(SigningError::Locked),
        Err(TryLockError::Error(error)) => Err(error.into()),
    }
}

/// Sync the directory entry after creating or replacing the record.
fn sync_dir(path: &Path) -> Result<(), SigningError> {
    #[cfg(unix)]
    {
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
        File::open(parent.unwrap_or(Path::new(".")))?.sync_all()?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SALT_LEN, tests::TreeSigningKey};

    #[test]
    fn failed_grinding_and_persistence_never_release_a_signature() {
        let dir =
            std::env::temp_dir().join(std::format!("winternitz-failure-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("once.key");
        let mut signer = TreeSigningKey::create(&path, &[1; SEED_LEN], 0).unwrap();
        let message = [0; MESSAGE_LEN];
        let mut bad = [0; SALT_LEN];
        for counter in 0u32.. {
            bad[..4].copy_from_slice(&counter.to_le_bytes());
            if crate::tests::encode(&bad, &signer.verifying_key().parameter, 0, &message).is_none()
            {
                break;
            }
        }
        let mut trials = 0;
        assert!(matches!(
            signer.sign_with(&message, |salt| {
                trials += 1;
                salt.copy_from_slice(&bad);
                Ok(())
            }),
            Err(SigningError::SaltsExhausted)
        ));
        assert_eq!(trials, crate::hazmat::MAX_TRIALS);
        assert!(matches!(
            signer.sign_with(&message, |_| Err(SigningError::Io(io::Error::other(
                "entropy unavailable"
            )))),
            Err(SigningError::Io(_))
        ));
        assert_eq!(signer.next_leaf(), 2);
        let before = std::fs::read(&path).unwrap();
        assert_eq!(before[HAS_MESSAGE], 0);
        drop(signer);
        let mut signer = TreeSigningKey::open(&path).unwrap();
        assert_eq!(signer.next_leaf(), 2);

        std::fs::create_dir(sibling(&path, ".tmp")).unwrap();
        assert!(matches!(signer.sign(&message), Err(SigningError::Io(_))));
        assert!(matches!(signer.sign(&message), Err(SigningError::Unusable)));
        assert_eq!(std::fs::read(&path).unwrap(), before);
        drop(signer);
        std::fs::remove_dir(sibling(&path, ".tmp")).unwrap();
        let mut signer = TreeSigningKey::open(&path).unwrap();
        let sig = signer.sign(&message).unwrap();
        assert_eq!(
            signer
                .sign_with(&message, |_| panic!("retry drew randomness"))
                .unwrap(),
            sig
        );
        drop(signer);
        let mut signer = TreeSigningKey::open(&path).unwrap();
        assert_eq!(
            signer
                .sign_with(&message, |_| panic!("reopened retry drew randomness"))
                .unwrap(),
            sig
        );
        assert_eq!(signer.verifying_key().verify(&message, &sig), Ok(()));
        drop(signer);
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn inconsistent_retry_records_and_legacy_files_are_rejected() {
        let dir =
            std::env::temp_dir().join(std::format!("winternitz-corrupt-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("once.key");
        let record = include_bytes!("../tests/winternitz.key");
        let mut variants = std::vec::Vec::new();
        let mut no_leaf = record.to_vec();
        no_leaf[NEXT_LEAF..HAS_MESSAGE].fill(0);
        variants.push(no_leaf);
        let mut no_message = record.to_vec();
        no_message[HAS_MESSAGE] = 0;
        variants.push(no_message);
        let key = crate::hazmat::SecretKey::<
            crate::Keccak256,
            crate::TargetSum<{ crate::TARGET_SUM }>,
        >::from_seed(record[SEED..NEXT_LEAF].try_into().unwrap());
        let mut invalid_salt = record.to_vec();
        for counter in 0u32.. {
            invalid_salt[SALT..SALT + 4].copy_from_slice(&counter.to_le_bytes());
            if crate::tests::encode(
                &invalid_salt[SALT..],
                key.parameter(),
                0,
                record[MESSAGE..SALT].try_into().unwrap(),
            )
            .is_none()
            {
                break;
            }
        }
        variants.push(invalid_salt);
        let mut legacy = std::vec![0; 89];
        legacy[0] = 1;
        variants.push(legacy);
        let mut extra = record.to_vec();
        extra.push(0);
        variants.push(extra);
        for bytes in variants {
            std::fs::write(&path, bytes).unwrap();
            assert!(matches!(
                crate::SigningKey::open(&path),
                Err(SigningError::Corrupt)
            ));
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
