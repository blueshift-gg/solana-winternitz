use crate::hazmat::{self, RawKey, Secrets};

use num_bigint::BigUint;
use serde_json::Value;
use std::vec::Vec;

use crate::{
    Encoding, Error, MESSAGE_LEN, PARAMETER_LEN, PUBLIC_KEY_LEN, SALT_LEN, SIGNATURE_LEN,
    Signature, SigningKey, TARGET_SUM, TargetSum, VerifyingKey,
    primitives::{self, ELEMENT_LEN, Node, ROLE_CHAIN, ROLE_MESSAGE, ROLE_TREE},
    syscalls,
};

/// The default encoding and its dimensions.
type Sum = TargetSum<TARGET_SUM>;
const CHAINS: usize = Sum::CHAINS;
const ELEMENTS_LEN: usize = Sum::ELEMENTS_LEN;
const POSITIONS: u8 = Sum::TOP + 1;

/// The default scheme's codeword.
pub(crate) fn encode(
    salt: &[u8],
    parameter: &[u8],
    leaf: u32,
    message: &[u8; MESSAGE_LEN],
) -> Option<[u8; CHAINS]> {
    Sum::encode::<crate::Keccak256>(parameter.try_into().unwrap(), leaf, salt, message)
}

fn hex(s: &str) -> Vec<u8> {
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn to_hex(b: &[u8]) -> std::string::String {
    b.iter().map(|x| std::format!("{x:02x}")).collect()
}

// Deliberately non-random public test data, never a production derivation.
fn key<K: RawKey>(tag: u8) -> K {
    let secrets: Vec<u8> = (0..K::LEAVES as usize * K::Encoding::ELEMENTS_LEN)
        .map(|i| (i % 251) as u8 ^ tag)
        .collect();
    K::from_secrets(&secrets, parameter(tag)).unwrap()
}

fn salt(parameter: &[u8], leaf: u32, message: &[u8; MESSAGE_LEN]) -> [u8; SALT_LEN] {
    let mut salt = [0; SALT_LEN];
    for counter in 0u32.. {
        salt[..4].copy_from_slice(&counter.to_le_bytes());
        if encode(&salt, parameter, leaf, message).is_some() {
            return salt;
        }
    }
    unreachable!()
}

fn sign<K: RawKey>(key: &K, leaf: u32, message: &[u8; MESSAGE_LEN]) -> K::Signature {
    key.sign_at_with_salt(leaf, message, &salt(key.parameter(), leaf, message))
        .unwrap()
}

fn parameter(i: u8) -> [u8; PARAMETER_LEN] {
    [0x50 ^ i; PARAMETER_LEN]
}

/// Pad a test tag to the fixed message length.
fn message(tag: &[u8]) -> [u8; MESSAGE_LEN] {
    let mut m = [0u8; MESSAGE_LEN];
    m[..tag.len()].copy_from_slice(tag);
    m
}

/// A 256-leaf instance for the key-file tests, without a Merkle tree: its
/// public key lists every leaf. `solana-xmss` is the real one.
pub(crate) struct Tree(Secrets<Sum>);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TreeKey {
    pub(crate) parameter: [u8; PARAMETER_LEN],
    leaves: [Node; 256],
}

impl AsRef<[u8]> for TreeKey {
    fn as_ref(&self) -> &[u8] {
        &self.parameter
    }
}

impl TreeKey {
    pub(crate) fn verify(
        &self,
        message: &[u8; MESSAGE_LEN],
        signature: &TreeSignature,
    ) -> Result<(), Error> {
        let mut elements = signature.elements;
        let leaf = primitives::leaf::<crate::Keccak256, Sum>(
            &self.parameter,
            signature.leaf,
            &signature.salt,
            &mut elements,
            message,
        );
        match leaf == self.leaves.get(signature.leaf as usize).copied() {
            true => Ok(()),
            false => Err(Error::InvalidSignature),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TreeSignature {
    leaf: u32,
    salt: [u8; SALT_LEN],
    elements: [u8; ELEMENTS_LEN],
}

impl TreeSignature {
    fn leaf(&self) -> u32 {
        self.leaf
    }
}

impl RawKey for Tree {
    type Hash = crate::Keccak256;
    type Encoding = Sum;
    type Signature = TreeSignature;
    type VerifyingKey = TreeKey;
    const LEAVES: u32 = 256;
    const HEIGHT: u8 = 8;

    fn from_secrets(secrets: &[u8], parameter: [u8; PARAMETER_LEN]) -> Result<Self, Error> {
        Secrets::from_bytes(Self::LEAVES, secrets, parameter).map(Self)
    }
    fn secrets(&self) -> &[u8] {
        self.0.as_bytes()
    }
    fn parameter(&self) -> &[u8; PARAMETER_LEN] {
        self.0.parameter()
    }
    fn verifying_key(&self) -> TreeKey {
        TreeKey {
            parameter: *self.0.parameter(),
            leaves: core::array::from_fn(|leaf| self.0.leaf::<crate::Keccak256>(leaf as u32)),
        }
    }
    fn sign_at_with_salt(
        &self,
        leaf: u32,
        message: &[u8; MESSAGE_LEN],
        salt: &[u8],
    ) -> Option<TreeSignature> {
        let signature = self.0.sign::<crate::Keccak256>(leaf, message, salt)?;
        Some(TreeSignature {
            leaf,
            salt: signature[..SALT_LEN].try_into().unwrap(),
            elements: signature[SALT_LEN..].try_into().unwrap(),
        })
    }
}

pub(crate) type TreeSigningKey = hazmat::SigningKey<Tree>;

/// Lemma 7's `η_T`, the points of `[w]^v` with coordinate sum `v(w−1) − d`,
/// by inclusion–exclusion.
fn layer_size(v: usize, w: usize, d: usize) -> BigUint {
    let binom = |n: usize, k: usize| -> BigUint {
        (0..k).fold(BigUint::from(1u8), |acc, i| {
            acc * BigUint::from(n - i) / BigUint::from(i + 1)
        })
    };
    let (mut plus, mut minus) = (BigUint::from(0u8), BigUint::from(0u8));
    for s in 0..=d / w {
        let term = binom(v, s) * binom(d - s * w + v - 1, v - 1);
        if s % 2 == 0 {
            plus += term
        } else {
            minus += term
        }
    }
    plus - minus
}

/// Parameter Requirements 2 and 3, eqs. (13)–(16), with L = 256 and K = 2^25.
/// The parameters are sized for `solana-xmss`'s 256 leaves; one leaf needs less.
#[test]
fn parameters_satisfy_dkkw25_requirements() {
    let (kc, kq) = (128.0f64, 64.0f64);
    let (log5, log3, log12) = (5f64.log2(), 3f64.log2(), 12f64.log2());
    let (w, v, log_l, log_k) = (
        f64::from(POSITIONS).log2(),
        CHAINS as f64,
        8.0,
        f64::from(hazmat::MAX_TRIALS).log2(),
    );
    // (13) digest, (14) salt, (15) element, (16) parameter, with qs = L.
    assert!(v * w >= (kc + log5 + 1.0).max(2.0 * (kq + log5 + 1.0) + 3.0));
    assert!(
        (8 * SALT_LEN) as f64
            >= (kc + log5 + log_l + log_k + 1.0).max(2.0 * (kq + log5 + log3 + log_k) + log_l)
    );
    assert!(
        (8 * ELEMENT_LEN) as f64
            >= (kc + log5 + 2.0 * w + log_l + v.log2())
                .max(2.0 * (kq + log5 + 2.0 * w + log_l + v.log2() + log12))
    );
    assert!((8 * PARAMETER_LEN) as f64 >= (kc + log5 + 3.0).max(2.0 * (kq + log5 + 2.0) + 5.0));
    // b-wagn/hashsig-parameters@95a80bc lower_bounds.py, same inputs, rounded
    // up to bytes as hash-sig's instantiations do.
    const { assert!(8 * ELEMENT_LEN >= 183 && 8 * PARAMETER_LEN >= 142 && 8 * SALT_LEN >= 194) };
    const { assert!(ELEMENT_LEN == 32 && PARAMETER_LEN == 18 && SALT_LEN == 25) };
    assert!(CHAINS * usize::from(w as u8) >= 138);

    // The target is the largest sum whose expected salt count (Lemma 7's
    // coefficient) stays within 2^20, and K leaves 32 times that many tries.
    let steps = CHAINS * usize::from(POSITIONS - 1) - usize::from(TARGET_SUM);
    assert_eq!(steps, 152);
    let trials = |steps| {
        BigUint::from(POSITIONS).pow(CHAINS as u32) / layer_size(CHAINS, POSITIONS.into(), steps)
    };
    assert!(trials(steps) <= BigUint::from(1u32 << 20));
    assert!(trials(steps - 1) > BigUint::from(1u32 << 20));
    assert!(trials(steps) * 32u32 <= BigUint::from(hazmat::MAX_TRIALS));
    assert_eq!(PUBLIC_KEY_LEN, 50);
    assert_eq!(SIGNATURE_LEN, 1177);
}

/// Keccak known answers also check concatenation of hash-input slices.
#[test]
fn hash_is_keccak_256() {
    assert_eq!(
        to_hex(&<crate::Keccak256 as crate::Hash>::hashv(&[b""])),
        "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470"
    );
    assert_eq!(
        to_hex(&<crate::Keccak256 as crate::Hash>::hashv(&[b"a", b"bc"])),
        "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45"
    );
}

/// `sys_hash` is agave's murmur3: `sol_sha256` per solana-define-syscall,
/// `sol_sha512` per solana-ecvrf. `sol_keccak256`'s id is what the SBPF
/// test exercises.
#[test]
fn syscall_ids_match_published_values() {
    assert_eq!(syscalls::sys_hash("sol_sha256"), 0x11f49d86);
    assert_eq!(syscalls::sys_hash("sol_sha512"), 0x9229cdcc);
}

/// `solana-xmss` relies on these: leaves and nodes share the tree role, with
/// leaves alone at level 0, and the chain and message roles differ from it.
/// The layouts are pinned against hash-sig in `solana-xmss`'s reference test.
#[test]
fn hash_domains_are_disjoint() {
    assert_eq!(
        [ROLE_CHAIN, ROLE_TREE, ROLE_MESSAGE],
        [0, 1, 2],
        "eqs. (17)–(19)"
    );
    let p = parameter(1);
    let (left, right) = ([1; ELEMENT_LEN], [2; ELEMENT_LEN]);
    let mut input = p.to_vec();
    input.extend([ROLE_TREE, 3, 0, 0, 0, 5]);
    input.extend(left);
    input.extend(right);
    assert_eq!(
        primitives::node::<crate::Keccak256>(&p, 3, 5, &left, &right)[..],
        <crate::Keccak256 as crate::Hash>::hashv(&[&input])[..]
    );
    let refused = std::panic::catch_unwind(|| {
        primitives::node::<crate::Keccak256>(&parameter(1), 0, 0, &[0; 32], &[0; 32])
    });
    assert!(refused.is_err(), "a node at level 0 would be a leaf");

    // A signature's leaf is the tree-role hash at level 0 of its chain ends.
    let secrets = Secrets::<Sum>::from_bytes(2, &[9; 2 * ELEMENTS_LEN], p).unwrap();
    let m = message(b"domains");
    let accepted = salt(&p, 1, &m);
    let elements = secrets.sign::<crate::Keccak256>(1, &m, &accepted).unwrap()[SALT_LEN..].to_vec();
    let leaf = |leaf| {
        primitives::leaf::<crate::Keccak256, Sum>(&p, leaf, &accepted, &mut elements.clone(), &m)
    };
    assert_eq!(leaf(1), Some(secrets.leaf::<crate::Keccak256>(1)));
    assert_ne!(
        secrets.leaf::<crate::Keccak256>(0),
        secrets.leaf::<crate::Keccak256>(1)
    );
    assert_ne!(
        leaf(0),
        Some(secrets.leaf::<crate::Keccak256>(1)),
        "the leaf index is bound"
    );
}

/// Another hash or target sum is another scheme: it signs and verifies on its own,
/// and its signatures mean nothing to a key of a different scheme with the same bytes.
#[test]
fn schemes_do_not_mix() {
    use crate::{Sha256, generic};
    type Other = generic::SecretKey<Sha256, TargetSum<300>>;
    let m = message(b"schemes");
    let sk = key::<Other>(3);
    let pk = sk.verifying_key();
    let mut counter = 0u64;
    let sig = sk
        .sign_at(0, &m, |salt| {
            counter += 1;
            salt.fill(0);
            salt[..8].copy_from_slice(&counter.to_le_bytes());
            Ok(())
        })
        .unwrap();
    assert_eq!(pk.verify(&m, &sig), Ok(()));
    let bytes = *pk.as_bytes();
    for refused in [
        generic::VerifyingKey::<Sha256, TargetSum<301>>::from_bytes(&bytes).verify(&m, &sig),
        generic::VerifyingKey::<crate::Keccak256, TargetSum<300>>::from_bytes(&bytes)
            .verify(&m, &sig),
    ] {
        assert_eq!(refused, Err(Error::InvalidSignature));
    }
}

#[test]
fn tampering_is_rejected() {
    let m = message(b"tamper");
    let sk = key::<hazmat::SecretKey>(2);
    let pk = sk.verifying_key();
    let sig = sign(&sk, 0, &m);
    assert_eq!(pk.verify(&m, &sig), Ok(()));
    for i in 0..SIGNATURE_LEN {
        let mut t = sig;
        t.0[i] ^= 1;
        assert_eq!(pk.verify(&m, &t), Err(Error::InvalidSignature), "byte {i}");
    }
    for i in 0..PUBLIC_KEY_LEN {
        let mut p = pk;
        p.0[i] ^= 1;
        assert_eq!(p.verify(&m, &sig), Err(Error::InvalidSignature));
    }
    for i in 0..MESSAGE_LEN {
        let mut t = m;
        t[i] ^= 1;
        assert_eq!(pk.verify(&t, &sig), Err(Error::InvalidSignature));
    }
}

fn temp_dir(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(std::format!(
        "solana-winternitz-{name}-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Key-file offset of the next leaf: version, height, parameter.
const NEXT_LEAF: usize = 2 + PARAMETER_LEN;

#[test]
fn signer_owns_leaf_allocation() {
    use crate::SigningError;
    type Tree = TreeSigningKey;
    const LEAVES: u32 = 256;
    let dir = temp_dir("signer");
    let path = dir.join("tree.key");
    let (a, b, y, z) = (message(b"a"), message(b"b"), message(b"y"), message(b"z"));

    let mut signer = Tree::create(&path).unwrap();
    let pk = signer.verifying_key();
    assert_eq!(signer.remaining(), LEAVES);
    assert!(matches!(Tree::create(&path), Err(SigningError::Locked)));
    assert!(matches!(Tree::open(&path), Err(SigningError::Locked)));

    let sig_a = signer.sign(&a).unwrap();
    assert_eq!(sig_a.leaf(), 0);
    assert_eq!(pk.verify(&a, &sig_a), Ok(()));
    assert_eq!(signer.sign(&a).unwrap(), sig_a);
    assert_eq!(signer.next_leaf(), 1);

    assert_eq!(signer.remaining(), LEAVES - 1);
    let sig_b = signer.sign(&b).unwrap();
    assert_eq!(sig_b.leaf(), 1);
    drop(signer);

    assert!(matches!(Tree::create(&path), Err(SigningError::Exists)));
    assert!(matches!(
        SigningKey::open(&path),
        Err(SigningError::Corrupt)
    ));
    assert!(matches!(
        Tree::open(dir.join("none.key")),
        Err(SigningError::Missing)
    ));

    // Restart: continue at the record; an older message is a new leaf.
    let mut signer = Tree::open(&path).unwrap();
    assert_eq!(signer.next_leaf(), 2);
    assert_eq!(signer.sign(&b).unwrap(), sig_b);
    assert_eq!(signer.sign(&a).unwrap().leaf(), 2);
    drop(signer);
    assert!(matches!(
        Tree::open(&path).unwrap().require_next_leaf_at_least(4),
        Err(SigningError::LeafBelowMinimum {
            next_leaf: 3,
            minimum: 4
        })
    ));
    Tree::open(&path)
        .unwrap()
        .require_next_leaf_at_least(3)
        .unwrap();

    // An uncommitted temporary file must not advance state.
    std::fs::write(dir.join("tree.key.tmp"), b"garbage").unwrap();
    assert_eq!(Tree::open(&path).unwrap().next_leaf(), 3);

    // A released sidecar remains reusable regardless of its contents.
    let lock = dir.join("tree.key.lock");
    std::fs::write(&lock, "anything").unwrap();
    drop(Tree::open(&path).unwrap());
    assert!(lock.exists());
    let record = std::fs::read(&path).unwrap();
    std::fs::write(&path, &record[..record.len() - 1]).unwrap();
    assert!(matches!(Tree::open(&path), Err(SigningError::Corrupt)));

    // Last leaf: one more message, then only that one.
    let mut last = record.clone();
    last[NEXT_LEAF..NEXT_LEAF + 4].copy_from_slice(&(LEAVES - 1).to_be_bytes());
    let accepted = salt(&last[2..20], LEAVES - 2, &last[25..57].try_into().unwrap());
    last[57..82].copy_from_slice(&accepted);
    std::fs::write(&path, &last).unwrap();
    let mut signer = Tree::open(&path).unwrap();
    assert_eq!(signer.remaining(), 1);
    let sig_z = signer.sign(&z).unwrap();
    assert_eq!(sig_z.leaf(), LEAVES - 1);
    assert_eq!(signer.remaining(), 0);
    assert!(matches!(signer.sign(&y), Err(SigningError::Exhausted)));
    assert_eq!(signer.sign(&z).unwrap(), sig_z);
    drop(signer);

    // The one-leaf instance.
    let path = dir.join("once.key");
    let mut once = SigningKey::create(&path).unwrap();
    let s = once.sign(&a).unwrap();
    assert_eq!(once.verifying_key().verify(&a, &s), Ok(()));
    assert_eq!(once.sign(&a).unwrap(), s);
    assert!(matches!(once.sign(&b), Err(SigningError::Exhausted)));
    drop(once);
    assert!(matches!(Tree::open(&path), Err(SigningError::Corrupt)));
    std::fs::remove_dir_all(&dir).unwrap();
}

/// Subprocess entry point for the lock-recovery test.
#[test]
fn hold_key_file() {
    let Ok(path) = std::env::var("SOLANA_WINTERNITZ_HOLD") else {
        return;
    };
    let _held = SigningKey::open(&path).unwrap();
    std::println!("HOLDING");
    loop {
        std::thread::sleep(core::time::Duration::from_secs(1));
    }
}

#[test]
fn lock_dies_with_its_holder() {
    use crate::SigningError;
    use std::io::BufRead;
    let dir = temp_dir("holder");
    let path = dir.join("once.key");
    drop(SigningKey::create(&path).unwrap());
    let mut child = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "tests::hold_key_file", "--nocapture"])
        .env("SOLANA_WINTERNITZ_HOLD", &path)
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut lines = std::io::BufReader::new(child.stdout.take().unwrap()).lines();
    assert!(lines.any(|line| line.unwrap() == "HOLDING"));
    assert!(matches!(SigningKey::open(&path), Err(SigningError::Locked)));
    child.kill().unwrap();
    child.wait().unwrap();
    drop(SigningKey::open(&path).unwrap());
    std::fs::remove_dir_all(&dir).unwrap();
}

/// A key file and its recorded signature pin signing in both languages.
#[test]
fn sampled_vectors_are_reproduced() {
    let vectors: Value = serde_json::from_str(include_str!("../tests/sampled.json")).unwrap();
    let dir = temp_dir("fixture");
    let path = dir.join("once.key");
    std::fs::write(&path, include_bytes!("../tests/winternitz.key")).unwrap();
    let before = std::fs::read(&path).unwrap();
    let mut once = SigningKey::open(&path).unwrap();
    let m = before[25..57].try_into().unwrap();
    let expected = hex(vectors["one_time_signature"].as_str().unwrap());
    let sig = once.sign(&m).unwrap();
    assert_eq!(sig.0.as_slice(), expected);
    assert_eq!(once.verifying_key().verify(&m, &sig), Ok(()));
    assert_eq!(std::fs::read(&path).unwrap(), before);
    drop(once);
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn raw_keys_require_all_chain_starts() {
    assert!(hazmat::SecretKey::from_secrets(&[0; 32], parameter(0)).is_err());
    assert!(hazmat::SecretKey::from_secrets(&[0; 2 * ELEMENTS_LEN], parameter(0)).is_err());
    assert!(Secrets::<Sum>::from_bytes(0, &[], parameter(0)).is_err());
    assert!(Secrets::<Sum>::from_bytes(2, &[0; ELEMENTS_LEN], parameter(0)).is_err());
    let key = key::<hazmat::SecretKey>(1);
    let m = message(b"bad salt");
    assert!(key.sign_at_with_salt(1, &m, &[0; SALT_LEN]).is_none());
    let bad = (0u32..)
        .find_map(|counter| {
            let mut salt = [0; SALT_LEN];
            salt[..4].copy_from_slice(&counter.to_le_bytes());
            encode(&salt, key.parameter(), 0, &m)
                .is_none()
                .then_some(salt)
        })
        .unwrap();
    assert!(key.sign_at_with_salt(0, &m, &bad).is_none());
}

/// Regenerate the key-file fixture and its signature.
#[test]
#[ignore]
fn regenerate_sampled_vectors() {
    let dir = temp_dir("regenerate");
    let path = dir.join("once.key");
    let mut once = SigningKey::create(&path).unwrap();
    let sig = once.sign(&message(b"sampled fixture")).unwrap();
    drop(once);
    std::fs::copy(&path, "tests/winternitz.key").unwrap();
    std::fs::write("tests/sampled.json", serde_json::to_string_pretty(&serde_json::json!({
        "test_inputs": "Public test data only: tests/winternitz.key is a key file with a recorded attempt; one_time_signature is the signature that attempt reproduces.",
        "one_time_signature": to_hex(&sig.0),
    })).unwrap() + "\n").unwrap();
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn sdk_encoding_contract() {
    let key = VerifyingKey::from_bytes(&[7; PUBLIC_KEY_LEN]);
    assert_eq!(
        VerifyingKey::try_from(key.as_bytes().as_slice()).unwrap(),
        key
    );
    assert_eq!(VerifyingKey::ref_from_bytes(key.as_bytes()).unwrap(), &key);
    assert_eq!(
        VerifyingKey::try_from(&[0u8; 40][..]),
        Err(Error::InvalidLength)
    );
    let signature = Signature::from_bytes(&[0; SIGNATURE_LEN]);
    assert_eq!(
        Signature::try_from(&signature.as_bytes()[..]).unwrap(),
        signature
    );
    assert_eq!(
        key.verify(&[0; MESSAGE_LEN], &signature),
        Err(Error::InvalidSignature)
    );
    assert_eq!(
        Signature::try_from(&[0u8; 852][..]),
        Err(Error::InvalidLength)
    );
}

/// Verify-only known answers, checked byte for byte by the Rust and
/// TypeScript verifiers: a valid signature and mutations each verifier must refuse.
#[test]
fn verify_vectors() {
    let vectors: Value = serde_json::from_str(include_str!("../tests/vectors.json")).unwrap();
    let pk =
        VerifyingKey::try_from(hex(vectors["public_key"].as_str().unwrap()).as_slice()).unwrap();
    let cases = vectors["cases"].as_array().unwrap();
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let m: [u8; MESSAGE_LEN] = hex(case["message"].as_str().unwrap()).try_into().unwrap();
        let sig = Signature::try_from(hex(case["signature"].as_str().unwrap()).as_slice()).unwrap();
        let expected = if case["valid"].as_bool().unwrap() {
            Ok(())
        } else {
            Err(Error::InvalidSignature)
        };
        assert_eq!(pk.verify(&m, &sig), expected, "{name}");
    }
    assert_eq!(cases.len(), 5);
}

/// Regenerate `tests/vectors.json`.
#[test]
#[ignore]
fn regenerate_verify_vectors() {
    fn case(name: &str, m: &[u8; MESSAGE_LEN], sig: &[u8], valid: bool) -> Value {
        serde_json::json!({ "name": name, "message": to_hex(m), "signature": to_hex(sig), "valid": valid })
    }
    /// A salt whose digest digits sum below the target, or above it: encoding refuses both.
    fn bad_salt(parameter: &[u8], m: &[u8; MESSAGE_LEN], above: bool) -> [u8; SALT_LEN] {
        (0u32..)
            .find_map(|counter| {
                let mut salt = [0xa5; SALT_LEN];
                salt[..4].copy_from_slice(&counter.to_le_bytes());
                // Leaf 0's message tweak.
                let sum: u16 = <crate::Keccak256 as crate::Hash>::hashv(&[
                    &salt,
                    parameter,
                    &[2, 0, 0, 0, 0, 0x84, 0x01],
                    m,
                ])[..18]
                    .iter()
                    .map(|b| u16::from(b & 15) + u16::from(b >> 4))
                    .sum();
                (if above {
                    sum > TARGET_SUM
                } else {
                    sum < TARGET_SUM
                })
                .then_some(salt)
            })
            .unwrap()
    }

    let once = key::<hazmat::SecretKey>(7);
    let once_pk = once.verifying_key();
    let m = message(b"one-time");
    let sig = sign(&once, 0, &m).0;
    let mut other = m;
    other[31] ^= 1;
    // Each refused salt is signed for its own codeword from the secret chain starts, so
    // that only the target-sum check refuses it.
    let off_target = |above: bool| {
        let salt = bad_salt(once_pk.parameter(), &m, above);
        let digest = <crate::Keccak256 as crate::Hash>::hashv(&[
            &salt,
            once_pk.parameter(),
            &[2, 0, 0, 0, 0, 0x84, 0x01],
            &m,
        ]);
        let mut chain = primitives::Chain::<crate::Keccak256>::new(once_pk.parameter(), 0);
        let mut forged = sig;
        forged[..SALT_LEN].copy_from_slice(&salt);
        for i in 0..CHAINS {
            let start: [u8; ELEMENT_LEN] =
                core::array::from_fn(|j| ((i * ELEMENT_LEN + j) % 251) as u8 ^ 7);
            let digit = digest[i / 2] >> (4 * (i % 2)) & 0x0f;
            forged[SALT_LEN + i * ELEMENT_LEN..][..ELEMENT_LEN]
                .copy_from_slice(&chain.walk(i as u8, 0, digit, &start));
        }
        forged
    };
    let (bad_sum, over_sum) = (off_target(false), off_target(true));
    let mut element = sig;
    element[SALT_LEN + 5 * ELEMENT_LEN] ^= 0x80;
    let cases = std::vec![
        case("valid", &m, &sig, true),
        case("other message", &other, &sig, false),
        case("salt misses the target sum", &m, &bad_sum, false),
        case("salt overshoots the target sum", &m, &over_sum, false),
        case("chain element flipped", &m, &element, false),
    ];

    std::fs::write(
        "tests/vectors.json",
        serde_json::to_string_pretty(&serde_json::json!({
            "test_inputs": "Public test data only: chain-start byte i = (i mod 251) xor 7; P = 18 bytes of 0x57; salt = first accepted counter LE32 padded to 25 bytes. The two target-sum cases are signed for their own codewords, so only the sum check refuses them. Every invalid case must fail verification.",
            "public_key": to_hex(&once_pk.0),
            "cases": cases,
        }))
        .unwrap()
            + "\n",
    )
    .unwrap();
}

/// Classical Winternitz at both widths against an independent Python `hashlib`
/// computation of the key and signature over SHA-256, and its rejections.
#[test]
fn checksum_encodings() {
    use crate::{Checksum, Keccak256, Sha256, generic};
    use sha2::Digest;
    fn check<E: Encoding>(public_key: &str, signature_hash: &str) {
        let starts: Vec<u8> = (0..E::ELEMENTS_LEN).map(|i| (i % 251) as u8).collect();
        let sk =
            generic::SecretKey::<Sha256, E>::from_secrets(&starts, [9; PARAMETER_LEN]).unwrap();
        let m: [u8; MESSAGE_LEN] = core::array::from_fn(|i| i as u8);
        let pk = sk.verifying_key();
        let sig = sk.sign_at(0, &m, |_| Ok(())).unwrap();
        assert_eq!(sig.as_ref().len(), E::SIGNATURE_LEN);
        assert_eq!(to_hex(pk.as_bytes()), public_key);
        assert_eq!(to_hex(&sha2::Sha256::digest(sig.as_ref())), signature_hash);
        assert_eq!(pk.verify(&m, &sig), Ok(()));

        let invalid = Err(Error::InvalidSignature);
        let keccak = generic::VerifyingKey::<Keccak256, E>::from_bytes(pk.as_bytes());
        assert_eq!(keccak.verify(&m, &sig), invalid);
        for i in 0..E::CHAINS {
            let mut tampered = sig;
            tampered.as_mut()[i * ELEMENT_LEN] ^= 1;
            assert_eq!(pk.verify(&m, &tampered), invalid);
        }
        // Every single-digit change needs a chain walked backwards: the checksum
        // falls when a digit rises, and the digit itself when it falls.
        let encode =
            |m: &[u8; MESSAGE_LEN]| E::encode::<Sha256>(&[0; PARAMETER_LEN], 0, &[], m).unwrap();
        let x = encode(&m);
        for i in 0..MESSAGE_LEN {
            for delta in [0x01, 0x10, 0xff, 0xf0, 0x0f] {
                let mut other = m;
                other[i] = other[i].wrapping_add(delta);
                let y = encode(&other);
                assert!(y.as_ref().iter().zip(x.as_ref()).any(|(a, b)| a < b));
                assert!(y.as_ref().iter().all(|&digit| digit <= E::TOP));
                assert_eq!(pk.verify(&other, &sig), invalid);
            }
        }
    }
    check::<Checksum<4>>(
        "ea93dce71abac311569c7295d35608c95b45e80085616939617ff7a33bcab802090909090909090909090909090909090909",
        "2fa610df6b06cebbd17b2b69786dc5dcc422cd1970f76318f9128cbe8f925b87",
    );
    check::<Checksum<8>>(
        "5e4022c6262160f30b63957b700a4d07641fa269fe2c9c95e8fd0d378e9b5dd8090909090909090909090909090909090909",
        "a17083aa2939ae02b9263b93d957a260d231a66139fc711f618ed4622db15bf2",
    );
    const { assert!(Checksum::<4>::SIGNATURE_LEN == 2144 && Checksum::<8>::SIGNATURE_LEN == 1088) };
}
