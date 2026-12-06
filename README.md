# Solana Winternitz

[![CI](https://github.com/blueshift-gg/solana-winternitz/actions/workflows/ci.yml/badge.svg)](https://github.com/blueshift-gg/solana-winternitz/actions/workflows/ci.yml)
[![Crates.io](https://img.shields.io/crates/v/solana-winternitz.svg)](https://crates.io/crates/solana-winternitz)
[![Docs.rs](https://docs.rs/solana-winternitz/badge.svg)](https://docs.rs/solana-winternitz)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

One-time hash-based signatures for Solana programs: DKKW25 target-sum
Winternitz over a 256-bit hash of your choice, Keccak-256 by default.
Verification is `no_std` and hashes with Solana's syscalls.

| Crate | Max. signatures per key | Signature | Public key | Verify CU |
|---|---:|---:|---:|---:|
| `solana-winternitz` | 1 | 1,177 bytes | 50 bytes | ~24,000 |
| [`solana-xmss`](https://github.com/blueshift-gg/solana-xmss) | 256 | 1,437 bytes | 50 bytes | ~25,700 |

A one-time key must sign exactly one message: two signatures from the same
key let anyone forge. If a signed message can fail and need signing again,
use [`solana-xmss`](https://github.com/blueshift-gg/solana-xmss), whose 256 leaves are one-time keys under a single
public key.

## Usage

```toml
[dependencies]
solana-winternitz = "0.4.0"
```

```rust
use solana_winternitz::{Error, VerifyingKey};

fn verify(key: &[u8], digest: &[u8; 32], signature: &[u8]) -> Result<(), Error> {
    VerifyingKey::try_from(key)?.verify(digest, signature)
}
```

Verification takes a 32-byte digest; your application chooses how to hash
its message.

### Other hashes and encodings

The scheme has two parameters, each a trait: the [`Hash`] its chains are built
on, and the [`Encoding`] that turns a message into the positions the chains
are opened at. `VerifyingKey` is `generic::VerifyingKey<Keccak256, TargetSum<388>>`.

```rust
use solana_winternitz::{Checksum, Sha256, TargetSum, generic};

type SumKey = generic::VerifyingKey<Sha256, TargetSum<300>>;
type ClassicalKey = generic::VerifyingKey<Sha256, Checksum<8>>;
```

| Encoding | Signature | Verify CU |
|---|---:|---:|
| `TargetSum<388>` (default) | 1,177 bytes | ~24,000, every signature |
| `Checksum<4>` | 2,144 bytes | 11,000 to 141,000, by digest; ~75,000 typical |
| `Checksum<8>` | 1,088 bytes | 72,000 to 1,150,000, by digest; ~600,000 typical |

`TargetSum<T>` is DKKW25's target-sum encoding: the signer tries salts until
the digits of the salted message hash sum to `T`. A higher sum means fewer
hashes to verify and more salts to try; a sum no codeword can reach fails to
compile. `Checksum<W>` is classical Winternitz with `W`-bit digits and a
checksum: no salt and no retries, at the costs above. It signs the digest as
given, so the digest must come from a collision-resistant hash.

Each choice is its own scheme: a key has the type of its scheme, and keys and
signatures of one are worthless under another. A signature is plain bytes,
`Encoding::SIGNATURE_LEN` of them. Implement [`Hash`] to bring another 256-bit
hash.

### Signing

Enable the `sign` feature for the host signer. Every key is derived from a
32-byte seed, so the seed alone restores it:

```rust,no_run
# #[cfg(feature = "sign")]
# fn main() -> Result<(), Box<dyn std::error::Error>> {
use solana_winternitz::SigningKey;

let seed: [u8; 32] = todo!("32 bytes from a CSPRNG, kept secret: it is the key");
let mut signer = SigningKey::create("once.key", &seed, 0)?;
let digest = [0u8; 32]; // Replace with your message digest.
let signature = signer.sign(&digest)?;
signer.verifying_key().verify(&digest, &signature)?;
# Ok(())
# }
# #[cfg(not(feature = "sign"))]
# fn main() {}
```

Resume with `SigningKey::open("once.key")`. Use one key file on a trusted local
filesystem, always through the same path. Never restore an older copy or
replace its `.lock` file. A signing attempt spends the key even on failure;
a failed transaction does not restore it. Exact retries return the saved
signature; any other message is refused. One seed makes one key file: two files of one seed
sign the same leaves. To restore a key from its seed after the file is lost,
pass a leaf past every one it may have signed as the last argument of
`create`, counting signatures in transactions that never landed: a leaf the
chain never accepted may still have been signed and seen. A one-time key that may have signed is spent.

The derivation hashes the seed with the scheme's hash under its own domain,
naming the encoding and the tree height, so one seed's keys under two schemes
share no chain, and none of it is computable from an Ed25519 key made from
the same seed.

Signing tries about 2^20 salts so that the verifier walks only 152 chain
steps: roughly 0.2 s natively and 2 s in TypeScript.

`hazmat` has raw keys with caller-managed usage, and the key file
`solana-xmss` signs through: `hazmat::SigningKey<hazmat::SecretKey<Sha256,
Checksum<8>>>` signs under any other scheme. `primitives` has the hash building
blocks `solana-xmss` builds its tree from; every tweak is defined there, so
leaf, node, chain and message hashes cannot collide.

## Example program

The [program](program/src/lib.rs) registers a one-time public key in an
account, verifies one signature against it and marks the key spent. The
[test](program/tests/registration.rs) generates a key, signs on the host,
creates the account with the System Program and submits the signature.

| Tag | Instruction data after tag | Operation |
|---|---|---|
| `0` | Public key, 50 bytes | Register the key |
| `1` | Digest, 32 bytes, then signature, 1,177 bytes | Verify and spend the key |

The key account signs registration and is writable for both operations. It
holds a state byte and the public key (51 bytes). A spent key refuses every
further signature.

## TypeScript

The [TypeScript package](packages/winternitz) includes browser-compatible
verification and a `./signer` export for file-backed signing under Bun.

## Tests

```sh
cargo test --lib --features sign
cargo test --doc --features sign
cargo build-sbf --arch v3 --manifest-path program/Cargo.toml
cargo test -p solana-winternitz-example --test registration -- --nocapture
bun install --frozen-lockfile
bun run test
```

CU figures use SBPF v3. SBPF tests need `cargo-build-sbf 4.2.0`.

## License

[MIT](LICENSE).

Based on [DKKW25](https://eprint.iacr.org/2025/055) and
[hash-sig](https://github.com/b-wagn/hash-sig/tree/e66a48565d73c4d83d54e1b28fe249ab8c0d8542),
using Keccak-256 and chain starts derived from a seed. Unaudited.

Version 0.3 moves XMSS to [`solana-xmss`](https://github.com/blueshift-gg/solana-xmss); keys, signatures and key
files are unchanged from 0.2. Versions 0.2 and later are a new scheme and are
not compatible with the 0.1.x releases (224-bit Keccak Winternitz without a
checksum, which must not be used).
