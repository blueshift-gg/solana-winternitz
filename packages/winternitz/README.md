# `@blueshift-gg/solana-winternitz`

TypeScript signing and verification for the
[Solana Winternitz](https://github.com/blueshift-gg/solana-winternitz)
crate: DKKW25 one-time Winternitz with target-sum encoding and Keccak-256.
A key permits one signing attempt, including failed salt sampling. For 256
signatures under one key, use
[`@blueshift-gg/solana-xmss`](https://www.npmjs.com/package/@blueshift-gg/solana-xmss).

```sh
bun add @blueshift-gg/solana-winternitz @noble/hashes
```

```ts
import { keccak_256 } from '@noble/hashes/sha3.js';
import { SigningKey } from '@blueshift-gg/solana-winternitz/signer';

const seed = crypto.getRandomValues(new Uint8Array(32)); // Keep it secret.
using signer = SigningKey.create('once.key', seed, 0);
const message = keccak_256(new TextEncoder().encode('example'));
const publicKey = signer.verifyingKey();
const signature = signer.sign(message);
publicKey.verify(message, signature);
```

Every key is derived from a 32-byte seed, so the seed alone restores it.
`create` writes the seed and the next unused leaf to a new file and refuses an
existing one. Use `SigningKey.open('once.key')` to resume. To restore a key
from its seed after the file is lost, pass the leaf after the last one the
chain accepted as `create`'s last argument: 1 for a key that has signed, which
is then spent. Messages must be 32-byte digests of the application's
authorized payload.

`sign` persists the attempt before returning. Retrying the recorded
message returns identical signature bytes, including after reopening; any
other message is refused with `Exhausted`. Salt exhaustion or randomness
failure spends the key. A write failure closes the signer.

Keep one authoritative key file on a trusted local filesystem, using
the same path. Never restore an older state or remove the permanent
`.lock` sidecar. Rust and TypeScript share the record and lock formats.
`SigningKey` requires Bun on macOS or Linux with glibc; the pure package root also
runs in browsers, workers and Node.

Import `VerifyingKey` from the package root to verify without a file or
platform dependencies. `fromBytes(bytes)` decodes an exact-size encoding,
`toBytes()` returns a copy, and `BYTE_LEN` is 50. A signature is plain bytes,
`SIGNATURE_LEN` (1,177) of them. `key.verify(message, signature)` throws
`CryptoError` with code `InvalidLength` or `InvalidSignature`. Signing and persistence failures throw
`SigningError` with a stable code and preserve underlying I/O errors as `cause`.
`ErrorCode` and `SigningErrorCode` are exported unions; match `code`, not
message text. `using` closes the signer on normal and exceptional scope exit;
`close()` is also available.

For caller-managed signing, `./hazmat`'s `SecretKey.fromSeed(seed)` derives a
key and `sign(0, digest, fill)` samples an accepted salt before signing. The
callback must fill every byte with CSPRNG output.

```ts
import { SecretKey } from '@blueshift-gg/solana-winternitz/hazmat';

const fill = (out: Uint8Array) => { crypto.getRandomValues(out); };
const secret = SecretKey.fromSeed(crypto.getRandomValues(new Uint8Array(32)));
const digest = new Uint8Array(32); // Replace with the application's message digest.
// This fresh key is used once and discarded, including on failure.
const signature = secret.sign(0, digest, fill);
secret.verifyingKey().verify(digest, signature);
```

If the seed survives a call, persist that its key is spent before calling
`sign`, including attempts that fail. `signWithSalt` reproduces a signature
from a recorded accepted salt; it does not sample randomness.

The derivation hashes the seed under its own domain, naming the encoding and
the tree height, so one seed's one-time key and its
`@blueshift-gg/solana-xmss` tree share no chain. `./primitives`, `./hazmat`'s
`Leaves` and `./signer`'s `KeyFile` are the pieces `@blueshift-gg/solana-xmss`
builds on. Unaudited.
