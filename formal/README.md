# formal/

Lean 4 proofs for the `solana-winternitz` verifier. The claims are the theorems in
[`Claims/SolanaWinternitz.lean`](Claims/SolanaWinternitz.lean); each has a proof under `Proofs/` that
`lake comparator` checks in CI.

## What is claimed

The verifier is generic over a `Hash` and an `Encoding`, and so are the claims: for every
hash implementation that computes some function `H` (`Spec.Bridge.Models`) and every
encoding implementation that is some spec encoding `E` (`Spec.Bridge.EncodingModels`),
`verify` never panics, on any byte slice: it returns `InvalidLength` exactly when the slice
is not the encoding's signature length, and otherwise accepts exactly what DKKW25's Ver
accepts (claim 1). And so on for `primitives::leaf` and `node` (claims 2–3) and
completeness from any chain starts (claim 5). Claim 4 says the crate's `TargetSum<T>` (every `T` that compiles), `Checksum<4>` and `Checksum<8>` are their
spec encodings, and claim 4b states claim 1 for the default `VerifyingKey`; claims 6–7 prove each spec encoding's codewords well formed and
incomparable (Definition 9); claims 8–9 are domain separation. `Encoding` is sealed, so
these three are every encoding the verifier can run.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `Spec/Winternitz.lean` | DKKW25 (ePrint 2025/055), transcribed, over any hash `H` and any `Encoding`; Construction 6 and classical Winternitz | by hand, reviewed |
| `Spec/Keccak.lean` | FIPS 202 Keccak-256, for the vectors only (no claim mentions it) | by hand, reviewed |
| `Spec/Vectors.lean`, `Spec/Vectors/` | Test data from `tests/vectors.json`; the spec on the crate's vectors at the default scheme, and on the classical encodings: pieces by the kernel, whole verifications compiled (`#guard`) | generated; by hand |
| `Spec/Extracted/SolanaWinternitz/{Types,Funs}.lean` | The shipped Rust, as Lean | **Aeneas, never edit** |
| `Spec/Extracted/SolanaWinternitz/{Types,Funs}External.lean` | Models of what Aeneas leaves external (four `core` functions, one opaque type) | by hand, trusted |
| `Spec/ExtractedVectors.lean` | The extracted Rust run on the crate's vectors, under a Keccak `Hash` instance | by hand |
| `Spec/Bridge.lean` | Rust values as spec values: `octets`, `Models`, `EncodingModels`, `HashInput` | by hand, trusted |
| `Claims/` | Every claim, ending `:= sorry` | by hand, trusted |
| `Proofs/` | The same statements with proofs | untrusted, checked by `lake comparator` |

## Tools (pinned)

| Tool | Version |
|---|---|
| Aeneas | `d86aa34c75fd036ac139eb6e65da1cacc5492d0f` |
| Charon | `9e193f0317dacc822cc864c1798b117c70dcf7df` (Aeneas's `charon-pin`) |
| Lean | `v4.36.0-rc2` (Aeneas's Lean library pin) |

## Regenerate the extracted Lean

```sh
bash formal/install-aeneas.sh d86aa34c75fd036ac139eb6e65da1cacc5492d0f ~/code/aeneas
AENEAS=~/code/aeneas formal/extract.sh
```

The same script writes `Spec/Vectors.lean` from `tests/vectors.json` (`formal/vectors.py`).
CI's `extract` job runs it and fails on any diff under `Spec/`. Aeneas
prints two warnings about `core::iter::range::Step` fields missing from its Lean model;
the extracted code does not use them.

The layout (root modules, `comparator.json`, CI) is kept in sync by
`python3 formal/fv_init.py . --aeneas d86aa34c75fd036ac139eb6e65da1cacc5492d0f solana-winternitz`.

## Build

```sh
cd formal && lake exe cache get && lake build
```

## Trusted

| Component | Lines | Why trusted |
|---|---|---|
| `Spec/Winternitz.lean` | 150 | DKKW25 transcription; pinned by the crate's vectors and an independent Python/OpenSSL computation |
| `Spec/Keccak.lean` | 115 | FIPS 202 transcription for the vectors; pinned by OpenSSL vectors |
| `Spec/Bridge.lean` | 86 | what "a Rust hash computes `H`" and "a Rust encoding is `E`" mean; the hash inputs of claim 8 |
| `Claims/SolanaWinternitz.lean` | 174 | the claims |
| `Spec/Extracted/SolanaWinternitz/{Funs,Types}External.lean` | 46, 12 | models of four `core` functions (slice equality, `then_some`, `Option`'s `?`) and the opaque `Keccak256` type |
| `src/hash.rs`, `solana-define-syscall` | 53, — | outside the claims: they hold for any `Hash`. That `Keccak256` and `Sha256` compute Keccak-256 and SHA-256 (an `unsafe` syscall on chain, declared by Anza's `solana-define-syscall`; RustCrypto on the host) is trusted |
| Aeneas's Lean models of `core` (`copy_from_slice`, `split_at_mut`, `to_le_bytes`, `to_be_bytes`, slice-to-array `try_from`, `Range::next`, indexing) | — | part of the Aeneas library at the pinned commit |
| Lean compiler and interpreter | — | run the `#guard` vector checks; the kernel checks the pieces and every proof |
| Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas `d86aa34c75fd036ac139eb6e65da1cacc5492d0f` | — | translate Rust to Lean; the extracted code is run on the crate's vectors |
| rustc, LLVM sBPF backend, the SVM | — | compile and run what Aeneas read |
| Lean 4 kernel, `propext`, `Quot.sound`, `Classical.choice` | — | check the proofs |

## Not covered

- **Unforgeability.** DKKW25's security reduction is not mechanised. The claims say the
  code computes the construction over the chosen hash and encoding; that the construction
  is secure rests on the paper, on the hash, and on the parameter requirements (eqs.
  (13)–(16)), which the Rust test `parameters_satisfy_dkkw25_requirements` checks for the
  default scheme only. The classical encodings' security rests on the digest being
  collision resistant (they sign it as given) and has no written reduction here.
- **Which function a hash computes.** Every claim holds for any `Hash` implementation that
  computes some `H` with 32-byte outputs; that `Keccak256` is Keccak-256 (a syscall on
  chain) is trusted, and only the vectors run Keccak.
- **One-time use.** The verifier is stateless. Refusing a second signature under one key
  is the caller's duty.
- **Signing** (`sign` feature: key generation and derivation from the seed, salt search,
  key files) and the TypeScript package. Claim 5 holds for any chain starts, so it covers
  whatever the seed derives without claiming how. Claim 5's `sign` is the Lean
  transcription of Construction 3's Sign, pinned to the Rust signer by the default-scheme vector; `hazmat` is not extracted.
- **Byte wrappers.** `VerifyingKey`'s `From`, `TryFrom` and `as_bytes` are extracted but have
  no claim; its derived impls (`Clone`, `PartialEq`, `Debug`, `Hash`, ...) are excluded
  from extraction (`extract.sh`).
- **The on-chain build.** CI runs the example program end to end on the v3 build only;
  there is no `.so` differential.
- **No CI step guards the trusted side.** A change to `Spec/`, `Claims/`, `comparator.json`,
  the extraction scripts or the gates is caught only by review of the pull request.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel:
  over a hundred Keccak calls take the kernel too long.
