# formal/

Lean 4 proofs for the `solana-winternitz` verifier. The claims are the theorems in
[`Claims/SolanaWinternitz.lean`](Claims/SolanaWinternitz.lean); each has a proof under `Proofs/` that
`lake comparator` checks in CI.

## Layout

| Path | What | Who writes it |
|---|---|---|
| `Spec/Keccak.lean`, `Spec/Winternitz.lean` | FIPS 202 and DKKW25 (ePrint 2025/055), transcribed | by hand, reviewed |
| `Spec/Vectors.lean`, `Spec/Vectors/` | Test data from `tests/vectors.json`; the specs on OpenSSL and crate vectors: pieces by the kernel, whole verifications compiled (`#guard`) | generated; by hand |
| `Spec/Extracted/SolanaWinternitz/{Types,Funs}.lean` | The shipped Rust, as Lean | **Aeneas, never edit** |
| `Spec/Extracted/SolanaWinternitz/FunsExternal.lean` | Models of what Aeneas leaves external (six `core` functions, `hashv`) | by hand, trusted |
| `Spec/ExtractedVectors.lean` | The extracted Rust run on the crate's vectors | by hand |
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
| `Spec/Keccak.lean` | 114 | FIPS 202 transcription; constants computed by the standard's algorithms; pinned by OpenSSL vectors |
| `Spec/Winternitz.lean` | 110 | DKKW25 transcription; pinned by the crate's vectors and an independent Python/OpenSSL computation |
| `Spec/Bridge.lean` | 36 | Rust byte arrays as octet strings; the hash inputs of claim 7 |
| `Claims/SolanaWinternitz.lean` | 112 | the claims |
| `Spec/Extracted/SolanaWinternitz/FunsExternal.lean` | 78 | models of six `core` functions and of `hashv` |
| `src/hash.rs`, `src/syscalls.rs` | 33, 67 | `hashv` is modelled as Keccak-256: on chain an `unsafe` call to the `sol_keccak256` syscall, on the host the `sha3` crate |
| `ref_from_bytes` (`src/lib.rs`, the `fixed_bytes!` macro) | 5 | `unsafe` cast from `&[u8; N]` to the `repr(transparent)` wrapper; excluded from extraction, no Miri or Kani harness. The on-chain example program reaches `verify` through it |
| Aeneas's Lean models of `core` (`copy_from_slice`, `to_le_bytes`, `to_be_bytes`, slice-to-array `try_from`, `Range::next`, indexing) | — | part of the Aeneas library at the pinned commit |
| Lean compiler and interpreter | — | run the `#guard` vector checks (whole verifications); the kernel checks the pieces |
| Charon `9e193f0317dacc822cc864c1798b117c70dcf7df`, Aeneas `d86aa34c75fd036ac139eb6e65da1cacc5492d0f` | — | translate Rust to Lean; the extracted code is run on the crate's vectors |
| rustc, LLVM sBPF backend, the SVM | — | compile and run what Aeneas read |
| Lean 4 kernel, `propext`, `Quot.sound`, `Classical.choice` | — | check the proofs |

## Not covered

- **Unforgeability.** DKKW25's security reduction is not mechanised. The claims say the
  code computes the construction; that the construction is secure rests on the paper,
  on Keccak, and on the parameter requirements (eqs. (13)–(16)), which the Rust test
  `parameters_satisfy_dkkw25_requirements` checks and Lean does not.
- **One-time use.** The verifier is stateless. Refusing a second signature under one key
  is the caller's duty (Vector closes or migrates the account).
- **Signing** (`sign` feature: key generation, salt search, key files) and the TypeScript
  package.
- **Byte wrappers** (`from_bytes`, `from_slice`, `ref_from_bytes`, `as_bytes`, …).
  `ref_from_bytes` is an `unsafe` pointer cast that Aeneas does not translate; it is
  excluded from the extraction.
- **From transaction bytes to `verify`.** The byte wrappers (`from_slice`, `from_bytes`,
  `ref_from_bytes`) have no claim. The safe ones are extracted; `ref_from_bytes` is
  `unsafe` and trusted (above).
- **The on-chain hash.** `hashv` on sBPF is trusted to be Keccak-256. CI runs the example
  program end to end on the v3 build only; the v0 build's dynamic syscall binding is built
  but not run. There is no `.so` differential yet.
- **No CI step guards the trusted side.** A change to `Spec/`, `Claims/`, `comparator.json`,
  the extraction scripts or the gates is caught only by review of the pull request.
- **Leaf indices in the Rust tests.** No Rust or TypeScript test of this crate leaves leaf
  0; byte-order mistakes in the index are caught by the proofs and by the Lean leaf vector.
- **The Rust signer.** Claim 6's `sign` is the Lean transcription of Construction 3's Sign,
  pinned to the Rust signer by one vector; `hazmat`'s signing code is not extracted.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel:
  154 Keccak calls take the kernel over 15 minutes.
