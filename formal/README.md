# formal/

Lean 4 proofs for the `solana-winternitz` verifier. Claims, findings and the trusted base
are in [`CLAIM.md`](CLAIM.md).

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
