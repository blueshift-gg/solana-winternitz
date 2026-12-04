# Formal verification claims

Status: **proven; red team rounds 1 to 5 done, round 5 with no new finding.** Grade: **none**.

## solana-winternitz

Source identity: this repository at `d79fd1bb03a4cd984de9b1e4a664b910ee366bdd` (crate
version 0.4.0), built without the `sign` feature: the `no_std` verifier that goes on chain.
Artifact class: **native** (Rust on sBPF), linked by Aeneas extraction
(`Spec/Extracted/SolanaWinternitz/`).

The scheme is target-sum Winternitz from DKKW25 (IACR ePrint 2025/055), Constructions 1–3
and 6, over `Th(P, T, m) = Trunc₂₃(Keccak-256(P ‖ T ‖ m))`.

### Threat model

| Entry point | A wrong answer costs |
|---|---|
| `VerifyingKey::verify` | A forged signature accepted moves funds (Vector's Winternitz scheme). A valid one refused locks them. |
| `primitives::leaf` | The same, through `solana-xmss`, which builds its verifier on it. |
| `primitives::node` | The same, through `solana-xmss`'s Merkle path. |

Nothing here holds a secret: the verifier is public, so timing is out of scope.

### Findings

Read against DKKW25 before any proof.

- **F1 (note).** The message tweak writes the leaf index least significant first; chain
  and tree tweaks write it most significant first. This follows the hash-sig reference
  implementation and is documented at `encode`. The spec states it as written.
- **F2 (note).** The message hash is `Keccak(ρ ‖ P ‖ 0x02 ‖ leaf ‖ m)`: the salt comes
  first, so its role byte is not where the chain and tree role bytes are. The message
  domain is separated from the others by input length (80 bytes against 48, 70 and 852),
  not by the role byte. Claim 7 proves the separation.
- **F3 (note).** `primitives::node` panics at level 0, which belongs to leaves
  (documented). Its one caller, `solana-xmss`, uses levels 1 to 8.
- **F4 (change made).** `encode` and `Chain::ends` used `iter_mut`, `zip` and
  `Iterator::sum`, for which Aeneas has no model. They are now plain range loops, which
  extract in full; `verify` went from 22,896 to 22,631 CU.

### Callers

| Caller | Meets the hypotheses |
|---|---|
| Vector `programs/vector/src/schemes/winternitz.rs` → `verify` | Claim 1 has none. |
| `solana-xmss` `src/lib.rs` → `primitives::leaf` | Claim 2 has none. |
| `solana-xmss` `src/lib.rs`, `src/hazmat.rs` → `primitives::node` | Levels `1..=8`, so claim 3a's `level ≠ 0` holds. |

### Claims

Stated in `Claims/SolanaWinternitz.lean`.

1. **`verify_correct`.** For every key, message and signature, `VerifyingKey::verify`
   returns, and returns `Ok` exactly when Construction 3's Ver accepts.
2. **`leaf_correct`.** For every input, `primitives::leaf` returns the leaf Ver computes,
   or `None` exactly when the salt misses the target sum.
3. **`node_correct`, `node_level_zero`.** Above level 0 `primitives::node` returns
   Construction 1's node; at level 0 it panics.
4. **`encode_sound`.** An accepted codeword is 36 digits below 16 that sum to 388.
5. **`incomparable`.** Two different accepted codewords each have a digit strictly below
   the other's (Definition 9).
6. **`complete`.** `verify` accepts every signature Construction 3's Sign builds, under
   the key Gen derives from the same chains.
7. **`hash_inputs_distinct`.** The encoding of hash inputs is injective: different
   purposes or different arguments give different byte strings.
8. **`hash_inputs_are_hashed`.** The inputs of claim 7 are what the spec hashes: a leaf, a
   node, one chain step and the codeword's digest are each the hash of the matching input.

Claims 1 to 3 are about the extracted Rust. Claims 4, 5, 7 and 8 are about the construction
it computes; claims 1 and 2 carry them to the code. Claim 6 is about both.

### Out of scope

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

### Trusted base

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

### Current grade

None. Failing for Bronze: a CI run (the gates pass locally and in the Linux sandbox). Then Silver: external models checked against
Rust on edge cases, `.so` differential.

### What the claims do not say

Besides Out of scope:

- **From transaction bytes to `verify`.** The byte wrappers (`from_slice`, `from_bytes`,
  `ref_from_bytes`) have no claim. The safe ones are extracted; `ref_from_bytes` is
  `unsafe` and trusted (above).
- **The on-chain hash.** `hashv` on sBPF is trusted to be Keccak-256. CI runs the example
  program end to end on the v3 build only; the v0 build's dynamic syscall binding is built
  but not run. There is no `.so` differential yet.
- **The source identity** is written by hand and nothing compares it with what consumers
  build: Vector and `solana-xmss` use a path override until 0.4.0 is published.
- **The trusted-side CI guard** covers `Spec/`, `Claims/` and `comparator.json`, not
  `extract.sh`, `vectors.py`, the lakefile, the toolchain pins, the workflow or the gate
  scripts (`fv_init.py`, `fv_witness.lean`, `fv_axioms.lean`, `install-aeneas.sh`). The
  generated `Funs.lean` and `Types.lean` are exempt from it and rest on the `extract` job,
  which has never run.
- **Leaf indices in the Rust tests.** No Rust or TypeScript test of this crate leaves leaf
  0; byte-order mistakes in the index are caught by the proofs and by the Lean leaf vector.
- **The Rust signer.** Claim 6's `sign` is the Lean transcription of Construction 3's Sign,
  pinned to the Rust signer by one vector; `hazmat`'s signing code is not extracted.
- **A whole verification** in the spec is checked compiled (`#guard`), not by the kernel:
  154 Keccak calls take the kernel over 15 minutes.

### Approval

Red team round 1 (`REDTEAM.md`): claims 1, 2, 3a, 3b, 4 and 6 approved as stated. Round 2:
all seven approved, claims 5 and 7 in their revised form. Round 3: claim 8 approved; its
finding R3-1 (the over-target vector did not reach the sum check in Rust) is fixed by
signing that vector from the secret chains. Round 4: R3-1 closed, all eight claims keep
their approval; its findings R4-1 (the under-target vector had the same flaw) and R4-2
(nothing tied `Spec/Vectors.lean` to `tests/vectors.json`) are fixed by signing both
off-target vectors and generating the Lean data in `extract.sh`. Round 5: no new finding
and no new survivor; the one carried item (nothing checked that the off-target vectors are
signed for their own codewords) is closed by two `#guard`s in `Spec/Vectors/Winternitz.lean`.
Leo: not yet.
