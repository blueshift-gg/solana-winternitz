# Red team

## Round 1: claims review, before proving

- Date: 2026-12-04
- Target: `e8d9a0c` plus the uncommitted `formal/CLAIM.md` line-count edit and the untracked
  `formal/Proofs/SolanaWinternitz/Lemmas.lean`. `src/`, `program/`, `tests/`, `Cargo.toml`
  are identical to `d79fd1b`, the source identity `CLAIM.md` names (`git diff --stat d79fd1b HEAD -- src program Cargo.toml tests` is empty).
- Paper: `dkkw25.txt` (ePrint 2025/055) was present and read: Constructions 1, 2, 3, 6,
  Definition 9, Lemmas 2, 7, 8, Corollary 2, eqs. (13)–(19), §7.1–7.2.
- Scope: claims, specs, external models, `CLAIM.md`. All claims end in `sorry` by design;
  no proof was reviewed. Nothing was edited except this file; every probe ran from a
  scratch directory outside the repo and is deleted.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1 | `verify_correct` | **Approve.** |
| 2 | `leaf_correct` | **Approve.** |
| 3a | `node_correct` (+ `.witness`) | **Approve.** |
| 3b | `node_level_zero` | **Approve.** |
| 4 | `encode_sound` (+ `.witness`) | **Approve.** Docstring note in R1-10. |
| 5 | `incomparable` (+ `.witness`) | **Approve.** Docstring note in R1-10. |
| 6 | `complete` (+ `.witness`) | **Approve the statement.** It does not yet mean what its name says until R1-3 is closed. |
| 7 | `hash_inputs_distinct` (+ `.witness`) | **Reject as stated** (R1-1): the statement is true but cannot be restated outside `Claims/`, so comparator cannot check it and the default build is red. Move the two definitions to `Spec/`; the statement itself can then stay. |

Reasons, briefly:

- **1.** Equality over every `[u8; 41]`, `[u8; 32]`, `[u8; 853]`, no hypotheses, `Result.ok`
  on the left (so no panic, no overflow, termination), both outcomes pinned (`Ok` iff the
  spec accepts, otherwise exactly `InvalidSignature`). This is the unconditional invariant.
  `Spec.Winternitz.verify` is Construction 3 Ver at one leaf: `VerPath` with `h = 0` is the
  comparison of `Th(P, tweakmt(0, 0), pk_ep)` with the root, which is what the spec does.
- **2.** Same shape over every leaf index. `octets` is injective, so `r.map octets = …`
  pins `r`.
- **3a/3b.** The hypothesis `level ≠ 0` is necessary (the code asserts) and 3b states what
  happens on the excluded input. Callers discharge it: `solana-xmss/src/lib.rs:62-69`
  (`1..=HEIGHT`) and `solana-xmss/src/hazmat.rs:76-79` (`for l in 1..=HEIGHT`).
  `Result.fail .assertionFailure` matches the extracted `massert`.
- **4, 5.** True by inspection; 5 gives one direction and the other follows by swapping
  `x` and `y` (`hne` is symmetric), which together is Definition 9.
- **6.** True by Lemma 2; `hstarts` is necessary (a short or mis-sized `starts` misaligns
  the flattened signature). No boundary input is excluded.
- **7.** True: the four constructors encode to 48, 852, 70 and 80 bytes, and within each
  every field has a fixed width and an injective encoding at the Rust types.

Deviations from the paper that the spec carries and I accept as disclosed or harmless:
Keccak-256 instead of SHA-3-256 (disclosed); epoch and chain indices from 0 where the paper
counts from 1 (injective relabelling); fixed-width tweak fields (§7.1 allows wider fields);
the message tweak's little-endian leaf index (CLAIM F1; injective); digits taken low nibble
first from the first 18 bytes where the paper says "first ℓw bits" (a fixed permutation of
digit positions). The salt-first message input (CLAIM F2) is the paper's own §7.2.1 layout,
not a deviation. Parameter requirements (13)–(16) recomputed by hand at L = 2^8, K = 2^25:
≥ 138, 194, 183, 142 bits against 144, 200, 184, 144. The security reduction and its
dependence on T = 388 were not reviewed (out of scope in `CLAIM.md`).

### Lane 1: gates

| Gate | Outcome |
|---|---|
| `lake build Spec Claims` | Green (3618 jobs); 13 `sorry` warnings, all in `Claims/`. Spec vectors (`decide +kernel` and `#guard`) pass. |
| `lake build` (default targets) | **Red**: `Proofs.SolanaWinternitz.hash_inputs_distinct` does not elaborate (R1-1). |
| `fv_witness` | Green: "every hypothesised claim in comparator.json has a matching witness". |
| `fv_init.py .. --check` | Out of sync: `Proofs.lean` (the untracked `Lemmas.lean` is not imported; R1-12). |
| `fv_axioms` | Blocked: needs `Proofs.olean`, which R1-1 prevents. |
| `lake comparator`, `--paranoid`, `lake check` | Blocked on this machine: "sandboxes the code it checks with `bwrap`, which needs Linux namespaces". Would fail on `sorryAx` at this stage regardless. |
| Aeneas regeneration and diff | Not run (no Aeneas checkout here). |
| Trusted-side guard fires | Not run: it is a pull-request CI step, and this round may not edit `Spec/`. Read only (R1-7). |
| `cargo test --lib --features sign --locked` | Green: 14 passed, 2 ignored (out-of-tree target dir). |
| sBPF build and `registration` test | Not run (would write build output into the repo). |

Extra checks I ran:

- `#print axioms` on `VerifyingKey.verify`, `primitives.leaf`, `primitives.node`,
  `hash.hashv`, `Spec.Winternitz.verify`, `Aeneas.Std.loop`: only `propext`,
  `Classical.choice`, `Quot.sound`. The claims are provable under `permitted_axioms` as
  far as their statements go.
- `Spec/Vectors.lean` byte lists equal `tests/vectors.json` (public key and all four cases).
- No `implemented_by`, `extern`, `partial`, `unsafe`, `native_decide`, `axiom` or `opaque`
  under `Spec/`.
- `CLAIM.md` trusted-base line counts match `wc -l` (114, 110, 17, 107, 77, 33, 67).

### Lane 2: claims

See the verdict table. `permitted_axioms` holds only the three standard axioms.

### Lane 3: link and coverage

- Extraction: whole crate, host target, no `sign` feature; `hash` and `syscalls` opaque;
  `ref_from_bytes` excluded. `Funs.lean` matches `src/primitives.rs` and `src/lib.rs` on
  reading (`walk`, `ends`, `encode`, `leaf`, `node`, `verify`, the three loops).
- Differential, shipped Rust (host) against spec and against the extracted Lean, on inputs
  the vectors do not reach. All agree:
  - `primitives::leaf` at leaf indices 1, `0x01020304`, `0xffffffff` (accepted salts found
    with `hazmat::sample_salt`), `P = 0x57…`, elements `(i mod 251) xor 7`, `m = 0xab…`.
  - `primitives::node` at `(level, index)` = `(1, 0)`, `(255, 0xffffffff)`, `(8, 0x80000001)`.
  - `verify` on all-`0x00` and all-`0xff` key, message and signature: extracted and spec
    both reject with `InvalidSignature`.
- External models against real Rust (`core` on the installed toolchain):
  - `split_first_chunk::<N>` on a 3-byte slice for N = 0, 3, 4: `Some(([], rest))`,
    `Some((all, []))`, `None`. Model agrees.
  - `as_flattened` on `[[u8; 0]; 3]`, `[[u8; 2]; 0]`, `[[1,2],[3,4]]`. Model agrees.
  - `[T; N] == [U]` on equal, shorter, longer, empty. Model agrees for `u8`; differs for a
    panicking `eq` (R1-5).
  - `then_some`, `Option`'s `branch` and `from_residual`: agree on reading.
  - `hashv`: host variant agrees with the spec through the vectors and the differential
    above. The on-chain variant was not run (R1-8).
- What ships outside the claims: R1-4 (byte wrappers, `ref_from_bytes`), R1-8 (`hashv` on
  chain, both syscall bindings), the `sign` feature and the TypeScript package (declared
  out of scope).

### Lane 4: bug-class walk

| # | Class | Applies | Caught by / status |
|---|---|---|---|
| 1 | Missed carry | No: no limb arithmetic. | — |
| 2 | Hand-rolled overflow check | No: none in the crate. | — |
| 3 | Lazy reduction overflow | No. | — |
| 4 | Non-canonical output | No: outputs are fixed-width byte strings compared bytewise. | — |
| 5 | Rounding direction | No: only `i / 2`, `i % 2` index arithmetic, inside claims 1–2. | — |
| 6 | `cfg` fast path forks proven code | Yes: `hashv` (solana / host), `sol_keccak256` (static / dynamic). | Nothing in Lean; trusted-base line for both files. Open: R1-8. |
| 7 | Host vs sBPF lowering | Yes. | No `.so` differential (`CLAIM.md` lists it as missing for Silver). Open: R1-8. |
| 8 | Release-mode wrap | Yes: `overflow-checks` is off in release; `k + 1`, `sum +=`, `i * ELEMENT_LEN`, `4 * (i % 2)`, `POSITIONS - 1`. | Claims 1, 2, 3a: `Result.ok` on every input rules out each overflow, once proven. |
| 9 | OOB / pointer UB | Yes: `ref_from_bytes` (pointer cast), on-chain `hashv` (`MaybeUninit`, raw syscall, `transmute` of the syscall id). | Nothing: no Kani or Miri harness; `ref_from_bytes` has no trusted-base line. **Finding R1-4.** |
| 10 | Under-constrained circuit | No: not a circuit. | — |
| 11 | Value not absorbed into Fiat–Shamir | No transcript. Nearest analogue (every verifier input reaches a hash) is read off the spec under claim 1. | — |
| 12 | Completeness break | Yes. | Claim 6, with R1-3. |
| 13 | LLVM miscompilation | Yes: `opt-level = 3`, `lto = "fat"`. | Trusted base (listed); CI's sBPF end-to-end test only. |
| 14 | Trusted constant table | Partly: no tables; the static syscall id is computed by a hand-written murmur3. | Host test pins `sol_sha256` and `sol_sha512` ids only; `sol_keccak256`'s id is exercised only by the sBPF test. I recomputed it independently as `0xd7793abb`; not checked against a published value. Keccak round constants and offsets in the spec are computed, and pinned by the OpenSSL vectors. |
| 15 | Spec bug | Yes. | Keccak: five OpenSSL vectors by the kernel, covering both padding branches and multi-block. Winternitz: **gaps R1-2, R1-3, R1-6.** |
| 16 | False lemma in an admitted module | Yes, from the proving phase on. | `lake comparator` / `fv_axioms`; neither could run here. |
| 17 | Vacuous claim | Yes. | `fv_witness` green; every hypothesised claim has a witness theorem. |
| 18 | Hypothesis excludes the buggy inputs | Yes. | Only `level ≠ 0` (covered by 3b and discharged by both callers) and claim 6's honest-signer hypotheses. |
| 19 | Invented axioms | Yes, from the proving phase on. | `permitted_axioms` is the standard three; guard on `comparator.json` (not exercised). |
| 20 | Claim about the wrong object | Yes. | Extraction is of `src/` at the named commit. Open: R1-4, R1-8, R1-9. |
| 21 | Translator bug | Yes. | Charon and Aeneas pinned and trusted; extracted code agrees with Rust on 4 vectors and the 8 differential points above. R1-11. |

### Lane 5: break it

- Mutants on Rust: not run. No golfed or gadget files, and this round may not edit source.
- Spec mutants (reasoned and probed in scratch copies, since `Spec/` may not be edited):
  survivors in R1-2 and R1-3. `targetSum`, `chains`, the nibble order, the chain position
  tweak and the node's big-endian index are each killed by an existing kernel vector;
  `top`, `leafHash` and `trunc`'s length are killed only by `#guard` (R1-6).
- Counterexamples: none found (lane 3 differential). `.so` not evaluated.
- ZK: not applicable.

### Findings

**R1-1. Claim 7 cannot be restated in `Proofs/`; default build is red.** Confirmed.
`HashInput` and `HashInput.bytes` are defined in `Claims/SolanaWinternitz.lean:86-98`.
`Proofs/SolanaWinternitz/hash_inputs_distinct.lean` imports only `Spec`, so `HashInput`
there is an auto-bound variable:

```
$ lake build
error: Proofs/SolanaWinternitz/hash_inputs_distinct.lean:8:52: Invalid field notation …
  a has type `HashInput` which does not have the necessary form.
- Proofs.SolanaWinternitz.hash_inputs_distinct
error: build failed
```

Affects claim 7 and blocks `fv_axioms`. Fix: move the two definitions to `Spec/` (they are
trusted either way) so both sides import the same constants. Bug class 16/20 (gate cannot
judge the claim).

**R1-2. No vector uses a non-zero leaf index, so the byte order of the leaf index is
unpinned in two of its three places.** Confirmed. Every check in
`Spec/Vectors/Winternitz.lean` and `Spec/ExtractedVectors.lean` passes leaf `0`, and
`le32 0 = be32 0` (`by decide`). The mutants "`messageInput` uses `be32`" and "`chainInput`
uses `le32`" therefore pass every vector; this is exactly the distinction CLAIM F1 calls
out. (`treeInput`'s index is pinned by the node vector at `0x01020304`.) The spec is right
today: it agrees with the Rust at leaves 1, `0x01020304`, `0xffffffff`, and the
big-endian-message mutant disagrees at the first two. Until `leaf_correct` is proven,
nothing in the repo holds that. Fix: add one accepted `leaf` vector at an asymmetric index
such as `0x01020304`. Bug class 15.

**R1-3. `Spec.Winternitz.sign` and `publicLeaf` are checked by nothing, and are not linked
to the shipped signer.** Confirmed: neither name occurs outside `Spec/Winternitz.lean` and
claim 6. Claim 6 therefore says "the verifier accepts what this Lean `sign` produces", and
whether that is what `hazmat::Secrets::sign` and `Secrets::leaf` produce rests on reading
(I read them; they match). `tests/vectors.json` documents its chain starts
(`(i mod 251) xor 7`), so two checks pin both: `publicLeaf p 0 starts = publicKey.take 23`
and `sign p 0 starts salt m = some (validSignature.drop 25)`. Also add "the Rust signer is
not linked to claim 6" to "What the claims do not say". Bug class 15, 12.

**R1-4. The path from transaction bytes to `verify` is outside every claim, and its
`unsafe` part has no harness and no trusted-base line.** Confirmed. The in-repo program
reaches `verify` only through `ref_from_bytes` (`program/src/lib.rs:40,56,65`), an
`unsafe` pointer cast (`src/lib.rs:81-85`) that is excluded from extraction. `CLAIM.md`
lists it under Out of scope but not under Trusted base, and there is no Kani or Miri
harness (bug class 9 asks for both). `from_bytes`, `from_slice`, `as_bytes` and
`parameter` are extracted (`Funs.lean`) and have no claim; a one-line round-trip claim
each (`from_slice b = Ok k ↔ b.length = 41 ∧ octets k = b`) would close the safe wrappers.
Bug class 9, 20.

**R1-5. The `[T; N] == [U]` model does not short-circuit.** Confirmed. Real Rust:
`[P(1), P(9)] == [P(2), P(9)][..]` with a `PartialEq` that panics on `9` returns
`Ok(false)` (the first mismatch ends the comparison). The model
(`FunsExternal.lean:18-22`) folds over every pair, so it returns `fail`. The model is
stricter than Rust for a partial `eq`. Harmless at its one use (`PartialEqU8`, total);
either state the model for total `eq` in its docstring or short-circuit. Low.

**R1-6. A whole verification, `leafHash` and `top` are pinned only by compiled
evaluation.** Confirmed (`Spec/Vectors/Winternitz.lean:37-40`, by its own comment). The bar
asks for `decide`/`rfl`. A kernel check of one `leafHash` (seven Keccak blocks) is within
reach of what the 300-byte Keccak vector already does, and would pin the 852-byte leaf
input in the kernel. Low. Bug class 15.

**R1-7. The trusted-side guard leaves the extraction and gate machinery unguarded.**
Suspected (read from `.github/workflows/fv.yml`, not exercised). The guarded paths are
`Spec`, `Claims`, `comparator.json`, `Cost.lean`. A pull request can change `extract.sh`
(what is opaque or excluded), `lakefile.toml` and `lake-manifest.json` (the Aeneas
library and its `core` models), `lean-toolchain`, `fv_witness.lean`, `fv_axioms.lean`, or
the workflow itself without the `claims-approved` label. Bug class 19, 21.

**R1-8. On-chain `hashv` rests on an end-to-end test of one build variant.** Suspected
(read from `.github/workflows/ci.yml`, not run). CI builds the program for v0 and v3 and
runs `registration` against whichever built last (v3), so the dynamic-syscall binding in
the v0 artifact is built and never executed. No job runs `tests/vectors.json` through the
`.so`. `CLAIM.md` already names the `.so` differential as missing for Silver; the v0 gap
is the new part. Bug class 6, 7, 13.

**R1-9. Source identity is hand-written and consumers do not yet resolve to it.** Note.
Nothing checks the hash in `CLAIM.md` against the tree CI extracts. Vector and
`solana-xmss` both reach the crate through a temporary `[patch]` path override pending
crates.io 0.4.0; once published, the claim should name the published checksum, or CI
should compare `cargo package` against the extracted tree. Bug class 20.

**R1-10. Three docstrings say more than their statements.** Note.
- Claim 4: "so a verifier walks exactly 152 chain steps" is not stated by any claim.
- Claim 5: a fact about arbitrary `Nat` lists, citing Lemma 7, which also carries an error
  bound that is not claimed. A corollary over two `encode` results stating both directions
  would be Definition 9 itself.
- Claim 7: "the hash is never asked the same question twice" reads as a statement about
  calls. The statement is that the input encoding is injective at the Rust types' lengths.

**R1-11. Trusted base omissions.** Note. Aeneas's Lean models of `core`
(`copy_from_slice`, `to_le_bytes`/`to_be_bytes`, slice-to-array `try_from`, `Range::next`,
indexing) are trusted separately from the translator and are not named. The `#guard`
checks trust Lean's compiler and interpreter, not only the kernel.

**R1-12. Work in progress in the tree.** Note. `Proofs/SolanaWinternitz/Lemmas.lean` is
untracked, ends in `sorry` with a `trace_state`, and puts `fv_init.py --check` out of
sync. Not reviewed this round.

### Before proving

Fix R1-1 (blocks the gates), add the vectors of R1-2 and R1-3 (each is one line and pins
the spec before proofs are built on it), and decide R1-4 (claim the safe wrappers, add a
trusted-base line or a harness for `ref_from_bytes`). The rest can ride with the proofs.

## Round 2: revised claims, proofs, mutation

- Date: 2026-12-04
- Target: `c33666c` ("formal: prove the seven verifier claims"), clean tree at the start.
  During the round the author committed `e5507da` ("split the verify lemmas from the
  primitives lemmas"): `Proofs/` only, trusted side and `src/` byte-identical
  (`git diff --quiet c33666c e5507da -- formal/Spec formal/Claims formal/comparator.json src`).
  The gates were rerun on `e5507da`; the mutation runs are against `c33666c` (lemma line
  numbers below refer to it).
- `src/`, `program/`, `tests/`, `Cargo.toml`, `Cargo.lock` are identical to `d79fd1b`, the
  source identity `CLAIM.md` names.
- Paper: `dkkw25.txt` read again for Definition 9, Construction 6, §7.1–7.2.2.
- Nothing in the repo was edited except this file. Every build, mutant and probe ran in
  copy-on-write clones under the session scratch directory; no `lake build` ran in the repo.
- Disclosure: while restarting my own scratch runs I ran `pkill -f "lake build"`. If the
  author had a `lake build` running at 19:49 CET it was killed too; rerun it.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1 | `verify_correct` | **Approve.** Proven; statement identical to `Claims/`. |
| 2 | `leaf_correct` | **Approve.** Proven. |
| 3a | `node_correct` (+ `.witness`) | **Approve.** Proven. |
| 3b | `node_level_zero` | **Approve.** Proven; the only thing that kills "drop the `assert!`" (R12). |
| 4 | `encode_sound` (+ `.witness`) | **Approve.** Proven; witness is the vector's codeword, by the kernel. |
| 5 | `incomparable` (+ `.witness`), revised | **Approve.** It is Definition 9 with `C` = the image of `encode`: both directions, indices below 36. The witness is two different accepted codewords (leaf 0 and leaf `0x01020304`), each checked by the kernel. |
| 6 | `complete` (+ `.witness`) | **Approve.** R1-3 is closed: `sign` and `publicLeaf` now reproduce the vector's key and signature (`#guard`), and my independent oracle agrees. |
| 7 | `hash_inputs_distinct` (+ `.witness`), revised | **Approve the statement**; it does not yet mean what its name and CLAIM F2 say (R2-1): nothing ties `HashInput.bytes` to what the spec hashes. R1-1 is closed. |

No proof weakens a statement and no claim was rejected. One new confirmed finding on the
trusted side (R2-1); the rest are survivors in declared-trusted code, test gaps the proofs
cover, and stale text.

### Lane 1: gates

| Gate | Outcome |
|---|---|
| Build freshness | `lake build Spec Proofs Claims` in a clone of the repo's `.lake`: "Build completed successfully (3639 jobs)" in 5 s, nothing rebuilt, so the repo's `.olean`s match its sources at `c33666c`. On `e5507da`: 3641 jobs, green. |
| `lake comparator`, `--paranoid`, `lake check` | **Blocked**: "sandboxes the code it checks with `bwrap`, which needs Linux namespaces" (run in the scratch clone). `fv.yml` has never run (the branch is local). So no comparator verdict exists for this tree yet. |
| Comparator stand-in (mine, `cmp.lean`) | Green on `c33666c` and `e5507da`. For all 13 `theorem_names`: the type in `Proofs` is `==` the type in `Claims`, it is a `theorem`, its axioms are within `propext`, `Quot.sound`, `Classical.choice` (`encode_sound`, its witness and `incomparable.witness` use only the first two), and every constant a statement reaches (up to 1361 per claim, 127 from `Spec`) comes from the same non-`Proofs` module with the same type and value on both sides. It does not replay proofs in an independent kernel as comparator does. |
| `fv_witness` | Green: "every hypothesised claim in comparator.json has a matching witness". |
| `fv_axioms` | Green: "804 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]". |
| `fv_init.py .. --check` | "in sync" (both commits). |
| Aeneas regeneration and diff | Green: `extract.sh` with Aeneas `d86aa34c` into a scratch destination; `Funs.lean` and `Types.lean` identical to the repo's. |
| Escape hatches | None: no `sorry`, `axiom`, `native_decide`, `implemented_by`, `opaque`, `unsafe`, `partial`, `extern` under `Spec/` or `Proofs/`; no lakefile flags. `set_option` only in generated `Types.lean` (linters, heartbeats) and one linter option in `Lemmas.lean`. |
| Trusted-side guard | Path filter exercised in a throwaway clone: edits to `Spec/Winternitz.lean`, `FunsExternal.lean`, `Claims/…`, `comparator.json` are listed; edits to `Funs.lean`, `extract.sh`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `fv_axioms.lean`, `fv_witness.lean`, `fv.yml` are not (R1-7, disclosed). The label check itself needs a pull request: not run. |
| `cargo test --lib --features sign --locked` | Green: 14 passed, 2 ignored. |
| sBPF | `cargo build-sbf` 4.2.0 (platform-tools v1.56), v0 and v3 built in scratch; see lane 5. |

### Lane 2: claims

- **Claim 5.** Compared with Definition 9 (paper l. 839–846): "for every distinct codewords
  x, x′ ∈ C: (∃i: xᵢ < x′ᵢ) ∧ (∃i′: x′ᵢ′ < xᵢ′)". The statement quantifies over two
  arbitrary `encode` results (any salt, `P`, leaf, message on either side), which is every
  pair of codewords the verifier can accept. Hypothesis `hne` is necessary. Dropping it,
  or tightening `i < 36` to `i < 35`, breaks the proof (H3, H9).
- **Claim 7.** True and proven: purposes are separated by length (48, 852, 70, 80), fields
  within a purpose by fixed widths. It also holds for `HashInput.node` at level 0, so the
  separation does not lean on claim 3b. The paper's tweaks share one length and differ in
  the first byte; here the tweaks are 7, 6 and 5 bytes and the salt precedes `P` in the
  message input, so whole-input injectivity is the right property to state. The gap is
  R2-1.
- **Unconditional invariant**: claim 1, no hypotheses, every `[u8; 41] × [u8; 32] × [u8; 853]`.
- **Hypotheses**: only `level ≠ 0` (3a; `solana-xmss` at `deb5d5a` calls `node` from
  `src/lib.rs:69,71` and `src/hazmat.rs:79` with levels `1..=HEIGHT`; 3b covers the
  excluded input) and claim 6's honest-signer hypotheses. Each one is load-bearing:
  replacing it by `True` breaks the proof (H1, H2, H8).
- **Statement mutants** (proof file copied to scratch, statement changed, `lake env lean`):
  all fail. H1 `level ≠ 0` dropped; H2 `s.length = 23` dropped; H3 `x ≠ y` dropped;
  H4 `d ≤ 14`; H5 `sum = 387`; H6 `Ok`/`Err` swapped; H7 `panic` for `assertionFailure`;
  H8 `hpk` dropped; H9 `i < 35`. Control (unmutated) passes.
- `permitted_axioms`: the standard three. Spec kernel-evaluable; no escape hatches.

### Lane 3: link and coverage

- Extraction reproduced (lane 1). Extracted and unclaimed: the `fixed_bytes!` wrappers for
  both types (`from_bytes`, `from_slice`, `try_from`, `as_bytes`, `as_ref`, `to_bytes`,
  `into_bytes`, `From`) and the derives. No coverage gate lists them (Silver item; R2-2).
- New vectors recomputed with an oracle I wrote for this round (pure-Python Keccak-f,
  checked on three known digests, plus the construction; shares no code with Rust or
  Lean): all four `tests/vectors.json` cases, the valid codeword, chain 17, the node at
  `(3, 0x01020304)`, and the R1-2/R1-3 additions (`encode`, chain 5 and `leaf` at leaf
  `0x01020304` = `f98db265…bd94`; `publicLeaf` = the key; `sign` = the signature). All
  agree with `Spec/Vectors/Winternitz.lean`.
- Shipped Rust (host) against the oracle on 60 points: `primitives::leaf` accepted and
  missed at leaves `0, 1, 0xff, 0x100, 0x01020304, 0x80000000, 0xffffffff` for
  `P` = `0x00…`, `0xff…`, `0x57…`; `primitives::node` at `(1,0)`, `(1,2³²−1)`, `(255,0)`,
  `(255,2³²−1)`, `(8,0x80000001)`, `(2,0x10000)`. 60 agree, 0 differ.
- Extracted Lean and spec on 11 of those points (`#guard`, scratch file against the
  repo's `.olean`s): leaves `0x100`, `0x80000000`, `0xffffffff`, two misses, four nodes at
  level 255. All pass.
- External models: unchanged since round 1 except the `eq` docstring (R1-5). Model
  mutants X01–X04 are each killed by a proof and by `Spec.ExtractedVectors`.
- `Spec/Vectors.lean` says "Generated from `tests/vectors.json`"; no generator is in the
  repo and nothing diffs the two. They agree today (round 1, and the four cases verify
  under both).

### Lane 4: bug-class walk

| # | Class | Applies | Caught by / status |
|---|---|---|---|
| 1 | Missed carry | No. | — |
| 2 | Hand-rolled overflow check | No. | — |
| 3 | Lazy reduction overflow | No. | — |
| 4 | Non-canonical output | No. | — |
| 5 | Rounding direction | No (`i / 2`, `i % 2` inside claims 1–2). | — |
| 6 | `cfg` fast path forks proven code | Yes: `hashv` host / solana, syscall static / dynamic. | Trusted base. Host mutant R26 survives Lean by design. Open: R1-8. |
| 7 | Host vs sBPF lowering | Yes. | Not in CI. This round: both `.so` builds agree with the vectors (lane 5). |
| 8 | Release-mode wrap | Yes. | Claims 1, 2, 3a now proven: `Result.ok` on every input. |
| 9 | OOB / pointer UB | Yes: `ref_from_bytes`, on-chain `hashv`. | Trusted-base lines exist now; still no Miri or Kani harness. |
| 10 | Under-constrained circuit | No. | — |
| 11 | Value not absorbed | No transcript. | — |
| 12 | Completeness break | Yes. | Claim 6, proven; `sign`/`publicLeaf` pinned to the vector. |
| 13 | LLVM miscompilation | Yes. | Trusted base; lane 5 `.so` run (vectors only). |
| 14 | Trusted constant table | Partly (murmur3 syscall id). | The v3 `.so` run exercises the id. No Lean claim. |
| 15 | Spec bug | Yes. | 36 of 41 trusted-side mutants killed by a vector, 3 by proofs only (S20, B03, B04), **2 survive: R2-1**. |
| 16 | False lemma in an admitted module | Yes. | `fv_axioms` green; no `sorry`. Comparator not run (blocked). |
| 17 | Vacuous claim | Yes. | `fv_witness` green; all five witnesses proven, three resting on kernel evaluation of `encode`. |
| 18 | Hypothesis excludes the buggy inputs | Yes. | Lane 2: hypotheses necessary, discharged, 3b covers level 0. |
| 19 | Invented axioms | Yes. | Stand-in and `fv_axioms`: only the standard three. |
| 20 | Claim about the wrong object | Yes. | Extraction reproduced. Open: R2-1 (claim 7's object), R2-2, R1-8, R1-9. |
| 21 | Translator bug | Yes. | Trusted; 11 more differential points this round. |

### Lane 5: break it

There is no mutation job in `fv.yml`; I ran the lane by hand. Per mutant: patch a scratch
copy, re-extract with Aeneas, `lake build Proofs`, `lake build Spec`, `cargo test --lib
--features sign --locked`. The CI `extract` diff gate trivially flags any source edit; the
columns below say what still fails after regeneration.

**Rust mutants (28).** `P` = killed by a proof, `V` = by `Spec.ExtractedVectors`, `T` = by
the crate's Rust tests.

| Mutant | Killed by | First failing proof |
|---|---|---|
| R01 `TARGET_SUM` 387 | P V T | `encode_spec` |
| R02 high nibble first | P V T | `encode_loop_spec` |
| R03 digit mask `0x1f` | P V T | `encode_loop_spec` |
| R04 message tweak leaf big-endian | P V, **not T** | `encode_spec` |
| R05 chain tweak leaf little-endian | P V, **not T** | `chain_new_spec` |
| R06 chain step tweak `k` | P V T | `walk_loop_spec` |
| R07 walk to `POSITIONS − 2` | P V T | `ends_loop_spec` |
| R08 chain index always 0 | P V T | `ends_loop_spec` |
| R09–R11 role bytes | P V T | `tree_tweak_spec`, `chain_new_spec`, `encode_spec` |
| R12 drop the level-0 `assert!` | P V T | `node_level_zero` only (`node_correct` still passes) |
| R13 node children swapped | P V T | `node_spec` |
| R14 `InvalidLength` for a missed sum | P V T | `verify_spec` |
| R15 verify at leaf 1 | P V T | `verify_spec` |
| R16 `P` before salt | P V T | `encode_spec` |
| R17 leaf hash index fixed at 0 | P V, **not T** | `leaf_hash_spec` |
| R18 tree index little-endian | P V T | `tree_tweak_spec` |
| R19 digits from digest bytes 14… | P V T | `encode_loop_spec` |
| R20 `sum >= TARGET_SUM` | P, **not V, not T** | `encode_spec` |
| R21 `POSITION` aliases `INDEX` | P V T | `position_spec` |
| R22 `parameter()` reads the key head | P V T | `parameter_spec` |
| R23 compare leaf with itself | P V T | `verify_spec` |
| R24 leaf hash at level 1 | P V T | `leaf_hash_spec` |
| R25 walk starts one step late | P V T | `walk_spec` |
| R26 host `hashv` → SHA3-256 | T only. **Survives Lean** (extraction unchanged) | — |
| R27 `from_bytes` returns zeros | T only. **Survives Lean** (proofs and vectors pass) | — |
| R28 `from_slice` swallows a wrong length | T only. **Survives Lean** | — |

**Trusted-side mutants (41).** `V` = a vector check fails, `P` = a proof fails.

- `Spec/Winternitz.lean`, 23 mutants (S01–S21, S23, S24: the five constants, each
  byte order, each role byte, the step tweak, nibble order, leaf level, child order,
  verify's leaf index and compared length, `publicLeaf`, `sign`, input order, `be32`,
  `element`): all killed by both V and P, except **S20** (`encode` accepts `sum ≥ T`):
  no vector fails; killed by claims 4 and 5 and `encode_spec`.
- `Spec/Keccak.lean`, 10 mutants (K01–K10): all killed by V. K02 (`0x81` → `0x86`) and
  K06 (the one-byte-of-room branch) are killed only by the 135-byte vector; no proof
  depends on them, as expected.
- `Spec/Bridge.lean`: B03 (chain input drops `k`) and B04 (`octets` masks a bit) killed by
  P only. **B01 and B02 survive everything** (R2-1).
- `FunsExternal.lean`, X01–X04: killed by both.

Round 1's R1-2 survivors are dead: S06 and S07 fail the kernel checks at leaf `0x01020304`.

**Counterexamples.** None (lane 3). **`.so`**: `tests/vectors.json` through the example
program under Mollusk, in scratch, for both builds
(v0 `sha256 f34ab90d…`, v3 `867ed2a7…`); output trimmed, every case matched its `valid` flag:

```
SO out_v0 | valid | program_result=Success | 22633 CU
SO out_v0 | other message | Failure(Custom(1)) | 1246 CU
SO out_v0 | salt misses the target sum | Failure(Custom(1)) | 1246 CU
SO out_v0 | chain element flipped | Failure(Custom(1)) | 22623 CU
SO out_v3 | valid | Success | 22625 CU   (rejections: 1238, 1238, 22615 CU)
```

So the v0 dynamic-syscall binding, never executed in CI (R1-8), does compute the vectors.
This is a one-off, not a gate. **ZK**: not applicable.

### Findings

**R2-1. Claim 7 is about a table nothing links to the spec.** Confirmed: two surviving
trusted-side mutants, with every vector and every proof green.

```diff
 -- Spec/Bridge.lean, B01
-  | .leaf p l ends => treeInput (octets p) 0 l.val (octetss ends).flatten
+  | .leaf p l ends => treeInput (octets p) 5 l.val (octetss ends).flatten
 -- B02
-  | .message salt p l m => messageInput (octets salt) (octets p) l.val (octets m)
+  | .message salt p l m => messageInput (octets p) (octets salt) l.val (octets m)
```

`hash_inputs_distinct` proves that `HashInput.bytes` is injective. That these four
constructors are the inputs `leafHash`, `node`, `walk` and `encode` hash is read off
`Spec/Bridge.lean`, not stated, so the claim's name, its docstring ("what the verifier
hashes") and CLAIM F2 ("Claim 7 proves the separation") promise a link that is not there.
The table is right today. The fix is four `rfl` claims; I checked that each elaborates:

```lean
leafHash (octets p) l.val (octetss ends) = trunc (HashInput.leaf p l ends).bytes
node (octets p) level.val index.val (octets a) (octets b) = trunc (HashInput.node p level index a b).bytes
walk (octets p) l.val i.val k.val 1 (octets x) = trunc (chainInput (octets p) l.val i.val (k.val + 1) (octets x))
encode (octets salt) (octets p) l.val (octets m) = (let x := digits (keccak256 (HashInput.message salt p l m).bytes); …)
```

With them in `Claims/`, B01 and B02 die. Bug class 20, 15. Affects claim 7.

**R2-2. Three Rust mutants survive the Lean side.** Confirmed (R26, R27, R28 above).
R27/R28 are the byte wrappers of R1-4: extracted, no claim, no coverage allowlist; the
crate's tests kill them. `CLAIM.md` discloses the wrappers under "What the claims do not
say", which is what the bar asks of a survivor, but the one-line round-trip claims
suggested in R1-4 would remove them. R26 is the host half of the trusted `hashv`; its
on-chain half has no equivalent of the Rust tests beyond the end-to-end program test.
Bug class 20, 6.

**R2-3. No vector has a digit sum above the target, and the crate's tests never leave
leaf 0.** Confirmed. R20 (`sum >= TARGET_SUM`, which breaks incomparability and with it
unforgeability) passes all 14 Rust tests and every extracted-code vector; S20 passes every
spec vector. Both die only in proofs. R04, R05 and R17 (leaf-index byte order and the leaf
hash's index) pass the Rust tests; the Lean leaf vector added for R1-2 kills them. The
proofs cover all four, so this is no gap in the claims, but the Rust and TypeScript suites
would ship R20. Add to `tests/vectors.json` a rejected case whose digits sum to 389 or
more, and a `primitives::leaf` case at a non-zero leaf. Bug class 15.

**R2-4. `CLAIM.md` and `README.md` are behind the tree.** Note.
- `CLAIM.md` still says "proofs in progress", "Failing for Bronze: proofs, CI run", and
  "await round 2".
- "What the claims do not say" lacks the sentence R1-3 asked for: claim 6's `sign` is the
  Lean transcription, pinned to the Rust signer by one vector, not linked to
  `hazmat::Secrets::sign`.
- `formal/README.md` says the spec vectors are "checked by the kernel"; nine checks
  (whole verifications, `leaf`, `publicLeaf`, `sign`) are `#guard` (`CLAIM.md` says so).

**R2-5. No comparator verdict and no mutation job exist yet.** Note. Comparator needs
Linux; `fv.yml` runs only on a pull request, which has not been opened. My stand-in is
not a substitute for the kernel replay. The Bronze line "Per-PR CI green" stays open until
the PR's first run; treat that run's `lake comparator` result as the gate, not this round.
A nightly mutation job (Gold) is absent; the scripts for this round's 69 mutants are in
the session scratch directory if they are wanted as its seed.

### Round 1 findings

| Finding | Status |
|---|---|
| R1-1 claim 7 not restatable | **Closed.** Definitions in `Spec/Bridge.lean`; statements identical on both sides. |
| R1-2 leaf index byte order unpinned | **Closed.** Kernel vectors at `0x01020304`; S06, S07, R04, R05 killed. |
| R1-3 `sign`/`publicLeaf` unchecked | **Closed** for the spec (two `#guard`s, oracle agrees). The requested `CLAIM.md` sentence is missing (R2-4). |
| R1-4 bytes-to-`verify` path | **Disclosed, open.** Trusted-base line for `ref_from_bytes` added; no harness; safe wrappers unclaimed (R2-2). |
| R1-5 `eq` model short-circuit | **Closed** (docstring states the total-`eq` assumption). |
| R1-6 `#guard`-only checks | **Disclosed.** Less weight now: claims 1–2 tie the spec to the code on every input. |
| R1-7 guard misses the machinery | **Disclosed, open.** Confirmed by exercising the path filter. |
| R1-8 on-chain `hashv`, v0 never run | **Disclosed, open.** Both builds pass the vectors once, by hand (lane 5). |
| R1-9 source identity by hand | **Disclosed, open.** |
| R1-10 docstrings | **Closed** (4 and 7 reworded, 5 restated). |
| R1-11 trusted-base omissions | **Closed.** |
| R1-12 work in progress in the tree | **Closed.** |

### Before approval

Close R2-1 (four `rfl` claims and their `comparator.json` entries), bring `CLAIM.md` up to
date (R2-4), and take the comparator verdict from the PR's first CI run (R2-5). R2-2 and
R2-3 are cheap and worth doing in the same change; neither blocks the seven claims.

## Round 3: claim 8 and the over-target vector

- Date: 2026-12-04
- Target: `092694f`, clean tree. Scope is the delta since round 2's `e5507da`: `51e4efc`
  (the "salt overshoots the target sum" vector in `tests/vectors.json`, `src/tests.rs`,
  the TypeScript test) and `092694f` (claim 8 and its proof, the vector in
  `Spec/Vectors.lean`, `Spec/Vectors/Winternitz.lean`, `Spec/ExtractedVectors.lean`,
  `comparator.json`, `CLAIM.md`, `README.md`).
- Non-test source is still `d79fd1b`: `git diff --stat d79fd1b HEAD -- src ':!src/tests.rs'
  program Cargo.toml Cargo.lock` is empty. `Spec/Winternitz.lean`, `Spec/Bridge.lean`,
  `Spec/Keccak.lean`, `Spec/Extracted/`, `extract.sh`, the lakefile, the pins, both gate
  scripts and `.github/` are unchanged since `e5507da`. Rounds 1 and 2 of this file are
  unchanged by the commit.
- Nothing in the repo was edited except this file. Builds, mutants and probes ran in
  copy-on-write clones under the session scratch directory (`rt3/`); no `lake build` ran in
  the repo and no process I did not start was touched.

**Plainly: one new confirmed finding with a mutation survivor (R3-1).** The new vector
does not do what R2-3 asked: the Rust mutant `sum >= TARGET_SUM` still passes all 14 Rust
tests, all 16 TypeScript tests and every extracted-code vector. It is a test gap, not a
claims gap: the proofs kill it. Claim 8 itself is right and closes R2-1 with no survivor.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1–6 | as in round 2 | **Approve**, unchanged. Statements identical in `Claims/` and `Proofs/`. |
| 7 | `hash_inputs_distinct` (+ `.witness`) | **Approve**, now without round 2's reservation: claim 8 ties its table to the spec. |
| 8 | `hash_inputs_are_hashed` | **Approve.** It is the statement R2-1 asked for; B01 and B02 die, and die only here. Notes in R3-2. |

### Lane 1: gates

| Gate | Outcome |
|---|---|
| Build freshness | `lake build Spec Proofs Claims` in a clone of the repo's `.lake`: "Build completed successfully (3643 jobs)" in 6 s, nothing rebuilt. Includes the two new `decide +kernel` checks and the two new `#guard`s. |
| `lake comparator`, `--paranoid`, `lake check` | Not rerun by me (no `bwrap` on this machine). The author reports a separate Linux sandbox run; I did not see its output, so I record no verdict for it. |
| Comparator stand-in (round 2's `cmp.lean`) | Green, 14 of 14: same statement on both sides, a `theorem`, axioms within the standard three, no statement constant from `Proofs`. Claim 8: 685 statement constants, 56 from `Spec`. |
| `fv_witness` | Green. It does not look at claim 8's hypothesis (R3-2). |
| `fv_axioms` | Green: "807 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]". |
| `fv_init.py .. --check` | "in sync". |
| Aeneas regeneration and diff | Green: `extract.sh` with Aeneas `d86aa34c` into scratch; `Funs.lean` and `Types.lean` identical to the repo's. |
| Escape hatches | None under `Spec/` (hand-written) or `Proofs/`. |
| Trusted-side guard | Workflow unchanged; not exercised again. The delta touches `Spec/`, `Claims/` and `comparator.json`, so the PR needs the label. |
| `cargo test --lib --features sign --locked` | Green: 14 passed, 2 ignored. |
| `bun test` | Green: 16 pass. |
| sBPF / `.so` | Not rerun: no non-test source change since round 2. |

### Lane 2: claims (claim 8)

- **Right statement.** Each conjunct equates a spec function with the hash of a
  `HashInput`, over every value of the Rust types, so `HashInput.bytes` is no longer a free
  table. Hashing in `Spec/Winternitz.lean` happens only in `trunc` (used by `walk`,
  `leafHash`, `node`) and in `encode`'s `keccak256`; those are the four conjuncts.
- **The `k'` hypothesis** (`k'.val = k.val + 1`):
  - Not vacuous: `k = 0, k' = 1` (probe P1).
  - Not too weak on the table side: every `k' ≠ 0` has its `k` (P1b), so every chain entry
    of the table with position ≥ 1 is covered.
  - Load-bearing: with `k'.val = k.val` the proof fails (H11); without it the statement is
    false.
  - It excludes exactly `k = 255`. There the spec's step wraps (`UInt8.ofNat 256 = 0`) and
    equals the table's `k = 0` entry (P2, proven). Nothing reaches it: digits are below 16
    (P5), so `leaf`, `publicLeaf` and `sign` walk positions 0 to 15 only.
- **What it leaves to reading** (notes, R3-2): only a one-step walk is stated; the
  equalities are of hashes, not of inputs.
- **Statement mutants** (proof copied to scratch, statement changed): all fail. H10
  hypothesis dropped; H11 `k' = k`; H12 two steps; H13 `sum ≥ targetSum`; H14 leaf at
  `l + 1`; H15 node children swapped; H16 `i` and `k'` swapped; H17 message at leaf 0.
  Control passes.
- Axioms of the proof: the standard three. No new hypothesis on any other claim.

### Lane 3: link and coverage

- New vector recomputed with round 2's independent Python oracle: digit sum 397, rejected.
  All five cases agree with their `valid` flag; `Spec/Vectors.lean` holds the same bytes as
  `tests/vectors.json` for the key and all five cases.
- Extraction unchanged (lane 1). Nothing new ships outside the claims.
- `CLAIM.md` still names `d79fd1b` as the source identity; HEAD differs from it in
  `src/tests.rs`, `tests/vectors.json` and the TypeScript test only. Worth one clause.

### Lane 4: bug-class walk

Rows 1–5, 10, 11: not applicable, as before. Rows 6, 7, 8, 9, 12, 13, 14, 16, 18, 19, 21:
unchanged from round 2 (no source, model or machinery change). Changed rows:

| # | Class | Status |
|---|---|---|
| 15 | Spec bug | S20 is now killed by a kernel vector (`Spec/Vectors/Winternitz.lean:31`). All ten trusted-side mutants of this round are killed. |
| 17 | Vacuous claim | `fv_witness` green, but blind to a hypothesis inside a conjunct (R3-2). Satisfiable here (P1). |
| 20 | Claim about the wrong object | R2-1 closed: B01, B02 and six further table mutants die in `hash_inputs_are_hashed`. |

### Lane 5: break it

**Trusted-side mutants (10)**, each with `lake build Spec` then `lake build Proofs` in the
scratch clone; the clone was rebuilt green afterwards (3643 jobs).

| Mutant | Vectors | Proofs: failing modules |
|---|---|---|
| B01 `HashInput.leaf` level 0 → 5 | pass | `hash_inputs_are_hashed` |
| B02 `HashInput.message` salt and `P` swapped | pass | `hash_inputs_are_hashed` |
| B03 `HashInput.chain` drops `k` | pass | `hash_inputs_are_hashed`, `hash_inputs_distinct` |
| B05 `HashInput.chain` `i` and `k` swapped | pass | `hash_inputs_are_hashed` |
| B06 `HashInput.node` children swapped | pass | `hash_inputs_are_hashed` |
| B07 `HashInput.leaf` drops the leaf index | pass | both |
| B08 `HashInput.message` drops the leaf index | pass | both |
| B09 `HashInput.chain` position `k + 1` | pass | both |
| B10 `HashInput.node` level fixed at 1 | pass | both |
| S20 spec `encode` accepts `sum ≥ T` | **fail** (`Vectors/Winternitz.lean:31`) | `Lemmas`, `encode_sound`, `incomparable`, `hash_inputs_are_hashed` |

B01, B02, B05 and B06 leave claim 7 provable, so claim 8 is the only thing between them
and a green tree. No vector reads the table; that is expected.

**Rust and TypeScript mutants (5).**

| Mutant | Rust tests | Extracted vectors | Proofs |
|---|---|---|---|
| R20 `sum >= TARGET_SUM` (`src/primitives.rs:92`) | **pass (14)** | **pass** (`lake build Spec` green after re-extraction) | fail (`Lemmas.lean:496`) |
| T20 the same in `packages/winternitz/src/core.ts:64` | — ; `bun test`: **pass (16)** | — | — |
| R04 message tweak leaf big-endian | **pass** | (killed, round 2) | (killed, round 2) |
| R05 chain tweak leaf little-endian | **pass** | (killed, round 2) | (killed, round 2) |
| R17 leaf hash index fixed at 0 | **pass** | (killed, round 2) | (killed, round 2) |

**Counterexamples**: none against the claims. **ZK**: not applicable.

### Findings

**R3-1. The over-target vector does not kill the over-target mutant.** Confirmed; mutation
survivor in the Rust and TypeScript suites and in `Spec.ExtractedVectors` (table above).
The vector is the valid signature with its salt replaced. Under `sum >= TARGET_SUM` the
mutant accepts the 397 codeword, walks chain elements that were signed for another
codeword, gets a different leaf and returns `InvalidSignature` anyway. The oracle shows
the same: real and `>=` verifier both reject the shipped case. Only the spec-level check
`encode … = none` sees the difference, and that kills S20, not R20.

The vector that separates them carries chain elements made for the over-target codeword:
with the vector's documented chain starts, walk chain `i` from position 0 to digit `x_i` of
the 397 codeword, under the same salt. Built with the oracle
(`/private/tmp/claude-501/s/725489772509/scratchpad/rt3/forged.hex`) and run as a throwaway
Rust test in scratch:

```
unmutated:  test tests::rt3_forged_overshoot ... ok          (Err(InvalidSignature))
R20:        test tests::rt3_forged_overshoot ... FAILED      left: Ok(())  right: Err(InvalidSignature)
```

Fix: in `regenerate_verify_vectors`, build the over-target case's elements from the
secret chains at the over-target codeword's digits instead of copying the valid
signature's (replace the current case; it adds nothing the below-target case lacks at the
`verify` level). Or assert `primitives::encode(..).is_none()` on the over-target salt in a
Rust test and the same in TypeScript. The second half of R2-3 is also still open: no Rust
test leaves leaf 0 (R04, R05, R17 pass the suite). Claims 1, 2, 4 and 5 cover all four
mutants, so this blocks no claim; it means the non-Lean suites would ship R20. Bug class 15.

**R3-2. Notes on claim 8.** Not blocking.
- `fv_witness` requires a witness only for hypotheses at the top of a claim. Claim 8 is a
  conjunction, so its `k'.val = k.val + 1` gets no vacuity check. It is satisfiable (P1);
  splitting the chain conjunct into its own theorem with a `.witness` would make the gate
  say so.
- A walk of more than one step is not mentioned. It is one-step walks composed
  (`walk p l i pos (n+1) x = walk p l i (pos+1) n (walk p l i pos 1 x)` is `rfl`, P4), and
  the positions stay within 1 to 15 (P5). That the composite functions `leaf`, `verify`,
  `publicLeaf` and `sign` hash nothing else is read off their definitions.
- The conjuncts equate hashes, not inputs. A wrong table would need a Keccak collision for
  every argument to pass, so this is a remark on the form only.
- `Claims/SolanaWinternitz.lean:6` still says "claims 4–7 are properties of the
  construction"; claim 8's docstring lacks the bold label the others have.

### Round 2 findings

| Finding | Status |
|---|---|
| R2-1 claim 7's table unlinked | **Closed** by claim 8. B01 and B02 killed. |
| R2-2 R26–R28 survive Lean | **Disclosed, open** (unchanged). |
| R2-3 no over-target vector; tests stay at leaf 0 | **Half closed.** Spec side closed: S20 dies on a kernel vector. Rust and TypeScript side open: R20, R04, R05, R17 still pass (R3-1). |
| R2-4 stale `CLAIM.md` / `README.md` | **Closed.** Status and grade lines current, the Rust-signer sentence is there, `README.md` says which checks are compiled. Line counts match `wc -l` (114, 110, 36, 112, 78, 33, 67). |
| R2-5 no comparator verdict, no mutation job | **Open** until the PR's CI run; the sandbox run was not reviewed here. |

### Regressions

None found. No trusted file other than `Claims/`, the vector data and the two vector
check files changed; every earlier statement is byte-identical; all gates I can run are
green.

### Before approval

Replace or supplement the over-target case so that R20 dies in `verify_vectors` (R3-1),
and take the comparator verdict from CI. Claim 8 can be approved as it stands. Because
this round has a confirmed finding, it does not count toward Gold's two clean rounds.

## Round 4: the over-target vector, signed from the chains

- Date: 2026-12-04
- Target: `c0f20cf`, clean tree. Scope is the delta since round 3's `092694f`: `1980c44`
  (`tests/vectors.json`, the generator in `src/tests.rs`) and `c0f20cf` (the same bytes in
  `Spec/Vectors.lean`, two notes in `CLAIM.md`, one comment in `Claims/`), then a short
  fresh pass.
- Non-test source is still `d79fd1b`: `git diff --stat d79fd1b HEAD -- src ':!src/tests.rs'
  program Cargo.toml Cargo.lock` is empty. Since `092694f` nothing changed under
  `Spec/Winternitz.lean`, `Spec/Bridge.lean`, `Spec/Keccak.lean`, `Spec/Extracted/`,
  `Spec/Vectors/`, `Spec/ExtractedVectors.lean`, `Proofs/`, `comparator.json`,
  `extract.sh`, `.github/`, `packages/` or `program/`. Rounds 1 to 3 of this file are
  untouched by the commit (`git diff 092694f HEAD -- formal/REDTEAM.md` removes no line).
- Nothing in the repo was edited except this file. Builds, mutants and probes ran in a
  copy-on-write clone under the session scratch directory (`rt4/`); no `lake build` ran in
  the repo; the only processes stopped were test binaries this round started.

**Plainly: R3-1 is closed. The mutant `sum >= TARGET_SUM` now fails the crate's Rust
tests, the TypeScript tests and the extracted-code vectors, and the vector is what its name
says. No claim is affected and no regression was found. The round is not clean: the fresh
pass has two new confirmed findings, both test gaps on the vector side, neither recorded in
`CLAIM.md`.** R4-1: the mirror mutant `sum <= TARGET_SUM` passes `verify_vectors` and every
extracted-code vector (the under-target vector has the flaw R3-1 had). R4-2: the Lean copy
of the vector data can go stale or lose a byte with every Lean gate green. The proofs kill
both Rust mutants, as before.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1–8 | as in round 3 | **Approve**, unchanged. `Claims/` differs from `092694f` in one comment ("claims 4–8"); the comparator stand-in reports the same statement on both sides for all 14 names. |

### Lane 1: gates

| Gate | Outcome |
|---|---|
| Build freshness | `lake build Spec Proofs Claims` in a clone of the repo's `.lake`: "Build completed successfully (3643 jobs)", nothing rebuilt. |
| `lake comparator`, `--paranoid`, `lake check` | Not run by me (no `bwrap` here; run separately in the Linux sandbox). No verdict recorded from this round. |
| Comparator stand-in (round 2's `cmp.lean`) | Green, 14 of 14, `bad=0`: same statements, axioms within the standard three. |
| `fv_witness` | Green. |
| `fv_axioms` | Green: "807 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]". |
| `fv_init.py .. --check` | "in sync". |
| Aeneas regeneration and diff | Green: `extract.sh` with Aeneas `d86aa34c` in the clone; `Spec/Extracted/` identical to the repo's. |
| Escape hatches | None under hand-written `Spec/` or `Proofs/`. |
| Trusted-side guard | Workflow unchanged; not exercised again. The delta touches `Spec/Vectors.lean` and `Claims/`, so the PR needs the label. |
| `cargo test --lib --features sign --locked` | Green: 14 passed, 2 ignored. |
| `bun test` | Green: 16 pass. |
| sBPF / `.so` | Not rerun: no non-test source change since round 2. |

### Lane 2: claims

No statement changed. Nothing to re-judge; round 3's verdicts stand.

### Lane 3: link and coverage (the vector)

- **The generator reproduces the file.** `regenerate_verify_vectors` run in the clone
  writes a `tests/vectors.json` byte-identical to the committed one.
- **The vector is what its name says.** With round 2's independent Python oracle: the
  salt's digit sum is 397; the case's 36 elements are exactly the documented chain starts
  walked to the 397 codeword's digits (equal to the signature round 3 forged by hand,
  `rt3/forged.hex`); the real verifier refuses it and a verifier with `>=` accepts it. The
  message is the valid case's. On the spec (probe, `lake env lean`): the chains of
  `overshotSignature`, walked from the 397 digits to the top, hash to `publicKey.take 23`,
  and the elements equal what `sign`'s body builds from `chainStarts`. So the sum check is
  the only thing that refuses it.
- **Same bytes in Lean.** `Spec/Vectors.lean` holds the key and all five cases of
  `tests/vectors.json` byte for byte (messages and signatures, 853 bytes each).
- `CLAIM.md`: line counts still match `wc -l` (114, 110, 36, 112, 78, 33, 67). The new
  "Leaf indices in the Rust tests" note is accurate: R04, R05 and R17 still pass all 14
  Rust tests.
- The valid case and the over-target case are two signatures under one test key for the
  same message. The key's chain starts are published in the file, so nothing is lost.

### Lane 4: bug-class walk

Rows 1–5, 10, 11: not applicable, as before. Rows 6–9, 12–14, 16–21: unchanged from round
3 (no source, spec, claim, model or machinery change). Row 15 (spec bug, vectors): the
over-target branch is now pinned on the Rust, TypeScript and extracted-code side as well as
on the spec; the under-target branch is pinned on the spec only (R4-1).

### Lane 5: break it

Per Rust mutant: patch the clone, `cargo test --lib --features sign --locked`, re-extract
with Aeneas, `lake build Spec`, `lake build Proofs`. The clone was re-extracted and rebuilt
green afterwards (3643 jobs, `Spec/Extracted/` identical to the repo's).

| Mutant | Rust tests | TypeScript tests | Extracted vectors | Proofs |
|---|---|---|---|---|
| R20 `sum >= TARGET_SUM` (`src/primitives.rs:92`, `core.ts:64`) | **fail**: `verify_vectors`, "salt overshoots the target sum", `left: Ok(())  right: Err(InvalidSignature)` | **fail**: "vector: salt overshoots the target sum" (15 pass, 1 fail) | **fail**: `Spec/ExtractedVectors.lean:33` | fail (`Lemmas.lean:496`) |
| R29 `sum <= TARGET_SUM` (new) | `verify_vectors` **passes**; the other 12 non-ignored tests pass (13 of 14); one signer test (`failed_grinding_and_persistence_never_release_a_signature`, 7 s unmutated) did not finish in 25 minutes and was stopped: no assertion failed, its search for a refused salt (`signer.rs:353`) rebuilds the public key on each try and refused salts are 2^-17.4 under the mutant | fail, in a signer test ("explicit randomness cannot mutate retries…"); all five vector cases **pass** | **pass** (`lake build Spec` green) | fail (`Lemmas.lean:496`) |
| R04, R05, R17 (leaf index) | pass (14), as disclosed in `CLAIM.md` | — | (killed, round 2) | (killed, round 2) |

Vector-data mutants, Lean side (`lake build Spec` then `Proofs` in the clone):

| Mutant | Vectors | Proofs |
|---|---|---|
| V1 `Spec/Vectors.lean` put back to its `092694f` bytes (the over-target case with the valid signature's elements) | **pass** | pass |
| V2 last byte of `overshotSignature` dropped (852 bytes) | **pass** | pass |

**Counterexamples**: none against the claims. **ZK**: not applicable.

### Findings

**R4-1. The under-target vector does not kill the under-target mutant.** Confirmed;
mutation survivor in `verify_vectors` and in `Spec.ExtractedVectors` (R29 above). It is
R3-1 mirrored. "salt misses the target sum" (digit sum 311) is the valid signature with its
salt replaced, so under `sum <= TARGET_SUM` the verifier accepts the 311 codeword, walks
elements signed for another codeword and refuses anyway. The spec side is fine: a spec
`encode` with `≤` (S29, run in the clone) fails the kernel check at
`Spec/Vectors/Winternitz.lean:26`. Under this mutant the verifier takes 99.9994% of salts as codewords (exact count over 16^36; sums above
388 are 2^-17.4), and two accepted codewords can be comparable. It is weaker than R20 as an
attack: a codeword at or above an honest 388 codeword in every digit, with sum ≤ 388, is
that codeword, so one honest signature still gives no forgery by walking forward. The
proofs kill it (`encode_spec`, hence claims 1, 2 and 6), so no claim is affected; no vector
on the Rust or extracted side does. The Rust suite turns slow, not red, in the time I gave
it (25 minutes for one test; the CI `test` job has no timeout of its own).
Fix, same as the last one: in `regenerate_verify_vectors` build the under-target case's
elements from the chain starts at its own digits (the loop added in `1980c44`, run for
both salts). Bug class 15.

**R4-2. Nothing ties `Spec/Vectors.lean` to `tests/vectors.json`, and no check says what
the over-target bytes are.** Confirmed (V1, V2). Round 2 noted that the file says
"Generated" with no generator and no diff; `c0f20cf` is the first time the gap mattered:
the fix had to be copied by hand, and with the old bytes left in place every Lean gate is
green (V1) while the extracted-code vector does not kill R20 (round 3's result on those
bytes). `ExtractedVectors.arr` also
turns a wrong-length vector into zeros, which any rejected case then passes (V2). Two
`#guard`s in `Spec/Vectors/Winternitz.lean` would pin the property the vector exists for
(both pass today; probe in the session scratch `rt4/probe.lean`): the over-target
signature's chains, walked from the 397 digits to the top, hash to `publicKey.take 23`; and
its elements are `chainStarts` walked to those digits. A generated `Vectors.lean` diffed in
CI would close the rest. Not in `CLAIM.md`. Bug class 15, 21.

**R4-3. Notes.** Not blocking.
- The generator writes the chain starts (`(i mod 251) xor 7`), the message tweak and the
  digit extraction a second time instead of reading them from `key(7)` and `encode`. It
  reproduces the file today; if the fixture key changes, the regenerated case silently
  becomes a chain mismatch again and `verify_vectors` stays green. The guards of R4-2
  would catch it on the Lean side.
- `tests/vectors.json`'s `test_inputs` line does not say that the over-target case is
  signed for its own codeword.

### Round 3 findings

| Finding | Status |
|---|---|
| R3-1 over-target vector does not kill R20 | **Closed.** R20 fails `verify_vectors`, the TypeScript vector test and `Spec/ExtractedVectors.lean:33`. Its last sentence (no Rust test leaves leaf 0) is now disclosed in `CLAIM.md`. |
| R3-2 notes on claim 8 | Comment in `Claims/` fixed ("claims 4–8"). The rest unchanged: no `.witness` for the `k'` hypothesis, no bold label on claim 8's docstring. |
| R2-2 R26–R28 survive Lean | **Disclosed, open** (unchanged). |
| R2-5 no comparator verdict, no mutation job | **Open** until the PR's CI run. |

### Regressions

None found. Every claim statement, the spec, the bridge, the extraction, the proofs and
the gates are byte-identical to round 3's target; the only trusted-side change is vector
data and one comment.

### Before approval

R3-1 needs nothing more. R4-1 and R4-2 are cheap (one more loop in the generator, two
`#guard`s) and block no claim; if they are left, add a line for each under "What the
claims do not say". Take the comparator verdict from CI. Because this round has confirmed
findings, it does not count toward Gold's two clean rounds.

## Round 5: both off-target vectors signed, the Lean data generated

- Date: 2026-12-04
- Target: `12e6f3c`, clean tree. Scope is the delta since round 4's `c0f20cf`: `693e15f`
  (`tests/vectors.json`, the generator in `src/tests.rs`) and `12e6f3c`
  (`formal/vectors.py`, `formal/extract.sh`, the generated `Spec/Vectors.lean`, the extract
  job's diff widened to `formal/Spec`, notes in `CLAIM.md` and `formal/README.md`), then a
  short fresh pass.
- Non-test source is still `d79fd1b`: `git diff --stat d79fd1b HEAD -- src ':!src/tests.rs'
  program Cargo.toml Cargo.lock` is empty; under `packages/` only the test's case count
  (4 to 5) differs. Since `c0f20cf` nothing changed under `Spec/` except `Vectors.lean`,
  nor under `Proofs/`, `Claims/`, `comparator.json`, `packages/` or `program/`. Rounds 1
  to 4 of this file are untouched by the commits (`git diff c0f20cf HEAD --
  formal/REDTEAM.md` removes no line).
- Nothing in the repo was edited except this file. Builds, mutants and probes ran in a
  copy-on-write clone under the session scratch directory (`rt5/`); no `lake build` ran in
  the repo; no process was stopped.

**Plainly: R4-1 is closed and the first half of R4-2 is closed. Both sum mutants, `>=` and
`<=`, now fail the crate's own vector test in Rust, the TypeScript vector test and the
extracted-code vectors, each on the vector named for it. `Spec/Vectors.lean` is reproduced
from `tests/vectors.json` byte for byte by `vectors.py` and by the whole `extract.sh`. No
claim is affected and no regression was found. This round has no new confirmed finding and
no new kind of survivor.** One item from round 4 is still open and still not in `CLAIM.md`:
the second half of R4-2 with R4-3's first note (nothing checks that the off-target vectors
are signed for their own codewords, so a stale `tests/vectors.json` passes every gate; V3
below shows it). `CLAIM.md`'s Approval paragraph calls R4-2 fixed; that is true of its
title and not of this remainder.

### Verdict per claim

| # | Claim | Verdict |
|---|---|---|
| 1–8 | as in round 4 | **Approve**, unchanged. `Claims/` is byte-identical to `c0f20cf`; the comparator stand-in reports the same statement on both sides for all 14 names. |

### Lane 1: gates

| Gate | Outcome |
|---|---|
| Build freshness | `lake build Spec Proofs Claims` in the clone: "Build completed successfully (3643 jobs)". |
| `lake comparator`, `--paranoid`, `lake check` | Not run by me (no `bwrap` here; run separately in the Linux sandbox). No verdict recorded from this round. |
| Comparator stand-in (round 2's `cmp.lean`) | Green, 14 of 14, `bad=0`. |
| `fv_witness` | Green. |
| `fv_axioms` | Green: "807 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]". |
| `fv_init.py .. --check` | "in sync". |
| `extract.sh` regeneration and diff | Green: with Aeneas `d86aa34c`, Charon `9e193f03` in the clone, `diff -r formal/Spec` against the repo is empty (the extraction and `Vectors.lean`). |
| Escape hatches | None under hand-written `Spec/` or `Proofs/`. |
| Trusted-side guard | Workflow guard step unchanged; not exercised again. `Spec/Vectors.lean` is under `Spec` and not exempted, so this delta needs the label. |
| `cargo test --lib --features sign --locked` | Green: 14 passed, 2 ignored (7.9 s). |
| `bun run test` | Green: 16 pass. |
| sBPF / `.so` | Not rerun: no non-test source change since round 2. |

### Lane 2: claims

No statement changed. Nothing to re-judge; round 4's verdicts stand.

### Lane 3: link and coverage (the vectors)

- **The generator reproduces the JSON.** `regenerate_verify_vectors` run in the clone
  writes a `tests/vectors.json` byte-identical to the committed one.
- **The Lean data is the JSON, byte for byte.** `python3 formal/vectors.py
  tests/vectors.json <scratch>` gives a file identical (`cmp`) to the committed
  `Spec/Vectors.lean`. Independently of `vectors.py` (a separate parse of the Lean
  literals): the key (41 bytes) and all five messages (32) and signatures (853) equal the
  JSON's, in its order, under the names `valid`, `other`, `missedSum`, `overshot`,
  `flipped`.
- **Both off-target vectors are what their names say.** Round 2's independent Python
  oracle on the committed JSON:

  | Case | digit sum | elements = chain starts walked to its own digits | real | `>=` | `<=` | no sum check |
  |---|---|---|---|---|---|---|
  | salt misses the target sum | 311 | yes | refuse | refuse | **accept** | accept |
  | salt overshoots the target sum | 397 | yes | refuse | **accept** | refuse | accept |

  On the spec (probe `rt5/probe.lean`, `lake env lean`): for both, the elements equal
  `chainStarts` walked to the salt's digits, and the chains walked on to the top hash to
  `publicKey.take 23`. So for each the sum check is the only thing that refuses it.
- **CI.** The extract job now runs `vectors.py` through `extract.sh` and diffs all of
  `formal/Spec`; a stale or edited `Vectors.lean` is red there (V1, V2 below).
- `CLAIM.md`: line counts still match `wc -l` (114, 110, 36, 112, 78, 33, 67). The
  guard bullet now names `vectors.py`; accurate. `formal/README.md`'s new sentence is
  accurate.

### Lane 4: bug-class walk

Rows 1–5, 10, 11: not applicable, as before. Rows 6–9, 12–14, 16–20: unchanged from round
4 (no source, spec, claim, model or proof change). Row 15 (spec bug, vectors): both
branches of the sum check are now pinned on the Rust, TypeScript, extracted-code and spec
sides. Row 21 (translator): `vectors.py` (38 lines) is a new translator of test data, not
of the proven object; its output is diffed in CI against itself, and checked this round
against an independent parse. A fault in it could weaken the vector checks, not a claim.

### Lane 5: break it

Per mutant: patch `src/primitives.rs:92` and `core.ts:64` in the clone, `cargo test --lib
--features sign --locked` (the vector test alone, then everything except
`failed_grinding_and_persistence_never_release_a_signature`, skipped as instructed),
`bun run test`, re-extract, `lake build Spec`, `lake build Proofs`. The clone was restored
and rebuilt green afterwards (3643 jobs, `formal/Spec`, `src` and `tests/vectors.json`
identical to the repo's).

| Mutant | Rust `verify_vectors` | TypeScript tests | Extracted vectors | Proofs |
|---|---|---|---|---|
| R20 `sum >= TARGET_SUM` | **fail**: "salt overshoots the target sum", `left: Ok(())  right: Err(InvalidSignature)` (12 pass, 1 fail of 13 run) | **fail**: "vector: salt overshoots the target sum" (15 pass, 1 fail) | **fail**: `Spec/ExtractedVectors.lean:33` | fail (`Lemmas.lean:496`) |
| R29 `sum <= TARGET_SUM` | **fail**: "salt misses the target sum", `left: Ok(())  right: Err(InvalidSignature)` (12 pass, 1 fail of 13 run) | **fail**: "vector: salt misses the target sum" (15 pass, 1 fail) | **fail**: `Spec/ExtractedVectors.lean:32` | fail (`Lemmas.lean:496`) |

R29 survived all three vector columns in round 4; it survives none now. A verifier with no
sum check accepts both vectors (oracle column above), so it is killed twice.

Vector-data mutants:

| Mutant | Outcome |
|---|---|
| V1 `Spec/Vectors.lean` put back to its `c0f20cf` bytes | **Caught**: `vectors.py` regenerates a different file, so the extract job's `git diff --exit-code -- formal/Spec` is red. (Survived in round 4.) |
| V2 a byte dropped from a signature in `Spec/Vectors.lean` | **Caught** the same way. With the byte dropped in the JSON instead: Rust `verify_vectors` panics at `tests.rs:532` (`from_slice`), the TypeScript vector test fails. |
| V4 the two off-target cases swapped in the JSON, Lean data regenerated | **Caught**: `Spec/Vectors/Winternitz.lean:29` (the `sum = 397` kernel check). `vectors.py` names cases by position; this check pins the two that matter. |
| V3 `tests/vectors.json` put back to its `c0f20cf` bytes (the under-target case carries the valid signature's elements), Lean data regenerated from it | **Survives**: Rust 14 passed, TypeScript 16 pass, `lake build Spec` and `Proofs` green, and the extract diff is empty by construction. With this JSON, R29 survives again (round 4's result on these bytes). |

**Counterexamples**: none against the claims. **ZK**: not applicable.

### Findings

No new finding.

**R4-2, remainder (carried, not new).** Confirmed by V3. The delta ties the Lean data to
the JSON; nothing ties the JSON to its generator or says what the two off-target vectors
must be. `regenerate_verify_vectors` is `#[ignore]` and CI does not run it and diff; the
two `#guard`s round 4 suggested are not there. So the property both fixes exist for (each
off-target signature is signed for its own codeword) holds today, by this round's oracle
and probe, and is held by no gate: a regenerated-then-edited or stale JSON, or a fixture
key change that the generator's hand-written chain starts do not follow (R4-3, first note,
unchanged in `693e15f`: the new closure still rebuilds the starts, the tweak and the
digits itself), turns either vector back into a chain mismatch with everything green. No
claim is affected: the proofs kill both mutants whatever the vectors say. Either fix is a
few lines: a CI step that runs the generator and diffs `tests/vectors.json`, or two
`#guard`s in `Spec/Vectors/Winternitz.lean` (`rt5/probe.lean` has both properties, true
for both vectors). Or one line under "What the claims do not say". Bug class 15.

**Notes.** Not blocking, not findings.
- `vectors.py` is not in the trusted-base table. It does not belong to the proof's trusted
  base; it is in the guard bullet. Fine as it is.
- The extract job's `git diff --exit-code` does not see untracked files, so a new file
  written by Aeneas or `vectors.py` under `formal/Spec` would not turn it red on its own.
  Older than this delta; no reproducer of harm (a new extracted file would change
  `Funs.lean`'s imports, which is tracked).

### Round 4 findings

| Finding | Status |
|---|---|
| R4-1 under-target vector does not kill R29 | **Closed.** R29 fails `verify_vectors`, the TypeScript vector test and `Spec/ExtractedVectors.lean:32`. |
| R4-2 nothing ties `Spec/Vectors.lean` to `tests/vectors.json`; no check says what the off-target bytes are | **First half closed** (V1, V2 caught; byte-for-byte reproduction). **Second half open**, not disclosed (V3). |
| R4-3 notes | `test_inputs` line fixed. The generator's second copy of the chain starts and digit extraction: unchanged. |
| R3-2 notes on claim 8 | Unchanged: no `.witness` for the `k'` hypothesis, no bold label on claim 8's docstring. |
| R2-2 R26–R28 survive Lean | **Disclosed, open** (unchanged). |
| R2-5 no comparator verdict, no mutation job | **Open** until the PR's CI run. |

### Regressions

None found. Every claim statement, the spec, the bridge, the extraction, the proofs and
the gates other than the extract job's diff path are byte-identical to round 4's target.
The four vectors that were not regenerated (valid, other message, over-target, flipped
element) and the public key are unchanged in `tests/vectors.json`; only the under-target
signature's elements changed (34 of the 36), and its salt did not.

### Before approval

R4-1 needs nothing more. For the remainder of R4-2 pick one: the CI diff of the
generator's output, the two `#guard`s, or a line in `CLAIM.md`; until then the Approval
paragraph's "R4-2 ... fixed" says a little more than is true. Take the comparator verdict
from CI. This round has no new confirmed finding, so by the bar's wording it counts as a
clean round; the carried item above is the one thing an auditor would still ask about.
