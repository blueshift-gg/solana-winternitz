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
