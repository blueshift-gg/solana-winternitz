# Status

solana-winternitz 0.4.0, verifier (`no_std`, no `sign` feature). Scope, trusted base and
"What the claims do not say" are in [`CLAIM.md`](CLAIM.md); the red-team rounds are in
[`REDTEAM.md`](REDTEAM.md).

## Grade: none

Against the skill's bar (`references/bar.md`):

| Item | State | Evidence |
|---|---|---|
| Bronze: `CLAIM.md`, cited spec, kernel-evaluable spec on vectors, claims and `theorem_names`, pins | met | `CLAIM.md`, `Spec/`, `Spec/Vectors/`, `comparator.json`, `README.md` |
| Bronze: per-PR CI green | **not met** | no CI run exists: nothing is pushed. The same gates pass in the Linux sandbox (below) |
| Silver: Lean reads the shipped artifact, regenerated and diffed in CI | met locally | `extract.sh`; red-team rounds 2 to 5 regenerated it byte for byte. CI's `extract` job has never run |
| Silver: claims in strong form | met | claims 1 to 3: equality to the spec on every input, no hypotheses on the invariant |
| Silver: external models checked against Rust on edge cases | partly | round 2 ran 60 boundary points for `leaf` and `node`; not a gate |
| Silver: coverage allowlist | not met | the byte wrappers are extracted and unclaimed |
| Silver: `.so` differential in CI | not met | round 2 ran both sBPF builds on the vectors by hand |
| Gold: two consecutive clean red-team rounds | not met | round 5 is the first with no new finding |
| Gold: nightly paranoid comparator and mutation run | not met | no CI |

## Gates

Run in the Linux sandbox (`fv-linux-gates.sh`) on the commit named in the first line:

```
== 98bd97a
== lake env lean --run fv_witness.lean
fv_witness: every hypothesised claim in comparator.json has a matching witness
-- ok: lake env lean --run fv_witness.lean
== lake comparator
Lean default kernel accepts the solution
Your solution is okay!
-- ok: lake comparator
== lake env lean --run fv_axioms.lean
fv_axioms: 808 declarations under [Spec, Proofs] use only [propext, Quot.sound, Classical.choice]
-- ok: lake env lean --run fv_axioms.lean
```

`lake check` is replaced by `fv_axioms` in Aeneas repos (the skill's `ci.md`).

## Claims

As stated in `Claims/SolanaWinternitz.lean`, all proven under `Proofs/`:

| # | Theorem | Says |
|---|---|---|
| 1 | `verify_correct` | `VerifyingKey::verify` never panics and returns `Ok` exactly when the spec's Ver accepts |
| 2 | `leaf_correct` | `primitives::leaf` equals the spec's leaf on every input |
| 3a | `node_correct` | `primitives::node` equals the spec's node at every level above 0 |
| 3b | `node_level_zero` | at level 0 it fails its assertion |
| 4 | `encode_sound` | an accepted codeword has 36 digits below 16 that sum to 388 |
| 5 | `incomparable` | no accepted codeword dominates another |
| 6 | `complete` | a signature built by the spec's Sign verifies |
| 7 | `hash_inputs_distinct` | the hash inputs are injective across purposes and arguments |
| 8 | `hash_inputs_are_hashed` | those inputs are what the spec hashes |

## Red team

Five rounds. Every claim is approved as stated. Rounds 1 to 4 each had confirmed findings,
all fixed or written into `CLAIM.md`; round 5 had none. Round 2's mutation run: 25 of 28 Rust
mutants and 39 of 41 trusted-side mutants killed, all 9 claim-statement mutants killed; the
two trusted-side survivors die since claim 8, and the three Rust survivors (two byte
wrappers, the host hash) are in `CLAIM.md`. Approved by: red team (Claude). Leo: not yet.

## Build time

Clean `lake build` of `formal/` (Mathlib and Aeneas prebuilt), Apple Silicon: 32 s wall.
No build-time pass was needed.
