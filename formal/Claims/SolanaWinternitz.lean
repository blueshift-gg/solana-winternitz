import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge

/-! Claims for `solana-winternitz` (`formal/CLAIM.md`). Trusted: every theorem ends in
`:= sorry`. Claims 1–3 are stated about the extracted Rust; claims 4–7 are properties of
the construction it computes (`Spec.Winternitz`), which claims 1–3 carry to the code. -/

namespace SolanaWinternitz

open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

/-- **Claim 1, the verifier.** For every key, message and signature, `verify` returns —
it never panics — and it returns `Ok` exactly when Construction 3's Ver accepts
(`Spec.Winternitz.verify`); every other input gets `InvalidSignature`. -/
theorem verify_correct (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig = Result.ok
      (if verify (octets pk) (octets m) (octets sig) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := sorry

/-- **Claim 2, the leaf.** For every input (every leaf index), `primitives::leaf` returns —
it never panics — the leaf Construction 3's Ver computes (`Spec.Winternitz.leaf`), or
`None` exactly when the salt misses the target sum. `solana-xmss` builds on this. -/
theorem leaf_correct (p : Array U8 18#usize) (leaf : U32) (salt : Array U8 25#usize)
    (elements : Array U8 828#usize) (m : Array U8 32#usize) :
    ∃ r, primitives.leaf p leaf salt elements m = Result.ok r ∧
      r.map octets = Spec.Winternitz.leaf (octets p) leaf.val (octets salt) (octets elements)
        (octets m) := sorry

/-- **Claim 3a, the node.** Above level 0, `primitives::node` returns Construction 1's
node (`Spec.Winternitz.node`). -/
theorem node_correct (p : Array U8 18#usize) (level : U8) (index : U32)
    (left right : Array U8 23#usize) (hlevel : level.val ≠ 0) :
    ∃ n, primitives.node p level index left right = Result.ok n ∧
      octets n = node (octets p) level.val index.val (octets left) (octets right) := sorry

theorem node_correct.witness :
    ∃ (_p : Array U8 18#usize) (level : U8) (_index : U32) (_left _right : Array U8 23#usize),
      level.val ≠ 0 := sorry

/-- **Claim 3b, level 0 is refused.** `primitives::node` panics at level 0 (its `assert!`) for every
other input, so it cannot produce a value in the leaves' hash domain. -/
theorem node_level_zero (p : Array U8 18#usize) (index : U32) (left right : Array U8 23#usize) :
    primitives.node p 0#u8 index left right = Result.fail Aeneas.Std.Error.assertionFailure := sorry

/-- **Claim 4, codewords.** Whatever `encode` accepts is 36 digits below 16 that sum to
the target, 388. -/
theorem encode_sound (salt p : List UInt8) (leaf : Nat) (m : List UInt8) (x : List Nat)
    (hx : encode salt p leaf m = some x) :
    x.length = 36 ∧ x.sum = 388 ∧ ∀ d ∈ x, d ≤ 15 := sorry

theorem encode_sound.witness :
    ∃ (salt p : List UInt8) (leaf : Nat) (m : List UInt8) (x : List Nat),
      encode salt p leaf m = some x := sorry

/-- **Claim 5, incomparability (Definition 9).** Two different accepted codewords each
have a digit strictly below the other's. A signature for `x` therefore never reveals every
chain element a signature for `y` needs: some chain would have to be walked backwards.
(Lemma 7's error bound is not claimed.) -/
theorem incomparable (salt p : List UInt8) (leaf : Nat) (m : List UInt8)
    (salt' p' : List UInt8) (leaf' : Nat) (m' : List UInt8) (x y : List Nat)
    (hx : encode salt p leaf m = some x) (hy : encode salt' p' leaf' m' = some y) (hne : x ≠ y) :
    (∃ i, i < 36 ∧ x.getD i 0 < y.getD i 0) ∧ (∃ i, i < 36 ∧ y.getD i 0 < x.getD i 0) := sorry

theorem incomparable.witness :
    ∃ (salt p : List UInt8) (leaf : Nat) (m : List UInt8)
      (salt' p' : List UInt8) (leaf' : Nat) (m' : List UInt8) (x y : List Nat),
      encode salt p leaf m = some x ∧ encode salt' p' leaf' m' = some y ∧ x ≠ y := sorry

/-- **Claim 6, completeness.** Every signature Construction 3's Sign builds
(`Spec.Winternitz.sign`) for chains starting at 36 arbitrary 23-byte values is accepted by
`verify` under the key Gen derives from the same chains (`publicLeaf`). -/
theorem complete (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature)
    (starts : List (List UInt8))
    (hstarts : starts.length = 36 ∧ ∀ s ∈ starts, s.length = 23)
    (hpk : (octets pk).take 23 = publicLeaf ((octets pk).drop 23) 0 starts)
    (hsig : sign ((octets pk).drop 23) 0 starts ((octets sig).take 25) (octets m) =
      some ((octets sig).drop 25)) :
    VerifyingKey.verify pk m sig = Result.ok (core.result.Result.Ok ()) := sorry

theorem complete.witness :
    ∃ (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) (starts : List (List UInt8)),
      (starts.length = 36 ∧ ∀ s ∈ starts, s.length = 23) ∧
      (octets pk).take 23 = publicLeaf ((octets pk).drop 23) 0 starts ∧
      sign ((octets pk).drop 23) 0 starts ((octets sig).take 25) (octets m) =
        some ((octets sig).drop 25) := sorry

/-- **Claim 7, domain separation.** The encoding of hash inputs is injective at the lengths
the Rust types fix: two inputs (`Spec.Bridge.HashInput`) with different purposes (a chain
step, a leaf, a node, a message encoding) or different arguments are different byte
strings. -/
theorem hash_inputs_distinct (a b : HashInput) (h : a.bytes = b.bytes) : a = b := sorry

theorem hash_inputs_distinct.witness : ∃ a b : HashInput, a.bytes = b.bytes := sorry

/-- Claim 8. The table of claim 7 is what the spec hashes: a leaf, a node, one chain step and
the codeword's digest are each the hash of the matching `HashInput`. -/
theorem hash_inputs_are_hashed :
    (∀ (p : Array U8 18#usize) (l : U32) (ends : Array (Array U8 23#usize) 36#usize),
      leafHash (octets p) l.val (octetss ends) = trunc (HashInput.leaf p l ends).bytes) ∧
    (∀ (p : Array U8 18#usize) (level : U8) (index : U32) (a b : Array U8 23#usize),
      node (octets p) level.val index.val (octets a) (octets b) =
        trunc (HashInput.node p level index a b).bytes) ∧
    (∀ (p : Array U8 18#usize) (l : U32) (i k k' : U8) (x : Array U8 23#usize),
      k'.val = k.val + 1 →
      walk (octets p) l.val i.val k.val 1 (octets x) = trunc (HashInput.chain p l i k' x).bytes) ∧
    (∀ (salt : Array U8 25#usize) (p : Array U8 18#usize) (l : U32) (m : Array U8 32#usize),
      encode (octets salt) (octets p) l.val (octets m) =
        (let x := digits (Spec.Keccak.keccak256 (HashInput.message salt p l m).bytes)
         if x.sum = targetSum then some x else none)) := sorry

end SolanaWinternitz
