import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge

/-! Claims for `solana-winternitz`. Trusted: every theorem ends in `:= sorry`.

The code is generic over a `Hash` and an `Encoding`, and so are claims 1–3 and 5: they
hold for every hash implementation that computes some function `H` (`Spec.Bridge.Models`)
and every encoding implementation that is some spec encoding `E`
(`Spec.Bridge.EncodingModels`). Claim 4 says the crate's three encodings are their spec
encodings; claims 6–7 are properties of those spec encodings; claims 8–9 are about what
is hashed. -/

namespace SolanaWinternitz

open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

/-- **Claim 1, the verifier.** For every key, digest and signature, `verify` returns — it
never panics — and returns `Ok` exactly when Construction 3's Ver accepts
(`Spec.Winternitz.verify`) over the same hash and encoding; every other input gets
`InvalidSignature`. -/
theorem verify_correct {S Self Cw Sig Err : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding)
    (hE : EncodingModels inst E) (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize)
    (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig)
    (hs : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back)) :
    generic.VerifyingKey.verify h inst pk m sig = Result.ok
      (if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := sorry

theorem verify_correct.witness :
    ∃ (S Self Cw Sig Err : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding) (_pk : generic.VerifyingKey S Self)
      (_m : Array U8 32#usize) (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig),
      Models h H ∧ EncodingModels inst E ∧
        inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back) := sorry

/-- **Claim 2, the leaf.** For every input with the encoding's lengths (every leaf index),
`primitives::leaf` returns — it never panics — the leaf Construction 3's Ver computes
(`Spec.Winternitz.leaf`), or `None` exactly when the encoding refuses the salt.
`solana-xmss` builds on this. -/
theorem leaf_correct {S Self Cw Sig Err : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding)
    (hE : EncodingModels inst E) (p : Array U8 18#usize) (leaf : U32) (salt elements : Slice U8)
    (m : Array U8 32#usize) (hsalt : salt.val.length = E.saltLen)
    (helements : elements.val.length = 32 * E.chains) :
    ∃ r, primitives.leaf h inst p leaf salt elements m = Result.ok r ∧
      r.1.map octets =
        Spec.Winternitz.leaf H E (octets p) leaf.val (bytes salt.val) (bytes elements.val)
          (octets m) := sorry

theorem leaf_correct.witness :
    ∃ (S Self Cw Sig Err : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding) (_p : Array U8 18#usize)
      (_leaf : U32) (salt elements : Slice U8) (_m : Array U8 32#usize),
      Models h H ∧ EncodingModels inst E ∧ salt.val.length = E.saltLen ∧
        elements.val.length = 32 * E.chains := sorry

/-- **Claim 3a, the node.** Above level 0, `primitives::node` returns Construction 1's
node (`Spec.Winternitz.node`). -/
theorem node_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (p : Array U8 18#usize) (level : U8) (index : U32)
    (left right : Array U8 32#usize) (hlevel : level.val ≠ 0) :
    ∃ n, primitives.node h p level index left right = Result.ok n ∧
      octets n = node H (octets p) level.val index.val (octets left) (octets right) := sorry

theorem node_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8) (_p : Array U8 18#usize)
      (level : U8) (_index : U32) (_left _right : Array U8 32#usize),
      Models h H ∧ level.val ≠ 0 := sorry

/-- **Claim 3b, level 0 is refused.** `primitives::node` panics at level 0 (its `assert!`)
for every other input, so it cannot produce a value in the leaves' hash domain. -/
theorem node_level_zero {S : Type} (h : hash.Hash S) (p : Array U8 18#usize) (index : U32)
    (left right : Array U8 32#usize) :
    primitives.node h p 0#u8 index left right = Result.fail Aeneas.Std.Error.assertionFailure :=
  sorry

/-- **Claim 4, the crate's encodings.** `TargetSum<T>` is Construction 6 at `T` for every
`T` the Rust compiles (`T ≤ 540`, its `const` assertion); `Checksum<4>` and `Checksum<8>`
are classical Winternitz at 4 and 8 bits. -/
theorem encodings_correct :
    (∀ T : U16, T.val ≤ 540 → EncodingModels (TargetSum T) (targetSum T.val)) ∧
    EncodingModels Checksum4 checksum4 ∧ EncodingModels Checksum8 checksum8 := sorry

/-- **Claim 4b, the default scheme.** Claims 1 and 4 together, for what the crate's
`VerifyingKey` names (`generic::VerifyingKey<Keccak256, TargetSum<388>>`, 1,177-byte
signatures), over whatever function its hash computes: `verify` never panics and accepts
exactly what Ver accepts at target sum 388. -/
theorem default_verify_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (pk : generic.VerifyingKey S (encoding.TargetSum 388#u16))
    (m : Array U8 32#usize) (sig : generic.Signature 1177#usize) :
    generic.VerifyingKey.verify h (TargetSum 388#u16) pk m sig = Result.ok
      (if verify H (targetSum 388) (octets pk.1) (octets m) (octets sig)
       then core.result.Result.Ok () else core.result.Result.Err Error.InvalidSignature) := sorry

theorem default_verify_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (_pk : generic.VerifyingKey S (encoding.TargetSum 388#u16)) (_m : Array U8 32#usize)
      (_sig : generic.Signature 1177#usize), Models h H := sorry

/-- **Claim 5, completeness.** Over every hash and every encoding whose codewords have its
`chains` digits, each at most `top` (claim 6), every signature Construction 3's Sign
builds (`Spec.Winternitz.sign`) for chains starting at arbitrary 32-byte values is
accepted by `verify` under the key Gen derives from the same chains (`publicLeaf`). -/
theorem complete {S Self Cw Sig Err : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding)
    (hE : EncodingModels inst E) (hcw : Codewords E) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig)
    (hs : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back))
    (starts : List (List UInt8))
    (hstarts : starts.length = E.chains ∧ ∀ x ∈ starts, x.length = 32)
    (hpk : (octets pk.1).take 32 = publicLeaf H E ((octets pk.1).drop 32) 0 starts)
    (hsig : sign H E ((octets pk.1).drop 32) 0 starts ((bytes s.val).take E.saltLen) (octets m) =
      some ((bytes s.val).drop E.saltLen)) :
    generic.VerifyingKey.verify h inst pk m sig = Result.ok (core.result.Result.Ok ()) := sorry

theorem complete.witness :
    ∃ (S Self Cw Sig Err : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding) (pk : generic.VerifyingKey S Self)
      (m : Array U8 32#usize) (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig)
      (starts : List (List UInt8)),
      Models h H ∧ EncodingModels inst E ∧ Codewords E ∧
        inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back) ∧
        (starts.length = E.chains ∧ ∀ x ∈ starts, x.length = 32) ∧
        (octets pk.1).take 32 = publicLeaf H E ((octets pk.1).drop 32) 0 starts ∧
        sign H E ((octets pk.1).drop 32) 0 starts ((bytes s.val).take E.saltLen) (octets m) =
          some ((bytes s.val).drop E.saltLen) := sorry

/-- **Claim 6, codewords.** Every codeword of the three encodings has its `chains` digits,
each at most `top`; a target-sum codeword's digits sum to `T`. -/
theorem codewords :
    (∀ T, Codewords (targetSum T)) ∧ Codewords checksum4 ∧ Codewords checksum8 ∧
    (∀ T H p leaf salt m x, (targetSum T).encode H p leaf salt m = some x → x.sum = T) := sorry

/-- **Claim 7, incomparability (Definition 9).** Under each of the three encodings, two
different codewords each have a digit strictly below the other's. A signature for one
therefore never reveals every chain element a signature for the other needs: some chain
would have to be walked backwards. (Lemma 7's error bound is not claimed.) -/
theorem incomparable :
    (∀ T, Incomparable (targetSum T)) ∧ Incomparable checksum4 ∧ Incomparable checksum8 := sorry

/-- **Claim 8, domain separation.** The encoding of hash inputs is injective at the lengths
the Rust types fix: two inputs the code can hash (`Spec.Bridge.HashInput`) with different
purposes (a chain step, a leaf over any number of chains, a node, a target-sum message) or
different arguments are different byte strings. -/
theorem hash_inputs_distinct (a b : HashInput) (ha : a.Valid) (hb : b.Valid)
    (h : a.bytes = b.bytes) : a = b := sorry

theorem hash_inputs_distinct.witness :
    ∃ a b : HashInput, a.Valid ∧ b.Valid ∧ a.bytes = b.bytes := sorry

/-- **Claim 9.** The table of claim 8 is what the spec hashes: a leaf, a node, one chain
step and the target-sum message digest are each `H` of the matching `HashInput`. -/
theorem hash_inputs_are_hashed (H : List UInt8 → List UInt8) :
    (∀ (p : Array U8 18#usize) (l : U32) (ends : List (Array U8 32#usize)),
      leafHash H (octets p) l.val (ends.map octets) = H (HashInput.leaf p l ends).bytes) ∧
    (∀ (p : Array U8 18#usize) (level : U8) (index : U32) (a b : Array U8 32#usize),
      node H (octets p) level.val index.val (octets a) (octets b) =
        H (HashInput.node p level index a b).bytes) ∧
    (∀ (p : Array U8 18#usize) (l : U32) (i k k' : U8) (x : Array U8 32#usize),
      k'.val = k.val + 1 →
      walk H (octets p) l.val i.val k.val 1 (octets x) = H (HashInput.chain p l i k' x).bytes) ∧
    (∀ (salt : Array U8 25#usize) (p : Array U8 18#usize) (l : U32) (t : U16)
        (m : Array U8 32#usize),
      (targetSum t.val).encode H (octets p) l.val (octets salt) (octets m) =
        (let x := (List.range 36).map (digit 4 (H (HashInput.message salt p l t m).bytes))
         if x.sum = t.val then some x else none)) := sorry

end SolanaWinternitz
