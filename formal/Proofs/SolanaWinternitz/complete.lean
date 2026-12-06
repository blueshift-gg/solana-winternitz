import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Verify
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem complete {S Self Cw : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw) (E : Encoding)
    (hE : EncodingModels inst E) (hcw : Codewords E) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (s : Slice U8) (hsalt : E.saltLen ≤ s.val.length)
    (starts : List (List UInt8))
    (hstarts : starts.length = E.chains ∧ ∀ x ∈ starts, x.length = 32)
    (hpk : (octets pk.1).take 32 = publicLeaf H E ((octets pk.1).drop 32) 0 starts)
    (hsig : sign H E ((octets pk.1).drop 32) 0 starts ((bytes s.val).take E.saltLen) (octets m) =
      some ((bytes s.val).drop E.saltLen)) :
    generic.VerifyingKey.verify h inst pk m s = Result.ok (core.result.Result.Ok ()) :=
  complete_of_chains_le h H hH inst E hE hE.chainsLe hcw pk m s hsalt starts hstarts hpk hsig

theorem complete.witness :
    ∃ (S Self Cw : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw) (E : Encoding) (pk : generic.VerifyingKey S Self)
      (m : Array U8 32#usize) (s : Slice U8) (starts : List (List UInt8)),
      Models h H ∧ EncodingModels inst E ∧ Codewords E ∧ E.saltLen ≤ s.val.length ∧
        (starts.length = E.chains ∧ ∀ x ∈ starts, x.length = 32) ∧
        (octets pk.1).take 32 = publicLeaf H E ((octets pk.1).drop 32) 0 starts ∧
        sign H E ((octets pk.1).drop 32) 0 starts ((bytes s.val).take E.saltLen) (octets m) =
          some ((bytes s.val).drop E.saltLen) := by
  refine ⟨Unit, Unit, _, zeroHash, _,
    constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)), emptyEncoding,
    ((Array.repeat 50#usize 0#u8, ()) : generic.VerifyingKey Unit Unit), Array.repeat 32#usize 0#u8,
    (Array.repeat 0#usize 0#u8).to_slice, [], zeroHash_models, emptyEnc_models, ?_,
    by simp [emptyEncoding], by simp [emptyEncoding], ?_, ?_⟩
  · intro H p leaf salt m x _ hx
    simp only [emptyEncoding, Option.some.injEq] at hx
    subst hx; simp [emptyEncoding]
  · simp only [publicLeaf, leafHash]; decide
  · simp [sign, emptyEncoding]

end SolanaWinternitz
