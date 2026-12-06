import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Verify
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem verify_correct {S Self Cw Sig Err : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding)
    (hE : EncodingModels inst E) (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize)
    (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig)
    (hs : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back)) :
    generic.VerifyingKey.verify h inst pk m sig = Result.ok
      (if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := by
  exact verify_correct_of_chains_le h H hH inst E hE hE.chainsLe pk m sig s back hs

theorem verify_correct.witness :
    ∃ (S Self Cw Sig Err : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding) (_pk : generic.VerifyingKey S Self)
      (_m : Array U8 32#usize) (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig),
      Models h H ∧ EncodingModels inst E ∧
        inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back) :=
  ⟨Unit, Unit, _, _, _, zeroHash, _, constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)),
    emptyEncoding, (Array.repeat 50#usize 0#u8, ()), Array.repeat 32#usize 0#u8,
    Array.repeat 0#usize 0#u8, _, _, zeroHash_models, emptyEnc_models,
    constEnc_as_mut _ _ _ _ _⟩

end SolanaWinternitz
