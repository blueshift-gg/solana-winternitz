import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Verify
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem verify_correct {S Self Cw : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw) (E : Encoding)
    (hE : EncodingModels inst E) (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize)
    (s : Slice U8) :
    generic.VerifyingKey.verify h inst pk m s = Result.ok
      (if s.val.length ≠ E.saltLen + 32 * E.chains then
        core.result.Result.Err Error.InvalidLength
       else if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) :=
  verify_correct_of_chains_le h H hH inst E hE hE.chainsLe pk m s

theorem verify_correct.witness :
    ∃ (S Self Cw : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw) (E : Encoding) (_pk : generic.VerifyingKey S Self)
      (_m : Array U8 32#usize) (_s : Slice U8),
      Models h H ∧ EncodingModels inst E :=
  ⟨Unit, Unit, _, zeroHash, _, constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)),
    emptyEncoding, (Array.repeat 50#usize 0#u8, ()), Array.repeat 32#usize 0#u8,
    (Array.repeat 0#usize 0#u8).to_slice, zeroHash_models, emptyEnc_models⟩

end SolanaWinternitz
