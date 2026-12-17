import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Verify
import Proofs.SolanaWinternitz.Encodings.Lemmas
import Proofs.SolanaWinternitz.verify_correct
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem default_verify_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (pk : generic.VerifyingKey S (encoding.TargetSum 388#u16))
    (m : Array U8 32#usize) (s : Slice U8) :
    generic.VerifyingKey.verify h (TargetSum 388#u16) pk m s = Result.ok
      (if s.val.length ≠ 1177 then core.result.Result.Err Error.InvalidLength
       else if verify H (targetSum 388) (octets pk.1) (octets m) (bytes s.val)
       then core.result.Result.Ok () else core.result.Result.Err Error.InvalidSignature) := by
  have e1 : (388#u16).val = 388 := by decide
  rw [verify_correct h H hH _ _ (Encodings.models_targetSum 388#u16 (by decide)) pk m s, e1]
  rfl

theorem default_verify_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (_pk : generic.VerifyingKey S (encoding.TargetSum 388#u16)) (_m : Array U8 32#usize)
      (_s : Slice U8), Models h H :=
  ⟨Unit, zeroHash, _, (Array.repeat 50#usize 0#u8, ()), Array.repeat 32#usize 0#u8,
    (Array.repeat 1177#usize 0#u8).to_slice, zeroHash_models⟩

end SolanaWinternitz
