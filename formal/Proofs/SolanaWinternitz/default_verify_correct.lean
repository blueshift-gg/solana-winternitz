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
    (m : Array U8 32#usize) (sig : generic.Signature 1177#usize) :
    generic.VerifyingKey.verify h (TargetSum 388#u16) pk m sig = Result.ok
      (if verify H (targetSum 388) (octets pk.1) (octets m) (octets sig)
       then core.result.Result.Ok () else core.result.Result.Err Error.InvalidSignature) := by
  have hs : (TargetSum 388#u16).coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig =
      Result.ok (Array.to_slice sig, Array.from_slice sig) := by
    simp [generic.Signature.Insts.CoreConvertAsMutSliceU8.as_mut, Array.to_slice_mut, lift]
  have e1 : (388#u16).val = 388 := by decide
  have e2 : bytes (Array.to_slice sig).val = octets sig := by simp [octets, Array.to_slice]
  rw [verify_correct h H hH _ _ (Encodings.models_targetSum 388#u16 (by decide)) pk m sig _ _ hs,
    e1, e2]

theorem default_verify_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (_pk : generic.VerifyingKey S (encoding.TargetSum 388#u16)) (_m : Array U8 32#usize)
      (_sig : generic.Signature 1177#usize), Models h H :=
  ⟨Unit, zeroHash, _, (Array.repeat 50#usize 0#u8, ()), Array.repeat 32#usize 0#u8,
    Array.repeat 1177#usize 0#u8, zeroHash_models⟩

end SolanaWinternitz
