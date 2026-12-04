import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem verify_correct (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig = Result.ok
      (if verify (octets pk) (octets m) (octets sig) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := by
  obtain ⟨r, hr, h⟩ := spec_ok_exists (verify_spec pk m sig)
  rw [hr, h]; rfl

end SolanaWinternitz
