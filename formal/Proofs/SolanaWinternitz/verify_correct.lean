import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem verify_correct (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig = Result.ok
      (if verify (octets pk) (octets m) (octets sig) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := sorry

end SolanaWinternitz
