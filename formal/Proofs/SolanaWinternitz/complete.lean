import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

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

end SolanaWinternitz
