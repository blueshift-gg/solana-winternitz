import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem encode_sound (salt p : List UInt8) (leaf : Nat) (m : List UInt8) (x : List Nat)
    (hx : encode salt p leaf m = some x) :
    x.length = 36 ∧ x.sum = 388 ∧ ∀ d ∈ x, d ≤ 15 := sorry

theorem encode_sound.witness :
    ∃ (salt p : List UInt8) (leaf : Nat) (m : List UInt8) (x : List Nat),
      encode salt p leaf m = some x := sorry

end SolanaWinternitz
