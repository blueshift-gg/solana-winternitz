import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem incomparable (salt p : List UInt8) (leaf : Nat) (m : List UInt8)
    (salt' p' : List UInt8) (leaf' : Nat) (m' : List UInt8) (x y : List Nat)
    (hx : encode salt p leaf m = some x) (hy : encode salt' p' leaf' m' = some y) (hne : x ≠ y) :
    (∃ i, i < 36 ∧ x.getD i 0 < y.getD i 0) ∧ (∃ i, i < 36 ∧ y.getD i 0 < x.getD i 0) := sorry

theorem incomparable.witness :
    ∃ (salt p : List UInt8) (leaf : Nat) (m : List UInt8)
      (salt' p' : List UInt8) (leaf' : Nat) (m' : List UInt8) (x y : List Nat),
      encode salt p leaf m = some x ∧ encode salt' p' leaf' m' = some y ∧ x ≠ y := sorry

end SolanaWinternitz
