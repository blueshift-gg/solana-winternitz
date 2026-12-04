import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem incomparable (x y : List Nat) (hlen : x.length = y.length) (hsum : x.sum = y.sum)
    (hne : x ≠ y) : ∃ i, i < x.length ∧ x.getD i 0 < y.getD i 0 := sorry

theorem incomparable.witness :
    ∃ x y : List Nat, x.length = y.length ∧ x.sum = y.sum ∧ x ≠ y := sorry

end SolanaWinternitz
