import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem hash_inputs_distinct (a b : HashInput) (h : a.bytes = b.bytes) : a = b := sorry

theorem hash_inputs_distinct.witness : ∃ a b : HashInput, a.bytes = b.bytes := sorry

end SolanaWinternitz
