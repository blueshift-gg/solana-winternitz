import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem node_correct (p : Array U8 18#usize) (level : U8) (index : U32)
    (left right : Array U8 23#usize) (hlevel : level.val ≠ 0) :
    ∃ n, primitives.node p level index left right = Result.ok n ∧
      octets n = node (octets p) level.val index.val (octets left) (octets right) := sorry

theorem node_correct.witness : ∃ level : U8, level.val ≠ 0 := sorry

end SolanaWinternitz
