import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem node_level_zero (p : Array U8 18#usize) (index : U32) (left right : Array U8 23#usize) :
    primitives.node p 0#u8 index left right = Result.fail Aeneas.Std.Error.assertionFailure := by
  unfold primitives.node
  simp [massert]

end SolanaWinternitz
