import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem leaf_correct (p : Array U8 18#usize) (leaf : U32) (salt : Array U8 25#usize)
    (elements : Array U8 828#usize) (m : Array U8 32#usize) :
    ∃ r, primitives.leaf p leaf salt elements m = Result.ok r ∧
      r.map octets = Spec.Winternitz.leaf (octets p) leaf.val (octets salt) (octets elements)
        (octets m) :=
  spec_ok_exists (leaf_spec p leaf salt elements m)

end SolanaWinternitz
