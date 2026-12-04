import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem hash_inputs_are_hashed :
    (∀ (p : Array U8 18#usize) (l : U32) (ends : Array (Array U8 23#usize) 36#usize),
      leafHash (octets p) l.val (octetss ends) = trunc (HashInput.leaf p l ends).bytes) ∧
    (∀ (p : Array U8 18#usize) (level : U8) (index : U32) (a b : Array U8 23#usize),
      node (octets p) level.val index.val (octets a) (octets b) =
        trunc (HashInput.node p level index a b).bytes) ∧
    (∀ (p : Array U8 18#usize) (l : U32) (i k k' : U8) (x : Array U8 23#usize),
      k'.val = k.val + 1 →
      walk (octets p) l.val i.val k.val 1 (octets x) = trunc (HashInput.chain p l i k' x).bytes) ∧
    (∀ (salt : Array U8 25#usize) (p : Array U8 18#usize) (l : U32) (m : Array U8 32#usize),
      encode (octets salt) (octets p) l.val (octets m) =
        (let x := digits (Spec.Keccak.keccak256 (HashInput.message salt p l m).bytes)
         if x.sum = targetSum then some x else none)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, ?_, fun _ _ _ _ => rfl⟩
  intro p l i k k' x h
  simp only [walk, HashInput.bytes, h]

end SolanaWinternitz
