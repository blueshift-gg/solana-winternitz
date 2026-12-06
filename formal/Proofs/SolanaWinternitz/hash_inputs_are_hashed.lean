import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem hash_inputs_are_hashed (H : List UInt8 → List UInt8) :
    (∀ (p : Array U8 18#usize) (l : U32) (ends : List (Array U8 32#usize)),
      leafHash H (octets p) l.val (ends.map octets) = H (HashInput.leaf p l ends).bytes) ∧
    (∀ (p : Array U8 18#usize) (level : U8) (index : U32) (a b : Array U8 32#usize),
      node H (octets p) level.val index.val (octets a) (octets b) =
        H (HashInput.node p level index a b).bytes) ∧
    (∀ (p : Array U8 18#usize) (l : U32) (i k k' : U8) (x : Array U8 32#usize),
      k'.val = k.val + 1 →
      walk H (octets p) l.val i.val k.val 1 (octets x) = H (HashInput.chain p l i k' x).bytes) ∧
    (∀ (salt : Array U8 25#usize) (p : Array U8 18#usize) (l : U32) (t : U16)
        (m : Array U8 32#usize),
      (targetSum t.val).encode H (octets p) l.val (octets salt) (octets m) =
        (let x := (List.range 36).map (digit 4 (H (HashInput.message salt p l t m).bytes))
         if x.sum = t.val then some x else none)) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ hk => ?_, fun _ _ _ _ _ => ?_⟩
  · simp only [walk, HashInput.bytes, hk]
  · have key : ∀ l : List Nat, @List.sum Nat instAddNat (MulZeroClass.toZero) l =
        @List.sum Nat instAddNat (Zero.ofOfNat0) l := fun _ => rfl
    simp only [targetSum, HashInput.bytes, key]

end SolanaWinternitz
