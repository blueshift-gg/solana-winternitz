import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem node_correct {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (p : Array U8 18#usize) (level : U8) (index : U32)
    (left right : Array U8 32#usize) (hlevel : level.val ≠ 0) :
    ∃ n, primitives.node h p level index left right = Result.ok n ∧
      octets n = node H (octets p) level.val index.val (octets left) (octets right) :=
  spec_ok_exists (node_spec hH p level index left right hlevel)

theorem node_correct.witness :
    ∃ (S : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8) (_p : Array U8 18#usize)
      (level : U8) (_index : U32) (_left _right : Array U8 32#usize),
      Models h H ∧ level.val ≠ 0 :=
  ⟨Unit, zeroHash, _, Array.repeat 18#usize 0#u8, 1#u8, 0#u32, Array.repeat 32#usize 0#u8,
    Array.repeat 32#usize 0#u8, zeroHash_models, by decide⟩

end SolanaWinternitz
