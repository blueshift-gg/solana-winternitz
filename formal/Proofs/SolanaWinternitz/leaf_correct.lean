import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem leaf_correct {S Self Cw Sig Err : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding)
    (hE : EncodingModels inst E) (p : Array U8 18#usize) (leaf : U32) (salt elements : Slice U8)
    (m : Array U8 32#usize) (hsalt : salt.val.length = E.saltLen)
    (helements : elements.val.length = 32 * E.chains) :
    ∃ r, primitives.leaf h inst p leaf salt elements m = Result.ok r ∧
      r.1.map octets =
        Spec.Winternitz.leaf H E (octets p) leaf.val (bytes salt.val) (bytes elements.val)
          (octets m) := by
  exact leaf_correct_of_chains_le h H hH inst E hE hE.chainsLe p leaf salt elements m hsalt
    helements

theorem leaf_correct.witness :
    ∃ (S Self Cw Sig Err : Type) (h : hash.Hash S) (H : List UInt8 → List UInt8)
      (inst : encoding.Encoding Self Cw Sig Err) (E : Encoding) (_p : Array U8 18#usize)
      (_leaf : U32) (salt elements : Slice U8) (_m : Array U8 32#usize),
      Models h H ∧ EncodingModels inst E ∧ salt.val.length = E.saltLen ∧
        elements.val.length = 32 * E.chains :=
  ⟨Unit, Unit, _, _, _, zeroHash, _, constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)),
    emptyEncoding, Array.repeat 18#usize 0#u8, 0#u32, (Array.repeat 0#usize 0#u8).to_slice,
    (Array.repeat 0#usize 0#u8).to_slice, Array.repeat 32#usize 0#u8,
    zeroHash_models, emptyEnc_models, by simp [emptyEncoding], by simp [emptyEncoding]⟩

end SolanaWinternitz
