import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

private theorem octets_length {N : Usize} (a : Array U8 N) : (octets a).length = N.val := by
  simp [octets]

private theorem octets_inj {N : Usize} {a b : Array U8 N} (h : octets a = octets b) : a = b := by
  apply Aeneas.Std.Array.ext
  refine List.map_injective_iff.mpr (fun x y hxy => ?_) h
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat hxy
  simpa using this

private theorem ofNat_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : UInt8.ofNat a = UInt8.ofNat b) : a = b := by
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at this
  omega

private theorem u8_inj {a b : U8} (h : UInt8.ofNat a.val = UInt8.ofNat b.val) : a = b :=
  UScalar.eq_of_val_eq (ofNat_inj a.lt_succ_max b.lt_succ_max h)

private theorem be32_length (n : Nat) : (be32 n).length = 4 := rfl

private theorem be32_inj {a b : U32} (h : be32 a.val = be32 b.val) : a = b := by
  apply UScalar.eq_of_val_eq
  have ha := a.lt_succ_max
  have hb := b.lt_succ_max
  simp only [be32, List.cons.injEq, and_true] at h
  obtain ⟨h3, h2, h1, h0⟩ := h
  have h3 := congrArg UInt8.toNat h3
  have h2 := congrArg UInt8.toNat h2
  have h1 := congrArg UInt8.toNat h1
  have h0 := congrArg UInt8.toNat h0
  simp only [UInt8.toNat_ofNat'] at h3 h2 h1 h0
  omega

private theorem octetss_length (a : Array (Array U8 23#usize) 36#usize) :
    (octetss a).flatten.length = 828 := by
  have : ∀ l : List (Array U8 23#usize), (l.map octets).flatten.length = 23 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih,
        octets_length, List.length_cons]; simp; omega
  simp [octetss, this]

private theorem octetss_inj {a b : Array (Array U8 23#usize) 36#usize}
    (h : (octetss a).flatten = (octetss b).flatten) : a = b := by
  have : ∀ l l' : List (Array U8 23#usize), l.length = l'.length →
      (l.map octets).flatten = (l'.map octets).flatten → l = l' := by
    intro l
    induction l with
    | nil => intro l' hl _; cases l' <;> simp_all
    | cons x l ih =>
      intro l' hl h
      cases l' with
      | nil => simp at hl
      | cons y l' =>
        simp only [List.map_cons, List.flatten_cons] at h
        obtain ⟨h1, h2⟩ := List.append_inj h (by simp [octets_length])
        rw [octets_inj h1, ih l' (by simpa using hl) h2]
  exact Aeneas.Std.Array.ext _ _ (this _ _ (by simp) h)

private theorem bytes_length (a : HashInput) : a.bytes.length =
    match a with
    | .chain .. => 48
    | .leaf .. => 852
    | .node .. => 70
    | .message .. => 80 := by
  cases a <;>
    simp [-List.length_flatten, HashInput.bytes, chainInput, treeInput, messageInput, le32,
      be32_length, octets_length, octetss_length]

theorem hash_inputs_distinct (a b : HashInput) (h : a.bytes = b.bytes) : a = b := by
  cases a <;> cases b <;>
    try (have hh := congrArg List.length h
         rw [bytes_length, bytes_length] at hh
         cases hh
         done)
  · -- chain
    simp only [HashInput.bytes, chainInput, List.append_assoc] at h
    obtain ⟨hp, h⟩ := List.append_inj h (by simp [octets_length])
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨hl, h⟩ := List.append_inj h rfl
    simp only [List.cons.injEq] at h
    obtain ⟨hi, hk, hx⟩ := h
    rw [octets_inj hp, be32_inj hl, u8_inj hi, u8_inj hk, octets_inj hx]
  · -- leaf
    simp only [HashInput.bytes, treeInput, List.append_assoc] at h
    obtain ⟨hp, h⟩ := List.append_inj h (by simp [octets_length])
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨hl, h⟩ := List.append_inj h rfl
    rw [octets_inj hp, be32_inj hl, octetss_inj h]
  · -- node
    simp only [HashInput.bytes, treeInput, List.append_assoc] at h
    obtain ⟨hp, h⟩ := List.append_inj h (by simp [octets_length])
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨hlevel, h⟩ := h
    obtain ⟨hl, h⟩ := List.append_inj h rfl
    obtain ⟨hleft, hright⟩ := List.append_inj h (by simp [octets_length])
    rw [octets_inj hp, u8_inj hlevel, be32_inj hl, octets_inj hleft, octets_inj hright]
  · -- message
    simp only [HashInput.bytes, messageInput, List.append_assoc] at h
    obtain ⟨hs, h⟩ := List.append_inj h (by simp [octets_length])
    obtain ⟨hp, h⟩ := List.append_inj h (by simp [octets_length])
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    obtain ⟨hl, h⟩ := List.append_inj h (by simp [le32, be32_length])
    rw [octets_inj hs, octets_inj hp, be32_inj (List.reverse_injective hl), octets_inj h]

theorem hash_inputs_distinct.witness : ∃ a b : HashInput, a.bytes = b.bytes :=
  ⟨.chain default 0#u32 0#u8 0#u8 default, _, rfl⟩

end SolanaWinternitz
