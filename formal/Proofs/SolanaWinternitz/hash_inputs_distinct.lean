import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

private theorem octets_length {N : Usize} (a : Array U8 N) : (octets a).length = N.val := by
  simp [octets, bytes]

private theorem octets_inj {N : Usize} {a b : Array U8 N} (h : octets a = octets b) : a = b := by
  apply Aeneas.Std.Array.ext
  refine List.map_injective_iff.mpr (fun x y hxy => ?_) h
  have : x.bv = y.bv := congrArg UInt8.toBitVec hxy
  cases x; cases y; simp_all

private theorem ofNat_inj {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : UInt8.ofNat a = UInt8.ofNat b) : a = b := by
  have := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat'] at this
  omega

private theorem u8_inj {a b : U8} (h : UInt8.ofNat a.val = UInt8.ofNat b.val) : a = b :=
  UScalar.eq_of_val_eq (ofNat_inj a.lt_succ_max b.lt_succ_max h)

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

private theorem le16_inj {a b : U16} (h : le16 a.val = le16 b.val) : a = b := by
  apply UScalar.eq_of_val_eq
  have ha := a.lt_succ_max
  have hb := b.lt_succ_max
  simp only [le16, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1⟩ := h
  have h1 := congrArg UInt8.toNat h1
  have h0 := congrArg UInt8.toNat h0
  simp only [UInt8.toNat_ofNat'] at h1 h0
  omega

private theorem ends_length (l : List (Array U8 32#usize)) :
    (l.map octets).flatten.length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, ih, octets_length,
      List.length_cons]
    simp; omega

private theorem ends_inj : ∀ {l l' : List (Array U8 32#usize)},
    (l.map octets).flatten = (l'.map octets).flatten → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by
    have := congrArg List.length h; simp only [ends_length] at this; simp at this
  | _ :: _, [], h => by
    have := congrArg List.length h; simp only [ends_length] at this; simp at this
  | x :: l, y :: l', h => by
    simp only [List.map_cons, List.flatten_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp [octets_length])
    rw [octets_inj h1, ends_inj h2]

private theorem bytes_length (a : HashInput) : a.bytes.length =
    match a with
    | .chain .. => 57
    | .leaf _ _ ends => 24 + 32 * ends.length
    | .node .. => 88
    | .message .. => 82 := by
  cases a <;>
    simp [-List.length_flatten, HashInput.bytes, chainInput, treeInput, messageInput, le32, le16,
      be32, octets_length, ends_length]
  omega

theorem hash_inputs_distinct (a b : HashInput) (ha : a.Valid) (hb : b.Valid)
    (h : a.bytes = b.bytes) : a = b := by
  have hh := congrArg List.length h
  rw [bytes_length, bytes_length] at hh
  cases a <;> cases b <;> simp only at hh <;> try omega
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
    rw [octets_inj hp, be32_inj hl, ends_inj h]
  · -- leaf vs node
    simp only [HashInput.bytes, treeInput, List.append_assoc] at h
    obtain ⟨_, h⟩ := List.append_inj h (by simp [octets_length])
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    have := ofNat_inj (by omega) (by scalar_tac) h.1
    simp only [HashInput.Valid] at hb
    omega
  · -- node vs leaf
    simp only [HashInput.bytes, treeInput, List.append_assoc] at h
    obtain ⟨_, h⟩ := List.append_inj h (by simp [octets_length])
    simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
    have := ofNat_inj (by scalar_tac) (by omega) h.1
    simp only [HashInput.Valid] at ha
    omega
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
    obtain ⟨hl, h⟩ := List.append_inj h (by simp [le32, be32])
    obtain ⟨ht, h⟩ := List.append_inj h rfl
    rw [octets_inj hs, octets_inj hp, be32_inj (List.reverse_injective hl), le16_inj ht,
      octets_inj h]

theorem hash_inputs_distinct.witness :
    ∃ a b : HashInput, a.Valid ∧ b.Valid ∧ a.bytes = b.bytes :=
  ⟨.chain default 0#u32 0#u8 0#u8 default, .chain default 0#u32 0#u8 0#u8 default,
    trivial, trivial, rfl⟩

end SolanaWinternitz
