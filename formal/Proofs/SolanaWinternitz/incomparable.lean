import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

/-- The spec's `List.sum` (core's `Zero`) is Mathlib's. -/
private theorem sum_inst (l : List Nat) : @List.sum Nat instAddNat Zero.ofOfNat0 l = l.sum := rfl

/-- A list nowhere above another of the same length sums to at most as much, and to the
same only when they are equal. -/
private theorem le_sum : ∀ (x y : List Nat), x.length = y.length →
    (∀ i < x.length, y.getD i 0 ≤ x.getD i 0) → y.sum ≤ x.sum ∧ (y.sum = x.sum → x = y)
  | [], [], _, _ => by simp
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | c :: x, d :: y, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have h0 : d ≤ c := by simpa using h 0 (by simp)
    have ht := le_sum x y hl fun i hi => by simpa using h (i + 1) (by simpa using hi)
    simp only [List.sum_cons]
    refine ⟨by omega, fun he => ?_⟩
    have hxy : x = y := ht.2 (by omega)
    subst hxy
    congr 1; omega

private theorem exists_lt (x y : List Nat) (hl : x.length = y.length) (hs : x.sum = y.sum)
    (hne : x ≠ y) : ∃ i, i < x.length ∧ x.getD i 0 < y.getD i 0 := by
  by_contra h
  push Not at h
  exact hne ((le_sum x y hl h).2 hs.symm)

private theorem targetSum_shape {T : Nat} {H : List UInt8 → List UInt8} {p : List UInt8}
    {leaf : Nat} {salt m : List UInt8} {x : List Nat}
    (hx : (targetSum T).encode H p leaf salt m = some x) : x.length = 36 ∧ x.sum = T := by
  simp only [targetSum] at hx
  split at hx
  · next hs => cases hx; exact ⟨by simp, by rw [← sum_inst]; exact hs⟩
  · cases hx

private theorem targetSum_incomparable (T : Nat) : Incomparable (targetSum T) := by
  intro H p leaf salt m p' leaf' salt' m' x y _ _ hx hy hne
  obtain ⟨hxl, hxs⟩ := targetSum_shape hx
  obtain ⟨hyl, hys⟩ := targetSum_shape hy
  have h1 := exists_lt x y (by omega) (by omega) hne
  have h2 := exists_lt y x (by omega) (by omega) (Ne.symm hne)
  rw [hxl] at h1
  rw [hyl] at h2
  exact ⟨h1, h2⟩

private theorem sub_sum (k : Nat) : ∀ l : List Nat, (∀ d ∈ l, d ≤ k) →
    (l.map (k - ·)).sum + l.sum = k * l.length
  | [], _ => by simp
  | d :: l, h => by
    have := sub_sum k l (fun e he => h e (by simp [he]))
    have hd := h d (by simp)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

private theorem digits_le (w : Nat) (m : List UInt8) :
    ∀ d ∈ (List.range (256 / w)).map (digit w m), d ≤ 2 ^ w - 1 := by
  intro d hd
  simp only [List.mem_map, List.mem_range] at hd
  obtain ⟨i, _, rfl⟩ := hd
  have := Nat.mod_lt ((m.getD (i / (8 / w)) 0).toNat / 2 ^ (w * (i % (8 / w))))
    (Nat.two_pow_pos w)
  simp only [digit]
  omega

/-- One direction of incomparability for classical Winternitz, given that the checksum
fits its digits and that base-`2^w` digits pointwise below give a number below. -/
private theorem checksum_one_side (w L : Nat)
    (hbound : 256 / w * (2 ^ w - 1) < 2 ^ (w * L))
    (hdig : ∀ c c', c < 2 ^ (w * L) →
      (∀ j < L, c / 2 ^ (w * j) % 2 ^ w ≤ c' / 2 ^ (w * j) % 2 ^ w) → c ≤ c')
    (m m' : List UInt8) :
    let x := (List.range (256 / w)).map (digit w m)
    let y := (List.range (256 / w)).map (digit w m')
    let cx := (x.map (2 ^ w - 1 - ·)).sum
    let cy := (y.map (2 ^ w - 1 - ·)).sum
    x ++ (List.range L).map (fun j => cx / 2 ^ (w * j) % 2 ^ w) ≠
        y ++ (List.range L).map (fun j => cy / 2 ^ (w * j) % 2 ^ w) →
      ∃ i, i < 256 / w + L ∧
        (x ++ (List.range L).map (fun j => cx / 2 ^ (w * j) % 2 ^ w)).getD i 0 <
          (y ++ (List.range L).map (fun j => cy / 2 ^ (w * j) % 2 ^ w)).getD i 0 := by
  intro x y cx cy hne
  have hxk := digits_le w m
  have hyk := digits_le w m'
  have hxl : x.length = 256 / w := by simp [x]
  have hyl : y.length = 256 / w := by simp [y]
  have sx := sub_sum _ x hxk
  have sy := sub_sum _ y hyk
  clear_value x y
  by_contra hc
  push Not at hc
  have hmsg : ∀ i < x.length, y.getD i 0 ≤ x.getD i 0 := fun i hi => by
    have := hc i (by omega)
    rwa [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)] at this
  obtain ⟨hle, heq⟩ := le_sum x y (by omega) hmsg
  by_cases he : y.sum = x.sum
  · obtain rfl := heq he
    exact hne rfl
  · have hcd : ∀ j < L, cy / 2 ^ (w * j) % 2 ^ w ≤ cx / 2 ^ (w * j) % 2 ^ w := fun j hj => by
      have := hc (256 / w + j) (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
        at this
      simpa [hxl, hyl, List.getD_eq_getElem?_getD, hj] using this
    rw [hyl] at sy
    rw [hxl] at sx
    rw [Nat.mul_comm] at hbound
    have := hdig cy cx (by simp only [cy]; omega) hcd
    simp only [cx, cy] at this
    omega

private theorem checksum_incomparable (w L : Nat)
    (hbound : 256 / w * (2 ^ w - 1) < 2 ^ (w * L))
    (hdig : ∀ c c', c < 2 ^ (w * L) →
      (∀ j < L, c / 2 ^ (w * j) % 2 ^ w ≤ c' / 2 ^ (w * j) % 2 ^ w) → c ≤ c') :
    Incomparable (checksum w L) := by
  intro H p leaf salt m p' leaf' salt' m' x y _ _ hx hy hne
  simp only [checksum, Option.some.injEq] at hx hy
  subst hx hy
  exact ⟨checksum_one_side w L hbound hdig m m' hne,
    checksum_one_side w L hbound hdig m' m (Ne.symm hne)⟩

theorem incomparable :
    (∀ T, Incomparable (targetSum T)) ∧ Incomparable checksum4 ∧ Incomparable checksum8 := by
  refine ⟨targetSum_incomparable, checksum_incomparable 4 3 (by norm_num) ?_,
    checksum_incomparable 8 2 (by norm_num) ?_⟩
  · intro c c' hc h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num)
    norm_num at hc h0 h1 h2
    omega
  · intro c c' hc h
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    norm_num at hc h0 h1
    omega

end SolanaWinternitz
