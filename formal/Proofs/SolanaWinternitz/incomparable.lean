import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Spec.Vectors
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

private theorem encode_shape {salt p : List UInt8} {leaf : Nat} {m : List UInt8} {x : List Nat}
    (hx : encode salt p leaf m = some x) : x.length = 36 ∧ x.sum = 388 := by
  simp only [encode] at hx
  split at hx
  · next hs => cases hx; exact ⟨by simp [digits, chains], hs⟩
  · cases hx

/-- A list nowhere below another of the same length sums to at least as much, and to the
same only when they are equal. -/
private theorem sum_le_of_not_lt : ∀ (x y : List Nat), x.length = y.length →
    (¬ ∃ i, i < x.length ∧ x.getD i 0 < y.getD i 0) → y.sum ≤ x.sum ∧ (y.sum = x.sum → x = y)
  | [], [], _, _ => by simp
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | c :: x, d :: y, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have h0 : d ≤ c := Nat.le_of_not_lt fun hlt => h ⟨0, by simp, by simpa using hlt⟩
    have ht := sum_le_of_not_lt x y hl fun ⟨i, hi, hlt⟩ =>
      h ⟨i + 1, by simpa using hi, by simpa using hlt⟩
    simp only [List.sum_cons]
    refine ⟨by omega, fun he => ?_⟩
    have hxy : x = y := ht.2 (by omega)
    subst hxy
    congr 1; omega

/-- Two different lists of equal length and equal sum: some entry of the first is below
the other's. -/
private theorem exists_lt (x y : List Nat) (hl : x.length = y.length) (hs : x.sum = y.sum)
    (hne : x ≠ y) : ∃ i, i < x.length ∧ x.getD i 0 < y.getD i 0 :=
  Classical.byContradiction fun h => hne ((sum_le_of_not_lt x y hl h).2 hs.symm)

theorem incomparable (salt p : List UInt8) (leaf : Nat) (m : List UInt8)
    (salt' p' : List UInt8) (leaf' : Nat) (m' : List UInt8) (x y : List Nat)
    (hx : encode salt p leaf m = some x) (hy : encode salt' p' leaf' m' = some y) (hne : x ≠ y) :
    (∃ i, i < 36 ∧ x.getD i 0 < y.getD i 0) ∧ (∃ i, i < 36 ∧ y.getD i 0 < x.getD i 0) := by
  obtain ⟨hxl, hxs⟩ := encode_shape hx
  obtain ⟨hyl, hys⟩ := encode_shape hy
  have h1 := exists_lt x y (by omega) (by omega) hne
  have h2 := exists_lt y x (by omega) (by omega) (Ne.symm hne)
  rw [hxl] at h1
  rw [hyl] at h2
  exact ⟨h1, h2⟩

theorem incomparable.witness :
    ∃ (salt p : List UInt8) (leaf : Nat) (m : List UInt8)
      (salt' p' : List UInt8) (leaf' : Nat) (m' : List UInt8) (x y : List Nat),
      encode salt p leaf m = some x ∧ encode salt' p' leaf' m' = some y ∧ x ≠ y :=
  ⟨Spec.Vectors.validSignature.take 25, Spec.Vectors.publicKey.drop 23, 0,
    Spec.Vectors.validMessage,
    [0xff, 0xb6, 0, 0] ++ List.replicate 21 0, Spec.Vectors.publicKey.drop 23, 0x01020304,
    Spec.Vectors.validMessage,
    [15, 8, 7, 13, 1, 12, 12, 12, 12, 15, 11, 15, 13, 15, 13, 13, 15, 14, 11, 7, 10, 11, 3,
      5, 7, 11, 13, 13, 13, 15, 3, 12, 4, 10, 12, 12],
    [12, 7, 10, 11, 5, 14, 8, 8, 13, 6, 13, 15, 14, 12, 12, 14, 14, 13, 11, 10, 15, 9, 15,
      13, 13, 11, 5, 15, 8, 14, 7, 0, 8, 15, 7, 11],
    by decide +kernel, by decide +kernel, by decide⟩

end SolanaWinternitz
