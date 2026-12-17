import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

private theorem mod_two_pow_le (n w : Nat) : n % 2 ^ w ≤ 2 ^ w - 1 := by
  have := Nat.mod_lt n (Nat.two_pow_pos w); omega

private theorem checksum_codewords (w len₂ : Nat) : Codewords (checksum w len₂) := by
  intro H p leaf salt m x _ hx
  simp only [checksum, Option.some.injEq] at hx
  subst hx
  refine ⟨by simp [checksum], fun d hd => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_range] at hd
  rcases hd with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
  · exact mod_two_pow_le _ _
  · exact mod_two_pow_le _ _

theorem codewords :
    (∀ T, Codewords (targetSum T)) ∧ Codewords checksum4 ∧ Codewords checksum8 ∧
    (∀ T H p leaf salt m x, (targetSum T).encode H p leaf salt m = some x → x.sum = T) := by
  refine ⟨fun T H p leaf salt m x _ hx => ?_, checksum_codewords 4 3, checksum_codewords 8 2,
    fun T H p leaf salt m x hx => ?_⟩
  · simp only [targetSum] at hx
    split at hx
    · cases hx
      refine ⟨by simp [targetSum], fun d hd => ?_⟩
      simp only [List.mem_map, List.mem_range] at hd
      obtain ⟨i, _, rfl⟩ := hd
      exact mod_two_pow_le _ 4
    · cases hx
  · simp only [targetSum] at hx
    split at hx
    · cases hx; assumption
    · cases hx

end SolanaWinternitz
