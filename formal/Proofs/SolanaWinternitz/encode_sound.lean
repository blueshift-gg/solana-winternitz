import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Spec.Vectors
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

theorem encode_sound (salt p : List UInt8) (leaf : Nat) (m : List UInt8) (x : List Nat)
    (hx : encode salt p leaf m = some x) :
    x.length = 36 ∧ x.sum = 388 ∧ ∀ d ∈ x, d ≤ 15 := by
  simp only [encode] at hx
  split at hx
  · next hs =>
    cases hx
    refine ⟨by simp [digits, chains], hs, ?_⟩
    intro d hd
    simp only [digits, List.mem_map] at hd
    obtain ⟨i, -, rfl⟩ := hd
    omega
  · cases hx

theorem encode_sound.witness :
    ∃ (salt p : List UInt8) (leaf : Nat) (m : List UInt8) (x : List Nat),
      encode salt p leaf m = some x :=
  ⟨Spec.Vectors.validSignature.take 25, Spec.Vectors.publicKey.drop 23, 0,
    Spec.Vectors.validMessage,
    [15, 8, 7, 13, 1, 12, 12, 12, 12, 15, 11, 15, 13, 15, 13, 13, 15, 14, 11, 7, 10, 11, 3,
      5, 7, 11, 13, 13, 13, 15, 3, 12, 4, 10, 12, 12], by decide +kernel⟩

end SolanaWinternitz
