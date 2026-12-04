import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Proofs.SolanaWinternitz.Lemmas
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz Spec.Keccak solana_winternitz

/-! `VerifyingKey::verify` against its spec (the entry point solana-xmss does not call). -/

namespace SolanaWinternitz

@[step]
theorem split_first_chunk_spec (N : Usize) (s : Slice U8) (h : N.val ≤ s.val.length) :
    core.slice.Slice.split_first_chunk N s
      ⦃ o => ∃ a r, o = some (a, r) ∧ a.val = s.val.take N.val ∧ r.val = s.val.drop N.val ⦄ := by
  unfold core.slice.Slice.split_first_chunk
  have : (s.val.take N.val).length = N.val := by simp [h]
  simp [this]

@[step]
theorem parameter_spec (pk : VerifyingKey) :
    VerifyingKey.parameter pk ⦃ a => a.val = pk.val.drop 23 ⦄ := by
  unfold VerifyingKey.parameter
  simp only [element_len_eq]
  step*

theorem verify_spec (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) :
    VerifyingKey.verify pk m sig
      ⦃ r => r = if verify (oct pk.val) (oct m.val) (oct sig.val) then core.result.Result.Ok ()
        else core.result.Result.Err Error.InvalidSignature ⦄ := by
  unfold VerifyingKey.verify
  simp only [element_len_eq]
  step*
  · have : elements.val = s.val.drop 25 := by simp_all
    simp [this, s_post]
  have h1 : salt.val = sig.val.take 25 ∧ a1.val = sig.val.drop 25 := by
    have e1 : salt.val = s.val.take 25 := by simp_all
    have e2 : elements.val = s.val.drop 25 := by simp_all
    have e3 : a1.val = elements.val := by simp_all
    rw [e1, e3, e2, s_post]; simp
  have hleaf : Option.map (fun a => oct a.val) o1 =
      Spec.Winternitz.leaf ((oct pk.val).drop 23) 0 ((oct sig.val).take 25)
        ((oct sig.val).drop 25) (oct m.val) := by
    rw [o1_post, a_post, h1.1, h1.2]; simp [oct_take, oct_drop]
  cases o1 with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    step*
    simp [verify, elementLen, saltLen, ← hleaf]
  | some v =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, array_eq_slice]
    step*
    · have hv : oct v.val = (oct pk.val).take 23 := by
        have : v.val = s1.val := by simp_all
        rw [this, s1_post]; simp [List.slice, oct_take]
      simp [verify, elementLen, saltLen, ← hleaf, hv]
    · have hv : oct v.val ≠ (oct pk.val).take 23 := by
        intro h
        have : v.val = s1.val := by
          apply oct_inj; rw [h, s1_post]; simp [List.slice, oct_take]
        simp_all
      simp [verify, elementLen, saltLen, ← hleaf, hv]

end SolanaWinternitz
