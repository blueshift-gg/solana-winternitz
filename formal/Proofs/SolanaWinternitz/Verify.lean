import Proofs.SolanaWinternitz.Lemmas

open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz solana_winternitz

/-! The winternitz verifier, over the shared leaf and node lemmas (not copied into solana-xmss). -/

namespace SolanaWinternitz

@[step]
theorem parameter_spec {S Self Cw Sig Err : Type} (h : hash.Hash S)
    (inst : encoding.Encoding Self Cw Sig Err) (pk : generic.VerifyingKey S Self) :
    generic.VerifyingKey.parameter h inst pk ⦃ a => a.val = pk.1.val.drop 32 ⦄ := by
  unfold generic.VerifyingKey.parameter
  obtain ⟨k, u⟩ := pk
  simp only [element_len_eq]
  step*

theorem verify_spec {S Self Cw Sig Err : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) {inst : encoding.Encoding Self Cw Sig Err} {E : Encoding}
    (hE : EncodingModels inst E) (hchains : E.chains ≤ 256) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (sig : Sig) (s : Slice U8) (back : Slice U8 → Sig)
    (hs : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = ok (s, back)) :
    generic.VerifyingKey.verify h inst pk m sig
      ⦃ r => r = if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
        else core.result.Result.Err Error.InvalidSignature ⦄ := by
  obtain ⟨sl, hsl, hslv⟩ := hE.saltLen
  have hsigl : s.val.length = E.saltLen + 32 * E.chains := by
    obtain ⟨s', b', h1, h2⟩ := hE.signature sig
    rw [hs] at h1; simp at h1; obtain ⟨rfl, rfl⟩ := h1; exact h2
  have SM : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig ⦃ y => y = (s, back) ⦄ := by
    rw [hs]; exact (WP.spec_ok _).2 rfl
  have SS : inst.SALT_LEN ⦃ y => y = sl ⦄ := by rw [hsl]; exact (WP.spec_ok _).2 rfl
  have LF := leaf_spec hH hE hchains
  unfold generic.VerifyingKey.verify
  simp only [element_len_eq]
  step*
  have hleaf : Option.map (fun a => bytes a.val) o =
      Spec.Winternitz.leaf H E ((bytes pk.1.val).drop 32) 0 ((bytes s.val).take E.saltLen)
        ((bytes s.val).drop E.saltLen) (bytes m.val) := by
    rw [o_post, a_post, salt_post2, salt_post3, i_post, hslv]; simp [bytes_take, bytes_drop]
  subst s_post
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    step*
    simp [verify, elementLen, octets_eq, ← hleaf]
  | some v =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, array_eq_slice]
    obtain ⟨k, u⟩ := pk
    step*
    · have hv : bytes v.val = (bytes k.val).take 32 := by
        have : v.val = s1.val := by simpa using (by assumption : decide (v.val = s1.val) = true)
        rw [this, s1_post]; simp [List.slice, bytes_take]
      simp [verify, elementLen, octets_eq, ← hleaf, hv]
    · have hv : bytes v.val ≠ (bytes k.val).take 32 := by
        intro he
        have : v.val = s1.val := by
          apply bytes_inj; rw [he, s1_post]; simp [List.slice, bytes_take]
        simp_all
      simp only at hleaf
      simp [verify, elementLen, octets_eq, ← hleaf, hv]


theorem verify_correct_of_chains_le {S Self Cw Sig Err : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err)
    (E : Encoding) (hE : EncodingModels inst E) (hchains : E.chains ≤ 256)
    (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (sig : Sig) (s : Slice U8)
    (back : Slice U8 → Sig)
    (hs : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back)) :
    generic.VerifyingKey.verify h inst pk m sig = Result.ok
      (if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := by
  obtain ⟨r, hr, hp⟩ := spec_ok_exists (verify_spec hH hE hchains pk m sig s back hs)
  rw [hr, hp]

theorem complete_of_chains_le {S Self Cw Sig Err : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw Sig Err)
    (E : Encoding) (hE : EncodingModels inst E) (hchains : E.chains ≤ 256) (hcw : Codewords E)
    (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (sig : Sig) (s : Slice U8)
    (back : Slice U8 → Sig)
    (hs : inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back))
    (starts : List (List UInt8))
    (hstarts : starts.length = E.chains ∧ ∀ x ∈ starts, x.length = 32)
    (hpk : (octets pk.1).take 32 = publicLeaf H E ((octets pk.1).drop 32) 0 starts)
    (hsig : sign H E ((octets pk.1).drop 32) 0 starts ((bytes s.val).take E.saltLen) (octets m) =
      some ((bytes s.val).drop E.saltLen)) :
    generic.VerifyingKey.verify h inst pk m sig = Result.ok (core.result.Result.Ok ()) := by
  rw [verify_correct_of_chains_le h H hH inst E hE hchains pk m sig s back hs]
  have hl := leaf_sign H hH.length E hcw _ 0 starts hstarts _ _ _ (by simp [octets_eq]) hsig
  simp [verify, elementLen, hl, hpk]

end SolanaWinternitz
