import Proofs.SolanaWinternitz.Lemmas

open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz solana_winternitz

/-! The winternitz verifier, over the shared leaf and node lemmas (not copied into solana-xmss). -/

namespace SolanaWinternitz

@[step]
theorem parameter_spec {S Self Cw : Type} (h : hash.Hash S)
    (inst : encoding.Encoding Self Cw) (pk : generic.VerifyingKey S Self) :
    generic.VerifyingKey.parameter h inst pk ⦃ a => a.val = pk.1.val.drop 32 ⦄ := by
  unfold generic.VerifyingKey.parameter
  obtain ⟨k, u⟩ := pk
  simp only [element_len_eq]
  step*

theorem verify_spec {S Self Cw : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) {inst : encoding.Encoding Self Cw} {E : Encoding}
    (hE : EncodingModels inst E) (hchains : E.chains ≤ 67) (pk : generic.VerifyingKey S Self)
    (m : Array U8 32#usize) (s : Slice U8) :
    generic.VerifyingKey.verify h inst pk m s
      ⦃ r => r = if s.val.length ≠ E.saltLen + 32 * E.chains then
          core.result.Result.Err Error.InvalidLength
        else if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
        else core.result.Result.Err Error.InvalidSignature ⦄ := by
  obtain ⟨sl, hsl, hslv⟩ := hE.saltLen
  obtain ⟨n, hn, hnv⟩ := hE.signatureLen
  have SN : inst.SIGNATURE_LEN ⦃ y => y = n ⦄ := by rw [hn]; exact (WP.spec_ok _).2 rfl
  have SS : inst.SALT_LEN ⦃ y => y = sl ⦄ := by rw [hsl]; exact (WP.spec_ok _).2 rfl
  have LF := leaf_spec hH hE hchains
  unfold generic.VerifyingKey.verify
  simp only [element_len_eq]
  by_cases hl : s.val.length = E.saltLen + 32 * E.chains
  swap
  · step*
  step*
  all_goals
    have hleaf : Option.map (fun a => bytes a.val) o =
        Spec.Winternitz.leaf H E ((bytes pk.1.val).drop 32) 0 ((bytes s.val).take E.saltLen)
          ((bytes s.val).drop E.saltLen) (bytes m.val) := by
      rw [o_post, a_post, salt_post2, salt_post3, i2_post, hslv]; simp [bytes_take, bytes_drop]
    rename_i ho
    subst ho
  · simp [verify, elementLen, octets_eq, ← hleaf, hl]
  · obtain ⟨k, u⟩ := pk
    simp only [array_eq_slice]
    step*
    · have hv : bytes leaf.val = (bytes k.val).take 32 := by
        have : leaf.val = s.val := by simpa using (by assumption : decide (leaf.val = s.val) = true)
        rw [this, s_post]; simp [List.slice, bytes_take]
      simp [verify, elementLen, octets_eq, ← hleaf, hv, hl]
    · have hv : bytes leaf.val ≠ (bytes k.val).take 32 := by
        intro he
        have : leaf.val = s.val := by
          apply bytes_inj; rw [he, s_post]; simp [List.slice, bytes_take]
        simp_all
      simp only at hleaf
      simp [verify, elementLen, octets_eq, ← hleaf, hv, hl]

theorem verify_correct_of_chains_le {S Self Cw : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw)
    (E : Encoding) (hE : EncodingModels inst E) (hchains : E.chains ≤ 67)
    (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (s : Slice U8) :
    generic.VerifyingKey.verify h inst pk m s = Result.ok
      (if s.val.length ≠ E.saltLen + 32 * E.chains then
        core.result.Result.Err Error.InvalidLength
       else if verify H E (octets pk.1) (octets m) (bytes s.val) then core.result.Result.Ok ()
       else core.result.Result.Err Error.InvalidSignature) := by
  obtain ⟨r, hr, hp⟩ := spec_ok_exists (verify_spec hH hE hchains pk m s)
  rw [hr, hp]

theorem complete_of_chains_le {S Self Cw : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw)
    (E : Encoding) (hE : EncodingModels inst E) (hchains : E.chains ≤ 67) (hcw : Codewords E)
    (pk : generic.VerifyingKey S Self) (m : Array U8 32#usize) (s : Slice U8)
    (hsalt : E.saltLen ≤ s.val.length) (starts : List (List UInt8))
    (hstarts : starts.length = E.chains ∧ ∀ x ∈ starts, x.length = 32)
    (hpk : (octets pk.1).take 32 = publicLeaf H E ((octets pk.1).drop 32) 0 starts)
    (hsig : sign H E ((octets pk.1).drop 32) 0 starts ((bytes s.val).take E.saltLen) (octets m) =
      some ((bytes s.val).drop E.saltLen)) :
    generic.VerifyingKey.verify h inst pk m s = Result.ok (core.result.Result.Ok ()) := by
  have hlen : s.val.length = E.saltLen + 32 * E.chains := by
    have := sign_length H hH.length E _ 0 starts hstarts _ _ _ hsig
    simp only [List.length_drop, bytes_length] at this
    omega
  rw [verify_correct_of_chains_le h H hH inst E hE hchains pk m s]
  have hl := leaf_sign H hH.length E hcw _ 0 starts hstarts _ _ _ (by simp [octets_eq]) hsig
  simp [verify, elementLen, hl, hpk, hlen]

end SolanaWinternitz
