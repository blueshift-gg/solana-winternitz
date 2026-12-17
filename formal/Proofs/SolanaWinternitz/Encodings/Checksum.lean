import Proofs.SolanaWinternitz.Encodings.Lemmas
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz solana_winternitz

/-! The classical encodings, `Checksum<4>` and `Checksum<8>`, against their spec encodings.
Not copied into solana-xmss, whose extraction reaches only `TargetSum`. -/

namespace SolanaWinternitz.Encodings

theorem c4_loop0_spec (msg : Array U8 32#usize) (start : Usize) (hs : start.val ≤ 64)
    (x : Array U8 67#usize) (sum : U16)
    (hx : ∀ j < start.val, (x.val[j]?).map (·.val) = some (digit 4 (octets msg) j))
    (hsum : sum.val = ((List.range start.val).map (fun i => 15 - digit 4 (octets msg) i)).sum) :
    encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode_loop0
      { start := start, «end» := 64#usize } msg x sum
      ⦃ x' sum' => (∀ j < 64, (x'.val[j]?).map (·.val) = some (digit 4 (octets msg) j)) ∧
        sum'.val = ((List.range 64).map (fun i => 15 - digit 4 (octets msg) i)).sum ⦄ := by
  unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode_loop0
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 64 - it.start.val)
    (inv := fun (it, x, sum) => it.end = 64#usize ∧ it.start.val ≤ 64 ∧
      (∀ j < it.start.val, (x.val[j]?).map (·.val) = some (digit 4 (octets msg) j)) ∧
      sum.val = ((List.range it.start.val).map (fun i => 15 - digit 4 (octets msg) i)).sum)
  · rintro ⟨it, x, sum⟩ ⟨hend, hle, hx, hsum⟩
    unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode_loop0.body
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 64 := by rw [hend] at hlt; scalar_tac
      simp only
      step*
      · have : i7 = i6 := by rw [i7_post, x1_post]; simp
        rw [this, i6_post, UScalar.val_and]; exact Nat.and_le_right
      have hD : (octets msg).getD (it.start.val / 2) 0 = UInt8.ofNat i2.val := by
        rw [i2_post]
        have hlt2 : it.start.val / 2 < msg.val.length := by simp; omega
        simp [octets, bytes, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt2, i1_post]
        apply UInt8.toNat_inj.1; simp
      have hd : i6.val = digit 4 (octets msg) it.start.val := by
        have h3 : it.start.val % 2 = 0 ∨ it.start.val % 2 = 1 := by omega
        have hi2 : i2.val < 256 := by scalar_tac
        rw [i6_post, UScalar.val_and, i5_post, i4_post, i3_post, digit, hD]
        rcases h3 with h3 | h3 <;> simp [h3, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hi2] <;>
          exact Nat.and_two_pow_sub_one_eq_mod _ 4
      have hi7 : i7 = i6 := by rw [i7_post, x1_post]; simp
      have hle15 := digit_le4 (octets msg) it.start.val
      have hsl := sum_range_le (fun i => 15 - digit 4 (octets msg) i) 15 it.start.val
        (fun _ => by omega)
      simp only [lift]
      step*
      refine ⟨by rw [o_post1, hend], by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [x1_post]
        by_cases hjs : j = it.start.val
        · subst hjs
          simp [Array.set_val_eq, List.getElem?_set_self (by simp; omega : it.start.val < x.val.length), hd]
        · simp only [Array.set_val_eq]
          rw [List.getElem?_set_ne (by omega)]
          exact hx j (by omega)
      · rw [checksum1_post, hst, List.range_succ, List.map_append, List.sum_append, hsum]
        simp [i8_post, hi7, hd]
    · obtain ⟨rfl, hst⟩ := o_post
      simp only
      have h64 : it.start.val = 64 := by rw [hend] at hlt; scalar_tac
      step*
  · exact ⟨rfl, hs, hx, hsum⟩

theorem c4_loop1_spec (c : U16) (d : List UInt8) (start : Usize) (hs : start.val ≤ 3)
    (x : Array U8 67#usize)
    (hx : ∀ j < 64, (x.val[j]?).map (·.val) = some (digit 4 d j))
    (hy : ∀ j < start.val, (x.val[64 + j]?).map (·.val) = some (c.val / 2 ^ (4 * j) % 2 ^ 4)) :
    encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode_loop1
      { start := start, «end» := 3#usize } x c
      ⦃ x' => (∀ j < 64, (x'.val[j]?).map (·.val) = some (digit 4 d j)) ∧
        (∀ j < 3, (x'.val[64 + j]?).map (·.val) = some (c.val / 2 ^ (4 * j) % 2 ^ 4)) ⦄ := by
  unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode_loop1
  apply loop.spec_decr_nat (measure := fun (it, _) => 3 - it.start.val)
    (inv := fun (it, x) => it.end = 3#usize ∧ it.start.val ≤ 3 ∧
      (∀ j < 64, (x.val[j]?).map (·.val) = some (digit 4 d j)) ∧
      (∀ j < it.start.val, (x.val[64 + j]?).map (·.val) = some (c.val / 2 ^ (4 * j) % 2 ^ 4)))
  · rintro ⟨it, x⟩ ⟨hend, hle, hx, hy⟩
    unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode_loop1.body
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 3 := by rw [hend] at hlt; scalar_tac
      simp only
      step*
      have hv : i5.val = c.val / 2 ^ (4 * it.start.val) % 2 ^ 4 := by
        rw [i5_post, UScalar.val_and, i3_post, UScalar.cast_val_eq, i2_post, i1_post,
          Nat.shiftRight_eq_div_pow]
        have h15 : (15#u8).val = 2 ^ 4 - 1 := rfl
        simp only [UScalarTy.U8_numBits_eq]
        rw [h15, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]
      refine ⟨by rw [o_post1, hend], by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [a_post, Array.set_val_eq, List.getElem?_set_ne (by omega)]
        exact hx j hj
      · intro j hj
        rw [a_post, Array.set_val_eq]
        by_cases hjs : j = it.start.val
        · subst hjs
          rw [i4_post, List.getElem?_set_self (by simp; omega)]
          simp [hv]
        · rw [List.getElem?_set_ne (by omega)]
          exact hy j (by omega)
    · obtain ⟨rfl, hst⟩ := o_post
      simp only
      have h3 : it.start.val = 3 := by rw [hend] at hlt; scalar_tac
      step*
      exact ⟨hx, fun j hj => hy j (by omega)⟩
  · exact ⟨rfl, hs, hx, hy⟩

theorem c4_encode_spec {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (p : Array U8 18#usize) (leaf : U32) (salt : Slice U8) (m : Array U8 32#usize) :
    encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode h p leaf salt m
      ⦃ o => o.map (fun x => x.val.map (·.val)) =
      checksum4.encode H (octets p) leaf.val (bytes salt.val) (octets m) ⦄ := by
  unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.encode
  have L0 := c4_loop0_spec m
  have L1 := c4_loop1_spec
  step*
  case hsum => simp
  simp only [checksum4, Spec.Winternitz.checksum, Option.map_some, Option.some.injEq,
    show (256 / 4 : Nat) = 64 from rfl]
  apply ext_two
  case hlen => simp
  case hA =>
    intro j hj
    simp at hj
    rw [x2_post j hj]; simp [hj]
  case hB =>
    intro j hj
    simp at hj
    simp only [List.length_map, List.length_range]
    rw [x2_post1 j hj]
    simp [hj, x1_post1, List.map_map, Function.comp_def]

theorem digit8 (d : List UInt8) (i : Nat) : digit 8 d i = (d.getD i 0).toNat := by
  unfold digit
  simp only [show 8 / 8 = 1 from rfl, Nat.div_one, Nat.mod_one, Nat.mul_zero, pow_zero]
  exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)

theorem c8_loop_spec (msg : Array U8 32#usize) (start : Usize) (hs : start.val ≤ 32)
    (x : Array U8 34#usize) (sum : U16)
    (hx : ∀ j < start.val, (x.val[j]?).map (·.val) = some (digit 8 (octets msg) j))
    (hsum : sum.val = ((List.range start.val).map (fun i => 255 - digit 8 (octets msg) i)).sum) :
    encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.encode_loop
      { start := start, «end» := 32#usize } msg x sum
      ⦃ x' sum' => (∀ j < 32, (x'.val[j]?).map (·.val) = some (digit 8 (octets msg) j)) ∧
        sum'.val = ((List.range 32).map (fun i => 255 - digit 8 (octets msg) i)).sum ⦄ := by
  unfold encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.encode_loop
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 32 - it.start.val)
    (inv := fun (it, x, sum) => it.end = 32#usize ∧ it.start.val ≤ 32 ∧
      (∀ j < it.start.val, (x.val[j]?).map (·.val) = some (digit 8 (octets msg) j)) ∧
      sum.val = ((List.range it.start.val).map (fun i => 255 - digit 8 (octets msg) i)).sum)
  · rintro ⟨it, x, sum⟩ ⟨hend, hle, hx, hsum⟩
    unfold encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.encode_loop.body
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 32 := by rw [hend] at hlt; scalar_tac
      simp only
      step*
      have hd : i1.val = digit 8 (octets msg) it.start.val := by
        rw [digit8, i1_post]
        have hlt2 : it.start.val < msg.val.length := by simp; omega
        simp [octets, bytes, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt2]
      have hi2 : i2 = i1 := by rw [i2_post, x1_post]; simp
      have hsl := sum_range_le (fun i => 255 - digit 8 (octets msg) i) 255 it.start.val
        (fun _ => by omega)
      simp only [lift]
      step*
      refine ⟨by rw [o_post1, hend], by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [x1_post]
        by_cases hjs : j = it.start.val
        · subst hjs
          simp [Array.set_val_eq, List.getElem?_set_self (by simp; omega : it.start.val < x.val.length), hd]
        · simp only [Array.set_val_eq]
          rw [List.getElem?_set_ne (by omega)]
          exact hx j (by omega)
      · rw [checksum1_post, hst, List.range_succ, List.map_append, List.sum_append, hsum]
        simp [i3_post, hi2, hd]
    · obtain ⟨rfl, hst⟩ := o_post
      simp only
      have h32 : it.start.val = 32 := by rw [hend] at hlt; scalar_tac
      step*
  · exact ⟨rfl, hs, hx, hsum⟩

theorem c8_encode_spec {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8)
    (p : Array U8 18#usize) (leaf : U32) (salt : Slice U8) (m : Array U8 32#usize) :
    encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.encode h p leaf salt m
      ⦃ o => o.map (fun x => x.val.map (·.val)) =
      checksum8.encode H (octets p) leaf.val (bytes salt.val) (octets m) ⦄ := by
  unfold encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.encode
  have L0 := c8_loop_spec m
  step*
  case hsum => simp
  have hl : (index_mut_back s3).val = x1.val.take 32 ++ a1.val ++ x1.val.drop 34 := by
    rw [s1_post2, s3_post, s2_post, setSlice_eq _ _ _ (by simp)]
    simp
  have ha : a1.val.map (·.val) = [checksum.val % 256, checksum.val / 256 % 256] := by
    rw [a1_post, toLEBytes16]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_⟩
    · show (BitVec.setWidth 8 checksum.bv).toNat = checksum.bv.toNat % 256
      rw [BitVec.toNat_setWidth]
    · show (BitVec.setWidth 8 (checksum.bv >>> 8)).toNat = checksum.bv.toNat / 256 % 256
      rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [checksum8, Spec.Winternitz.checksum, Option.map_some, Option.some.injEq,
    show (256 / 8 : Nat) = 32 from rfl]
  apply ext_two
  case hlen => simp
  case hA =>
    intro j hj
    simp at hj
    rw [hl, List.append_assoc, List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt hj, x1_post j hj]
    simp [hj]
  case hB =>
    intro j hj
    simp at hj
    simp only [List.length_map, List.length_range]
    rw [hl, List.append_assoc, List.getElem?_append_right (by simp),
      List.getElem?_append_left (by simp; omega)]
    have e : 32 + j - (List.take 32 x1.val).length = j := by simp
    rw [e, ← List.getElem?_map, ha]
    have hcs : (List.map (fun x => 2 ^ 8 - 1 - x) (List.map (digit 8 (octets m)) (List.range 32))).sum
        = checksum.val := by
      rw [x1_post1, List.map_map]; rfl
    simp only [hcs]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp

theorem models_checksum4 : EncodingModels encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867 checksum4 := by
  apply models_of encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867 checksum4 _ (by simp [checksum4, Spec.Winternitz.checksum]) _ _
    (by simp [checksum4, Spec.Winternitz.checksum]) _ _ rfl rfl
    (fun h H _ p leaf salt m => c4_encode_spec h H p leaf salt m)
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.CHAINS, checksum4, Spec.Winternitz.checksum]
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.TOP, checksum4, Spec.Winternitz.checksum]
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.SALT_LEN, checksum4, Spec.Winternitz.checksum]
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.CHAINS, primitives.ELEMENT_LEN, checksum4, Spec.Winternitz.checksum]
    exact mul_ok _ _ (by scalar_tac)
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.CHAINS, encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867.SALT_LEN, primitives.ELEMENT_LEN, checksum4, Spec.Winternitz.checksum]
    obtain ⟨n, hn, hv⟩ := mul_ok 67#usize 32#usize (by scalar_tac)
    obtain ⟨k, hk, hkv⟩ := add_ok 0#usize n (by scalar_tac)
    exact ⟨k, by rw [hn]; simpa using hk, by simp at hv hkv; omega⟩

theorem models_checksum8 : EncodingModels encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834 checksum8 := by
  apply models_of encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834 checksum8 _ (by simp [checksum8, Spec.Winternitz.checksum]) _ _
    (by simp [checksum8, Spec.Winternitz.checksum]) _ _ rfl rfl
    (fun h H _ p leaf salt m => c8_encode_spec h H p leaf salt m)
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.CHAINS, checksum8, Spec.Winternitz.checksum]
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.TOP, checksum8, Spec.Winternitz.checksum]
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.SALT_LEN, checksum8, Spec.Winternitz.checksum]
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.CHAINS, primitives.ELEMENT_LEN, checksum8, Spec.Winternitz.checksum]
    exact mul_ok _ _ (by scalar_tac)
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.CHAINS, encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834.SALT_LEN, primitives.ELEMENT_LEN, checksum8, Spec.Winternitz.checksum]
    obtain ⟨n, hn, hv⟩ := mul_ok 34#usize 32#usize (by scalar_tac)
    obtain ⟨k, hk, hkv⟩ := add_ok 0#usize n (by scalar_tac)
    exact ⟨k, by rw [hn]; simpa using hk, by simp at hv hkv; omega⟩

end SolanaWinternitz.Encodings
