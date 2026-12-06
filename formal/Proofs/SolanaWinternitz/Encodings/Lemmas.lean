import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz.Encodings

theorem spec_ok_exists {α} {m : Result α} {p : α → Prop} (h : m ⦃ x => p x ⦄) :
    ∃ a, m = ok a ∧ p a := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).1 h⟩
  | vis i k => simp at h
  | div => simp at h

theorem hashv_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8} (hH : Models h H)
    (data : Slice (Slice U8)) : h.hashv data ⦃ a => octets a = H (concat data) ⦄ := by
  obtain ⟨a, ha, he⟩ := hH.hashv data
  simp [ha, he]

theorem digit_le4 (d : List UInt8) (i : Nat) : digit 4 d i ≤ 15 := by
  unfold digit; omega

theorem sum_range_le (g : Nat → Nat) (k n : Nat) (hg : ∀ i, g i ≤ k) :
    ((List.range n).map g).sum ≤ k * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := hg n
    simp [Nat.mul_succ]; omega

theorem ext_two (l : List U8) (A B : List Nat) (hlen : l.length = A.length + B.length)
    (hA : ∀ j < A.length, (l[j]?).map (·.val) = A[j]?)
    (hB : ∀ j < B.length, (l[A.length + j]?).map (·.val) = B[j]?) :
    l.map (·.val) = A ++ B := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases h1 : j < A.length
  · rw [hA j h1, List.getElem?_append_left h1]
  · by_cases h2 : j < A.length + B.length
    · have := hB (j - A.length) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      rw [this, List.getElem?_append_right (by omega)]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]; rfl

theorem sig_as_mut (N : Usize) (sig : generic.Signature N) : ∃ s back,
    generic.Signature.Insts.CoreConvertAsMutSliceU8.as_mut sig = ok (s, back) ∧
      s.val.length = N.val := by
  simp [generic.Signature.Insts.CoreConvertAsMutSliceU8.as_mut, Array.to_slice_mut, lift]

theorem mul_ok (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ n, x * y = ok n ∧ n.val = x.val * y.val :=
  spec_ok_exists (Usize.mul_spec h)

theorem add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ n, x + y = ok n ∧ n.val = x.val + y.val :=
  spec_ok_exists (Usize.add_spec h)

abbrev TSLoop := encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.encode_loop

theorem ts_loop_spec (digest : Array U8 32#usize) (start : Usize) (hs : start.val ≤ 36)
    (x : Array U8 36#usize) (sum : U16)
    (hx : ∀ j < start.val, (x.val[j]?).map (·.val) = some (digit 4 (octets digest) j))
    (hsum : sum.val = ((List.range start.val).map (digit 4 (octets digest))).sum) :
    TSLoop { start := start, «end» := 36#usize } digest x sum
      ⦃ x' sum' => (∀ j < 36, (x'.val[j]?).map (·.val) = some (digit 4 (octets digest) j)) ∧
        sum'.val = ((List.range 36).map (digit 4 (octets digest))).sum ⦄ := by
  unfold TSLoop encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.encode_loop
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 36 - it.start.val)
    (inv := fun (it, x, sum) => it.end = 36#usize ∧ it.start.val ≤ 36 ∧
      (∀ j < it.start.val, (x.val[j]?).map (·.val) = some (digit 4 (octets digest) j)) ∧
      sum.val = ((List.range it.start.val).map (digit 4 (octets digest))).sum)
  · rintro ⟨it, x, sum⟩ ⟨hend, hle, hx, hsum⟩
    unfold encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.encode_loop.body
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 36 := by rw [hend] at hlt; scalar_tac
      simp only
      step*
      have hD : (octets digest).getD (it.start.val / 2) 0 = UInt8.ofNat i2.val := by
        rw [i2_post]
        have hlt2 : it.start.val / 2 < digest.val.length := by simp; omega
        simp [octets, bytes, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt2, i1_post]
        apply UInt8.toNat_inj.1; simp
      have hd : i6.val = digit 4 (octets digest) it.start.val := by
        have h3 : it.start.val % 2 = 0 ∨ it.start.val % 2 = 1 := by omega
        have hi2 : i2.val < 256 := by scalar_tac
        rw [i6_post, UScalar.val_and, i5_post, i4_post, i3_post, digit, hD]
        rcases h3 with h3 | h3 <;> simp [h3, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hi2] <;>
          exact Nat.and_two_pow_sub_one_eq_mod _ 4
      have hi7 : i7 = i6 := by rw [i7_post, x1_post]; simp
      have hle15 := digit_le4 (octets digest) it.start.val
      have hsl := sum_range_le _ 15 it.start.val (digit_le4 (octets digest))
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
      · rw [sum1_post, hst, List.range_succ, List.map_append, List.sum_append, hsum, hi7]
        simp [hd]
    · obtain ⟨rfl, hst⟩ := o_post
      simp only
      have h36 : it.start.val = 36 := by rw [hend] at hlt; scalar_tac
      step*
  · exact ⟨rfl, hs, hx, hsum⟩

theorem toLEBytes32 (b : BitVec 32) : b.toLEBytes =
    [b.setWidth 8, (b >>> 8).setWidth 8, (b >>> 16).setWidth 8, (b >>> 24).setWidth 8] := by
  have e (w : Nat) (hw : 0 < w) (c : BitVec w) :
      c.toLEBytes = c.setWidth 8 :: ((c >>> 8).setWidth (w - 8)).toLEBytes := by
    rw [BitVec.toLEBytes]; simp [hw]
  have z (c : BitVec 0) : c.toLEBytes = [] := by rw [BitVec.toLEBytes]; simp
  rw [e 32 (by omega), e 24 (by omega), e 16 (by omega), e 8 (by omega), z]
  simp only [List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq
  all_goals simp [Nat.shiftRight_eq_div_pow]
  all_goals omega

theorem toLEBytes16 (b : BitVec 16) : b.toLEBytes = [b.setWidth 8, (b >>> 8).setWidth 8] := by
  have e (w : Nat) (hw : 0 < w) (c : BitVec w) :
      c.toLEBytes = c.setWidth 8 :: ((c >>> 8).setWidth (w - 8)).toLEBytes := by
    rw [BitVec.toLEBytes]; simp [hw]
  have z (c : BitVec 0) : c.toLEBytes = [] := by rw [BitVec.toLEBytes]; simp
  rw [e 16 (by omega), e 8 (by omega), z]
  simp only [List.cons.injEq, and_true, true_and]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]

theorem le32_spec (x : U32) : bytes (x.bv.toLEBytes.map UScalar.mk) = le32 x.val := by
  have hx : x.val = x.bv.toNat := rfl
  rw [toLEBytes32]
  simp only [bytes, le32, be32, hx, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega

theorem le16_spec (x : U16) : bytes (x.bv.toLEBytes.map UScalar.mk) = le16 x.val := by
  have hx : x.val = x.bv.toNat := rfl
  rw [toLEBytes16]
  simp only [bytes, le16, hx, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> apply UInt8.toNat_inj.1
  · simp
  · simp; omega

theorem setSlice_eq {α} (s : List α) (i : Nat) (s' : List α) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  have : min s'.length (s.length - i) = s'.length := by omega
  simp [List.setSlice!, this]


theorem ts_encode_spec (T : U16) (hT : T.val ≤ 540) {S : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H)
    (p : Array U8 18#usize) (leaf : U32) (salt : Slice U8) (m : Array U8 32#usize) :
    encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.encode T h p leaf salt m ⦃ o => o.map (fun x => x.val.map (·.val)) =
      (targetSum T.val).encode H (octets p) leaf.val (bytes salt.val) (octets m) ⦄ := by
  unfold encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.encode
  have HV := hashv_spec hH
  have L := ts_loop_spec
  simp only [core.bool.Bool.then_some]
  step*
  · simp
  have hX : x1.val.map (·.val) = (List.range 36).map (digit 4 (octets digest)) := by
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 36
    · rw [List.getElem?_map, x1_post j hj]; simp [hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have hl : a.val.length = 4 := by simp
  have hl1 : a1.val.length = 2 := by simp
  have hTw : bytes (index_mut_back1 s5).val = [2] ++ le32 leaf.val ++ le16 T.val := by
    rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post]
    rw [setSlice_eq _ _ _ (by simp), setSlice_eq _ _ _ (by simp)]
    simp [bytes, primitives.ROLE_MESSAGE]
    rw [← le32_spec, ← le16_spec, ← a_post, ← a1_post]; rfl
  have hD : octets digest = H (messageInput (bytes salt.val) (octets p) leaf.val T.val (octets m)) := by
    rw [digest_post, s9_post]
    simp [concat, s6_post, s7_post, s8_post, messageInput, hTw, octets]
  simp only [targetSum, ← hD]
  by_cases hs : sum = T
  · have : ((List.range 36).map (digit 4 (octets digest))).sum = T.val := by rw [← x1_post1, hs]
    simp [hs, this, hX]
  · have : ((List.range 36).map (digit 4 (octets digest))).sum ≠ T.val := by
      intro h; apply hs; apply UScalar.eq_of_val_eq; rw [x1_post1, h]
    simp [hs, this]

theorem c4_loop0_spec (msg : Array U8 32#usize) (start : Usize) (hs : start.val ≤ 64)
    (x : Array U8 67#usize) (sum : U16)
    (hx : ∀ j < start.val, (x.val[j]?).map (·.val) = some (digit 4 (octets msg) j))
    (hsum : sum.val = ((List.range start.val).map (fun i => 15 - digit 4 (octets msg) i)).sum) :
    encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode_loop0
      { start := start, «end» := 64#usize } msg x sum
      ⦃ x' sum' => (∀ j < 64, (x'.val[j]?).map (·.val) = some (digit 4 (octets msg) j)) ∧
        sum'.val = ((List.range 64).map (fun i => 15 - digit 4 (octets msg) i)).sum ⦄ := by
  unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode_loop0
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 64 - it.start.val)
    (inv := fun (it, x, sum) => it.end = 64#usize ∧ it.start.val ≤ 64 ∧
      (∀ j < it.start.val, (x.val[j]?).map (·.val) = some (digit 4 (octets msg) j)) ∧
      sum.val = ((List.range it.start.val).map (fun i => 15 - digit 4 (octets msg) i)).sum)
  · rintro ⟨it, x, sum⟩ ⟨hend, hle, hx, hsum⟩
    unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode_loop0.body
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
    encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode_loop1
      { start := start, «end» := 3#usize } x c
      ⦃ x' => (∀ j < 64, (x'.val[j]?).map (·.val) = some (digit 4 d j)) ∧
        (∀ j < 3, (x'.val[64 + j]?).map (·.val) = some (c.val / 2 ^ (4 * j) % 2 ^ 4)) ⦄ := by
  unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode_loop1
  apply loop.spec_decr_nat (measure := fun (it, _) => 3 - it.start.val)
    (inv := fun (it, x) => it.end = 3#usize ∧ it.start.val ≤ 3 ∧
      (∀ j < 64, (x.val[j]?).map (·.val) = some (digit 4 d j)) ∧
      (∀ j < it.start.val, (x.val[64 + j]?).map (·.val) = some (c.val / 2 ^ (4 * j) % 2 ^ 4)))
  · rintro ⟨it, x⟩ ⟨hend, hle, hx, hy⟩
    unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode_loop1.body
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
    encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode h p leaf salt m
      ⦃ o => o.map (fun x => x.val.map (·.val)) =
      checksum4.encode H (octets p) leaf.val (bytes salt.val) (octets m) ⦄ := by
  unfold encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.encode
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
    encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.encode_loop
      { start := start, «end» := 32#usize } msg x sum
      ⦃ x' sum' => (∀ j < 32, (x'.val[j]?).map (·.val) = some (digit 8 (octets msg) j)) ∧
        sum'.val = ((List.range 32).map (fun i => 255 - digit 8 (octets msg) i)).sum ⦄ := by
  unfold encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.encode_loop
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 32 - it.start.val)
    (inv := fun (it, x, sum) => it.end = 32#usize ∧ it.start.val ≤ 32 ∧
      (∀ j < it.start.val, (x.val[j]?).map (·.val) = some (digit 8 (octets msg) j)) ∧
      sum.val = ((List.range it.start.val).map (fun i => 255 - digit 8 (octets msg) i)).sum)
  · rintro ⟨it, x, sum⟩ ⟨hend, hle, hx, hsum⟩
    unfold encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.encode_loop.body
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
    encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.encode h p leaf salt m
      ⦃ o => o.map (fun x => x.val.map (·.val)) =
      checksum8.encode H (octets p) leaf.val (bytes salt.val) (octets m) ⦄ := by
  unfold encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.encode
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

theorem models_of {N : Usize} {Self Sig Err : Type} (inst : encoding.Encoding Self (Array U8 N) Sig Err)
    (E : Spec.Winternitz.Encoding)
    (hc : ∃ c, inst.CHAINS = Result.ok c ∧ c.val = E.chains) (hle : E.chains ≤ 256)
    (ht : ∃ t, inst.TOP = Result.ok t ∧ t.val = E.top)
    (hs : ∃ s, inst.SALT_LEN = Result.ok s ∧ s.val = E.saltLen)
    (he : ∃ n, inst.ELEMENTS_LEN = Result.ok n ∧ n.val = 32 * E.chains)
    (hg : ∃ n, inst.SIGNATURE_LEN = Result.ok n ∧ n.val = E.saltLen + 32 * E.chains)
    (hsig : ∀ sig, ∃ s back,
      inst.coreconvertAsMutSelf_SignatureSliceU8Inst.as_mut sig = Result.ok (s, back) ∧
        s.val.length = E.saltLen + 32 * E.chains)
    (hinst : inst.coreconvertAsRefSelf_CodewordSliceU8Inst = Array.Insts.CoreConvertAsRefSlice U8 N)
    (hN : N.val = E.chains)
    (henc : ∀ {S : Type} (h : hash.Hash S) (H : List UInt8 → List UInt8), Models h H →
      ∀ (p : Array U8 18#usize) (leaf : U32) (salt : Slice U8) (m : Array U8 32#usize),
        inst.encode h p leaf salt m ⦃ o => o.map (fun x => x.val.map (·.val)) =
          E.encode H (octets p) leaf.val (bytes salt.val) (octets m) ⦄) :
    EncodingModels inst E := by
  refine ⟨hc, hle, ht, hs, he, hg, hsig, ?_⟩
  intro S h H hH p leaf salt m _
  obtain ⟨o, ho, hp⟩ := spec_ok_exists (henc h H hH p leaf salt m)
  refine ⟨o, ho, ?_⟩
  cases o with
  | none => exact hp.symm
  | some c =>
    refine ⟨_, by rw [hinst]; rfl, ?_, by rw [← hp]; simp⟩
    simp [hN]

theorem models_targetSum (T : U16) (hT : T.val ≤ 540) : EncodingModels (TargetSum T) (targetSum T.val) := by
  apply models_of (TargetSum T) (targetSum T.val) _ (by simp [targetSum]) _ _ _ _ _ rfl rfl
    (fun h H hH p leaf salt m => ts_encode_spec T hT h H hH p leaf salt m)
  · simp [encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.CHAINS, targetSum]
  · simp [encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.TOP, targetSum]
  · have e : encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.SALT_LEN T = 25#usize := by unfold encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.SALT_LEN; with_unfolding_all rfl
    simp [e, targetSum]
  · simp [encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.CHAINS, primitives.ELEMENT_LEN, targetSum]
    exact mul_ok _ _ (by scalar_tac)
  · have e : encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.SALT_LEN T = 25#usize := by unfold encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.SALT_LEN; with_unfolding_all rfl
    simp [encoding.TargetSum.Insts.Solana_winternitzEncodingEncodingArrayU836Signature1177Error.CHAINS, e, primitives.ELEMENT_LEN, targetSum]
    obtain ⟨n, hn, hv⟩ := mul_ok 36#usize 32#usize (by scalar_tac)
    obtain ⟨k, hk, hkv⟩ := add_ok 25#usize n (by scalar_tac)
    exact ⟨k, by rw [hn]; simpa using hk, by simp at hv hkv; omega⟩
  · intro sig; simpa [targetSum] using sig_as_mut _ sig

theorem models_checksum4 : EncodingModels Checksum4 checksum4 := by
  apply models_of Checksum4 checksum4 _ (by simp [checksum4, Spec.Winternitz.checksum]) _ _ _ _ _ rfl rfl
    (fun h H _ p leaf salt m => c4_encode_spec h H p leaf salt m)
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.CHAINS, checksum4, Spec.Winternitz.checksum]
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.TOP, checksum4, Spec.Winternitz.checksum]
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.SALT_LEN, checksum4, Spec.Winternitz.checksum]
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.CHAINS, primitives.ELEMENT_LEN, checksum4, Spec.Winternitz.checksum]
    exact mul_ok _ _ (by scalar_tac)
  · simp [encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.CHAINS, encoding.Checksum4.Insts.Solana_winternitzEncodingEncodingArrayU867Signature2144Error.SALT_LEN, primitives.ELEMENT_LEN, checksum4, Spec.Winternitz.checksum]
    obtain ⟨n, hn, hv⟩ := mul_ok 67#usize 32#usize (by scalar_tac)
    obtain ⟨k, hk, hkv⟩ := add_ok 0#usize n (by scalar_tac)
    exact ⟨k, by rw [hn]; simpa using hk, by simp at hv hkv; omega⟩
  · intro sig; simpa [checksum4, Spec.Winternitz.checksum] using sig_as_mut _ sig

theorem models_checksum8 : EncodingModels Checksum8 checksum8 := by
  apply models_of Checksum8 checksum8 _ (by simp [checksum8, Spec.Winternitz.checksum]) _ _ _ _ _ rfl rfl
    (fun h H _ p leaf salt m => c8_encode_spec h H p leaf salt m)
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.CHAINS, checksum8, Spec.Winternitz.checksum]
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.TOP, checksum8, Spec.Winternitz.checksum]
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.SALT_LEN, checksum8, Spec.Winternitz.checksum]
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.CHAINS, primitives.ELEMENT_LEN, checksum8, Spec.Winternitz.checksum]
    exact mul_ok _ _ (by scalar_tac)
  · simp [encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.CHAINS, encoding.Checksum8.Insts.Solana_winternitzEncodingEncodingArrayU834Signature1088Error.SALT_LEN, primitives.ELEMENT_LEN, checksum8, Spec.Winternitz.checksum]
    obtain ⟨n, hn, hv⟩ := mul_ok 34#usize 32#usize (by scalar_tac)
    obtain ⟨k, hk, hkv⟩ := add_ok 0#usize n (by scalar_tac)
    exact ⟨k, by rw [hn]; simpa using hk, by simp at hv hkv; omega⟩
  · intro sig; simpa [checksum8, Spec.Winternitz.checksum] using sig_as_mut _ sig

end SolanaWinternitz.Encodings
