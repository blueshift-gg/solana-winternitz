import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz Spec.Keccak solana_winternitz

/-! Correspondence lemmas for `solana_winternitz`: each extracted function against its spec. -/

namespace SolanaWinternitz

/-! ## Keccak-256 returns 32 bytes -/

theorem build_length (f : Nat → Nat → UInt64) : (build f).length = 25 := by simp [build]

theorem keccakF_length (a : List UInt64) (h : a.length = 25) : (keccakF a).length = 25 := by
  unfold keccakF
  generalize List.range 24 = l
  induction l generalizing a with
  | nil => simpa
  | cons r l ih => exact ih _ (by simp [round, iota, build_length])

theorem absorb_length (n : Nat) (m : List UInt8) (a : List UInt64) (h : a.length = 25) :
    (absorb n m a).length = 25 := by
  induction n generalizing m a with
  | zero => simpa [absorb]
  | succ n ih => exact ih _ _ (by simp [absorbBlock, keccakF_length])

theorem keccak256_length (m : List UInt8) : (keccak256 m).length = 32 := by
  simp [keccak256, bytesOfLane, absorb_length]

/-! ## The hash model -/

/-- A `U8` list as octets (the list form of `Spec.Bridge.octets`). -/
def oct (l : List U8) : List UInt8 := l.map fun b => UInt8.ofBitVec b.bv

theorem ofBitVec_inj {a b : U8} (h : UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv) : a = b := by
  have : a.bv = b.bv := congrArg UInt8.toBitVec h
  cases a; cases b; simp_all

theorem oct_inj {l m : List U8} (h : oct l = oct m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [oct]
  | cons a l ih =>
    cases m with
    | nil => simp [oct] at h
    | cons b m =>
      simp only [oct, List.map_cons, List.cons.injEq] at h
      rw [ih (by simpa [oct] using h.2), ofBitVec_inj h.1]

@[simp] theorem oct_nil : oct [] = [] := rfl
@[simp] theorem oct_cons (a : U8) (l : List U8) : oct (a :: l) = UInt8.ofNat a.val :: oct l := by
  simp only [oct, List.map_cons, List.cons.injEq, and_true]
  apply UInt8.toNat_inj.1; simp
@[simp] theorem oct_length (l : List U8) : (oct l).length = l.length := by simp [oct]
@[simp] theorem oct_append (l m : List U8) : oct (l ++ m) = oct l ++ oct m := by simp [oct]
theorem oct_take (n : Nat) (l : List U8) : oct (l.take n) = (oct l).take n := by simp [oct, List.map_take]
theorem oct_drop (n : Nat) (l : List U8) : oct (l.drop n) = (oct l).drop n := by simp [oct, List.map_drop]
theorem octets_eq {N : Usize} (a : Array U8 N) : octets a = oct a.val := rfl

@[step]
theorem hashv_spec (data : Slice (Slice U8)) :
    hash.hashv data ⦃ a => oct a.val = keccak256 (data.val.flatMap fun s => oct s.val) ⦄ := by
  unfold hash.hashv
  simp only [keccak256_length, List.length_map]
  simp [oct, Array.from_val, List.map_map, Function.comp_def]

theorem toLEBytes32 (b : BitVec 32) : b.toLEBytes =
    [b.setWidth 8, (b >>> 8).setWidth 8, (b >>> 16).setWidth 8, (b >>> 24).setWidth 8] := by
  have e (w : Nat) (hw : 0 < w) (c : BitVec w) :
      c.toLEBytes = c.setWidth 8 :: ((c >>> 8).setWidth (w - 8)).toLEBytes := by
    rw [BitVec.toLEBytes]; simp [hw]
  have z (c : BitVec 0) : c.toLEBytes = [] := by rw [BitVec.toLEBytes]; simp
  rw [e 32 (by omega), e 24 (by omega), e 16 (by omega), e 8 (by omega), z]
  simp only [List.cons.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem le32_spec (x : U32) : oct (x.bv.toLEBytes.map UScalar.mk) = le32 x.val := by
  have hx : x.val = x.bv.toNat := rfl
  rw [toLEBytes32]
  simp only [oct, le32, be32, hx, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega

theorem be32_spec (x : U32) : oct (x.bv.toBEBytes.map UScalar.mk) = be32 x.val := by
  have := le32_spec x
  simp only [BitVec.toBEBytes, oct, le32, List.map_reverse] at *
  rw [this, List.reverse_reverse]

theorem setSlice_eq {α} (s : List α) (i : Nat) (s' : List α) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  have : min s'.length (s.length - i) = s'.length := by omega
  simp [List.setSlice!, this]

@[step]
theorem tree_tweak_spec (level : U8) (index : U32) :
    primitives.tree_tweak level index
      ⦃ a => oct a.val = [1, UInt8.ofNat level.val] ++ be32 index.val ⦄ := by
  unfold primitives.tree_tweak
  step*
  have ha : oct a.val = be32 index.val := by rw [a_post]; exact be32_spec index
  have hl : a.val.length = 4 := by simp
  simp only [s_post2, s2_post, s1_post]
  rw [setSlice_eq _ _ _ (by simp [hl])]
  simp [hl, ha, primitives.ROLE_TREE]

@[step]
theorem node_spec (p : Array U8 18#usize) (level : U8) (index : U32)
    (left right : Array U8 23#usize) (hlevel : level.val ≠ 0) :
    primitives.node p level index left right
      ⦃ n => oct n.val = node (oct p.val) level.val index.val (oct left.val) (oct right.val) ⦄ := by
  unfold primitives.node
  step*
  · simp [primitives.ELEMENT_LEN]
  · cases r <;> simp_all [primitives.ELEMENT_LEN]
  · rename_i hr
    subst r_post
    simp only at hr
    rw [hr.1, s5_post]
    simp only [node, trunc, treeInput, elementLen, primitives.ELEMENT_LEN, List.slice]
    simp [oct_take, a1_post, s4_post, s_post, s1_post, s2_post, s3_post, a_post]

theorem flatMap_val_length {N : Usize} (l : List (Array U8 N)) :
    (l.flatMap Array.val).length = l.length * N.val := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.add_mul, Nat.add_comm]

@[step]
theorem as_flattened_spec {N : Usize} (s : Slice (Array U8 N))
    (h : s.val.length * N.val ≤ Usize.max) :
    core.slice.SliceArray.as_flattened s ⦃ r => r.val = s.val.flatMap Array.val ⦄ := by
  unfold core.slice.SliceArray.as_flattened
  simp [h]

theorem oct_flatMap {N : Usize} (l : List (Array U8 N)) :
    oct (l.flatMap Array.val) = (l.map fun e => oct e.val).flatten := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

@[step]
theorem leaf_hash_spec (p : Slice U8) (leaf : U32) (ends : Array (Array U8 23#usize) 36#usize) :
    primitives.leaf_hash p leaf ends
      ⦃ n => oct n.val = leafHash (oct p.val) leaf.val (ends.val.map fun e => oct e.val) ⦄ := by
  unfold primitives.leaf_hash
  step*
  · simp [primitives.ELEMENT_LEN]
  · cases r <;> simp_all [primitives.ELEMENT_LEN]
  · rename_i hr
    subst r_post
    simp only at hr
    rw [hr.1, s4_post]
    simp only [leafHash, trunc, treeInput, elementLen, primitives.ELEMENT_LEN, List.slice]
    simp [oct_take, a1_post, s3_post, s_post, s1_post, s2_post, a_post, oct_flatMap]

/-! ## Chains -/

@[simp] theorem tweak_eq : primitives.Chain.TWEAK = 18#usize := by
  simp [primitives.Chain.TWEAK, PARAMETER_LEN]
@[simp] theorem element_len_eq : primitives.ELEMENT_LEN = 23#usize := by
  simp [primitives.ELEMENT_LEN]
@[step] theorem index_spec : primitives.Chain.INDEX ⦃ i => i.val = 23 ⦄ := by
  unfold primitives.Chain.INDEX; simp only [tweak_eq]; step*
@[step] theorem position_spec : primitives.Chain.POSITION ⦃ i => i.val = 24 ⦄ := by
  unfold primitives.Chain.POSITION; simp only [tweak_eq]; step*
@[step] theorem value_spec : primitives.Chain.VALUE ⦃ i => i.val = 25 ⦄ := by
  unfold primitives.Chain.VALUE; simp only [tweak_eq, primitives.CHAIN_TWEAK_LENGTH]; step*

/-- The fixed head of the chain buffer: `P ‖ 0x00 ‖ leaf`, 23 bytes. -/
def chainHead (p : List UInt8) (leaf : Nat) : List UInt8 := p ++ [0] ++ be32 leaf

@[step]
theorem chain_new_spec (p : Slice U8) (leaf : U32) (hp : p.val.length = 18) :
    primitives.Chain.new p leaf
      ⦃ c => (oct c.val).take 23 = chainHead (oct p.val) leaf.val ⦄ := by
  unfold primitives.Chain.new
  simp only [tweak_eq]
  step*
  have ha : oct a.val = be32 leaf.val := by rw [a_post]; exact be32_spec leaf
  have hl : a.val.length = 4 := by simp
  have hpl : (oct p.val).length = 18 := by simp [hp]
  simp only [s2_post2, s4_post, s3_post, buf2_post, s_post2, s1_post, i_post, Array.set_val_eq,
    Array.to_slice]
  rw [setSlice_eq _ _ _ (by simp [hl]), setSlice_eq _ _ _ (by simp [hp])]
  simp [oct_take, oct_drop, hl, hp, ha, chainHead, primitives.ROLE_CHAIN, List.take_append, hpl]
  rw [List.take_of_length_le (l := oct p.val) (by omega),
    List.take_of_length_le (l := oct p.val) (by omega),
    List.take_of_length_le (l := be32 leaf.val) (by simp [be32])]
  simp [be32]

@[step]
theorem walk_loop_spec (p : List UInt8) (leaf i : Nat) (hh : (chainHead p leaf).length = 23)
    (v : Usize) (hv : v.val = 25) (start stop : U8) (hft : start.val ≤ stop.val)
    (a : Array U8 48#usize) (ha : (oct a.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i]) :
    primitives.Chain.walk_loop v { start := start, «end» := stop } a
      ⦃ a' => (oct a'.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i] ∧
        (oct a'.val).drop 25 =
          walk p leaf i start.val (stop.val - start.val) ((oct a.val).drop 25) ⦄ := by
  unfold primitives.Chain.walk_loop
  apply loop.spec_decr_nat (measure := fun (it, _) => stop.val - it.start.val)
    (inv := fun (it, b) => it.end = stop ∧ start.val ≤ it.start.val ∧ it.start.val ≤ stop.val ∧
      (oct b.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i] ∧
      walk p leaf i it.start.val (stop.val - it.start.val) ((oct b.val).drop 25) =
        walk p leaf i start.val (stop.val - start.val) ((oct a.val).drop 25))
  · rintro ⟨it, b⟩ ⟨he, hs, hle, hb, hw⟩
    unfold primitives.Chain.walk_loop.body
    step*
    · have hn : ¬ it.start.val < it.end.val := by
        intro h; simp [h] at o_post; simp_all
      have e : stop.val - it.start.val = 0 := by rw [he] at hn; omega
      rw [e] at hw
      exact ⟨hb, by simpa [walk] using hw⟩
    · rename_i ho
      subst ho
      split_ifs at o_post with hlt <;> simp at o_post
      obtain ⟨rfl, _⟩ := o_post
      scalar_tac
    · simp
    · simp [s2_post1, s3_post1, hv]
    · have ho : o = some k := by assumption
      split_ifs at o_post with hlt
      swap
      · simp [ho] at o_post
      obtain ⟨hk, hst⟩ := o_post
      have hk' : k = it.start := by simpa [ho] using hk
      have hB : (oct b.val).length = 48 := by simp
      have hlen : (oct b.val).take 24 ++ UInt8.ofNat i1.val :: (oct b.val).drop 25 =
          chainInput p leaf i (it.start.val + 1) ((oct b.val).drop 25) := by
        rw [hb, i1_post, hk']; simp [chainInput, chainHead]
      have ha1 : oct a1.val = chainInput p leaf i (it.start.val + 1) ((oct b.val).drop 25) := by
        rw [← hlen, a1_post]
        simp only [Array.set_val_eq, i2_post, oct, List.set_eq_take_append_cons_drop]
        simp [List.map_take, List.map_drop]
        apply UInt8.toNat_inj.1; simp
      have hs3 : oct s3.val = trunc (oct a1.val) := by
        rw [s3_post]
        simp [List.slice, oct_take, h_post, s1_post, s_post, trunc, elementLen]
      have hl3 : s3.val.length = 23 := by simpa using s3_post1
      have hnew : oct (index_mut_back s4).val =
          (oct a1.val).take 25 ++ trunc (oct a1.val) := by
        rw [s2_post2, s4_post, setSlice_eq _ _ _ (by simp [hv, hl3]), ← hs3]
        simp [hv, hl3, oct_take]
      have hl1 : (oct a1.val).length = 48 := by simp
      refine ⟨by rw [o_post1, he], by omega, by rw [he] at hlt; omega, ?_, ?_, by rw [he] at hlt; omega⟩
      · rw [hnew, List.take_append_of_le_length (by simp), List.take_take, ha1, ← hlen]
        simp [hb, List.take_append, hh]
      · rw [hnew, List.drop_append_of_le_length (by simp)]
        have e : stop.val - it.start.val = (stop.val - iter1.start.val) + 1 := by
          rw [he] at hlt; omega
        rw [e] at hw
        simp only [walk] at hw
        rw [← hw, hst, ha1]
        simp
  · exact ⟨rfl, le_rfl, hft, ha, rfl⟩

@[step]
theorem walk_spec (p : List UInt8) (leaf : Nat) (hh : (chainHead p leaf).length = 23)
    (c : primitives.Chain) (hc : (oct c.val).take 23 = chainHead p leaf)
    (i start stop : U8) (hft : start.val ≤ stop.val) (x : Array U8 23#usize) :
    primitives.Chain.walk c i start stop x
      ⦃ r c' => oct r.val = walk p leaf i.val start.val (stop.val - start.val) (oct x.val) ∧
        (oct c'.val).take 23 = chainHead p leaf ⦄ := by
  unfold primitives.Chain.walk
  have L := walk_loop_spec p leaf i.val hh
  have hset (a : primitives.Chain) (i2 : Usize) (h2 : i2.val = 25) (i1 : Usize) (h1 : i1.val = 23)
      (ha : a = c.set i1 i) (y : Array U8 48#usize)
      (hy : y.val = a.val.setSlice! i2.val x.to_slice.val) :
      (oct y.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i.val] ∧
        (oct y.val).drop 25 = oct x.val := by
    have hc48 : (oct c.val).length = 48 := by simp
    have hA : oct a.val = (oct c.val).take 23 ++ UInt8.ofNat i.val :: (oct c.val).drop 24 := by
      rw [ha]
      simp only [Array.set_val_eq, h1, oct, List.set_eq_take_append_cons_drop]
      simp [List.map_take, List.map_drop]
      apply UInt8.toNat_inj.1; simp
    have hY : oct y.val = (oct a.val).take 25 ++ oct x.val := by
      rw [hy, setSlice_eq _ _ _ (by simp [h2])]
      simp [h2, oct_take]
    have hal : (oct a.val).length = 48 := by simp
    rw [hY]
    refine ⟨?_, by rw [List.drop_append_of_le_length (by simp [hal])]; simp [hal]⟩
    rw [List.take_append_of_le_length (by simp [hal]), List.take_take, hA, hc]
    simp [List.take_append, hh]
  step*
  all_goals
    have hy : (index_mut_back s2).val = a.val.setSlice! i2.val x.to_slice.val := by
      rw [s_post2, s2_post, s1_post]
    have H := hset a i2 (by assumption) i1 (by assumption) (by assumption) _ hy
  · have : s3.val.length = 23 := by simp_all
    cases r
    · exact ⟨_, rfl⟩
    · simp_all
  · rename_i hr
    subst r_post
    simp only at hr
    refine ⟨?_, ?_⟩
    · rw [hr.1, s3_post]
      simp_all [oct_drop]
    · have := congrArg (List.take 23) a2_post
      simpa [List.take_take, List.take_append, hh] using this

end SolanaWinternitz
