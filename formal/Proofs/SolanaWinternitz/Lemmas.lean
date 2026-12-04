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
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp [Nat.shiftRight_eq_div_pow] <;> omega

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

@[step]
theorem try_from_shared_spec {T : Type} (N : Usize) (s : Slice T) (h : s.val.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s ⦃ r => ∃ a, r = .Ok a ∧ a.val = s.val ⦄ := by
  have hl : s.len = N := UScalar.eq_of_val_eq (by simpa using h)
  simp [core.array.TryFromSharedArraySlice.try_from, hl]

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

/-- The chain end the verifier computes for chain `j`. -/
def endOf (p : List UInt8) (leaf : Nat) (x : List Nat) (elements : List UInt8) (j : Nat) :
    List UInt8 :=
  walk p leaf j (x.getD j 0) (top - x.getD j 0) (element elements j)

@[step]
theorem ends_loop_spec (p : List UInt8) (leaf : Nat) (hh : (chainHead p leaf).length = 23)
    (x : Array U8 36#usize) (hx : ∀ d ∈ x.val, d.val ≤ 15) (elements : Array U8 828#usize)
    (start : Usize) (hs : start.val ≤ 36)
    (c : primitives.Chain) (hc : (oct c.val).take 23 = chainHead p leaf)
    (e : Array (Array U8 23#usize) 36#usize)
    (he : ∀ j < start.val, (e.val[j]?).map (fun a => oct a.val) =
      some (endOf p leaf (x.val.map (·.val)) (oct elements.val) j)) :
    primitives.Chain.ends_loop { start := start, «end» := 36#usize } c x elements e
      ⦃ e' c' => (∀ j < 36, (e'.val[j]?).map (fun a => oct a.val) =
          some (endOf p leaf (x.val.map (·.val)) (oct elements.val) j)) ∧
        (oct c'.val).take 23 = chainHead p leaf ⦄ := by
  unfold primitives.Chain.ends_loop
  have W := walk_spec p leaf hh
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 36 - it.start.val)
    (inv := fun (it, c, e) => it.end = 36#usize ∧ it.start.val ≤ 36 ∧
      (oct c.val).take 23 = chainHead p leaf ∧
      ∀ j < it.start.val, (e.val[j]?).map (fun a => oct a.val) =
        some (endOf p leaf (x.val.map (·.val)) (oct elements.val) j))
  · rintro ⟨it, c, e⟩ ⟨hend, hle, hc, he⟩
    unfold primitives.Chain.ends_loop.body
    simp only [element_len_eq]
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 36 := by rw [hend] at hlt; scalar_tac
      have hel : elements.val.length = 828 := by simp
      have hx' : (x.val[it.start.val]'(by simp; omega)).val ≤ 15 := hx _ (List.getElem_mem _)
      simp only [primitives.POSITIONS]
      step*
      · simp only [s_post1, Array.to_slice, Slice.length]; simp [hel]; scalar_tac
      have hev : element.val = s1.val := by simp_all
      have hel' : oct element.val = Spec.Winternitz.element (oct elements.val) it.start.val := by
        rw [hev, s1_post, s_post, i1_post]
        simp [Spec.Winternitz.element, elementLen, List.slice, oct_take, oct_drop, Nat.mul_comm]
      have hi2 : i2.val = it.start.val := by
        rw [i2_post]; simp [UScalar.cast_val_eq]; scalar_tac
      refine ⟨by rw [o_post1, hend], by omega, a_post1, ?_, by omega⟩
      intro j hj
      rw [a1_post]
      by_cases hjs : j = it.start.val
      · subst hjs
        simp only [Array.set_val_eq, List.getElem?_set_self (by simp; omega : it.start.val < e.val.length),
          Option.map_some, Option.some.injEq]
        rw [a_post, hi2, hel', i3_post]
        have hxi : x.val[it.start.val]? = some (x.val[it.start.val]'(by simp; omega)) :=
          List.getElem?_eq_getElem _
        simp [endOf, top, i4_post, hxi]
      · simp only [Array.set_val_eq]
        rw [List.getElem?_set_ne (by omega)]
        exact he j (by omega)
    · obtain ⟨rfl, hst⟩ := o_post
      simp only
      have h36 : it.start.val = 36 := by rw [hend] at hlt; scalar_tac
      step*
  · exact ⟨rfl, hs, hc, he⟩

@[step]
theorem ends_spec (p : List UInt8) (leaf : Nat) (hh : (chainHead p leaf).length = 23)
    (x : Array U8 36#usize) (hx : ∀ d ∈ x.val, d.val ≤ 15) (elements : Array U8 828#usize)
    (c : primitives.Chain) (hc : (oct c.val).take 23 = chainHead p leaf) :
    primitives.Chain.ends c x elements
      ⦃ e' _ => e'.val.map (fun a => oct a.val) =
        (List.range 36).map (endOf p leaf (x.val.map (·.val)) (oct elements.val)) ⦄ := by
  unfold primitives.Chain.ends
  have L := ends_loop_spec p leaf hh x hx elements 0#usize (by simp) c hc
    (Array.repeat 36#usize (Array.repeat 23#usize 0#u8)) (by simp)
  simp only [primitives.CHAINS]
  step*
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 36
  · rw [List.getElem?_map, e'_post j hj]; simp [hj]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ## The codeword -/

/-- Digit `i` of a digest, as the spec computes it. -/
def digit (d : List UInt8) (i : Nat) : Nat := (d.getD (i / 2) 0).toNat / 16 ^ (i % 2) % 16

theorem digit_le (d : List UInt8) (i : Nat) : digit d i ≤ 15 := by
  unfold digit; omega

theorem digit_sum_le (d : List UInt8) (n : Nat) :
    ((List.range n).map (digit d)).sum ≤ 15 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    have := digit_le d n
    simp; omega

@[step]
theorem encode_loop_spec (digest : Array U8 32#usize) (start : Usize) (hs : start.val ≤ 36)
    (x : Array U8 36#usize) (sum : U16)
    (hx : ∀ j < start.val, (x.val[j]?).map (·.val) = some (digit (oct digest.val) j))
    (hsum : sum.val = ((List.range start.val).map (digit (oct digest.val))).sum) :
    primitives.encode_loop { start := start, «end» := 36#usize } digest x sum
      ⦃ x' sum' => (∀ j < 36, (x'.val[j]?).map (·.val) = some (digit (oct digest.val) j)) ∧
        sum'.val = ((List.range 36).map (digit (oct digest.val))).sum ⦄ := by
  unfold primitives.encode_loop
  apply loop.spec_decr_nat (measure := fun (it, _, _) => 36 - it.start.val)
    (inv := fun (it, x, sum) => it.end = 36#usize ∧ it.start.val ≤ 36 ∧
      (∀ j < it.start.val, (x.val[j]?).map (·.val) = some (digit (oct digest.val) j)) ∧
      sum.val = ((List.range it.start.val).map (digit (oct digest.val))).sum)
  · rintro ⟨it, x, sum⟩ ⟨hend, hle, hx, hsum⟩
    unfold primitives.encode_loop.body
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < 36 := by rw [hend] at hlt; scalar_tac
      simp only
      step*
      have hD : (oct digest.val).getD (it.start.val / 2) 0 = UInt8.ofNat i2.val := by
        rw [i2_post]
        have hlt2 : it.start.val / 2 < digest.val.length := by simp; omega
        simp [oct, List.getD, List.getElem?_map, List.getElem?_eq_getElem hlt2, i1_post]
        apply UInt8.toNat_inj.1; simp
      have hd : i6.val = digit (oct digest.val) it.start.val := by
        have h3 : it.start.val % 2 = 0 ∨ it.start.val % 2 = 1 := by omega
        have hi2 : i2.val < 256 := by scalar_tac
        rw [i6_post, UScalar.val_and, i5_post, i4_post, i3_post, digit, hD]
        rcases h3 with h3 | h3 <;> rw [h3] <;>
          simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hi2] <;>
          exact Nat.and_two_pow_sub_one_eq_mod _ 4
      have hi7 : i7 = i6 := by rw [i7_post, x1_post]; simp
      have hle15 := digit_le (oct digest.val) it.start.val
      have hsl := digit_sum_le (oct digest.val) it.start.val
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

theorem digits_eq (d : List UInt8) : digits d = (List.range 36).map (digit d) := rfl

@[step]
theorem encode_spec (salt p : Slice U8) (leaf : U32) (m : Array U8 32#usize) :
    primitives.encode salt p leaf m
      ⦃ r => r.map (fun x => x.val.map (·.val)) =
        encode (oct salt.val) (oct p.val) leaf.val (oct m.val) ⦄ := by
  unfold primitives.encode
  simp only [primitives.CHAINS, core.bool.Bool.then_some]
  step*
  · simp
  have hX : x1.val.map (·.val) = digits (oct digest.val) := by
    rw [digits_eq]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < 36
    · rw [List.getElem?_map, x1_post j hj]; simp [hj]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have ha : oct a.val = le32 leaf.val := by rw [a_post]; exact le32_spec leaf
  have hl : a.val.length = 4 := by simp
  have hDg : oct digest.val =
      keccak256 (messageInput (oct salt.val) (oct p.val) leaf.val (oct m.val)) := by
    have hT : oct (index_mut_back s2).val = 2 :: le32 leaf.val := by
      simp only [s_post2, s2_post, s1_post]
      rw [setSlice_eq _ _ _ (by simp [hl])]
      simp [hl, ha, primitives.ROLE_MESSAGE]
    rw [digest_post, s5_post, s3_post, s4_post]
    simp [messageInput, hT]
  have hsum : sum.val = (digits (oct digest.val)).sum := by rw [x1_post1, digits_eq]
  simp only [encode, ← hDg]
  by_cases hs : sum = primitives.TARGET_SUM
  · have : (digits (oct digest.val)).sum = targetSum := by
      rw [← hsum, hs]; simp [primitives.TARGET_SUM, targetSum]
    simp [hs, this, hX]
  · have : (digits (oct digest.val)).sum ≠ targetSum := by
      intro h
      apply hs
      apply UScalar.eq_of_val_eq
      rw [hsum, h]; simp [primitives.TARGET_SUM, targetSum]
    simp [hs, this]

/-! ## The leaf and the verifier -/

theorem chainHead_length (p : List UInt8) (leaf : Nat) (hp : p.length = 18) :
    (chainHead p leaf).length = 23 := by simp [chainHead, be32, hp]

theorem encode_digits_le {salt p : List UInt8} {leaf : Nat} {m : List UInt8} {x : List Nat}
    (h : encode salt p leaf m = some x) : ∀ d ∈ x, d ≤ 15 := by
  simp only [encode] at h
  split_ifs at h
  simp only [Option.some.injEq] at h
  subst h
  intro d hd
  rw [digits_eq] at hd
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hd
  exact digit_le _ _

@[step]
theorem leaf_spec (p : Array U8 18#usize) (leaf : U32) (salt : Array U8 25#usize)
    (elements : Array U8 828#usize) (m : Array U8 32#usize) :
    primitives.leaf p leaf salt elements m
      ⦃ r => r.map (fun a => oct a.val) =
        Spec.Winternitz.leaf (oct p.val) leaf.val (oct salt.val) (oct elements.val) (oct m.val) ⦄ := by
  unfold primitives.leaf
  have hh := chainHead_length (oct p.val) leaf.val (by simp)
  have E := ends_spec (oct p.val) leaf.val hh
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  step as ⟨o, ho⟩
  subst hs hs1
  simp only [Array.val_to_slice] at ho
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    simp only [Option.map_none] at ho
    step*
    simp [Spec.Winternitz.leaf, ← ho]
  | some x =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    simp only [Option.map_some] at ho
    have hx : ∀ d ∈ x.val, d.val ≤ 15 := by
      intro d hd
      exact encode_digits_le ho.symm d.val (List.mem_map.2 ⟨d, hd, rfl⟩)
    step*
    simp only [Option.map_some, Spec.Winternitz.leaf, ← ho, a_post, s3_post, Array.val_to_slice,
      ends_post, chains]
    rfl

theorem spec_ok_exists {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = ok a ∧ p a := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).1 h⟩
  | vis i k => simp at h
  | div => simp at h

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

theorem array_eq_slice (a : Array U8 23#usize) (s : Slice U8) :
    Array.Insts.CoreCmpPartialEqSlice.eq core.cmp.PartialEqU8 a s = ok (decide (a.val = s.val)) := by
  unfold Array.Insts.CoreCmpPartialEqSlice.eq
  by_cases hl : a.val.length = s.val.length
  · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte]
    generalize a.val = l at hl
    generalize s.val = m at hl
    suffices ∀ acc : Bool, List.foldlM (fun (acc : Bool) (p : U8 × U8) => do
        let b ← core.cmp.PartialEqU8.eq p.1 p.2
        ok (acc && b)) acc (l.zip m) = ok (acc && decide (l = m)) by simpa using this true
    induction l generalizing m with
    | nil =>
      cases m with
      | nil => intro acc; cases acc <;> rfl
      | cons y m => simp at hl
    | cons x l ih =>
      cases m with
      | nil => simp at hl
      | cons y m =>
        intro acc
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [List.zip_cons_cons, List.foldlM_cons, liftFun2, core.cmp.impls.PartialEqU8.eq]
        have := ih m hl (acc && decide (x = y))
        simp only [liftFun2, core.cmp.impls.PartialEqU8.eq] at this
        have e : (do let b ← (ok (decide (x = y)) : Result Bool); ok (acc && b)) =
            ok (acc && decide (x = y)) := by simp
        rw [e]
        simp only [bind_tc_ok]
        rw [this]
        by_cases hxy : x = y <;> simp [hxy]
  · have : a.val ≠ s.val := fun h => hl (by rw [h])
    simp only [ne_eq, hl, not_false_eq_true, ↓reduceIte, this, decide_false]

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
