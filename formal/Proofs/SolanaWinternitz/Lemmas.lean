import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
open Aeneas Aeneas.Std Result Spec.Bridge Spec.Winternitz solana_winternitz

/-! Correspondence lemmas for `solana_winternitz`: each extracted function against its spec,
over any hash instance that models some `H`. -/

namespace SolanaWinternitz

/-! ## Octets -/

theorem ofBitVec_inj {a b : U8} (h : UInt8.ofBitVec a.bv = UInt8.ofBitVec b.bv) : a = b := by
  have : a.bv = b.bv := congrArg UInt8.toBitVec h
  cases a; cases b; simp_all

theorem bytes_inj {l m : List U8} (h : bytes l = bytes m) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [bytes]
  | cons a l ih =>
    cases m with
    | nil => simp [bytes] at h
    | cons b m =>
      simp only [bytes, List.map_cons, List.cons.injEq] at h
      rw [ih (by simpa [bytes] using h.2), ofBitVec_inj h.1]

@[simp] theorem bytes_nil : bytes [] = [] := rfl
@[simp] theorem bytes_cons (a : U8) (l : List U8) :
    bytes (a :: l) = UInt8.ofNat a.val :: bytes l := by
  simp only [bytes, List.map_cons, List.cons.injEq, and_true]
  apply UInt8.toNat_inj.1; simp
@[simp] theorem bytes_length (l : List U8) : (bytes l).length = l.length := by simp [bytes]
@[simp] theorem bytes_append (l m : List U8) : bytes (l ++ m) = bytes l ++ bytes m := by
  simp [bytes]
theorem bytes_take (n : Nat) (l : List U8) : bytes (l.take n) = (bytes l).take n := by
  simp [bytes, List.map_take]
theorem bytes_drop (n : Nat) (l : List U8) : bytes (l.drop n) = (bytes l).drop n := by
  simp [bytes, List.map_drop]
theorem octets_eq {N : Usize} (a : Array U8 N) : octets a = bytes a.val := rfl

theorem bytes_set (l : List U8) (i : Nat) (v : U8) :
    bytes (l.set i v) = (bytes l).set i (UInt8.ofNat v.val) := by
  simp only [bytes, List.map_set]
  congr 1
  apply UInt8.toNat_inj.1; simp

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

theorem le32_spec (x : U32) : bytes (x.bv.toLEBytes.map UScalar.mk) = le32 x.val := by
  have hx : x.val = x.bv.toNat := rfl
  rw [toLEBytes32]
  simp only [bytes, le32, be32, hx, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.1 <;> simp <;> omega

theorem be32_spec (x : U32) : bytes (x.bv.toBEBytes.map UScalar.mk) = be32 x.val := by
  have := le32_spec x
  simp only [BitVec.toBEBytes, bytes, le32, List.map_reverse] at *
  rw [this, List.reverse_reverse]

theorem setSlice_eq {α} (s : List α) (i : Nat) (s' : List α) (h : i + s'.length ≤ s.length) :
    s.setSlice! i s' = s.take i ++ s' ++ s.drop (i + s'.length) := by
  have : min s'.length (s.length - i) = s'.length := by omega
  simp [List.setSlice!, this]

/-! ## The hash -/

theorem hashv_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8} (hH : Models h H)
    (data : Slice (Slice U8)) :
    h.hashv data ⦃ a => bytes a.val = H (concat data) ⦄ := by
  obtain ⟨a, ha, he⟩ := hH.hashv data
  rw [ha]; exact (WP.spec_ok a).2 he

theorem spec_ok_exists {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ a, m = ok a ∧ p a := by
  cases m with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).1 h⟩
  | vis i k => simp at h
  | div => simp at h

/-- A hash instance for witnesses: every input hashes to zeros. -/
def zeroHash : hash.Hash Unit := ⟨fun _ => ok (Array.repeat 32#usize 0#u8)⟩

theorem zeroHash_models : Models zeroHash (fun _ => List.replicate 32 0) :=
  ⟨fun _ => by simp, fun _ => ⟨_, rfl, by decide⟩⟩

/-- An encoding instance for witnesses: `c` chains, top 0, no salt, signatures of `n` bytes,
and `encode` always gives `cw`. -/
def constEnc (c el n : Usize) (cw : Option (Array U8 c)) :
    encoding.Encoding Unit (Array U8 c) where
  DOMAIN := ok (Array.repeat 3#usize 0#u8)
  CHAINS := ok c
  TOP := ok 0#u8
  SALT_LEN := ok 0#usize
  ELEMENTS_LEN := ok el
  SIGNATURE_LEN := ok n
  sealedSealedInst := {}
  coreconvertAsRefSelf_CodewordSliceU8Inst := Array.Insts.CoreConvertAsRefSlice U8 c
  encode := fun _ _ _ _ _ => ok cw

/-- The spec encoding of `constEnc 0 0 0 (some [])`. -/
def emptyEncoding : Encoding := ⟨0, 0, 0, fun _ _ _ _ _ => some []⟩

theorem emptyEnc_models :
    EncodingModels (constEnc 0#usize 0#usize 0#usize (some (Array.repeat 0#usize 0#u8)))
      emptyEncoding where
  chains := ⟨_, rfl, rfl⟩
  chainsLe := by decide
  top := ⟨_, rfl, rfl⟩
  saltLen := ⟨_, rfl, rfl⟩
  saltLenLe := by decide
  elementsLen := ⟨_, rfl, rfl⟩
  signatureLen := ⟨_, rfl, rfl⟩
  encode _ _ _ _ _ _ _ _ := ⟨some (Array.repeat 0#usize 0#u8), rfl,
    ⟨_, rfl, by simp [emptyEncoding], by simp [emptyEncoding]⟩⟩

/-! ## Tree hashes -/

@[step]
theorem tree_tweak_spec (level : U8) (index : U32) :
    primitives.tree_tweak level index
      ⦃ a => bytes a.val = [1, UInt8.ofNat level.val] ++ be32 index.val ⦄ := by
  unfold primitives.tree_tweak
  step*
  have ha : bytes a.val = be32 index.val := by rw [a_post]; exact be32_spec index
  have hl : a.val.length = 4 := by simp
  simp only [s_post2, s2_post, s1_post]
  rw [setSlice_eq _ _ _ (by simp [hl])]
  simp [hl, ha, primitives.ROLE_TREE]

theorem node_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8} (hH : Models h H)
    (p : Array U8 18#usize) (level : U8) (index : U32) (left right : Array U8 32#usize)
    (hlevel : level.val ≠ 0) :
    primitives.node h p level index left right
      ⦃ n => bytes n.val =
        node H (bytes p.val) level.val index.val (bytes left.val) (bytes right.val) ⦄ := by
  unfold primitives.node
  have := hashv_spec hH
  step*
  rw [n_post, s4_post]
  simp [concat, node, treeInput, s_post, s1_post, s2_post, s3_post, a_post]

theorem leaf_hash_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) (p : Array U8 18#usize) (leaf : U32) (ends : Slice U8) :
    primitives.leaf_hash h p leaf ends
      ⦃ n => bytes n.val = H (treeInput (bytes p.val) 0 leaf.val (bytes ends.val)) ⦄ := by
  unfold primitives.leaf_hash
  have := hashv_spec hH
  step*
  rw [n_post, s2_post]
  simp [concat, treeInput, s_post, s1_post, a_post]

/-! ## Chains -/

set_option linter.unusedSimpArgs false in
@[simp] theorem tweak_eq {S : Type} (h : hash.Hash S) : primitives.Chain.TWEAK h = 18#usize := by
  simp [primitives.Chain.TWEAK, PARAMETER_LEN]
@[simp] theorem element_len_eq : primitives.ELEMENT_LEN = 32#usize := by
  simp [primitives.ELEMENT_LEN]
@[step] theorem index_spec {S : Type} (h : hash.Hash S) :
    primitives.Chain.INDEX h ⦃ i => i.val = 23 ⦄ := by
  unfold primitives.Chain.INDEX; simp only [tweak_eq]; step*
@[step] theorem position_spec {S : Type} (h : hash.Hash S) :
    primitives.Chain.POSITION h ⦃ i => i.val = 24 ⦄ := by
  unfold primitives.Chain.POSITION; step*
@[step] theorem value_spec : primitives.CHAIN_VALUE ⦃ i => i.val = 25 ⦄ := by
  unfold primitives.CHAIN_VALUE; simp only [PARAMETER_LEN, primitives.CHAIN_TWEAK_LENGTH]; step*

/-- The fixed head of the chain buffer: `P ‖ 0x00 ‖ leaf`, 23 bytes. -/
def chainHead (p : List UInt8) (leaf : Nat) : List UInt8 := p ++ [0] ++ be32 leaf

theorem chainHead_length (p : List UInt8) (leaf : Nat) (hp : p.length = 18) :
    (chainHead p leaf).length = 23 := by simp [chainHead, be32, hp]

@[step]
theorem chain_new_spec {S : Type} (h : hash.Hash S) (p : Array U8 18#usize) (leaf : U32) :
    primitives.Chain.new h p leaf
      ⦃ c => (bytes c.1.val).take 23 = chainHead (bytes p.val) leaf.val ⦄ := by
  unfold primitives.Chain.new
  simp only [tweak_eq]
  step*
  apply (WP.spec_ok _).2
  have ha : bytes a.val = be32 leaf.val := by rw [a_post]; exact be32_spec leaf
  have hl : a.val.length = 4 := by simp
  have hpl : (bytes p.val).length = 18 := by simp
  simp only [s3_post2, s5_post, s4_post, buf2_post, s_post2, s2_post, s1_post, i_post,
    Array.set_val_eq, Array.to_slice]
  rw [setSlice_eq _ _ _ (by simp [hl]), setSlice_eq _ _ _ (by simp)]
  simp [bytes_take, bytes_drop, hl, ha, chainHead, primitives.ROLE_CHAIN, List.take_append, hpl]
  rw [List.take_of_length_le (l := bytes p.val) (by omega),
    List.take_of_length_le (l := bytes p.val) (by omega),
    List.take_of_length_le (l := be32 leaf.val) (by simp [be32])]
  simp [be32]

theorem walk_loop_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) (p : List UInt8) (leaf i : Nat) (hh : (chainHead p leaf).length = 23)
    (v : Usize) (hv : v.val = 25) (start stop : U8)
    (a : Array U8 57#usize) (ha : (bytes a.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i]) :
    primitives.Chain.walk_loop h v { start := start, «end» := stop } a
      ⦃ a' => (bytes a'.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i] ∧
        (bytes a'.val).drop 25 =
          walk H p leaf i start.val (stop.val - start.val) ((bytes a.val).drop 25) ⦄ := by
  unfold primitives.Chain.walk_loop
  have hs := hashv_spec hH
  apply loop.spec_decr_nat (measure := fun (it, _) => stop.val - it.start.val)
    (inv := fun (it, b) => it.end = stop ∧
      (bytes b.val).take 24 = chainHead p leaf ++ [UInt8.ofNat i] ∧
      walk H p leaf i it.start.val (stop.val - it.start.val) ((bytes b.val).drop 25) =
        walk H p leaf i start.val (stop.val - start.val) ((bytes a.val).drop 25))
  · rintro ⟨it, b⟩ ⟨he, hb, hw⟩
    unfold primitives.Chain.walk_loop.body
    step*
    · have hn : ¬ it.start.val < it.end.val := by
        intro hlt; simp [hlt] at o_post; simp_all
      have e : stop.val - it.start.val = 0 := by rw [he] at hn; omega
      rw [e] at hw
      exact ⟨hb, by simpa [walk] using hw⟩
    · rename_i ho
      subst ho
      split_ifs at o_post with hlt <;> simp at o_post
      obtain ⟨rfl, _⟩ := o_post
      scalar_tac
    · have ho : o = some k := by assumption
      split_ifs at o_post with hlt
      swap
      · simp [ho] at o_post
      obtain ⟨hk, hst⟩ := o_post
      have hk' : k = it.start := by simpa [ho] using hk
      have hlen : (bytes b.val).take 24 ++ UInt8.ofNat i1.val :: (bytes b.val).drop 25 =
          chainInput p leaf i (it.start.val + 1) ((bytes b.val).drop 25) := by
        rw [hb, i1_post, hk']; simp [chainInput, chainHead]
      have ha1 : bytes a1.val = chainInput p leaf i (it.start.val + 1) ((bytes b.val).drop 25) := by
        rw [← hlen, a1_post, Array.set_val_eq, bytes_set, i2_post,
          List.set_eq_take_append_cons_drop]
        simp
      have hl3 : s3.val.length = 32 := by simp [s3_post]
      have hnew : bytes (index_mut_back s4).val = (bytes a1.val).take 25 ++ bytes h.val := by
        rw [s2_post2, s4_post, setSlice_eq _ _ _ (by simp [hv, hl3])]
        simp [hv, bytes_take, s3_post]
      have hhv : bytes h.val = H (bytes a1.val) := by
        rw [h_post, s1_post, s_post]; simp [concat]
      refine ⟨by rw [o_post1, he], ?_, ?_, by rw [he] at hlt; omega⟩
      · rw [hnew, List.take_append_of_le_length (by simp), List.take_take, ha1, ← hlen]
        simp [hb, List.take_append, hh]
      · rw [hnew, List.drop_append_of_le_length (by simp)]
        have e : stop.val - it.start.val = (stop.val - iter1.start.val) + 1 := by
          rw [he] at hlt; omega
        rw [e] at hw
        simp only [walk] at hw
        rw [← hw, hst, hhv, ha1]
        simp
  · exact ⟨rfl, ha, rfl⟩

theorem walk_init (c a1 y : Array U8 57#usize) (x : Array U8 32#usize) (i : U8) (i1 i2 : Usize)
    (h1 : i1.val = 23) (h2 : i2.val = 25) (ha : a1 = c.set i1 i)
    (hy : y.val = a1.val.setSlice! i2.val x.val) :
    (bytes y.val).take 24 = (bytes c.val).take 23 ++ [UInt8.ofNat i.val] ∧
      (bytes y.val).drop 25 = bytes x.val := by
  have hA : bytes a1.val = (bytes c.val).take 23 ++ UInt8.ofNat i.val :: (bytes c.val).drop 24 := by
    rw [ha, Array.set_val_eq, bytes_set, h1, List.set_eq_take_append_cons_drop]
    simp
  have hY : bytes y.val = (bytes a1.val).take 25 ++ bytes x.val := by
    rw [hy, setSlice_eq _ _ _ (by simp [h2])]
    simp [h2, bytes_take]
  rw [hY, hA]
  constructor
  · rw [List.take_append_of_le_length (by simp)]
    simp [List.take_append, List.take_take]
  · rw [List.drop_append_of_le_length (by simp)]; simp

theorem walk_spec {S : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) (p : List UInt8) (leaf : Nat) (hh : (chainHead p leaf).length = 23)
    (c : primitives.Chain S) (hc : (bytes c.1.val).take 23 = chainHead p leaf)
    (i start stop : U8) (x : Array U8 32#usize) :
    primitives.Chain.walk h c i start stop x
      ⦃ r c' => bytes r.val = walk H p leaf i.val start.val (stop.val - start.val) (bytes x.val) ∧
        (bytes c'.1.val).take 23 = chainHead p leaf ⦄ := by
  unfold primitives.Chain.walk
  have L := walk_loop_spec hH p leaf i.val hh
  obtain ⟨c, u⟩ := c
  step*
  all_goals
    have hy : (index_mut_back s2).val = a1.val.setSlice! i2.val x.val := by
      rw [s_post2, s2_post, s1_post]; simp
    have I := walk_init c a1 _ x i i1 i2 i1_post i2_post a1_post hy
  · rw [I.1, hc]
  · have : s3.length = 32 := by simp_all
    cases r
    · exact ⟨_, rfl⟩
    · simp_all
  · rename_i hr
    subst r_post
    simp only at hr
    refine ⟨?_, ?_⟩
    · rw [hr.1, s3_post, ← I.2, ← a3_post1]
      simp [i2_post, bytes_drop]
    · have := congrArg (List.take 23) a3_post
      simpa [List.take_take, List.take_append, hh] using this

@[step]
theorem try_from_shared_spec {T : Type} (N : Usize) (s : Slice T) (h : s.val.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s ⦃ r => ∃ a, r = .Ok a ∧ a.val = s.val ⦄ := by
  have hl : s.len = N := UScalar.eq_of_val_eq (by simpa using h)
  simp [core.array.TryFromSharedArraySlice.try_from, hl]

theorem walk_length (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32)
    (p : List UInt8) (leaf i pos n : Nat) (x : List UInt8) (hx : x.length = 32) :
    (walk H p leaf i pos n x).length = 32 := by
  induction n generalizing pos x with
  | zero => simpa [walk]
  | succ n ih => simp only [walk]; exact ih _ _ (hH _)

theorem flatten_len32 (k : Nat) (f : Nat → List UInt8) (hf : ∀ i < k, (f i).length = 32) :
    ((List.range k).map f).flatten.length = 32 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => hf i (by omega))]
    simp [hf k (by omega)]; omega

/-- Sign's chain elements are `32 · chains` bytes. -/
theorem sign_length (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32) (E : Encoding)
    (p : List UInt8) (leaf : Nat) (starts : List (List UInt8))
    (hstarts : starts.length = E.chains ∧ ∀ s ∈ starts, s.length = 32) (salt m σ : List UInt8)
    (h : sign H E p leaf starts salt m = some σ) : σ.length = 32 * E.chains := by
  unfold sign at h
  cases hx : E.encode H p leaf salt m with
  | none => simp [hx] at h
  | some x =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    rw [← h]
    refine flatten_len32 _ _ (fun i hi => walk_length H hH _ _ _ _ _ _ ?_)
    have hl : i < starts.length := by rw [hstarts.1]; exact hi
    rw [List.getD_eq_getElem _ _ hl]
    exact hstarts.2 _ (List.getElem_mem _)

/-- The chain end the verifier computes for chain `j`. -/
def endOf (H : List UInt8 → List UInt8) (p : List UInt8) (leaf top : Nat) (x : List Nat)
    (elements : List UInt8) (j : Nat) : List UInt8 :=
  walk H p leaf j (x.getD j 0) (top - x.getD j 0) (element elements j)

theorem endOf_length (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32)
    (p : List UInt8) (leaf top : Nat) (x : List Nat) (elements : List UInt8) (j : Nat)
    (hj : 32 * (j + 1) ≤ elements.length) : (endOf H p leaf top x elements j).length = 32 :=
  walk_length H hH _ _ _ _ _ _ (by simp [element, elementLen]; omega)

theorem flatten_ends_length (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32)
    (p : List UInt8) (leaf top : Nat) (x : List Nat) (elements : List UInt8) (k : Nat)
    (hk : 32 * k ≤ elements.length) :
    ((List.range k).map (endOf H p leaf top x elements)).flatten.length = 32 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih (by omega)]
    simp [endOf_length H hH p leaf top x elements k (by omega)]; omega

theorem leaf_loop_spec {S Self Cw : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) (inst : encoding.Encoding Self Cw) (top : U8)
    (htop : inst.TOP = ok top) (p : List UInt8) (leaf : Nat) (hh : (chainHead p leaf).length = 23)
    (x : Slice U8) (n : Usize) (hn : n.val ≤ 67) (hx : x.val.length = n.val)
    (orig : Slice U8) (horig : orig.val.length = 32 * n.val)
    (c : primitives.Chain S) (hc : (bytes c.1.val).take 23 = chainHead p leaf)
    (ends : Array U8 2144#usize) :
    primitives.leaf_loop h inst { start := 0#usize, «end» := n } orig x c ends
      ⦃ e' => (bytes e'.val).take (32 * n.val) =
        ((List.range n.val).map (endOf H p leaf top.val (x.val.map (·.val)) (bytes orig.val))).flatten ⦄ := by
  unfold primitives.leaf_loop
  have W := walk_spec hH p leaf hh
  have T : inst.TOP ⦃ t => t = top ⦄ := by rw [htop]; exact (WP.spec_ok _).2 rfl
  have hF := flatten_ends_length H hH.length p leaf top.val (x.val.map (·.val)) (bytes orig.val)
  apply loop.spec_decr_nat (measure := fun (it, _, _) => n.val - it.start.val)
    (inv := fun (it, ch, e) => it.end = n ∧ it.start.val ≤ n.val ∧
      (bytes ch.1.val).take 23 = chainHead p leaf ∧
      (bytes e.val).take (32 * it.start.val) = ((List.range it.start.val).map
        (endOf H p leaf top.val (x.val.map (·.val)) (bytes orig.val))).flatten)
  · rintro ⟨it, ch, e⟩ ⟨hend, hle, hch, he⟩
    unfold primitives.leaf_loop.body
    simp only [element_len_eq]
    step as ⟨o, iter1, o_post, o_post1⟩
    split_ifs at o_post with hlt
    · obtain ⟨rfl, hst⟩ := o_post
      have hi : it.start.val < n.val := by rw [hend] at hlt; exact hlt
      step*
      · simp only [s_post1, Slice.length, horig, i1_post]; scalar_tac
      · simp only [s1_post1, i1_post]; scalar_tac
      have hav : a.val = element.val := by
        subst r_post; simp only [core.result.Result.Ok.injEq] at *; subst_vars; assumption
      have ha : bytes a.val = Spec.Winternitz.element (bytes orig.val) it.start.val := by
        rw [hav, element_post, s_post, i1_post]
        simp [List.slice, Spec.Winternitz.element, elementLen, bytes_take, bytes_drop, Nat.mul_comm]
      have hi2 : i2.val = it.start.val := by
        rw [i2_post]; simp [UScalar.cast_val_eq]; scalar_tac
      have hi3 : i3.val = (x.val.map (·.val)).getD it.start.val 0 := by
        rw [i3_post]; simp [List.getD, hx, hi]
      have hend' : bytes «end».val =
          endOf H p leaf top.val (x.val.map (·.val)) (bytes orig.val) it.start.val := by
        rw [end_post, hi2, hi3, ha, i4_post]; rfl
      have hendl : «end».val.length = 32 := by simp
      have hi1 : i1.val + 32 ≤ 2144 := by rw [i1_post]; omega
      have hnew : (index_mut_back (index_mut_back1 s4)).val =
          e.val.take i1.val ++ «end».val ++ e.val.drop (i1.val + 32) := by
        rw [s1_post2, s2_post2, s4_post, s3_post, s1_post, Array.val_to_slice,
          setSlice_eq _ _ _ (by simp; omega), setSlice_eq _ _ _ (by simp [hendl]; omega)]
        simp [hendl, List.drop_drop]
        omega
      refine ⟨by rw [o_post1, hend], by omega, end_post1, ?_, by omega⟩
      have hFl := hF it.start.val (by simp [horig]; omega)
      rw [hnew, hst, bytes_append, bytes_append, bytes_take, i1_post, Nat.mul_comm it.start.val 32,
        he, List.range_succ, List.map_append, List.flatten_append]
      have hEl := endOf_length H hH.length p leaf top.val (x.val.map (·.val)) (bytes orig.val)
        it.start.val (by simp [horig]; omega)
      simp [List.take_append, hFl, hEl, Nat.mul_add, hend']
    · obtain ⟨rfl, hst⟩ := o_post
      have hn' : it.start.val = n.val := by rw [hend] at hlt; omega
      step*
  · refine ⟨rfl, by simp, hc, by simp⟩

/-! ## The leaf -/

@[step] theorem max_elements_len_spec : primitives.MAX_ELEMENTS_LEN ⦃ i => i.val = 2144 ⦄ := by
  unfold primitives.MAX_ELEMENTS_LEN; simp only [element_len_eq]; step*

theorem leaf_spec {S Self Cw : Type} {h : hash.Hash S} {H : List UInt8 → List UInt8}
    (hH : Models h H) {inst : encoding.Encoding Self Cw} {E : Encoding}
    (hE : EncodingModels inst E) (hchains : E.chains ≤ 67) (p : Array U8 18#usize) (leaf : U32)
    (salt elements : Slice U8) (m : Array U8 32#usize) (hsalt : salt.val.length = E.saltLen)
    (helements : elements.val.length = 32 * E.chains) :
    primitives.leaf h inst p leaf salt elements m
      ⦃ r => r.map (fun a => bytes a.val) =
        Spec.Winternitz.leaf H E (bytes p.val) leaf.val (bytes salt.val) (bytes elements.val)
          (bytes m.val) ⦄ := by
  obtain ⟨c, hc, hcv⟩ := hE.chains
  obtain ⟨t, ht, htv⟩ := hE.top
  obtain ⟨sl, hsl, hslv⟩ := hE.saltLen
  obtain ⟨el, hel, helv⟩ := hE.elementsLen
  obtain ⟨o, ho, hom⟩ := hE.encode h H hH p leaf salt m hsalt
  have hh := chainHead_length (bytes p.val) leaf.val (by simp)
  have hsl' : Slice.len salt = sl := UScalar.eq_of_val_eq (by simp [hsalt, hslv])
  have hel' : Slice.len elements = el := UScalar.eq_of_val_eq (by simp [helements, helv])
  have SC : inst.CHAINS ⦃ y => y = c ⦄ := by rw [hc]; exact (WP.spec_ok _).2 rfl
  have SS : inst.SALT_LEN ⦃ y => y = sl ⦄ := by rw [hsl]; exact (WP.spec_ok _).2 rfl
  have SL : inst.ELEMENTS_LEN ⦃ y => y = el ⦄ := by rw [hel]; exact (WP.spec_ok _).2 rfl
  have SE : inst.encode h p leaf salt m ⦃ y => y = o ⦄ := by rw [ho]; exact (WP.spec_ok _).2 rfl
  unfold primitives.leaf
  cases o with
  | none =>
    simp only [octets_eq] at hom
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    step*
    subst o_post
    step*
    simp [Spec.Winternitz.leaf, hom]
  | some cw =>
    obtain ⟨x, hx, hxl, hxe⟩ := hom
    simp only [octets_eq] at hxe
    have SX : inst.coreconvertAsRefSelf_CodewordSliceU8Inst.as_ref cw ⦃ y => y = x ⦄ := by
      rw [hx]; exact (WP.spec_ok _).2 rfl
    have L := leaf_loop_spec hH inst t ht (bytes p.val) leaf.val hh x c (by omega) (by omega)
      elements (by omega)
    have LH := leaf_hash_spec hH p leaf
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    step*
    subst o_post
    step*
    subst x_post i_post
    step*
    have hs : bytes s.val = ((List.range E.chains).map
        (endOf H (bytes p.val) leaf.val t.val (x.val.map (·.val)) (bytes elements.val))).flatten := by
      rw [s_post, i2_post, Array.val_to_slice, List.slice, Nat.sub_zero, List.drop_zero, bytes_take,
        helv, ← hcv, ends1_post]
    rw [Option.map_some, a_post, hs, Spec.Winternitz.leaf, hxe, Option.map_some]
    simp only [leafHash, htv]
    rfl

/-! ## The verifier -/

theorem array_eq_slice {N : Usize} (a : Array U8 N) (s : Slice U8) :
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

/-! ## Completeness, at the spec level -/

/-- Walking `a + b` steps is walking `a`, then `b` from where that stopped (Lemma 2). -/
theorem walk_add (H : List UInt8 → List UInt8) (p : List UInt8) (leaf i pos a b : Nat)
    (x : List UInt8) :
    walk H p leaf i pos (a + b) x = walk H p leaf i (pos + a) b (walk H p leaf i pos a x) := by
  induction a generalizing pos x with
  | zero => simp [walk]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [walk]
    rw [ih]
    congr 1; omega

theorem element_flatten (ls : List (List UInt8)) (h : ∀ l ∈ ls, l.length = 32) (i : Nat)
    (hi : i < ls.length) : element ls.flatten i = ls[i] := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    have hl : l.length = 32 := h l (by simp)
    cases i with
    | zero => simp [element, elementLen, hl]
    | succ i =>
      have hi' : i < ls.length := by simpa using hi
      have := ih (fun l hl => h l (by simp [hl])) i hi'
      simp only [element, elementLen] at this ⊢
      simp only [List.flatten_cons, List.getElem_cons_succ, List.drop_append, hl]
      rw [List.drop_of_length_le (by omega), show 32 * (i + 1) - 32 = 32 * i by omega]
      simpa using this

/-- Sign then Ver's leaf is Gen's leaf. -/
theorem leaf_sign (H : List UInt8 → List UInt8) (hH : ∀ x, (H x).length = 32) (E : Encoding)
    (hcw : Codewords E) (p : List UInt8) (leaf : Nat) (starts : List (List UInt8))
    (hstarts : starts.length = E.chains ∧ ∀ s ∈ starts, s.length = 32) (salt m σ : List UInt8)
    (hm : m.length = 32) (h : sign H E p leaf starts salt m = some σ) :
    Spec.Winternitz.leaf H E p leaf salt σ m = some (publicLeaf H E p leaf starts) := by
  unfold sign at h
  unfold Spec.Winternitz.leaf
  generalize hx : E.encode H p leaf salt m = e at h ⊢
  cases e with
  | none => simp at h
  | some x =>
    obtain ⟨-, hxd⟩ := hcw H p leaf salt m x hm hx
    rw [Option.map_some, Option.some.injEq] at h
    rw [Option.map_some, Option.some.injEq, publicLeaf, ← h]
    refine congrArg (leafHash H p leaf) ?_
    apply List.map_congr_left
    intro i hi
    have hic : i < E.chains := by simpa using hi
    have hd : x.getD i 0 ≤ E.top := by
      by_cases hl : i < x.length
      · simpa [List.getD, List.getElem?_eq_getElem hl] using hxd x[i] (List.getElem_mem hl)
      · simp [List.getD, List.getElem?_eq_none (by omega : x.length ≤ i)]
    have hsl : ∀ j < E.chains, (starts.getD j []).length = 32 := by
      intro j hj
      have hl : j < starts.length := by omega
      simpa [List.getD, List.getElem?_eq_getElem hl] using hstarts.2 _ (List.getElem_mem hl)
    rw [element_flatten _ (by
        intro l hl
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
        exact walk_length H hH _ _ _ _ _ _ (hsl j (by simpa using hj))) i (by simpa using hic)]
    simp only [List.getElem_map, List.getElem_range]
    have := walk_add H p leaf i 0 (x.getD i 0) (E.top - x.getD i 0) (starts.getD i [])
    rw [show x.getD i 0 + (E.top - x.getD i 0) = E.top by omega, Nat.zero_add] at this
    exact this.symm

/-! ## Claim 2 under `E.chains ≤ 67`

The Rust's `const { assert!(E::CHAINS <= 256 && E::ELEMENTS_LEN <= MAX_ELEMENTS_LEN) }`,
which `EncodingModels.chainsLe` discharges: with more chains `primitives.leaf` panics. -/

theorem leaf_correct_of_chains_le {S Self Cw : Type} (h : hash.Hash S)
    (H : List UInt8 → List UInt8) (hH : Models h H) (inst : encoding.Encoding Self Cw)
    (E : Encoding) (hE : EncodingModels inst E) (hchains : E.chains ≤ 67) (p : Array U8 18#usize)
    (leaf : U32) (salt elements : Slice U8) (m : Array U8 32#usize)
    (hsalt : salt.val.length = E.saltLen) (helements : elements.val.length = 32 * E.chains) :
    ∃ r, primitives.leaf h inst p leaf salt elements m = Result.ok r ∧
      r.map octets =
        Spec.Winternitz.leaf H E (octets p) leaf.val (bytes salt.val) (bytes elements.val)
          (octets m) :=
  spec_ok_exists (leaf_spec hH hE hchains p leaf salt elements m hsalt helements)

end SolanaWinternitz
