import Spec.Extracted.SolanaWinternitz.Funs
import Spec.Winternitz
import Spec.Bridge
import Spec.Vectors
import Proofs.SolanaWinternitz.Lemmas
open Aeneas.Std Spec.Bridge Spec.Winternitz solana_winternitz

namespace SolanaWinternitz

/-- Walking `a + b` steps is walking `a`, then `b` from where that stopped (Lemma 2). -/
theorem walk_add (p : List UInt8) (leaf i pos a b : Nat) (x : List UInt8) :
    walk p leaf i pos (a + b) x = walk p leaf i (pos + a) b (walk p leaf i pos a x) := by
  induction a generalizing pos x with
  | zero => simp [walk]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [walk]
    rw [ih]
    congr 1; omega

theorem walk_length (p : List UInt8) (leaf i pos n : Nat) (x : List UInt8) (hx : x.length = 23) :
    (walk p leaf i pos n x).length = 23 := by
  induction n generalizing pos x with
  | zero => simpa [walk]
  | succ n ih =>
    simp only [walk]
    exact ih _ _ (by simp [trunc, elementLen, keccak256_length])

theorem element_flatten (ls : List (List UInt8)) (h : ∀ l ∈ ls, l.length = 23) (i : Nat)
    (hi : i < ls.length) : element ls.flatten i = ls[i] := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    have hl : l.length = 23 := h l (by simp)
    cases i with
    | zero => simp [element, elementLen, hl]
    | succ i =>
      have hi' : i < ls.length := by simpa using hi
      have := ih (fun l hl => h l (by simp [hl])) i hi'
      simp only [element, elementLen] at this ⊢
      simp only [List.flatten_cons, List.getElem_cons_succ, List.drop_append, hl]
      rw [List.drop_of_length_le (by omega), show 23 * (i + 1) - 23 = 23 * i by omega]
      simpa using this

/-- Sign then Ver's leaf is Gen's leaf. -/
theorem leaf_sign (p : List UInt8) (leaf : Nat) (starts : List (List UInt8))
    (hstarts : starts.length = 36 ∧ ∀ s ∈ starts, s.length = 23) (salt m σ : List UInt8)
    (h : sign p leaf starts salt m = some σ) :
    Spec.Winternitz.leaf p leaf salt σ m = some (publicLeaf p leaf starts) := by
  unfold sign at h
  unfold Spec.Winternitz.leaf
  generalize hx : encode salt p leaf m = e at h ⊢
  cases e with
  | none => simp at h
  | some x =>
    rw [Option.map_some, Option.some.injEq] at h
    rw [Option.map_some, Option.some.injEq, publicLeaf, ← h]
    refine congrArg (leafHash p leaf) ?_
    apply List.map_congr_left
    intro i hi
    have hi36 : i < 36 := by simpa [chains] using hi
    have hd : x.getD i 0 ≤ 15 := by
      by_cases hl : i < x.length
      · have := encode_digits_le hx x[i] (List.getElem_mem hl)
        simpa [List.getD, List.getElem?_eq_getElem hl] using this
      · simp [List.getD, List.getElem?_eq_none (by omega : x.length ≤ i)]
    have hs : (starts.getD i []).length = 23 := by
      have hl : i < starts.length := by omega
      simpa [List.getD, List.getElem?_eq_getElem hl] using hstarts.2 _ (List.getElem_mem hl)
    rw [element_flatten _ (by
        intro l hl
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hl
        by_cases hj : j < starts.length
        · exact walk_length _ _ _ _ _ _ (by
            simpa [List.getD, List.getElem?_eq_getElem hj] using hstarts.2 _ (List.getElem_mem hj))
        · simp_all [chains]) i (by simpa [chains] using hi36)]
    simp only [List.getElem_map, List.getElem_range]
    have := walk_add p leaf i 0 (x.getD i 0) (top - x.getD i 0) (starts.getD i [])
    rw [show x.getD i 0 + (top - x.getD i 0) = top by unfold top; omega, Nat.zero_add] at this
    exact this.symm

theorem complete (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature)
    (starts : List (List UInt8))
    (hstarts : starts.length = 36 ∧ ∀ s ∈ starts, s.length = 23)
    (hpk : (octets pk).take 23 = publicLeaf ((octets pk).drop 23) 0 starts)
    (hsig : sign ((octets pk).drop 23) 0 starts ((octets sig).take 25) (octets m) =
      some ((octets sig).drop 25)) :
    VerifyingKey.verify pk m sig = Result.ok (core.result.Result.Ok ()) := by
  obtain ⟨r, hr, h⟩ := spec_ok_exists (verify_spec pk m sig)
  have hl := leaf_sign _ 0 starts hstarts _ _ _ hsig
  have hv : verify (oct pk.val) (oct m.val) (oct sig.val) = true := by
    have e : ∀ {N : Usize} (a : Array U8 N), oct a.val = octets a := fun _ => rfl
    simp only [verify, elementLen, saltLen, e, hl, hpk]; simp
  rw [hr, h]; simp [hv]

/-- Octets as a Rust `[u8; N]` (zeros on a wrong length). -/
def arr (N : Usize) (l : List UInt8) : Array U8 N :=
  if hl : (l.map fun b => (⟨b.toBitVec⟩ : U8)).length = N.val then Array.from _ hl
  else Array.repeat N 0#u8

theorem octets_arr (N : Usize) (l : List UInt8) (hl : l.length = N.val) : octets (arr N l) = l := by
  unfold arr
  split
  · simp only [octets, Array.from_val, List.map_map]
    exact (List.map_congr_left fun b _ => rfl).trans (List.map_id _)
  · simp_all

theorem flatten_length (ls : List (List UInt8)) (h : ∀ l ∈ ls, l.length = 23) :
    ls.flatten.length = 23 * ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp [h l (by simp), ih (fun l hl => h l (by simp [hl]))]; omega

theorem complete.witness :
    ∃ (pk : VerifyingKey) (m : Array U8 32#usize) (sig : Signature) (starts : List (List UInt8)),
      (starts.length = 36 ∧ ∀ s ∈ starts, s.length = 23) ∧
      (octets pk).take 23 = publicLeaf ((octets pk).drop 23) 0 starts ∧
      sign ((octets pk).drop 23) 0 starts ((octets sig).take 25) (octets m) =
        some ((octets sig).drop 25) := by
  -- The crate's vector: its `P`, salt and message; the chains start at zeros.
  let P := Spec.Vectors.publicKey.drop 23
  let salt := Spec.Vectors.validSignature.take 25
  let msg := Spec.Vectors.validMessage
  let starts : List (List UInt8) := List.replicate 36 (List.replicate 23 0)
  have hst : starts.length = 36 ∧ ∀ s ∈ starts, s.length = 23 := by
    refine ⟨by simp [starts], fun s hs => ?_⟩
    rw [List.eq_of_mem_replicate hs]; simp
  have hP : P.length = 18 := by decide
  have hsalt : salt.length = 25 := by decide
  have hmsg : msg.length = 32 := by decide
  have hE : (encode salt P 0 msg).isSome = true := by decide +kernel
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hE
  let σ := ((List.range chains).map fun i => walk P 0 i 0 (x.getD i 0) (starts.getD i [])).flatten
  have hσ : sign P 0 starts salt msg = some σ := by simp [sign, hx, σ]
  have hσl : σ.length = 828 := by
    rw [flatten_length _ (by
      intro l hl
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
      have hj : j < 36 := by simpa [chains] using hj
      have hjs : j < starts.length := by rw [hst.1]; exact hj
      exact walk_length _ _ _ _ _ _ (by
        simpa [List.getD, List.getElem?_eq_getElem hjs] using hst.2 _ (List.getElem_mem hjs)))]
    simp [chains]
  have hleaf : (publicLeaf P 0 starts).length = 23 := by
    simp [publicLeaf, leafHash, trunc, elementLen, keccak256_length]
  refine ⟨arr 41#usize (publicLeaf P 0 starts ++ P), arr 32#usize msg, arr 853#usize (salt ++ σ),
    starts, hst, ?_, ?_⟩
  · rw [octets_arr _ _ (by simp [hleaf, hP])]
    simp [← hleaf]
  · rw [octets_arr _ _ (by simp [hleaf, hP]), octets_arr _ _ (by simp [hsalt, hσl]),
      octets_arr _ _ (by simp [hmsg])]
    have e1 : (publicLeaf P 0 starts ++ P).drop 23 = P := by simp [← hleaf]
    have e2 : (salt ++ σ).take 25 = salt := by simp [← hsalt]
    have e3 : (salt ++ σ).drop 25 = σ := by simp [← hsalt]
    rw [e1, e2, e3, hσ]

end SolanaWinternitz
