module

public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
public import PaperLib.LinearAlgebra.Matrix.Bareiss

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Fraction-Free Bareiss Elimination

This module formalizes an executable fraction-free Bareiss Gaussian elimination algorithm with full
pivoting over zigzag-encoded integer lists, proves exact bordered-minor loop invariants and
polynomial intermediate bit-length bounds using the Desnanot–Jacobi condensation identity and
Leibniz determinant bound, and establishes deterministic polynomial-time computability in Mathlib's
multi-stack Turing machine model (`Turing.FinTM2`) under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.encodeAugMatrix`: row-major zigzag list encoding of `[A | b]`.
- `PaperLib.Computability.bareissInit`: initial Bareiss state `[0, intToNatCode 1, M, X']`.
- `PaperLib.Computability.bareissStep`: single fraction-free Bareiss pivoting and elimination step.
- `PaperLib.Computability.bareissRun`: full `min m n`-step Bareiss elimination run.
- `PaperLib.Computability.bareissRank`, `PaperLib.Computability.bareissDet`,
  `PaperLib.Computability.bareissConsistent`, `PaperLib.Computability.bareissTopA`,
  `PaperLib.Computability.bareissTopB`: state accessors and reduced-system extractors.

## Main results

- `PaperLib.Computability.length_encodeAugMatrix`,
  `PaperLib.Computability.natCodeToInt_encodeAugMatrix_getD`: encoding length and entry decoding.
- `PaperLib.Computability.bareissRun_invariant`: exact bordered-minor loop invariant and
  `(m + 1)! * H ^ (m + 1)` intermediate entry magnitude bound across all iterations.
- `PaperLib.Computability.bareissRun_spec`: full termination specification linking
  `bareissConsistent`, `bareissDet`, `bareissTopA`, and `bareissTopB` to integer feasibility of
  `A *ᵥ x = b`.
- `PaperLib.Computability.computableInPolyTime_bareissRun`,
  `PaperLib.Computability.computableInPolyTime_bareissConsistent`,
  `PaperLib.Computability.computableInPolyTime_bareissRank_unary`,
  `PaperLib.Computability.computableInPolyTime_bareissDetAbs`,
  `PaperLib.Computability.computableInPolyTime_bareissTopA`,
  `PaperLib.Computability.computableInPolyTime_bareissTopB`: deterministic polynomial-time
  computability of Bareiss elimination and all state accessors.

## References

- E. H. Bareiss, *Sylvester's identity and multistep integer-preserving Gaussian elimination*,
  Mathematics of Computation **22** (1968), 565–578, doi:10.1090/S0025-5718-1968-0226829-0.
- J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, Chapter 5.
-/

public section

namespace PaperLib.Computability

open _root_.Computability
open scoped _root_.Matrix

/-! ### 1. Augmented Matrix Encoding and Executable Bareiss State -/

/-- Row-major zigzag list encoding of the augmented integer matrix `[A | b]`. -/
def encodeAugMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : List ℕ :=
  (List.range (m * (n + 1))).map fun idx ↦
    if hi : idx / (n + 1) < m then
      intToNatCode (PaperLib.Matrix.augMatrix A b ⟨idx / (n + 1), hi⟩
        ⟨idx % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
    else 0

/-- Swap indices `r` and `a` on `ℕ`, leaving all other indices fixed. -/
private def swapNat (r a x : ℕ) : ℕ :=
  if x = r then a else if x = a then r else x

/-- Initial Bareiss working state of length `2 + 2 * m * (n + 1)` storing rank `0`, pivot
determinant `1`, and two zigzag-normalized copies of the `m × (n + 1)` augmented matrix `aug`. -/
def bareissInit (m n : ℕ) (aug : List ℕ) : List ℕ :=
  let block := (List.range (m * (n + 1))).map fun idx ↦
    intToNatCode (natCodeToInt (aug.getD idx 0))
  0 :: intToNatCode 1 :: (block ++ block)

/-- Single fraction-free Bareiss elimination step with full pivoting over rows `≥ r` and
columns `r ≤ q < n`. If no nonzero pivot exists, the state is returned unchanged. -/
def bareissStep (m n : ℕ) (st : List ℕ) : List ℕ :=
  let r := clampBinToUnary m (st.getD 0 0)
  let N := m * (n + 1)
  let pivIdx := findFirstLt (m * n) fun l ↦
    let p := l / n
    let q := l % n
    decide (r ≤ p) && decide (r ≤ q) &&
      !(decide (natCodeToInt (st.getD (2 + p * (n + 1) + q) 0) = 0))
  if pivIdx = m * n then st
  else
    let p := pivIdx / n
    let q := pivIdx % n
    let d := natCodeToInt (st.getD 1 0)
    let piv := natCodeToInt (st.getD (2 + p * (n + 1) + q) 0)
    let mBlock := (List.range N).map fun idx ↦
      let i := idx / (n + 1)
      let j := idx % (n + 1)
      let si := swapNat r p i
      let sj := swapNat r q j
      if decide (r < i) && decide (r < j) then
        let mij := natCodeToInt (st.getD (2 + si * (n + 1) + sj) 0)
        let mir := natCodeToInt (st.getD (2 + si * (n + 1) + q) 0)
        let mrj := natCodeToInt (st.getD (2 + p * (n + 1) + sj) 0)
        intToNatCode ((piv * mij - mir * mrj) / d)
      else
        st.getD (2 + si * (n + 1) + sj) 0
    let xBlock := (List.range N).map fun idx ↦
      let i := idx / (n + 1)
      let j := idx % (n + 1)
      st.getD (2 + N + swapNat r p i * (n + 1) + swapNat r q j) 0
    (r + 1) :: intToNatCode piv :: (mBlock ++ xBlock)

/-- Full fraction-free Bareiss elimination performing `min m n` pivot steps from
`bareissInit m n aug`. -/
def bareissRun (m n : ℕ) (aug : List ℕ) : List ℕ :=
  iterNatList (fun q ↦ bareissStep q.1.1.1.1 q.1.1.1.2 q.2)
    (fun x ↦ bareissInit x.1.1 x.1.2 x.2) ((m, n), aug) (min m n)

/-- Unfolding equality for `bareissRun` in terms of `iterNatList`. -/
theorem bareissRun_eq (m n : ℕ) (aug : List ℕ) :
    bareissRun m n aug =
      iterNatList (fun q ↦ bareissStep q.1.1.1.1 q.1.1.1.2 q.2)
        (fun x ↦ bareissInit x.1.1 x.1.2 x.2) ((m, n), aug) (min m n) := by
  simp [bareissRun]

/-- Current pivot rank stored in a Bareiss working state. -/
def bareissRank (st : List ℕ) : ℕ :=
  st.getD 0 0

/-- Current leading `r × r` pivot determinant stored in a Bareiss working state. -/
def bareissDet (st : List ℕ) : ℤ :=
  natCodeToInt (st.getD 1 0)

/-- Rational consistency check on a Bareiss working state: tests whether every row `r ≤ i < m`
has zero bordered minor in the right-hand side column `n`. -/
def bareissConsistent (m n : ℕ) (st : List ℕ) : Bool :=
  let r := clampBinToUnary m (bareissRank st)
  (List.range m).all fun i ↦
    decide (i < r) || decide (natCodeToInt (st.getD (2 + i * (n + 1) + n) 0) = 0)

/-- Flattened row-major `r × n` zigzag list of the leading `r = min (bareissRank st) m` rows of
the permuted coefficient matrix in the `X'` block. -/
def bareissTopA (m n : ℕ) (st : List ℕ) : List ℕ :=
  let r := clampBinToUnary m (bareissRank st)
  (List.range (r * n)).map fun idx ↦
    st.getD (2 + m * (n + 1) + (idx / n) * (n + 1) + idx % n) 0

/-- Flattened `r`-element zigzag list of the leading `r = min (bareissRank st) m` entries of
the permuted right-hand side vector in column `n` of the `X'` block. -/
def bareissTopB (m n : ℕ) (st : List ℕ) : List ℕ :=
  let r := clampBinToUnary m (bareissRank st)
  (List.range r).map fun i ↦
    st.getD (2 + m * (n + 1) + i * (n + 1) + n) 0

/-! ### 2. Basic List Indexing and Encoding Lemmas -/

private lemma getD_map_range {α : Type*} (N : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private lemma getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {k : ℕ} (hk : k < l₁.length) :
    (l₁ ++ l₂).getD k d = l₁.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (d : α) {k : ℕ}
    (hk : l₁.length ≤ k) :
    (l₁ ++ l₂).getD k d = l₂.getD (k - l₁.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private lemma getD_le_sum (l : List ℕ) (k : ℕ) : l.getD k 0 ≤ l.sum := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[k]? with
  | none => exact Nat.zero_le _
  | some v => exact List.le_sum_of_mem (List.mem_of_getElem? h)

private lemma rowCol_lt {m w i j : ℕ} (hi : i < m) (hj : j < w) :
    i * w + j < m * w := by
  have h1 : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right w hi
  have h2 : i * w + j < i * w + w := Nat.add_lt_add_left hj (i * w)
  linarith

private lemma rowCol_div {w i j : ℕ} (hj : j < w) : (i * w + j) / w = i := by
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le j) hj
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hj, Nat.zero_add]

private lemma rowCol_mod {w i j : ℕ} (hj : j < w) : (i * w + j) % w = j := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

private lemma swapNat_lt {N r a x : ℕ} (hr : r < N) (ha : a < N) (hx : x < N) :
    swapNat r a x < N := by
  unfold swapNat
  split_ifs <;> assumption

private lemma swapNat_eq_equivSwap {N : ℕ} (r a x : Fin N) :
    swapNat r.1 a.1 x.1 = (Equiv.swap r a x).1 := by
  unfold swapNat
  by_cases hxr : x = r
  · subst hxr; simp
  · have hxr' : x.1 ≠ r.1 := fun h ↦ hxr (Fin.ext h)
    by_cases hxa : x = a
    · subst hxa; simp [hxr']
    · have hxa' : x.1 ≠ a.1 := fun h ↦ hxa (Fin.ext h)
      simp [hxr', hxa', Equiv.swap_apply_of_ne_of_ne hxr hxa]

/-- Length of the flattened augmented matrix encoding `encodeAugMatrix A b`. -/
@[simp, grind =]
theorem length_encodeAugMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    (encodeAugMatrix A b).length = m * (n + 1) := by
  simp [encodeAugMatrix]

/-- Entry access of `encodeAugMatrix A b` at row `i` and column `j`. -/
theorem encodeAugMatrix_getD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (i : Fin m) (j : Fin (n + 1)) :
    (encodeAugMatrix A b).getD (i.1 * (n + 1) + j.1) 0 =
      intToNatCode (PaperLib.Matrix.augMatrix A b i j) := by
  have hlt : i.1 * (n + 1) + j.1 < m * (n + 1) := rowCol_lt i.2 j.2
  have hdiv : (i.1 * (n + 1) + j.1) / (n + 1) = i.1 := rowCol_div j.2
  have hmod : (i.1 * (n + 1) + j.1) % (n + 1) = j.1 := rowCol_mod j.2
  rw [encodeAugMatrix, getD_map_range _ _ _ hlt]
  have hi : (i.1 * (n + 1) + j.1) / (n + 1) < m := by rw [hdiv]; exact i.2
  simp only [hi, ↓reduceDIte]
  congr 2
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Entry decoding of `encodeAugMatrix A b` at row `i` and column `j`. -/
theorem natCodeToInt_encodeAugMatrix_getD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) (i : Fin m) (j : Fin (n + 1)) :
    natCodeToInt ((encodeAugMatrix A b).getD (i.1 * (n + 1) + j.1) 0) =
      PaperLib.Matrix.augMatrix A b i j := by
  rw [encodeAugMatrix_getD, natCodeToInt_intToNatCode]

/-! ### 3. Bareiss Loop Invariant and Termination Specification -/

private lemma bound_mono_minor {m k H : ℕ} (hH : 1 ≤ H) (hk : k ≤ m + 1) :
    k.factorial * H ^ k ≤ (m + 1).factorial * H ^ (m + 1) :=
  Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right hH hk)

private lemma le_minor_bound_of_le_H {m H x : ℕ} (hH : 1 ≤ H) (hx : x ≤ H) :
    x ≤ (m + 1).factorial * H ^ (m + 1) := by
  calc
    x ≤ H := hx
    _ = 1 * H ^ 1 := by simp
    _ ≤ (m + 1).factorial * H ^ (m + 1) :=
      Nat.mul_le_mul (Nat.factorial_pos _) (Nat.pow_le_pow_right hH (Nat.succ_pos m))

private lemma le_minor_bound_of_le_m {m H r : ℕ} (hH : 1 ≤ H) (hr : r ≤ m) :
    r ≤ 2 * ((m + 1).factorial * H ^ (m + 1)) + 1 := by
  have h1 : r ≤ (m + 1).factorial := le_trans (Nat.le_succ_of_le hr) (Nat.self_le_factorial _)
  have h2 : 1 ≤ H ^ (m + 1) := Nat.one_le_pow _ _ hH
  have h3 : (m + 1).factorial ≤ (m + 1).factorial * H ^ (m + 1) := Nat.le_mul_of_pos_right _ h2
  omega

private def BareissInv (m n : ℕ) (X : Matrix (Fin m) (Fin (n + 1)) ℤ) (H t : ℕ)
    (ht : t ≤ min m n) (s : List ℕ) : Prop :=
  s.length = 2 + 2 * m * (n + 1) ∧
  (∀ v ∈ s, v ≤ 2 * ((m + 1).factorial * H ^ (m + 1)) + 1) ∧
  ∃ (σ : Equiv.Perm (Fin m)) (τ₀ : Equiv.Perm (Fin n))
    (τ : Equiv.Perm (Fin (n + 1))) (hr_t : bareissRank s ≤ t),
    (∀ j : Fin n, τ j.castSucc = (τ₀ j).castSucc) ∧
    τ (Fin.last n) = Fin.last n ∧
    bareissDet s = PaperLib.Matrix.leadingMinor (X.submatrix σ τ) (bareissRank s)
      (le_trans hr_t (le_trans ht (min_le_left m n)))
      (le_trans hr_t (le_trans ht (min_le_right m n))) ∧
    bareissDet s ≠ 0 ∧
    (∀ (i : Fin m) (j : Fin (n + 1)),
      natCodeToInt (s.getD (2 + m * (n + 1) + i.1 * (n + 1) + j.1) 0) = X (σ i) (τ j)) ∧
    (∀ (i : Fin m) (j : Fin (n + 1)), bareissRank s ≤ i.1 → bareissRank s ≤ j.1 →
      natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0) =
        PaperLib.Matrix.borderedMinor (X.submatrix σ τ) (bareissRank s)
          (le_trans hr_t (le_trans ht (min_le_left m n)))
          (le_trans hr_t (le_trans ht (min_le_right m n))) i j) ∧
    (bareissDet s).natAbs ≤ (m + 1).factorial * H ^ (m + 1) ∧
    (∀ (i : Fin m) (j : Fin (n + 1)),
      (natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0)).natAbs ≤
        (m + 1).factorial * H ^ (m + 1)) ∧
    (∀ (i : Fin m) (j : Fin (n + 1)),
      (natCodeToInt (s.getD (2 + m * (n + 1) + i.1 * (n + 1) + j.1) 0)).natAbs ≤
        (m + 1).factorial * H ^ (m + 1)) ∧
    (bareissRank s < t → ∀ (i : Fin m) (j : Fin n), bareissRank s ≤ i.1 → bareissRank s ≤ j.1 →
      natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0) = 0)

private lemma bareissInit_inv (m n : ℕ) (aug : List ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hX : ∀ (i : Fin m) (j : Fin (n + 1)),
      (natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)).natAbs ≤ H) :
    BareissInv m n
      (Matrix.of fun i j ↦ natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0))
      H 0 (Nat.zero_le _) (bareissInit m n aug) := by
  let X : Matrix (Fin m) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j ↦ natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)
  let B : ℕ := (m + 1).factorial * H ^ (m + 1)
  have h1_le_B : 1 ≤ B := le_minor_bound_of_le_H hH hH
  let block := (List.range (m * (n + 1))).map fun idx ↦
    intToNatCode (natCodeToInt (aug.getD idx 0))
  have hblock_len : block.length = m * (n + 1) := by simp [block]
  have hblock_mem : ∀ v ∈ block, v ≤ 2 * B + 1 := by
    intro v hv
    simp only [block, List.mem_map, List.mem_range] at hv
    rcases hv with ⟨idx, hidx, rfl⟩
    have hi : idx / (n + 1) < m := Nat.div_lt_of_lt_mul (by linarith)
    have hj : idx % (n + 1) < n + 1 := Nat.mod_lt idx (Nat.succ_pos n)
    have hidx_eq : idx / (n + 1) * (n + 1) + idx % (n + 1) = idx := by
      linarith [Nat.div_add_mod idx (n + 1)]
    have hleH : (natCodeToInt (aug.getD idx 0)).natAbs ≤ H := by
      rw [← hidx_eq]
      exact hX ⟨idx / (n + 1), hi⟩ ⟨idx % (n + 1), hj⟩
    have hleB : (natCodeToInt (aug.getD idx 0)).natAbs ≤ B :=
      le_minor_bound_of_le_H hH hleH
    exact le_trans (intToNatCode_le _) (by omega)
  have hlen : (bareissInit m n aug).length = 2 + 2 * m * (n + 1) := by
    simp only [bareissInit, List.length_cons, List.length_append, List.length_map,
      List.length_range]
    ring
  have hmem : ∀ v ∈ bareissInit m n aug, v ≤ 2 * B + 1 := by
    intro v hv
    simp only [bareissInit, List.mem_cons, List.mem_append] at hv
    rcases hv with rfl | rfl | hv | hv
    · exact Nat.zero_le _
    · exact le_trans (intToNatCode_le 1) (by omega)
    · exact hblock_mem v hv
    · exact hblock_mem v hv
  have hgetM : ∀ (i : Fin m) (j : Fin (n + 1)),
      natCodeToInt ((bareissInit m n aug).getD (2 + i.1 * (n + 1) + j.1) 0) = X i j := by
    intro i j
    have hlt : i.1 * (n + 1) + j.1 < m * (n + 1) := rowCol_lt i.2 j.2
    have hidx : 2 + i.1 * (n + 1) + j.1 = (i.1 * (n + 1) + j.1) + 2 := by omega
    rw [hidx]
    change natCodeToInt ((0 :: intToNatCode 1 :: (block ++ block)).getD
      ((i.1 * (n + 1) + j.1) + 2) 0) = X i j
    simp only [List.getD_cons_succ]
    rw [getD_append_left block block 0 (by rw [hblock_len]; exact hlt)]
    simp only [block, getD_map_range _ _ _ hlt, natCodeToInt_intToNatCode, X, Matrix.of_apply]
  have hgetX : ∀ (i : Fin m) (j : Fin (n + 1)),
      natCodeToInt ((bareissInit m n aug).getD (2 + m * (n + 1) + i.1 * (n + 1) + j.1) 0) =
        X i j := by
    intro i j
    have hlt : i.1 * (n + 1) + j.1 < m * (n + 1) := rowCol_lt i.2 j.2
    have hidx : 2 + m * (n + 1) + i.1 * (n + 1) + j.1 =
        (m * (n + 1) + (i.1 * (n + 1) + j.1)) + 2 := by omega
    rw [hidx]
    change natCodeToInt ((0 :: intToNatCode 1 :: (block ++ block)).getD
      ((m * (n + 1) + (i.1 * (n + 1) + j.1)) + 2) 0) = X i j
    simp only [List.getD_cons_succ]
    rw [getD_append_right block block 0 (by rw [hblock_len]; exact Nat.le_add_right _ _),
      hblock_len, Nat.add_sub_cancel_left]
    simp only [block, getD_map_range _ _ _ hlt, natCodeToInt_intToNatCode, X, Matrix.of_apply]
  refine ⟨hlen, hmem, 1, 1, 1, by simp [bareissRank, bareissInit], fun _ ↦ rfl, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, fun h ↦ by simp [bareissRank, bareissInit] at h⟩
  · simp [bareissDet, bareissRank, bareissInit]
  · simp [bareissDet, bareissInit]
  · exact hgetX
  · intro i j _ _
    rw [hgetM i j]
    simp [bareissRank, bareissInit, X]
  · simp only [bareissDet, bareissInit, List.getD_cons_succ, List.getD_cons_zero,
      natCodeToInt_intToNatCode]
    simpa using h1_le_B
  · intro i j
    rw [hgetM i j]
    exact le_minor_bound_of_le_H hH (hX i j)
  · intro i j
    rw [hgetX i j]
    exact le_minor_bound_of_le_H hH (hX i j)

private lemma bareissStep_inv {m n : ℕ} {X : Matrix (Fin m) (Fin (n + 1)) ℤ}
    {H t : ℕ} (hH : 1 ≤ H) (hX : ∀ (i : Fin m) (j : Fin (n + 1)), (X i j).natAbs ≤ H)
    (ht : t + 1 ≤ min m n) {st : List ℕ}
    (hinv : BareissInv m n X H t (Nat.le_of_succ_le ht) st) :
    BareissInv m n X H (t + 1) ht (bareissStep m n st) := by
  let B : ℕ := (m + 1).factorial * H ^ (m + 1)
  have ht_prev : t ≤ min m n := Nat.le_of_succ_le ht
  rcases hinv with ⟨hlen, hmem, σ, τ₀, τ, hr_t, hτ_cast, hτ_last, hd_eq, hd_ne, hX', hM,
    hd_abs, hM_abs, hX'_abs, hzero⟩
  set r := bareissRank st
  have hr_m : r ≤ m := le_trans hr_t (le_trans ht_prev (min_le_left m n))
  have hr_n : r ≤ n := le_trans hr_t (le_trans ht_prev (min_le_right m n))
  have hclamp : clampBinToUnary m (st.getD 0 0) = r := by
    rw [clampBinToUnary_eq_min]
    exact Nat.min_eq_left hr_m
  let pred : ℕ → Bool := fun l ↦
    let p := l / n
    let q := l % n
    decide (r ≤ p) && decide (r ≤ q) &&
      !(decide (natCodeToInt (st.getD (2 + p * (n + 1) + q) 0) = 0))
  set pivIdx := findFirstLt (m * n) pred
  have hpivIdx_le : pivIdx ≤ m * n := findFirstLt_le (m * n) pred
  by_cases hpiv_end : pivIdx = m * n
  · have hst_eq : bareissStep m n st = st := by
      unfold bareissStep
      dsimp only
      rw [hclamp]
      change (if pivIdx = m * n then st else _) = st
      exact ite_eq_left_iff.mpr fun h ↦ absurd hpiv_end h
    rw [hst_eq]
    refine ⟨hlen, hmem, σ, τ₀, τ, Nat.le_succ_of_le hr_t, hτ_cast, hτ_last, hd_eq, hd_ne,
      hX', hM, hd_abs, hM_abs, hX'_abs, ?_⟩
    intro _ i j hi hj
    by_contra hne
    have hlt_mn : i.1 * n + j.1 < m * n := rowCol_lt i.2 j.2
    have hpred_true : pred (i.1 * n + j.1) = true := by
      dsimp only [pred]
      rw [rowCol_div j.2, rowCol_mod j.2, decide_eq_true hi, decide_eq_true hj,
        decide_eq_false hne]
      rfl
    have hspec := (findFirstLt_spec (m * n) pred).1 ⟨i.1 * n + j.1, hlt_mn, hpred_true⟩
    exact absurd hpiv_end (ne_of_lt hspec.1)
  · have hpiv_lt : pivIdx < m * n := lt_of_le_of_ne hpivIdx_le hpiv_end
    have hpred_piv : pred pivIdx = true := by
      by_contra hnot
      have hex : ∃ k < m * n, pred k = true := by
        by_contra hno
        push Not at hno
        have hall : ∀ k < m * n, pred k = false := fun k hk ↦ by
          cases hpk : pred k
          · rfl
          · exact absurd hpk (hno k hk)
        exact hpiv_end ((findFirstLt_spec (m * n) pred).2 hall)
      exact hnot ((findFirstLt_spec (m * n) pred).1 hex).2.1
    have hn_pos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hpiv_lt
      · exact hn
    set p := pivIdx / n
    set q := pivIdx % n
    have hp_lt : p < m := Nat.div_lt_of_lt_mul (by linarith)
    have hq_lt : q < n := Nat.mod_lt pivIdx hn_pos
    have hp_ge : (r ≤ p ∧ r ≤ q) ∧
        natCodeToInt (st.getD (2 + p * (n + 1) + q) 0) ≠ 0 := by
      simpa [pred, p, q] using hpred_piv
    rcases hp_ge with ⟨⟨hr_le_p, hr_le_q⟩, hpiv_ne⟩
    have hr_eq_t : r = t := by
      by_contra hne_t
      exact hpiv_ne (hzero (lt_of_le_of_ne hr_t hne_t) ⟨p, hp_lt⟩ ⟨q, hq_lt⟩ hr_le_p hr_le_q)
    have hr1_m : r + 1 ≤ m := by have := le_trans ht (min_le_left m n); omega
    have hr1_n : r + 1 ≤ n := by have := le_trans ht (min_le_right m n); omega
    have hr_lt_m : r < m := Nat.lt_of_succ_le hr1_m
    have hr_lt_n : r < n := Nat.lt_of_succ_le hr1_n
    let N := m * (n + 1)
    set d := natCodeToInt (st.getD 1 0)
    set piv := natCodeToInt (st.getD (2 + p * (n + 1) + q) 0)
    let mBlock := (List.range N).map fun idx ↦
      let i := idx / (n + 1)
      let j := idx % (n + 1)
      let si := swapNat r p i
      let sj := swapNat r q j
      if decide (r < i) && decide (r < j) then
        let mij := natCodeToInt (st.getD (2 + si * (n + 1) + sj) 0)
        let mir := natCodeToInt (st.getD (2 + si * (n + 1) + q) 0)
        let mrj := natCodeToInt (st.getD (2 + p * (n + 1) + sj) 0)
        intToNatCode ((piv * mij - mir * mrj) / d)
      else
        st.getD (2 + si * (n + 1) + sj) 0
    let xBlock := (List.range N).map fun idx ↦
      let i := idx / (n + 1)
      let j := idx % (n + 1)
      st.getD (2 + N + swapNat r p i * (n + 1) + swapNat r q j) 0
    have hst'_eq : bareissStep m n st = (r + 1) :: intToNatCode piv :: (mBlock ++ xBlock) := by
      unfold bareissStep
      dsimp only
      rw [hclamp]
      change (if pivIdx = m * n then st else _) = _
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hpiv_end
    rw [hst'_eq]
    have hmBlock_len : mBlock.length = N := by simp [mBlock]
    have hxBlock_len : xBlock.length = N := by simp [xBlock]
    let rFinM : Fin m := ⟨r, hr_lt_m⟩
    let pFinM : Fin m := ⟨p, hp_lt⟩
    let rFinN : Fin n := ⟨r, hr_lt_n⟩
    let qFinN : Fin n := ⟨q, hq_lt⟩
    let rFinN1 : Fin (n + 1) := rFinN.castSucc
    let qFinN1 : Fin (n + 1) := qFinN.castSucc
    let σ' : Equiv.Perm (Fin m) := σ * Equiv.swap rFinM pFinM
    let τ₀' : Equiv.Perm (Fin n) := τ₀ * Equiv.swap rFinN qFinN
    let τ' : Equiv.Perm (Fin (n + 1)) := τ * Equiv.swap rFinN1 qFinN1
    have hτ'_cast : ∀ j : Fin n, τ' j.castSucc = (τ₀' j).castSucc := fun j ↦ by
      simp only [τ', τ₀', Equiv.Perm.mul_apply]
      have hsw : Equiv.swap rFinN1 qFinN1 j.castSucc = (Equiv.swap rFinN qFinN j).castSucc := by
        apply Fin.ext
        have h1 := swapNat_eq_equivSwap rFinN1 qFinN1 j.castSucc
        have h2 := swapNat_eq_equivSwap rFinN qFinN j
        rw [Fin.val_castSucc, ← h1, ← h2]
        rfl
      rw [hsw, hτ_cast]
    have hτ'_last : τ' (Fin.last n) = Fin.last n := by
      simp only [τ', Equiv.Perm.mul_apply]
      have hne1 : Fin.last n ≠ rFinN1 := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [rFinN1, rFinN] at this; omega
      have hne2 : Fin.last n ≠ qFinN1 := fun h ↦ by
        have := congr_arg Fin.val h; dsimp [qFinN1, qFinN] at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, hτ_last]
    have hsub_eq : X.submatrix σ' τ' =
        (X.submatrix σ τ).submatrix (Equiv.swap rFinM pFinM) (Equiv.swap rFinN1 qFinN1) := by
      ext i j; rfl
    have hlead_pres : PaperLib.Matrix.leadingMinor (X.submatrix σ' τ') r hr_m hr_n = d := by
      rw [hsub_eq]
      exact (PaperLib.Matrix.leadingMinor_submatrix_swap (X.submatrix σ τ) hr_lt_m hr_n
        pFinM hr_le_p qFinN1 hr_le_q).trans hd_eq.symm
    have hbm_swap : ∀ (i : Fin m) (j : Fin (n + 1)), r ≤ i.1 → r ≤ j.1 →
        natCodeToInt (st.getD (2 + swapNat r p i.1 * (n + 1) + swapNat r q j.1) 0) =
          PaperLib.Matrix.borderedMinor (X.submatrix σ' τ') r hr_m hr_n i j := by
      intro i j hi hj
      have hsi_eq : swapNat r p i.1 = (Equiv.swap rFinM pFinM i).1 :=
        swapNat_eq_equivSwap rFinM pFinM i
      have hsj_eq : swapNat r q j.1 = (Equiv.swap rFinN1 qFinN1 j).1 :=
        swapNat_eq_equivSwap rFinN1 qFinN1 j
      have hsi_ge : r ≤ (Equiv.swap rFinM pFinM i).1 := by
        rw [← hsi_eq]; unfold swapNat; split_ifs <;> omega
      have hsj_ge : r ≤ (Equiv.swap rFinN1 qFinN1 j).1 := by
        rw [← hsj_eq]; unfold swapNat; split_ifs <;> omega
      rw [hsi_eq, hsj_eq, hM (Equiv.swap rFinM pFinM i) (Equiv.swap rFinN1 qFinN1 j)
        hsi_ge hsj_ge, hsub_eq]
      exact (PaperLib.Matrix.borderedMinor_submatrix_swap (X.submatrix σ τ) hr_lt_m hr_n
        pFinM hr_le_p qFinN1 hr_le_q i j).symm
    have hsr : swapNat r p r = p := by simp [swapNat]
    have hsq : swapNat r q r = q := by simp [swapNat]
    have hpiv_bm : piv =
        PaperLib.Matrix.borderedMinor (X.submatrix σ' τ') r hr_m hr_n rFinM rFinN1 := by
      have h := hbm_swap rFinM rFinN1 le_rfl le_rfl
      simpa [rFinM, rFinN1, rFinN, hsr, hsq, piv] using h
    have hpiv_eq : piv = PaperLib.Matrix.leadingMinor (X.submatrix σ' τ') (r + 1) hr1_m hr1_n := by
      rw [PaperLib.Matrix.leadingMinor_succ (X.submatrix σ' τ') hr1_m hr1_n]
      exact hpiv_bm
    have hmBlock_gt : ∀ (i : Fin m) (j : Fin (n + 1)), r < i.1 → r < j.1 →
        natCodeToInt (mBlock.getD (i.1 * (n + 1) + j.1) 0) =
          PaperLib.Matrix.borderedMinor (X.submatrix σ' τ') (r + 1) hr1_m hr1_n i j := by
      intro i j hi hj
      have hlt : i.1 * (n + 1) + j.1 < N := rowCol_lt i.2 j.2
      rw [getD_map_range N _ 0 hlt]
      simp only [rowCol_div j.2, rowCol_mod j.2, hi, hj, decide_true, Bool.and_self, ↓reduceIte,
        natCodeToInt_intToNatCode]
      have hdj := PaperLib.Matrix.desnanotJacobi_borderedMinor (X.submatrix σ' τ') hr1_m hr1_n
        (by rw [hlead_pres]; exact hd_ne) i j
      have hmij := hbm_swap i j (le_of_lt hi) (le_of_lt hj)
      have hmir : natCodeToInt (st.getD (2 + swapNat r p i.1 * (n + 1) + q) 0) =
          PaperLib.Matrix.borderedMinor (X.submatrix σ' τ') r hr_m hr_n i rFinN1 := by
        simpa [rFinN1, rFinN, hsq] using hbm_swap i rFinN1 (le_of_lt hi) le_rfl
      have hmrj : natCodeToInt (st.getD (2 + p * (n + 1) + swapNat r q j.1) 0) =
          PaperLib.Matrix.borderedMinor (X.submatrix σ' τ') r hr_m hr_n rFinM j := by
        simpa [rFinM, hsr] using hbm_swap rFinM j le_rfl (le_of_lt hj)
      rw [hlead_pres] at hdj
      have hnum : piv * natCodeToInt (st.getD (2 + swapNat r p i.1 * (n + 1) + swapNat r q j.1) 0) -
          natCodeToInt (st.getD (2 + swapNat r p i.1 * (n + 1) + q) 0) *
            natCodeToInt (st.getD (2 + p * (n + 1) + swapNat r q j.1) 0) =
          d * PaperLib.Matrix.borderedMinor (X.submatrix σ' τ') (r + 1) hr1_m hr1_n i j := by
        rw [hpiv_bm, hmij, hmir, hmrj]
        exact hdj.symm
      rw [hnum]
      exact Int.mul_ediv_cancel_left _ hd_ne
    have hX'_entries : ∀ (a : Fin m) (c : Fin (n + 1)), (X.submatrix σ' τ' a c).natAbs ≤ H :=
      fun a c ↦ hX (σ' a) (τ' c)
    have hmBlock_abs : ∀ (i : Fin m) (j : Fin (n + 1)),
        (natCodeToInt (mBlock.getD (i.1 * (n + 1) + j.1) 0)).natAbs ≤ B := by
      intro i j
      by_cases hgt : r < i.1 ∧ r < j.1
      · rw [hmBlock_gt i j hgt.1 hgt.2]
        exact le_trans (PaperLib.Matrix.natAbs_borderedMinor_le _ hr1_m hr1_n i j H hX'_entries)
          (bound_mono_minor hH (by omega))
      · have hlt : i.1 * (n + 1) + j.1 < N := rowCol_lt i.2 j.2
        rw [getD_map_range N _ 0 hlt]
        have hcond : (decide (r < i.1) && decide (r < j.1)) = false := by
          by_cases hi : r < i.1
          · have hj : ¬ r < j.1 := fun hj ↦ hgt ⟨hi, hj⟩
            simp [hi, hj]
          · simp [hi]
        simp only [rowCol_div j.2, rowCol_mod j.2, hcond, Bool.false_eq_true, ↓reduceIte]
        exact hM_abs ⟨swapNat r p i.1, swapNat_lt hr_lt_m hp_lt i.2⟩
          ⟨swapNat r q j.1, swapNat_lt (Nat.lt_succ_of_lt hr_lt_n) (Nat.lt_succ_of_lt hq_lt) j.2⟩
    have h2N : 2 * m * (n + 1) = 2 * N := by dsimp [N]; ring
    have hmBlock_mem : ∀ v ∈ mBlock, v ≤ 2 * B + 1 := by
      intro v hv
      simp only [mBlock, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨idx, hidx, rfl⟩
      have hi : idx / (n + 1) < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      have hj : idx % (n + 1) < n + 1 := Nat.mod_lt idx (Nat.succ_pos n)
      by_cases hgt : (decide (r < idx / (n + 1)) && decide (r < idx % (n + 1))) = true
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
        have hgt' : r < idx / (n + 1) ∧ r < idx % (n + 1) := by simpa using hgt
        have hval := hmBlock_abs ⟨idx / (n + 1), hi⟩ ⟨idx % (n + 1), hj⟩
        have hget : mBlock.getD (idx / (n + 1) * (n + 1) + idx % (n + 1)) 0 =
            intToNatCode ((piv * natCodeToInt (st.getD
              (2 + swapNat r p (idx / (n + 1)) * (n + 1) + swapNat r q (idx % (n + 1))) 0) -
              natCodeToInt (st.getD (2 + swapNat r p (idx / (n + 1)) * (n + 1) + q) 0) *
              natCodeToInt (st.getD (2 + p * (n + 1) + swapNat r q (idx % (n + 1))) 0)) / d) := by
          rw [getD_map_range N _ 0 (rowCol_lt hi hj)]
          simp only [rowCol_div hj, rowCol_mod hj, hgt'.1, hgt'.2, decide_true, Bool.and_self,
            ↓reduceIte]
        rw [hget, natCodeToInt_intToNatCode] at hval
        exact le_trans (intToNatCode_le _) (by omega)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
        have hsi : swapNat r p (idx / (n + 1)) < m := swapNat_lt hr_lt_m hp_lt hi
        have hsj : swapNat r q (idx % (n + 1)) < n + 1 :=
          swapNat_lt (Nat.lt_succ_of_lt hr_lt_n) (Nat.lt_succ_of_lt hq_lt) hj
        have hk_lt : 2 + swapNat r p (idx / (n + 1)) * (n + 1) + swapNat r q (idx % (n + 1)) <
            st.length := by
          rw [hlen, h2N]; have hrc : swapNat r p (idx / (n + 1)) * (n + 1) +
            swapNat r q (idx % (n + 1)) < N := rowCol_lt hsi hsj; omega
        rw [List.getD_eq_getElem _ _ hk_lt]
        exact hmem _ (List.getElem_mem hk_lt)
    have hxBlock_mem : ∀ v ∈ xBlock, v ≤ 2 * B + 1 := by
      intro v hv
      simp only [xBlock, List.mem_map, List.mem_range] at hv
      rcases hv with ⟨idx, hidx, rfl⟩
      have hi : idx / (n + 1) < m := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
      have hj : idx % (n + 1) < n + 1 := Nat.mod_lt idx (Nat.succ_pos n)
      have hsi : swapNat r p (idx / (n + 1)) < m := swapNat_lt hr_lt_m hp_lt hi
      have hsj : swapNat r q (idx % (n + 1)) < n + 1 :=
        swapNat_lt (Nat.lt_succ_of_lt hr_lt_n) (Nat.lt_succ_of_lt hq_lt) hj
      have hk_lt : 2 + N + swapNat r p (idx / (n + 1)) * (n + 1) +
          swapNat r q (idx % (n + 1)) < st.length := by
        rw [hlen, h2N]; have hrc : swapNat r p (idx / (n + 1)) * (n + 1) +
          swapNat r q (idx % (n + 1)) < N := rowCol_lt hsi hsj; omega
      rw [List.getD_eq_getElem _ _ hk_lt]
      exact hmem _ (List.getElem_mem hk_lt)
    have hpiv_abs : piv.natAbs ≤ B := hM_abs pFinM qFinN1
    have hlen' : ((r + 1) :: intToNatCode piv :: (mBlock ++ xBlock)).length =
        2 + 2 * m * (n + 1) := by
      simp only [List.length_cons, List.length_append, hmBlock_len, hxBlock_len, N]
      ring
    have hmem' : ∀ v ∈ (r + 1) :: intToNatCode piv :: (mBlock ++ xBlock), v ≤ 2 * B + 1 := by
      intro v hv
      simp only [List.mem_cons, List.mem_append] at hv
      rcases hv with rfl | rfl | hv | hv
      · exact le_minor_bound_of_le_m hH hr1_m
      · exact le_trans (intToNatCode_le piv) (by omega)
      · exact hmBlock_mem v hv
      · exact hxBlock_mem v hv
    refine ⟨hlen', hmem', σ', τ₀', τ', by simp [bareissRank, hr_eq_t], hτ'_cast, hτ'_last,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hlt ↦ by simp [bareissRank, hr_eq_t] at hlt⟩
    · simpa [bareissDet, bareissRank] using hpiv_eq
    · simpa [bareissDet] using hpiv_ne
    · intro i j
      have hlt : i.1 * (n + 1) + j.1 < N := rowCol_lt i.2 j.2
      have hidx : 2 + m * (n + 1) + i.1 * (n + 1) + j.1 =
          (N + (i.1 * (n + 1) + j.1)) + 2 := by omega
      rw [hidx]
      simp only [List.getD_cons_succ]
      rw [getD_append_right mBlock xBlock 0 (by rw [hmBlock_len]; exact Nat.le_add_right _ _),
        hmBlock_len, Nat.add_sub_cancel_left]
      simp only [xBlock, getD_map_range N _ 0 hlt, rowCol_div j.2, rowCol_mod j.2]
      have hsi : swapNat r p i.1 = (Equiv.swap rFinM pFinM i).1 :=
        swapNat_eq_equivSwap rFinM pFinM i
      have hsj : swapNat r q j.1 = (Equiv.swap rFinN1 qFinN1 j).1 :=
        swapNat_eq_equivSwap rFinN1 qFinN1 j
      rw [hsi, hsj]
      exact hX' (Equiv.swap rFinM pFinM i) (Equiv.swap rFinN1 qFinN1 j)
    · intro i j hi hj
      simp only [bareissRank, List.getD_cons_zero] at hi hj ⊢
      have hlt : i.1 * (n + 1) + j.1 < N := rowCol_lt i.2 j.2
      have hidx : 2 + i.1 * (n + 1) + j.1 = (i.1 * (n + 1) + j.1) + 2 := by omega
      rw [hidx]
      simp only [List.getD_cons_succ]
      rw [getD_append_left mBlock xBlock 0 (by rw [hmBlock_len]; exact hlt)]
      exact hmBlock_gt i j (Nat.lt_of_succ_le hi) (Nat.lt_of_succ_le hj)
    · simpa [bareissDet] using hpiv_abs
    · intro i j
      have hlt : i.1 * (n + 1) + j.1 < N := rowCol_lt i.2 j.2
      have hidx : 2 + i.1 * (n + 1) + j.1 = (i.1 * (n + 1) + j.1) + 2 := by omega
      rw [hidx]
      simp only [List.getD_cons_succ]
      rw [getD_append_left mBlock xBlock 0 (by rw [hmBlock_len]; exact hlt)]
      exact hmBlock_abs i j
    · intro i j
      have hlt : i.1 * (n + 1) + j.1 < N := rowCol_lt i.2 j.2
      have hidx : 2 + m * (n + 1) + i.1 * (n + 1) + j.1 =
          (N + (i.1 * (n + 1) + j.1)) + 2 := by omega
      rw [hidx]
      simp only [List.getD_cons_succ]
      rw [getD_append_right mBlock xBlock 0 (by rw [hmBlock_len]; exact Nat.le_add_right _ _),
        hmBlock_len, Nat.add_sub_cancel_left]
      simp only [xBlock, getD_map_range N _ 0 hlt, rowCol_div j.2, rowCol_mod j.2]
      exact hX'_abs ⟨swapNat r p i.1, swapNat_lt hr_lt_m hp_lt i.2⟩
        ⟨swapNat r q j.1, swapNat_lt (Nat.lt_succ_of_lt hr_lt_n) (Nat.lt_succ_of_lt hq_lt) j.2⟩

/-- Exact bordered-minor loop invariant and `(m + 1)! * H ^ (m + 1)` intermediate entry magnitude
bound for `t ≤ min m n` iterations of `bareissStep` on any flattened `m × (n + 1)` integer list. -/
theorem bareissRun_invariant (m n : ℕ) (aug : List ℕ) (H : ℕ) (hH : 1 ≤ H)
    (hX : ∀ (i : Fin m) (j : Fin (n + 1)),
      (natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)).natAbs ≤ H)
    (t : ℕ) (ht : t ≤ min m n) :
    let s := iterNatList (fun q ↦ bareissStep q.1.1.1.1 q.1.1.1.2 q.2)
      (fun x ↦ bareissInit x.1.1 x.1.2 x.2) ((m, n), aug) t
    let X : Matrix (Fin m) (Fin (n + 1)) ℤ :=
      Matrix.of fun i j ↦ natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)
    s.length = 2 + 2 * m * (n + 1) ∧
    (∀ v ∈ s, v ≤ 2 * ((m + 1).factorial * H ^ (m + 1)) + 1) ∧
    ∃ (σ : Equiv.Perm (Fin m)) (τ₀ : Equiv.Perm (Fin n))
      (τ : Equiv.Perm (Fin (n + 1))) (hr_t : bareissRank s ≤ t),
      (∀ j : Fin n, τ j.castSucc = (τ₀ j).castSucc) ∧
      τ (Fin.last n) = Fin.last n ∧
      bareissDet s = PaperLib.Matrix.leadingMinor (X.submatrix σ τ) (bareissRank s)
        (le_trans hr_t (le_trans ht (min_le_left m n)))
        (le_trans hr_t (le_trans ht (min_le_right m n))) ∧
      bareissDet s ≠ 0 ∧
      (∀ (i : Fin m) (j : Fin (n + 1)),
        natCodeToInt (s.getD (2 + m * (n + 1) + i.1 * (n + 1) + j.1) 0) = X (σ i) (τ j)) ∧
      (∀ (i : Fin m) (j : Fin (n + 1)), bareissRank s ≤ i.1 → bareissRank s ≤ j.1 →
        natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0) =
          PaperLib.Matrix.borderedMinor (X.submatrix σ τ) (bareissRank s)
            (le_trans hr_t (le_trans ht (min_le_left m n)))
            (le_trans hr_t (le_trans ht (min_le_right m n))) i j) ∧
      (bareissDet s).natAbs ≤ (m + 1).factorial * H ^ (m + 1) ∧
      (∀ (i : Fin m) (j : Fin (n + 1)),
        (natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0)).natAbs ≤
          (m + 1).factorial * H ^ (m + 1)) ∧
      (∀ (i : Fin m) (j : Fin (n + 1)),
        (natCodeToInt (s.getD (2 + m * (n + 1) + i.1 * (n + 1) + j.1) 0)).natAbs ≤
          (m + 1).factorial * H ^ (m + 1)) ∧
      (bareissRank s < t → ∀ (i : Fin m) (j : Fin n), bareissRank s ≤ i.1 → bareissRank s ≤ j.1 →
        natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0) = 0) := by
  change BareissInv m n
    (Matrix.of fun i j ↦ natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)) H t ht _
  induction t with
  | zero =>
    rw [iterNatList_zero]
    exact bareissInit_inv m n aug H hH hX
  | succ t ih =>
    rw [iterNatList_succ]
    exact bareissStep_inv hH hX ht (ih (Nat.le_of_succ_le ht))

private lemma exists_mulVec_submatrix_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (∃ x : Fin n → ℤ, A *ᵥ x = b) ↔
      (∃ x : Fin n → ℤ, A.submatrix σ τ *ᵥ x = b ∘ σ) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ τ, ?_⟩
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    rw [Equiv.sum_comp τ (fun j ↦ A (σ i) j * x j)]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hx (σ i)
  · rintro ⟨x, hx⟩
    refine ⟨x ∘ τ.symm, ?_⟩
    ext i
    have h := congr_fun hx (σ.symm i)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Equiv.apply_symm_apply] at h ⊢
    rw [← Equiv.sum_comp τ (fun j ↦ A i j * x (τ.symm j))]
    simpa using h

/-- Termination specification of `bareissRun` on `encodeAugMatrix A b`: extracts row and column
permutations `(σ, τ)` putting a nonzero `r × r` determinant in the leading corner, recovers the
top `r` rows of the permuted system via `bareissTopA` and `bareissTopB`, certifies infeasibility
when `bareissConsistent` is `false`, and reduces integer feasibility to the top `r` rows when
`bareissConsistent` is `true`. -/
theorem bareissRun_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) :
    let s := bareissRun m n (encodeAugMatrix A b)
    let r := bareissRank s
    ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (hr_m : r ≤ m) (hr_n : r ≤ n),
      let A' := A.submatrix σ τ
      let b' := b ∘ σ
      let topA : Matrix (Fin r) (Fin n) ℤ :=
        A'.submatrix (fun k : Fin r ↦ ⟨k.1, lt_of_lt_of_le k.2 hr_m⟩) id
      let topB : Fin r → ℤ := fun k ↦ b' ⟨k.1, lt_of_lt_of_le k.2 hr_m⟩
      bareissDet s =
        (topA.submatrix id (fun k : Fin r ↦ ⟨k.1, lt_of_lt_of_le k.2 hr_n⟩)).det ∧
      bareissDet s ≠ 0 ∧
      (∀ (i : Fin r) (j : Fin n),
        natCodeToInt ((bareissTopA m n s).getD (i.1 * n + j.1) 0) = topA i j) ∧
      (∀ (i : Fin r),
        natCodeToInt ((bareissTopB m n s).getD i.1 0) = topB i) ∧
      (bareissConsistent m n s = false → ¬ ∃ x : Fin n → ℤ, A *ᵥ x = b) ∧
      (bareissConsistent m n s = true →
        ((∃ x : Fin n → ℤ, A *ᵥ x = b) ↔ (∃ x : Fin n → ℤ, topA *ᵥ x = topB))) := by
  let aug := encodeAugMatrix A b
  let H := max 1 aug.sum
  have hH : 1 ≤ H := le_max_left 1 aug.sum
  have hX : ∀ (i : Fin m) (j : Fin (n + 1)),
      (natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)).natAbs ≤ H := fun i j ↦
    le_trans (natAbs_natCodeToInt_le _) (le_trans (getD_le_sum aug _) (le_max_right 1 aug.sum))
  rcases bareissRun_invariant m n aug H hH hX (min m n) le_rfl with
    ⟨_, _, σ, τ₀, τ, hr_t, hτ_cast, hτ_last, hd_eq, hd_ne, hX', hM, _, _, _, hzero⟩
  set s := bareissRun m n aug
  set r := bareissRank s
  have hr_m : r ≤ m := le_trans hr_t (min_le_left m n)
  have hr_n : r ≤ n := le_trans hr_t (min_le_right m n)
  let A' := A.submatrix σ τ₀
  let b' := b ∘ σ
  let X : Matrix (Fin m) (Fin (n + 1)) ℤ :=
    Matrix.of fun i j ↦ natCodeToInt (aug.getD (i.1 * (n + 1) + j.1) 0)
  have hX'_s : ∀ (i : Fin m) (j : Fin (n + 1)),
      natCodeToInt (s.getD (2 + m * (n + 1) + i.1 * (n + 1) + j.1) 0) = X (σ i) (τ j) := hX'
  have hM_s : ∀ (i : Fin m) (j : Fin (n + 1)), r ≤ i.1 → r ≤ j.1 →
      natCodeToInt (s.getD (2 + i.1 * (n + 1) + j.1) 0) =
        PaperLib.Matrix.borderedMinor (X.submatrix σ τ) r hr_m hr_n i j := hM
  have hX_eq : X = PaperLib.Matrix.augMatrix A b := by
    ext i j
    exact natCodeToInt_encodeAugMatrix_getD A b i j
  have hX_sub : X.submatrix σ τ = PaperLib.Matrix.augMatrix A' b' := by
    ext i j
    rw [Matrix.submatrix_apply, hX_eq]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [hτ_last, PaperLib.Matrix.augMatrix_last, PaperLib.Matrix.augMatrix_last]
      rfl
    · rw [hτ_cast j', PaperLib.Matrix.augMatrix_castSucc, PaperLib.Matrix.augMatrix_castSucc]
      rfl
  have hd_eq' : bareissDet s = PaperLib.Matrix.leadingMinor (PaperLib.Matrix.augMatrix A' b')
      r hr_m hr_n := by
    rw [← hX_sub]; exact hd_eq
  have hzero_bm : ∀ i : Fin m, r ≤ i.1 → ∀ j : Fin n, r ≤ j.1 →
      PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A' b') r hr_m hr_n i j.castSucc =
        0 := by
    intro i hi j hj
    have hr_lt : r < min m n := lt_min (lt_of_le_of_lt hi i.2) (lt_of_le_of_lt hj j.2)
    rw [← hX_sub, ← hM_s i j.castSucc hi hj]
    exact hzero hr_lt i j hi hj
  have hclamp : clampBinToUnary m r = r := by
    rw [clampBinToUnary_eq_min]; exact Nat.min_eq_left hr_m
  refine ⟨σ, τ₀, hr_m, hr_n, ?_, hd_ne, ?_, ?_, ?_, ?_⟩
  · rw [hd_eq', PaperLib.Matrix.leadingMinor_eq_det, PaperLib.Matrix.leadingSubmatrix_augMatrix]
    congr 1
  · intro i j
    have hlt : i.1 * n + j.1 < r * n := rowCol_lt i.2 j.2
    simp only [bareissTopA, r, hclamp, getD_map_range (r * n) _ 0 hlt, rowCol_div j.2,
      rowCol_mod j.2]
    have h := hX'_s ⟨i.1, lt_of_lt_of_le i.2 hr_m⟩ j.castSucc
    rw [hX_eq, hτ_cast j, PaperLib.Matrix.augMatrix_castSucc] at h
    simpa [A'] using h
  · intro i
    simp only [bareissTopB, r, hclamp, getD_map_range r _ 0 i.2]
    have h := hX'_s ⟨i.1, lt_of_lt_of_le i.2 hr_m⟩ (Fin.last n)
    rw [hX_eq, hτ_last, PaperLib.Matrix.augMatrix_last] at h
    simpa [b'] using h
  · intro hfalse
    simp only [bareissConsistent, r, hclamp, List.all_eq_false, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq, not_or] at hfalse
    rcases hfalse with ⟨i, hi_lt, hi_not_lt, hne⟩
    have hi_ge : r ≤ i := Nat.le_of_not_lt hi_not_lt
    have hbm_ne : PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A' b')
        r hr_m hr_n ⟨i, hi_lt⟩ (Fin.last n) ≠ 0 := by
      rw [← hX_sub, ← hM_s ⟨i, hi_lt⟩ (Fin.last n) hi_ge hr_n]
      exact hne
    rw [exists_mulVec_submatrix_iff A b σ τ₀]
    exact PaperLib.Matrix.not_exists_int_mulVec_of_borderedMinor_rhs_ne_zero A' b' hr_m hr_n
      (hd_eq' ▸ hd_ne) hzero_bm ⟨⟨i, hi_lt⟩, hi_ge, hbm_ne⟩
  · intro htrue
    simp only [bareissConsistent, r, hclamp, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, decide_eq_true_eq] at htrue
    have hrhs : ∀ i : Fin m, r ≤ i.1 →
        PaperLib.Matrix.borderedMinor (PaperLib.Matrix.augMatrix A' b') r hr_m hr_n i
          (Fin.last n) = 0 := by
      intro i hi
      rcases htrue i.1 i.2 with hlt | h0
      · exact absurd hlt (not_lt_of_ge hi)
      · rw [← hX_sub, ← hM_s i (Fin.last n) hi hr_n]
        exact h0
    rw [exists_mulVec_submatrix_iff A b σ τ₀]
    exact PaperLib.Matrix.exists_int_mulVec_iff_topRows A' b' hr_m hr_n
      (hd_eq' ▸ hd_ne) hzero_bm hrhs

/-! ### 4. Polynomial-Time Computability -/

section PolyTime

private lemma pfst {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pid {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] :
    ComputableInPolyTime ea ea id :=
  computableInPolyTime_id ea

private lemma paddU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmulU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdivU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmodU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma pleU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma pltU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peqU {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pswapNat {α αΓ : Type} {ea : α → List αΓ} {r a y : α → ℕ}
    (hr : ComputableInPolyTime ea unaryUnit r) (ha : ComputableInPolyTime ea unaryUnit a)
    (hy : ComputableInPolyTime ea unaryUnit y) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ swapNat (r x) (a x) (y x)) :=
  (ComputableInPolyTime.ite (peqU hy hr) ha
    (ComputableInPolyTime.ite (peqU hy ha) hr hy)).of_eq fun x ↦ by
      simp [swapNat]

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {l : α → List ℕ} {k : α → ℕ}
    (hl : ComputableInPolyTime ea encodeBinaryNatList l)
    (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (l x).getD (k x) 0) :=
  (hl.prodMk hk).comp computableInPolyTime_getD_binNatList

private lemma pconsNat {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNatList g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_cons_binNatList

private abbrev bareissEnc :=
  encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList

private lemma pbm : ComputableInPolyTime bareissEnc unaryUnit
    (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.1) := pfst.comp pfst

private lemma pbn : ComputableInPolyTime bareissEnc unaryUnit
    (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2) := pfst.comp psnd

private lemma pbn1 : ComputableInPolyTime bareissEnc unaryUnit
    (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2 + 1) := pbn.comp computableInPolyTime_succ_unary

private lemma pbst : ComputableInPolyTime bareissEnc encodeBinaryNatList
    (fun p : (ℕ × ℕ) × List ℕ ↦ p.2) := psnd

private lemma pbr : ComputableInPolyTime bareissEnc unaryUnit
    (fun p : (ℕ × ℕ) × List ℕ ↦ clampBinToUnary p.1.1 (p.2.getD 0 0)) :=
  computableInPolyTime_clampBinToUnary pbm (pgetD pbst (pconst 0))

private lemma computableInPolyTime_bareissInit :
    ComputableInPolyTime bareissEnc encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissInit p.1.1 p.1.2 p.2) := by
  have hN := pmulU pbm pbn1
  have hEntry : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBinaryNat
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦ intToNatCode (natCodeToInt (q.1.2.getD q.2 0))) :=
    ((pgetD (pfst.comp psnd) psnd).comp computableInPolyTime_natCodeToInt).comp
      computableInPolyTime_intToNatCode
  have hBlock : ComputableInPolyTime bareissEnc encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦
        (List.range (p.1.1 * (p.1.2 + 1))).map fun idx ↦
          intToNatCode (natCodeToInt (p.2.getD idx 0))) :=
    computableInPolyTime_build_binNatList hN hEntry
  exact pconsNat (pconst 0)
    (pconsNat (pconst (intToNatCode 1))
      ((hBlock.prodMk hBlock).comp computableInPolyTime_append_binNatList))

private lemma computableInPolyTime_bareissStep :
    ComputableInPolyTime bareissEnc encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissStep p.1.1 p.1.2 p.2) := by
  have hn := pbn
  have hn1 := pbn1
  have hst := pbst
  have hr := pbr
  have hN := pmulU pbm pbn1
  have hmn := pmulU pbm pbn
  -- Pivot search predicate on `(p, l)`
  have hPred : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBool
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        decide (clampBinToUnary q.1.1.1 (q.1.2.getD 0 0) ≤ q.2 / q.1.1.2) &&
          decide (clampBinToUnary q.1.1.1 (q.1.2.getD 0 0) ≤ q.2 % q.1.1.2) &&
          !(decide (natCodeToInt
            (q.1.2.getD (2 + q.2 / q.1.1.2 * (q.1.1.2 + 1) + q.2 % q.1.1.2) 0) = 0))) := by
    have hq_r := (pfst (eb := unaryUnit)).comp hr
    have hq_n := (pfst (eb := unaryUnit)).comp hn
    have hq_n1 := (pfst (eb := unaryUnit)).comp hn1
    have hq_st := (pfst (eb := unaryUnit)).comp hst
    have hq_p := pdivU psnd hq_n
    have hq_q := pmodU psnd hq_n
    have hq_idx := paddU (paddU (pconst 2) (pmulU hq_p hq_n1)) hq_q
    have hq_val := (pgetD hq_st hq_idx).comp computableInPolyTime_natCodeToInt
    have hq_ne0 := ((hq_val.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_eq_int).not
    exact ((pleU hq_r hq_p).and (pleU hq_r hq_q)).and hq_ne0
  have hpivIdx : ComputableInPolyTime bareissEnc unaryUnit
      (fun p : (ℕ × ℕ) × List ℕ ↦
        findFirstLt (p.1.1 * p.1.2) fun l ↦
          decide (clampBinToUnary p.1.1 (p.2.getD 0 0) ≤ l / p.1.2) &&
            decide (clampBinToUnary p.1.1 (p.2.getD 0 0) ≤ l % p.1.2) &&
            !(decide (natCodeToInt
              (p.2.getD (2 + l / p.1.2 * (p.1.2 + 1) + l % p.1.2) 0) = 0))) :=
    computableInPolyTime_findFirst_lt hmn hPred
  have hp := pdivU hpivIdx hn
  have hq := pmodU hpivIdx hn
  have hd : ComputableInPolyTime bareissEnc encodeSignedBinaryInt
      (fun p : (ℕ × ℕ) × List ℕ ↦ natCodeToInt (p.2.getD 1 0)) :=
    (pgetD hst (pconst 1)).comp computableInPolyTime_natCodeToInt
  have hpiv : ComputableInPolyTime bareissEnc encodeSignedBinaryInt
      (fun p : (ℕ × ℕ) × List ℕ ↦
        natCodeToInt (p.2.getD (2 + (findFirstLt (p.1.1 * p.1.2) fun l ↦
          decide (clampBinToUnary p.1.1 (p.2.getD 0 0) ≤ l / p.1.2) &&
            decide (clampBinToUnary p.1.1 (p.2.getD 0 0) ≤ l % p.1.2) &&
            !(decide (natCodeToInt
              (p.2.getD (2 + l / p.1.2 * (p.1.2 + 1) + l % p.1.2) 0) = 0))) / p.1.2 *
            (p.1.2 + 1) + (findFirstLt (p.1.1 * p.1.2) fun l ↦
          decide (clampBinToUnary p.1.1 (p.2.getD 0 0) ≤ l / p.1.2) &&
            decide (clampBinToUnary p.1.1 (p.2.getD 0 0) ≤ l % p.1.2) &&
            !(decide (natCodeToInt
              (p.2.getD (2 + l / p.1.2 * (p.1.2 + 1) + l % p.1.2) 0) = 0))) % p.1.2) 0)) :=
    (pgetD hst (paddU (paddU (pconst 2) (pmulU hp hn1)) hq)).comp computableInPolyTime_natCodeToInt
  -- Build `mBlock`
  have hmEntry : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBinaryNat
      (fun w : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        let p := w.1
        let r := clampBinToUnary p.1.1 (p.2.getD 0 0)
        let pivIdx := findFirstLt (p.1.1 * p.1.2) fun l ↦
          decide (r ≤ l / p.1.2) && decide (r ≤ l % p.1.2) &&
            !(decide (natCodeToInt
              (p.2.getD (2 + l / p.1.2 * (p.1.2 + 1) + l % p.1.2) 0) = 0))
        let pv := pivIdx / p.1.2
        let qv := pivIdx % p.1.2
        let i := w.2 / (p.1.2 + 1)
        let j := w.2 % (p.1.2 + 1)
        let si := swapNat r pv i
        let sj := swapNat r qv j
        if decide (r < i) && decide (r < j) then
          intToNatCode
            ((natCodeToInt (p.2.getD (2 + pv * (p.1.2 + 1) + qv) 0) *
                natCodeToInt (p.2.getD (2 + si * (p.1.2 + 1) + sj) 0) -
              natCodeToInt (p.2.getD (2 + si * (p.1.2 + 1) + qv) 0) *
                natCodeToInt (p.2.getD (2 + pv * (p.1.2 + 1) + sj) 0)) /
              natCodeToInt (p.2.getD 1 0))
        else
          p.2.getD (2 + si * (p.1.2 + 1) + sj) 0) := by
    have wr := (pfst (eb := unaryUnit)).comp hr
    have wp := (pfst (eb := unaryUnit)).comp hp
    have wq := (pfst (eb := unaryUnit)).comp hq
    have wn1 := (pfst (eb := unaryUnit)).comp hn1
    have wst := (pfst (eb := unaryUnit)).comp hst
    have wd := (pfst (eb := unaryUnit)).comp hd
    have wpiv := (pfst (eb := unaryUnit)).comp hpiv
    have wi := pdivU psnd wn1
    have wj := pmodU psnd wn1
    have wsi := pswapNat wr wp wi
    have wsj := pswapNat wr wq wj
    have wcond := (pltU wr wi).and (pltU wr wj)
    have widx_ij := paddU (paddU (pconst 2) (pmulU wsi wn1)) wsj
    have widx_ir := paddU (paddU (pconst 2) (pmulU wsi wn1)) wq
    have widx_rj := paddU (paddU (pconst 2) (pmulU wp wn1)) wsj
    have wraw_ij := pgetD wst widx_ij
    have wmij := wraw_ij.comp computableInPolyTime_natCodeToInt
    have wmir := (pgetD wst widx_ir).comp computableInPolyTime_natCodeToInt
    have wmrj := (pgetD wst widx_rj).comp computableInPolyTime_natCodeToInt
    have wprod1 := (wpiv.prodMk wmij).comp computableInPolyTime_mul_int
    have wprod2 := (wmir.prodMk wmrj).comp computableInPolyTime_mul_int
    have wdiff := (wprod1.prodMk wprod2).comp computableInPolyTime_sub_int
    have wquot := (wdiff.prodMk wd).comp computableInPolyTime_ediv_int
    exact ComputableInPolyTime.ite wcond (wquot.comp computableInPolyTime_intToNatCode) wraw_ij
  have hmBlock := computableInPolyTime_build_binNatList hN hmEntry
  -- Build `xBlock`
  have hxEntry : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBinaryNat
      (fun w : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        let p := w.1
        let r := clampBinToUnary p.1.1 (p.2.getD 0 0)
        let pivIdx := findFirstLt (p.1.1 * p.1.2) fun l ↦
          decide (r ≤ l / p.1.2) && decide (r ≤ l % p.1.2) &&
            !(decide (natCodeToInt
              (p.2.getD (2 + l / p.1.2 * (p.1.2 + 1) + l % p.1.2) 0) = 0))
        let pv := pivIdx / p.1.2
        let qv := pivIdx % p.1.2
        let i := w.2 / (p.1.2 + 1)
        let j := w.2 % (p.1.2 + 1)
        p.2.getD (2 + p.1.1 * (p.1.2 + 1) + swapNat r pv i * (p.1.2 + 1) +
          swapNat r qv j) 0) := by
    have wr := (pfst (eb := unaryUnit)).comp hr
    have wp := (pfst (eb := unaryUnit)).comp hp
    have wq := (pfst (eb := unaryUnit)).comp hq
    have wn1 := (pfst (eb := unaryUnit)).comp hn1
    have wN := (pfst (eb := unaryUnit)).comp hN
    have wst := (pfst (eb := unaryUnit)).comp hst
    have wi := pdivU psnd wn1
    have wj := pmodU psnd wn1
    have wsi := pswapNat wr wp wi
    have wsj := pswapNat wr wq wj
    have widx := paddU (paddU (paddU (pconst 2) wN) (pmulU wsi wn1)) wsj
    exact pgetD wst widx
  have hxBlock := computableInPolyTime_build_binNatList hN hxEntry
  have hr1Bin : ComputableInPolyTime bareissEnc encodeBinaryNat
      (fun p : (ℕ × ℕ) × List ℕ ↦ clampBinToUnary p.1.1 (p.2.getD 0 0) + 1) :=
    (hr.comp computableInPolyTime_succ_unary).comp computableInPolyTime_unary_to_binary
  have hNew := pconsNat hr1Bin
    (pconsNat (hpiv.comp computableInPolyTime_intToNatCode)
      ((hmBlock.prodMk hxBlock).comp computableInPolyTime_append_binNatList))
  refine (ComputableInPolyTime.ite (peqU hpivIdx hmn) hst hNew).of_eq fun p ↦ ?_
  simp [bareissStep]

/-- Full fraction-free Bareiss elimination `((m, n), aug) ↦ bareissRun m n aug` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_bareissRun :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissRun p.1.1 p.1.2 p.2) := by
  have hm : ComputableInPolyTime bareissEnc unaryUnit (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.1) :=
    pfst.comp pfst
  have hn : ComputableInPolyTime bareissEnc unaryUnit (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2) :=
    pfst.comp psnd
  have hbound : ComputableInPolyTime bareissEnc unaryUnit
      (fun p : (ℕ × ℕ) × List ℕ ↦ min p.1.1 p.1.2) :=
    (ComputableInPolyTime.ite (pleU hm hn) hm hn).of_eq fun p ↦ by
      by_cases h : p.1.1 ≤ p.1.2
      · simp [h]
      · simp [h, Nat.min_eq_right (le_of_not_ge h)]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList bareissEnc unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList
      (fun q : (((ℕ × ℕ) × List ℕ) × ℕ) × List ℕ ↦ bareissStep q.1.1.1.1 q.1.1.1.2 q.2) :=
    (((pfst.comp pfst).comp pfst).prodMk psnd).comp computableInPolyTime_bareissStep
  let S : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 * Polynomial.X + Polynomial.C 2) *
      (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 8)
  refine computableInPolyTime_iterate_natList hbound computableInPolyTime_bareissInit hstep S
    fun ⟨⟨m, n⟩, aug⟩ j hj ↦ ?_
  set L := (bareissEnc ((m, n), aug)).length
  have hL_eq : L = m + n + (encodeBinaryNatList aug).length := by
    simp [L, length_encodeProdList]
  have hmL : m ≤ L := by omega
  have hnL : n ≤ L := by omega
  have haugL : (encodeBinaryNatList aug).length ≤ L := by omega
  let H := max 1 aug.sum
  have hH1 : 1 ≤ H := le_max_left 1 aug.sum
  have hH_le_pow : H ≤ 2 ^ L := by
    have hsum : aug.sum < 2 ^ (encodeBinaryNatList aug).length :=
      sum_lt_two_pow_length_encodeBinaryNatList aug
    have hpow : 2 ^ (encodeBinaryNatList aug).length ≤ 2 ^ L :=
      Nat.pow_le_pow_right (by decide : 0 < 2) haugL
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by decide)
    exact max_le h1 (le_of_lt (lt_of_lt_of_le hsum hpow))
  have hX : ∀ (i : Fin m) (c : Fin (n + 1)),
      (natCodeToInt (aug.getD (i.1 * (n + 1) + c.1) 0)).natAbs ≤ H := fun i c ↦
    le_trans (natAbs_natCodeToInt_le _) (le_trans (getD_le_sum aug _) (le_max_right 1 aug.sum))
  obtain ⟨hlen, hmem, _⟩ := bareissRun_invariant m n aug H hH1 hX j hj
  set s := iterNatList (fun q ↦ bareissStep q.1.1.1.1 q.1.1.1.2 q.2)
    (fun x ↦ bareissInit x.1.1 x.1.2 x.2) ((m, n), aug) j
  set B := 2 * ((m + 1).factorial * H ^ (m + 1)) + 1
  have hB_lt : B < 2 ^ (2 * L ^ 2 + 3 * L + 3) := by
    have hfac : (m + 1).factorial ≤ 2 ^ ((m + 1) * (m + 1)) :=
      PaperLib.Matrix.factorial_le_two_pow_sq (m + 1)
    have hHpow : H ^ (m + 1) ≤ 2 ^ (L * (m + 1)) := by
      calc
        H ^ (m + 1) ≤ (2 ^ L) ^ (m + 1) := Nat.pow_le_pow_left hH_le_pow (m + 1)
        _ = 2 ^ (L * (m + 1)) := (Nat.pow_mul 2 L (m + 1)).symm
    have hprod : (m + 1).factorial * H ^ (m + 1) ≤ 2 ^ ((m + 1) * (m + 1) + L * (m + 1)) := by
      rw [Nat.pow_add 2]
      exact Nat.mul_le_mul hfac hHpow
    have hexp : (m + 1) * (m + 1) + L * (m + 1) ≤ 2 * L ^ 2 + 3 * L + 1 := by
      have hm1 : m + 1 ≤ L + 1 := Nat.add_le_add_right hmL 1
      have h1 : (m + 1) * (m + 1) ≤ (L + 1) * (L + 1) := Nat.mul_le_mul hm1 hm1
      have h2 : L * (m + 1) ≤ L * (L + 1) := Nat.mul_le_mul_left L hm1
      nlinarith
    have hprod2 : (m + 1).factorial * H ^ (m + 1) ≤ 2 ^ (2 * L ^ 2 + 3 * L + 1) :=
      le_trans hprod (Nat.pow_le_pow_right (by decide : 0 < 2) hexp)
    have hpow_pos : 1 ≤ 2 ^ (2 * L ^ 2 + 3 * L + 1) := Nat.one_le_pow _ 2 (by decide)
    have hpow_step : 2 ^ (2 * L ^ 2 + 3 * L + 3) = 4 * 2 ^ (2 * L ^ 2 + 3 * L + 1) := by
      rw [show 2 * L ^ 2 + 3 * L + 3 = (2 * L ^ 2 + 3 * L + 1) + 2 by omega, Nat.pow_add]
      ring
    omega
  have hB_len : (encodeBinaryNat B).length ≤ 2 * L ^ 2 + 3 * L + 3 :=
    length_encodeBinaryNat_le_of_lt_two_pow B (2 * L ^ 2 + 3 * L + 3) hB_lt
  have hs_len : s.length ≤ 2 * L ^ 2 + 2 * L + 2 := by
    rw [hlen]
    have hmn_le : m * (n + 1) ≤ L * (L + 1) :=
      Nat.mul_le_mul hmL (Nat.add_le_add_right hnL 1)
    nlinarith
  have henc := length_encodeBinaryNatList_le_of_forall_le s B hmem
  have hS_eval : S.eval L = (2 * L ^ 2 + 2 * L + 2) * (4 * L ^ 2 + 6 * L + 8) := by
    simp [S]
  rw [hS_eval]
  have h2 : 2 * (encodeBinaryNat B).length + 2 ≤ 4 * L ^ 2 + 6 * L + 8 := by omega
  exact le_trans henc (Nat.mul_le_mul hs_len h2)

/-- Rational consistency check `((m, n), st) ↦ bareissConsistent m n st` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_bareissConsistent :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
      encodeBool
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissConsistent p.1.1 p.1.2 p.2) := by
  have hP : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBool
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        decide (q.2 < clampBinToUnary q.1.1.1 (bareissRank q.1.2)) ||
          decide (natCodeToInt (q.1.2.getD (2 + q.2 * (q.1.1.2 + 1) + q.1.1.2) 0) = 0)) := by
    have hq_r := (pfst (eb := unaryUnit)).comp pbr
    have hq_n := (pfst (eb := unaryUnit)).comp pbn
    have hq_n1 := (pfst (eb := unaryUnit)).comp pbn1
    have hq_st := (pfst (eb := unaryUnit)).comp pbst
    have hlt := pltU psnd hq_r
    have hidx := paddU (paddU (pconst 2) (pmulU psnd hq_n1)) hq_n
    have hval := (pgetD hq_st hidx).comp computableInPolyTime_natCodeToInt
    have heq0 := (hval.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_eq_int
    exact (ComputableInPolyTime.ite hlt (pconst true) heq0).of_eq fun q ↦ by
      by_cases h : q.2 < clampBinToUnary q.1.1.1 (q.1.2.getD 0 0)
      · simp only [Function.comp_apply, bareissRank, h, decide_true, ↓reduceIte, Bool.true_or]
      · simp only [Function.comp_apply, bareissRank, h, decide_false, Bool.false_eq_true,
          ↓reduceIte, Bool.false_or]
  exact pbm.forall_lt hP

/-- Clamped unary rank extraction `((m, n), st) ↦ min (bareissRank st) m` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_bareissRank_unary :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
      unaryUnit
      (fun p : (ℕ × ℕ) × List ℕ ↦ min (bareissRank p.2) p.1.1) :=
  pbr.of_eq fun p ↦ clampBinToUnary_eq_min p.1.1 (bareissRank p.2)

/-- Extracting the absolute pivot determinant `st ↦ (bareissDet st).natAbs` in binary is computable
in deterministic polynomial time. -/
theorem computableInPolyTime_bareissDetAbs :
    ComputableInPolyTime encodeBinaryNatList encodeBinaryNat
      (fun st : List ℕ ↦ (bareissDet st).natAbs) :=
  ((pgetD (pid (ea := encodeBinaryNatList)) (pconst 1)).comp
    computableInPolyTime_natCodeToInt).comp computableInPolyTime_natAbs_int

/-- Extracting the leading `r × n` permuted coefficient block `bareissTopA m n st` is computable
in deterministic polynomial time. -/
theorem computableInPolyTime_bareissTopA :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissTopA p.1.1 p.1.2 p.2) := by
  have hentry : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBinaryNat
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        q.1.2.getD (2 + q.1.1.1 * (q.1.1.2 + 1) + (q.2 / q.1.1.2) * (q.1.1.2 + 1) +
          q.2 % q.1.1.2) 0) := by
    have hq_m := (pfst (eb := unaryUnit)).comp pbm
    have hq_n := (pfst (eb := unaryUnit)).comp pbn
    have hq_n1 := (pfst (eb := unaryUnit)).comp pbn1
    have hq_st := (pfst (eb := unaryUnit)).comp pbst
    have hidx := paddU (paddU (paddU (pconst 2) (pmulU hq_m hq_n1))
      (pmulU (pdivU psnd hq_n) hq_n1)) (pmodU psnd hq_n)
    exact pgetD hq_st hidx
  exact computableInPolyTime_build_binNatList (pmulU pbr pbn) hentry

/-- Extracting the leading `r`-element permuted right-hand side `bareissTopB m n st` is computable
in deterministic polynomial time. -/
theorem computableInPolyTime_bareissTopB :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList)
      encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissTopB p.1.1 p.1.2 p.2) := by
  have hentry : ComputableInPolyTime (encodeProdList bareissEnc unaryUnit) encodeBinaryNat
      (fun q : ((ℕ × ℕ) × List ℕ) × ℕ ↦
        q.1.2.getD (2 + q.1.1.1 * (q.1.1.2 + 1) + q.2 * (q.1.1.2 + 1) + q.1.1.2) 0) := by
    have hq_m := (pfst (eb := unaryUnit)).comp pbm
    have hq_n := (pfst (eb := unaryUnit)).comp pbn
    have hq_n1 := (pfst (eb := unaryUnit)).comp pbn1
    have hq_st := (pfst (eb := unaryUnit)).comp pbst
    have hidx := paddU (paddU (paddU (pconst 2) (pmulU hq_m hq_n1))
      (pmulU psnd hq_n1)) hq_n
    exact pgetD hq_st hidx
  exact computableInPolyTime_build_binNatList pbr hentry

end PolyTime

end PaperLib.Computability
