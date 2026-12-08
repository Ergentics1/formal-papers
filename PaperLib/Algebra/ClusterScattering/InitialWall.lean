module

public import PaperLib.Algebra.ClusterScattering.ScatteringGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial Wall Automorphisms, Adjoint Action, Bounded-Coordinate Subgroups, and Slice Uniqueness

This module develops the explicit algebra of the initial wall-crossing automorphisms
`initWallElem hB₀ hU L k = expMap hB₀ hU (initWallLie d L k)` in the truncated scattering group
`ScatteringGroup B₀ d L`:

1. Explicit binomial action formulas for `initWallElem` and its inverse (`descBinom (±m k) (n k)`).
2. Explicit adjoint action `g_k * lieOp X * g_k⁻¹` and `g_k⁻¹ * lieOp X * g_k` via Chu–Vandermonde.
3. The bounded-coordinate subgroups `boundedPosSubgroup` (`n k ≤ ∑ j, (B₀ k j)⁻ * n j`) and
   `boundedNegSubgroup` (`n k ≤ ∑ j, (B₀ k j)⁺ * n j`), together with finite-polynomial conjugation
   closure under `g_k⁻¹ * · * g_k` and `g_k * · * g_k⁻¹` on the appropriate sign half-spaces.
4. Slice uniqueness (`eq_of_eq_on_slice`): two elements of `ScatteringGroup B₀ d L` that agree on
   two consecutive slices `{m | m k = a}` and `{m | m k = a + 1}` are equal.

## Main declarations

- `TauCeti.expDeg_smul_single`, `TauCeti.toIntVec_smul_single`, `TauCeti.pStar_smul_single_apply`,
  `TauCeti.pStar_smul_single_self`, `TauCeti.pStar_sub_smul_single_self`,
  `TauCeti.smul_single_le_iff`, `TauCeti.sum_boxFinset_single_left`,
  `TauCeti.sum_boxFinset_single_right`: coordinate-ray and box-sum collapse lemmas.
- `TauCeti.initWallLie`, `TauCeti.initWallElem`, `TauCeti.logMap_initWallElem`,
  `TauCeti.initWallElem_mem_raySubgroup`, `TauCeti.initWallElem_ne_one`,
  `TauCeti.truncHom_initWallElem`, `TauCeti.initWallElem_apply`, `TauCeti.initWallElem_inv_apply`,
  `TauCeti.initWallElem_mul_apply`, `TauCeti.mul_initWallElem_apply`: initial wall generators,
  scattering elements, and explicit descending-binomial action formulas.
- `TauCeti.adInitWallLie`, `TauCeti.logMap_conj_initWallElem`,
  `TauCeti.logMap_conj_initWallElem_inv`: explicit Lie-algebra adjoint action of initial walls.
- `TauCeti.boundedPosPred`, `TauCeti.boundedNegPred`, `TauCeti.boundedPosSubgroup`,
  `TauCeti.boundedNegSubgroup`, `TauCeti.conj_initWallElem_inv_mem_boundedNeg`,
  `TauCeti.conj_initWallElem_mem_boundedPos`: bounded-coordinate subgroups and conjugation closure.
- `TauCeti.exists_ne_zero_boundedPosPred`, `TauCeti.exists_not_boundedPosPred`,
  `TauCeti.exists_ne_zero_boundedNegPred`, `TauCeti.exists_not_boundedNegPred`,
  `TauCeti.exists_ne_one_mem_boundedPosSubgroup`, `TauCeti.initWallElem_notMem_boundedPosSubgroup`,
  `TauCeti.exists_ne_one_mem_boundedNegSubgroup`, `TauCeti.initWallElem_notMem_boundedNegSubgroup`,
  `TauCeti.exists_boundedNegPred_not_boundedPosPred_fin_two`: non-vacuity and separation witnesses.
- `TauCeti.op_apply_zero_right`, `TauCeti.eq_of_eq_on_slice`: `z^0 = 1` invariance and
  two-slice uniqueness in `ScatteringGroup B₀ d L`.
-/

public section

namespace TauCeti

open PaperLib.Algebra.ClusterScattering

section InitialWallSection

/-! ### 1. Basis-Vector Helpers and Box-Sum Collapse Along a Coordinate Ray -/

/-- Total degree of `r • Pi.single k 1` equals `r`. -/
theorem expDeg_smul_single {I : Type*} [Fintype I] [DecidableEq I] (k : I) (r : ℕ) :
    expDeg (r • (Pi.single k 1 : I → ℕ)) = r := by
  simp [expDeg_def, Pi.single_apply]

private theorem expDeg_eq_coord_of_ray {I : Type*} [Fintype I] [DecidableEq I] {n : I → ℕ} {k : I}
    (h : n = n k • (Pi.single k 1 : I → ℕ)) : expDeg n = n k := by
  conv_lhs => rw [h]
  exact expDeg_smul_single k (n k)

/-- Casting `r • Pi.single k 1` to `I → ℤ` yields `(r : ℤ) • Pi.single k 1`. -/
theorem toIntVec_smul_single {I : Type*} [DecidableEq I] (k : I) (r : ℕ) :
    toIntVec (r • (Pi.single k 1 : I → ℕ)) = (r : ℤ) • (Pi.single k 1 : I → ℤ) := by
  ext i
  by_cases hi : i = k <;> simp [toIntVec_apply, hi]

/-- Coordinate evaluation of `pStar B₀` on `r • Pi.single k 1` at `j` equals `-(B₀ j k * r)`. -/
theorem pStar_smul_single_apply {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (k j : I) (r : ℕ) :
    pStar B₀ (toIntVec (r • (Pi.single k 1 : I → ℕ))) j = -(B₀ j k * (r : ℤ)) := by
  rw [toIntVec_smul_single, pStar_smul, Pi.smul_apply, smul_eq_mul, pStar_single]
  ring

/-- For skew-symmetrizable `(B₀, d)`, the `k`-th coordinate of `pStar B₀ (r • e_k)` vanishes. -/
theorem pStar_smul_single_self {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) (r : ℕ) :
    pStar B₀ (toIntVec (r • (Pi.single k 1 : I → ℕ))) k = 0 := by
  rw [pStar_smul_single_apply, hB₀.apply_self k, zero_mul, neg_zero]

/-- Subtracting `r • Pi.single k 1` (`r ≤ n k`) from `n` preserves `pStar B₀ (toIntVec n) k`
when `(B₀, d)` is skew-symmetrizable. -/
theorem pStar_sub_smul_single_self {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (n : I → ℕ) (k : I) {r : ℕ} (hr : r ≤ n k) :
    pStar B₀ (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) k = pStar B₀ (toIntVec n) k := by
  have hle : r • (Pi.single k 1 : I → ℕ) ≤ n := fun i ↦ by
    by_cases hi : i = k
    · subst hi; simpa using hr
    · simp [hi]
  have hadd : n = r • (Pi.single k 1 : I → ℕ) + (n - r • (Pi.single k 1 : I → ℕ)) :=
    (natVec_add_sub_cancel hle).symm
  have h := congrArg (fun x ↦ pStar B₀ (toIntVec x) k) hadd
  rw [toIntVec_add, pStar_add, Pi.add_apply, pStar_smul_single_self hB₀, zero_add] at h
  exact h.symm

/-- Coordinatewise comparison `r • Pi.single k 1 ≤ n` holds if and only if `r ≤ n k`. -/
theorem smul_single_le_iff {I : Type*} [DecidableEq I] (n : I → ℕ) (k : I) (r : ℕ) :
    r • (Pi.single k 1 : I → ℕ) ≤ n ↔ r ≤ n k := by
  constructor
  · intro h; simpa using h k
  · intro h i
    by_cases hi : i = k
    · subst hi; simpa using h
    · simp [hi]

/-- Box sum over `a ≤ n` of a function supported on the ray `ℕ • e_k` collapses to a sum over
`r ∈ Finset.range (n k + 1)`. -/
theorem sum_boxFinset_single_left {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ) (k : I)
    (f : (I → ℕ) → ℚ) (hf : ∀ a, (∀ r : ℕ, a ≠ r • (Pi.single k 1 : I → ℕ)) → f a = 0) :
    ∑ a ∈ boxFinset n, f a = ∑ r ∈ Finset.range (n k + 1), f (r • (Pi.single k 1 : I → ℕ)) := by
  set S : Finset (I → ℕ) := (Finset.range (n k + 1)).image (fun r ↦ r • (Pi.single k 1 : I → ℕ))
  have hsub : S ⊆ boxFinset n := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
    rw [mem_boxFinset, smul_single_le_iff]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have htrim : ∑ a ∈ boxFinset n, f a = ∑ a ∈ S, f a := by
    symm
    refine Finset.sum_subset hsub fun a ha hnot ↦ ?_
    refine hf a fun r hr ↦ hnot ?_
    subst hr
    have hle : r ≤ n k := (smul_single_le_iff n k r).mp (mem_boxFinset.mp ha)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
  rw [htrim]
  refine Finset.sum_image fun r₁ _ r₂ _ heq ↦ ?_
  have h := congr_fun heq k
  simpa using h

/-- Symmetrized box-sum collapse when the right factor `n - a` is supported on `ℕ • e_k`. -/
theorem sum_boxFinset_single_right {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ) (k : I)
    (g : (I → ℕ) → (I → ℕ) → ℚ)
    (hg : ∀ a b, (∀ r : ℕ, b ≠ r • (Pi.single k 1 : I → ℕ)) → g a b = 0) :
    ∑ a ∈ boxFinset n, g a (n - a) =
      ∑ r ∈ Finset.range (n k + 1),
        g (n - r • (Pi.single k 1 : I → ℕ)) (r • (Pi.single k 1 : I → ℕ)) := by
  rw [sum_boxFinset_symm n g]
  exact sum_boxFinset_single_left n k (fun b ↦ g (n - b) b) (fun b hb ↦ hg (n - b) b hb)

private theorem truncOp1_sum_apply {I α : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} (s : Finset α) (f : α → TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (∑ x ∈ s, f x).toFun n m = ∑ x ∈ s, (f x).toFun n m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => simp [ih]

private theorem poly_sum_coeff {α : Type*} (s : Finset α) (f : α → Polynomial ℚ) (r : ℕ) :
    (∑ x ∈ s, f x).coeff r = ∑ x ∈ s, (f x).coeff r := by
  simp

/-! ### 2. Initial Wall Lie Element, Scattering Element, and Explicit Binomial Action -/

/-- The Lie algebra generator of the `k`-th initial wall:
`initWallLie d L k` has coefficient `(d k)⁻¹ * (-1)^(r - 1) / r^2` at `r • e_k` (`1 ≤ r ≤ L`). -/
@[expose]
def initWallLie {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℤ) (L : ℕ) (k : I) :
    ScatteringLie I L where
  coeff n :=
    if n = n k • (Pi.single k 1 : I → ℕ) ∧ 1 ≤ n k ∧ n k ≤ L then
      (d k : ℚ)⁻¹ * ((-1 : ℚ) ^ (n k - 1) / (n k : ℚ) ^ 2)
    else 0
  coeff_zero := by simp
  zero_of_gt n h := by
    split_ifs with hc
    · exfalso
      have hdeg : expDeg n = n k := expDeg_eq_coord_of_ray hc.1
      omega
    · rfl

/-- Coefficient formula for `initWallLie d L k`. -/
theorem initWallLie_coeff {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℤ) (L : ℕ) (k : I)
    (n : I → ℕ) :
    (initWallLie d L k).coeff n =
      if n = n k • (Pi.single k 1 : I → ℕ) ∧ 1 ≤ n k ∧ n k ≤ L then
        (d k : ℚ)⁻¹ * ((-1 : ℚ) ^ (n k - 1) / (n k : ℚ) ^ 2)
      else 0 := rfl

/-- The `k`-th initial wall-crossing automorphism `𝔭_{e_k} ∈ ScatteringGroup B₀ d L`. -/
@[expose]
noncomputable def initWallElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I) :
    ScatteringGroup B₀ d L :=
  expMap hB₀ hU (initWallLie d L k)

/-- The logarithm of `initWallElem hB₀ hU L k` equals `initWallLie d L k`. -/
@[simp] theorem logMap_initWallElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I) :
    logMap (initWallElem hB₀ hU L k) = initWallLie d L k :=
  logMap_expMap hB₀ hU _

/-- The `k`-th initial wall element lies in `raySubgroup hB₀ hU (Pi.single k 1)`. -/
theorem initWallElem_mem_raySubgroup {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I) :
    initWallElem hB₀ hU L k ∈ raySubgroup hB₀ hU (Pi.single k 1) := by
  intro n hne
  rw [logMap_initWallElem, initWallLie_coeff] at hne
  split_ifs at hne with hc
  · exact ⟨n k, hc.1⟩
  · exact absurd rfl hne

/-- For `1 ≤ L`, the `k`-th initial wall element `initWallElem hB₀ hU L k` is non-identity. -/
theorem initWallElem_ne_one {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (hL : 1 ≤ L) (k : I) :
    initWallElem hB₀ hU L k ≠ 1 := by
  intro h1
  have hlog := congrArg (fun g ↦ (logMap g).coeff (Pi.single k 1)) h1
  rw [logMap_initWallElem, logMap_one hB₀ hU, initWallLie_coeff, ScatteringLie.zero_coeff] at hlog
  have hdk : (d k : ℚ) ≠ 0 := by exact_mod_cast (hB₀.pos k).ne'
  simp only [Pi.single_eq_same, one_smul, le_refl, hL, and_self, ↓reduceIte, tsub_self, pow_zero,
    Nat.cast_one, one_pow, div_one, mul_one] at hlog
  exact inv_ne_zero hdk hlog

/-- Truncating `initWallElem hB₀ hU (L + 1) k` down to degree `L` recovers
`initWallElem hB₀ hU L k`. -/
theorem truncHom_initWallElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I) :
    truncHom B₀ d L (initWallElem hB₀ hU (L + 1) k) = initWallElem hB₀ hU L k := by
  have hlog : logMap (truncHom B₀ d L (initWallElem hB₀ hU (L + 1) k)) = initWallLie d L k := by
    rw [logMap_truncHom hB₀ hU, logMap_initWallElem]
    ext n
    simp only [truncLie_coeff, initWallLie_coeff]
    by_cases hL : expDeg n ≤ L
    · simp only [hL, ↓reduceIte]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        have hdeg : expDeg n = n k := expDeg_eq_coord_of_ray h1.1
        exact h2 ⟨h1.1, h1.2.1, by omega⟩
      · exfalso
        exact h1 ⟨h2.1, h2.2.1, by omega⟩
      · rfl
    · simp only [hL, ↓reduceIte]
      split_ifs with hc
      · exfalso
        have hdeg : expDeg n = n k := expDeg_eq_coord_of_ray hc.1
        omega
      · rfl
  rw [← expMap_logMap hB₀ hU (truncHom B₀ d L (initWallElem hB₀ hU (L + 1) k)), hlog]
  rfl

/-- Shift operator `z^m ↦ z^{m + p*(e_k)} t^{e_k}` in `TruncOp1 B₀ L`. -/
private def singleShiftOp {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (L : ℕ)
    (k : I) : TruncOp1 B₀ L where
  toFun n _ := if n = (Pi.single k 1 : I → ℕ) ∧ 1 ≤ L then 1 else 0
  zero_of_gt n _ h := by
    split_ifs with hc
    · exfalso
      have hdeg : expDeg n = 1 := by rw [hc.1]; simp [expDeg_def]
      omega
    · rfl

private theorem singleShiftOp_pow_apply {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (k : I) (r : ℕ) (n : I → ℕ) (m : I → ℤ) :
    (singleShiftOp B₀ L k ^ r).toFun n m =
      if n = r • (Pi.single k 1 : I → ℕ) ∧ r ≤ L then 1 else 0 := by
  induction r generalizing n m with
  | zero =>
    simp only [pow_zero, TruncOp1.one_apply, zero_smul, Nat.zero_le, and_true]
  | succ r ih =>
    rw [pow_succ, TruncOp1.mul_apply]
    by_cases hL : expDeg n ≤ L
    · simp only [hL, ↓reduceIte]
      have hcoll := sum_boxFinset_single_left n k
        (fun a ↦ (singleShiftOp B₀ L k).toFun a m *
          (singleShiftOp B₀ L k ^ r).toFun (n - a) (m + pStar B₀ (toIntVec a)))
        fun a ha ↦ by
          have hne : a ≠ Pi.single k 1 := by simpa using ha 1
          simp [singleShiftOp, hne]
      rw [hcoll]
      by_cases hnk : 1 ≤ n k
      · rw [Finset.sum_eq_single 1]
        · rw [one_smul, ih]
          simp only [singleShiftOp]
          by_cases hL1 : 1 ≤ L
          · simp only [hL1, and_self, ↓reduceIte, one_mul]
            have hiff : (n - Pi.single k 1 = r • (Pi.single k 1 : I → ℕ) ∧ r ≤ L) ↔
                (n = (r + 1) • (Pi.single k 1 : I → ℕ) ∧ r + 1 ≤ L) := by
              constructor
              · rintro ⟨heq, _⟩
                have hadd := natVec_add_sub_cancel ((smul_single_le_iff n k 1).mpr hnk)
                simp only [one_smul] at hadd
                have hn : n = (r + 1) • (Pi.single k 1 : I → ℕ) := by
                  rw [← hadd, heq, add_smul, one_smul, add_comm]
                have hdeg : expDeg n = r + 1 := by rw [hn, expDeg_smul_single]
                exact ⟨hn, by omega⟩
              · rintro ⟨hn, hrL⟩
                refine ⟨?_, by omega⟩
                ext i
                have hi := congr_fun hn i
                by_cases hik : i = k
                · subst hik; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                    Pi.single_eq_same, mul_one] at hi ⊢; omega
                · simp [hi, hik]
            split_ifs with h1 h2 h2
            · rfl
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · rfl
          · have hnr : ¬(r + 1 ≤ L) := by omega
            simp only [hL1, and_false, ↓reduceIte, zero_mul, hnr]
        · intro t _ ht
          have hne : t • (Pi.single k 1 : I → ℕ) ≠ Pi.single k 1 := by
            intro heq
            have h := congr_fun heq k
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h
            exact ht h
          simp only [singleShiftOp, hne, false_and, ↓reduceIte, zero_mul]
        · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
      · have hnk0 : n k = 0 := by omega
        have hne : n ≠ (r + 1) • (Pi.single k 1 : I → ℕ) := by
          intro heq
          have h := congr_fun heq k
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h
          omega
        simp only [hnk0, Nat.zero_add, Finset.range_one, Finset.sum_singleton, zero_smul, hne,
          false_and, ↓reduceIte]
        have h01 : (0 : I → ℕ) ≠ Pi.single k 1 := by
          intro heq
          have h := congr_fun heq k
          simp at h
        simp only [singleShiftOp, h01, false_and, ↓reduceIte, zero_mul]
    · simp only [hL, ↓reduceIte]
      split_ifs with hc
      · exfalso
        have hdeg : expDeg n = r + 1 := by rw [hc.1, expDeg_smul_single]
        omega
      · rfl

/-- Diagonal operator multiplying `z^m` by the rational scalar `(ε * m k : ℚ)`. -/
private def coordOp {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ)
    (k : I) (ε : ℤ) : TruncOp1 B₀ L where
  toFun n m := if n = 0 then ((ε * m k : ℤ) : ℚ) else 0
  zero_of_gt n _ h := by
    have hne : n ≠ 0 := by intro h0; subst h0; simp at h
    simp [hne]

private theorem coordOp_apply {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (k : I) (ε : ℤ) (n : I → ℕ) (m : I → ℤ) :
    (coordOp B₀ L k ε).toFun n m = if n = 0 then ((ε * m k : ℤ) : ℚ) else 0 := rfl

private theorem coordOp_pow_apply {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (k : I) (ε : ℤ) (s : ℕ) (n : I → ℕ) (m : I → ℤ) :
    (coordOp B₀ L k ε ^ s).toFun n m =
      if n = 0 then ((ε * m k : ℤ) : ℚ) ^ s else 0 := by
  induction s generalizing n m with
  | zero =>
    simp [TruncOp1.one_apply]
  | succ s ih =>
    rw [pow_succ, TruncOp1.mul_apply]
    by_cases hn : n = 0
    · subst hn
      have h0sub : (0 : I → ℕ) - 0 = 0 := by ext i; simp
      simp only [expDeg_zero, Nat.zero_le, ↓reduceIte, boxFinset_zero, Finset.sum_singleton,
        h0sub, toIntVec_zero, pStar_zero, add_zero, coordOp_apply, ih, pow_succ']
    · by_cases hL : expDeg n ≤ L
      · simp only [hL, ↓reduceIte, hn]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha0 : a = 0
        · subst ha0
          have hsub : n - 0 = n := by ext i; simp
          rw [hsub, ih n (m + pStar B₀ (toIntVec 0)), coordOp_apply]
          simp only [hn, ↓reduceIte, mul_zero]
        · rw [coordOp_apply]
          simp only [ha0, ↓reduceIte, zero_mul]
      · simp only [hL, ↓reduceIte, hn]

private theorem coordOp_pow_mul_apply {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (k : I) (ε : ℤ) (s : ℕ) (A : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ)
    (hL : expDeg n ≤ L) :
    (coordOp B₀ L k ε ^ s * A).toFun n m =
      A.toFun n m * ((ε * (m + pStar B₀ (toIntVec n)) k : ℤ) : ℚ) ^ s := by
  rw [TruncOp1.mul_apply]
  simp only [hL, ↓reduceIte]
  rw [Finset.sum_eq_single n]
  · simp [coordOp_pow_apply]
  · intro a ha han
    have hne : n - a ≠ 0 := by
      intro h0
      have hadd := natVec_add_sub_cancel (mem_boxFinset.mp ha)
      rw [h0, add_zero] at hadd
      exact han hadd
    simp [coordOp_pow_apply, hne]
  · intro hn; exact absurd (mem_boxFinset.mpr le_rfl) hn

private theorem mul_coordOp_apply {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    (L : ℕ) (k : I) (ε : ℤ) (A : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ)
    (hL : expDeg n ≤ L) :
    (A * coordOp B₀ L k ε).toFun n m =
      ((ε * m k : ℤ) : ℚ) * A.toFun n m := by
  rw [TruncOp1.mul_apply]
  simp only [hL, ↓reduceIte]
  rw [Finset.sum_eq_single 0]
  · simp [coordOp_apply]
  · intro a _ ha0
    simp [coordOp_apply, ha0]
  · intro h0; exact absurd (mem_boxFinset.mpr (fun _ ↦ Nat.zero_le _)) h0

private theorem commute_coordOp_singleShiftOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (L : ℕ) (k : I) (ε : ℤ) :
    Commute (coordOp B₀ L k ε) (singleShiftOp B₀ L k) := by
  ext n m
  by_cases hL : expDeg n ≤ L
  · have h1 := coordOp_pow_mul_apply B₀ L k ε 1 (singleShiftOp B₀ L k) n m hL
    rw [pow_one, pow_one] at h1
    rw [h1, mul_coordOp_apply B₀ L k ε (singleShiftOp B₀ L k) n m hL]
    by_cases hn : n = Pi.single k 1 ∧ 1 ≤ L
    · have hp0 : pStar B₀ (toIntVec n) k = 0 := by
        rw [hn.1]; simpa using pStar_smul_single_self hB₀ k 1
      rw [Pi.add_apply, hp0, add_zero]
      simp only [singleShiftOp, hn, and_self, ↓reduceIte, mul_one, one_mul]
    · simp only [singleShiftOp, hn, ↓reduceIte, zero_mul, mul_zero]
  · rw [TruncOp1.mul_apply, TruncOp1.mul_apply]
    simp only [hL, ↓reduceIte]

private theorem aeval_singleShiftOp_apply {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (L : ℕ) (k : I) (p : Polynomial ℚ) (n : I → ℕ) (m : I → ℤ) :
    (Polynomial.aeval (singleShiftOp B₀ L k) p).toFun n m =
      if n = n k • (Pi.single k 1 : I → ℕ) ∧ n k ≤ L then p.coeff (n k) else 0 := by
  have hnil : (singleShiftOp B₀ L k) ^ (L + 1) = 0 := by
    ext n' m'
    rw [singleShiftOp_pow_apply, TruncOp1.zero_apply]
    have hnot : ¬(L + 1 ≤ L) := by omega
    simp only [hnot, and_false, ↓reduceIte]
  have heval : Polynomial.aeval (singleShiftOp B₀ L k) p =
      ∑ r ∈ Finset.range (L + 1), p.coeff r • (singleShiftOp B₀ L k) ^ r := by
    have hmod : polyModEq L p
        (∑ r ∈ Finset.range (L + 1), Polynomial.C (p.coeff r) * Polynomial.X ^ r) := by
      intro r hr
      rw [poly_sum_coeff]
      rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr
        rw [Polynomial.coeff_C_mul_X_pow]
        simp [Ne.symm hbr]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) h
    rw [aeval_eq_of_polyModEq hnil hmod, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
  rw [heval, truncOp1_sum_apply]
  split_ifs with hc
  · rw [Finset.sum_eq_single (n k)]
    · rw [TruncOp1.smul_apply, singleShiftOp_pow_apply]
      split_ifs
      simp
    · intro r _ hr
      have hne : n ≠ r • (Pi.single k 1 : I → ℕ) := by
        intro heq
        have h := congr_fun heq k
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h
        exact hr h.symm
      rw [TruncOp1.smul_apply, singleShiftOp_pow_apply]
      simp only [hne, false_and, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hc.2)) h
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hne : n ≠ r • (Pi.single k 1 : I → ℕ) := by
      intro heq
      have h := congr_fun heq k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h
      exact hc ⟨by rwa [h], by omega⟩
    rw [TruncOp1.smul_apply, singleShiftOp_pow_apply]
    simp only [hne, false_and, ↓reduceIte, mul_zero]

private theorem exp_smul_initWallLie_apply {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (L : ℕ) (k : I) (ε : ℤ)
    (n : I → ℕ) (m : I → ℤ) :
    (TruncOp1.exp (lieOp B₀ d L ((ε : ℚ) • initWallLie d L k))).toFun n m =
      if n = n k • (Pi.single k 1 : I → ℕ) ∧ n k ≤ L then
        descBinom (ε * m k) (n k)
      else 0 := by
  set U := singleShiftOp B₀ L k
  set C := coordOp B₀ L k ε
  set A := Polynomial.aeval U (logPoly L)
  have hcomm : Commute C A := commute_aeval_right (commute_coordOp_singleShiftOp hB₀ L k ε) _
  have hlie : lieOp B₀ d L ((ε : ℚ) • initWallLie d L k) = C * A := by
    ext n' m'
    by_cases hL : expDeg n' ≤ L
    · have hmul := coordOp_pow_mul_apply B₀ L k ε 1 A n' m' hL
      rw [pow_one, pow_one] at hmul
      rw [hmul, aeval_singleShiftOp_apply, coeff_logPoly, lieOp_apply, ScatteringLie.smul_coeff,
        initWallLie_coeff]
      split_ifs with hc hc1 hc2 hc1 hc2
      · have hp0 : pStar B₀ (toIntVec n') k = 0 := by
          conv_lhs => rw [hc.1]
          exact pStar_smul_single_self hB₀ k (n' k)
        have hdot : weightedDot d (toIntVec n') m' = d k * (n' k : ℤ) * m' k := by
          conv_lhs => rw [hc.1]
          rw [toIntVec_smul_single, weightedDot_smul_left, weightedDot_single_left]
          ring
        have hdk : (d k : ℚ) ≠ 0 := by exact_mod_cast (hB₀.pos k).ne'
        have hnk0 : (n' k : ℚ) ≠ 0 := by
          have : 0 < n' k := by omega
          positivity
        rw [Pi.add_apply, hp0, add_zero, hdot]
        push_cast
        field_simp
      · exact absurd ⟨hc.2.1, hc.2.2⟩ hc2
      · exact absurd ⟨hc.1, hc.2.2⟩ hc1
      · exact absurd ⟨hc1.1, hc2.1, hc2.2⟩ hc
      · ring
      · ring
    · rw [TruncOp1.mul_apply, lieOp_apply, ScatteringLie.smul_coeff, initWallLie_coeff]
      simp only [hL, ↓reduceIte]
      split_ifs with hc
      · exfalso
        have hdeg : expDeg n' = n' k := expDeg_eq_coord_of_ray hc.1
        omega
      · simp
  rw [hlie, TruncOp1.exp_def, expPoly_def, map_sum, truncOp1_sum_apply]
  have hterm : ∀ s ∈ Finset.range (L + 1),
      (Polynomial.aeval (C * A) (Polynomial.C (s.factorial : ℚ)⁻¹ * Polynomial.X ^ s)).toFun n m =
        (s.factorial : ℚ)⁻¹ * ((ε * m k : ℤ) : ℚ) ^ s * (A ^ s).toFun n m := by
    intro s _
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, ← Algebra.smul_def,
      TruncOp1.smul_apply, hcomm.mul_pow]
    by_cases hL : expDeg n ≤ L
    · rw [coordOp_pow_mul_apply B₀ L k ε s (A ^ s) n m hL]
      have hApow : A ^ s = Polynomial.aeval U (logPoly L ^ s) := (map_pow _ _ _).symm
      rw [hApow, aeval_singleShiftOp_apply]
      split_ifs with hc
      · have hp0 : pStar B₀ (toIntVec n) k = 0 := by
          conv_lhs => rw [hc.1]
          exact pStar_smul_single_self hB₀ k (n k)
        rw [Pi.add_apply, hp0, add_zero]
        ring
      · ring
    · rw [TruncOp1.mul_apply]
      simp only [hL, ↓reduceIte, mul_zero]
      have hApow : A ^ s = Polynomial.aeval U (logPoly L ^ s) := (map_pow _ _ _).symm
      rw [hApow, aeval_singleShiftOp_apply]
      split_ifs with hc
      · exfalso
        have hdeg : expDeg n = n k := expDeg_eq_coord_of_ray hc.1
        omega
      · simp
  rw [Finset.sum_congr rfl hterm]
  have hcomp : Polynomial.aeval U
      ((expPoly L).comp (Polynomial.C ((ε * m k : ℤ) : ℚ) * logPoly L)) =
      ∑ s ∈ Finset.range (L + 1),
        ((s.factorial : ℚ)⁻¹ * ((ε * m k : ℤ) : ℚ) ^ s) • A ^ s := by
    rw [Polynomial.aeval_comp, expPoly_def, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
      ← Algebra.smul_def, ← Algebra.smul_def, smul_pow, smul_smul]
  have hsum_eq : ∑ s ∈ Finset.range (L + 1),
      (s.factorial : ℚ)⁻¹ * ((ε * m k : ℤ) : ℚ) ^ s * (A ^ s).toFun n m =
      (Polynomial.aeval U
        ((expPoly L).comp (Polynomial.C ((ε * m k : ℤ) : ℚ) * logPoly L))).toFun n m := by
    rw [hcomp, truncOp1_sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ by simp
  rw [hsum_eq, aeval_singleShiftOp_apply]
  split_ifs with hc
  · exact expPoly_smul_logPoly L (ε * m k) (n k) hc.2
  · rfl

/-- Explicit operator action of `initWallElem hB₀ hU L k` on `z^m`: supported on `r • e_k`
(`r ≤ L`) with coefficient `descBinom (m k) r`. -/
theorem initWallElem_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I)
    (n : I → ℕ) (m : I → ℤ) :
    (initWallElem hB₀ hU L k).op.toFun n m =
      if n = n k • (Pi.single k 1 : I → ℕ) ∧ n k ≤ L then
        descBinom (m k) (n k)
      else 0 := by
  have h := exp_smul_initWallLie_apply hB₀ L k 1 n m
  simpa [initWallElem, expMap_op] using h

/-- Explicit operator action of `(initWallElem hB₀ hU L k)⁻¹` on `z^m`: supported on `r • e_k`
(`r ≤ L`) with coefficient `descBinom (-m k) r`. -/
theorem initWallElem_inv_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (L : ℕ) (k : I)
    (n : I → ℕ) (m : I → ℤ) :
    ((initWallElem hB₀ hU L k)⁻¹).op.toFun n m =
      if n = n k • (Pi.single k 1 : I → ℕ) ∧ n k ≤ L then
        descBinom (-m k) (n k)
      else 0 := by
  have hinv : (initWallElem hB₀ hU L k)⁻¹ =
      expMap hB₀ hU (((-1 : ℤ) : ℚ) • initWallLie d L k) := by
    rw [initWallElem, ← expMap_neg hB₀ hU]
    simp
  rw [hinv, expMap_op]
  simpa using exp_smul_initWallLie_apply hB₀ L k (-1) n m

/-- Explicit operator action of `initWallElem hB₀ hU L k * h` at `expDeg n ≤ L`. -/
theorem initWallElem_mul_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (k : I)
    (h : ScatteringGroup B₀ d L) (n : I → ℕ) (m : I → ℤ) (hL : expDeg n ≤ L) :
    (initWallElem hB₀ hU L k * h).op.toFun n m =
      ∑ r ∈ Finset.range (n k + 1),
        descBinom (m k + pStar B₀ (toIntVec n) k) r *
          h.op.toFun (n - r • (Pi.single k 1 : I → ℕ)) m := by
  rw [ScatteringGroup.mul_op, TruncOp1.mul_apply]
  simp only [hL, ↓reduceIte]
  rw [sum_boxFinset_single_right n k
    (fun a b ↦ h.op.toFun a m * (initWallElem hB₀ hU L k).op.toFun b (m + pStar B₀ (toIntVec a)))
    (fun a b hb ↦ by
      rw [initWallElem_apply]
      have hne : b ≠ b k • (Pi.single k 1 : I → ℕ) := hb (b k)
      simp only [hne, false_and, ↓reduceIte, mul_zero])]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrL : r ≤ L := by
    have : n k ≤ expDeg n := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    omega
  rw [initWallElem_apply]
  have hp := pStar_sub_smul_single_self hB₀ n k hrnk
  have hrk : (r • (Pi.single k 1 : I → ℕ)) k = r := by simp
  simp only [hrk, hrL, and_self, ↓reduceIte, Pi.add_apply, hp]
  ring

/-- Explicit operator action of `h * initWallElem hB₀ hU L k` at `expDeg n ≤ L`. -/
theorem mul_initWallElem_apply {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (k : I)
    (h : ScatteringGroup B₀ d L) (n : I → ℕ) (m : I → ℤ) (hL : expDeg n ≤ L) :
    (h * initWallElem hB₀ hU L k).op.toFun n m =
      ∑ r ∈ Finset.range (n k + 1),
        h.op.toFun (n - r • (Pi.single k 1 : I → ℕ))
            (m + (r : ℤ) • pStar B₀ (Pi.single k 1)) *
          descBinom (m k) r := by
  rw [ScatteringGroup.mul_op, TruncOp1.mul_apply]
  simp only [hL, ↓reduceIte]
  rw [sum_boxFinset_single_left n k
    (fun a ↦ (initWallElem hB₀ hU L k).op.toFun a m *
      h.op.toFun (n - a) (m + pStar B₀ (toIntVec a)))
    (fun a ha ↦ by
      rw [initWallElem_apply]
      have hne : a ≠ a k • (Pi.single k 1 : I → ℕ) := ha (a k)
      simp only [hne, false_and, ↓reduceIte, zero_mul])]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hrL : r ≤ L := by
    have : n k ≤ expDeg n := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    omega
  rw [initWallElem_apply, toIntVec_smul_single, pStar_smul]
  have hrk : (r • (Pi.single k 1 : I → ℕ)) k = r := by simp
  simp only [hrk, hrL, and_self, ↓reduceIte]
  ring

/-! ### 3. Explicit Adjoint Action of `initWallElem` and `initWallElem⁻¹` on `ScatteringLie` -/

/-- Explicit Lie algebra adjoint action `Ad_{g_k^ε}(X)` for `ε : ℤ` (in particular `ε ∈ {1, -1}`):
at exponent `n` with `expDeg n ≤ L`, its coefficient is
`∑_{r = 0}^{n k} descBinom (ε * p*(n)_k) r * X(n - r e_k)`. -/
@[expose]
def adInitWallLie {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (L : ℕ)
    (k : I) (ε : ℤ) (X : ScatteringLie I L) : ScatteringLie I L where
  coeff n :=
    if expDeg n ≤ L then
      ∑ r ∈ Finset.range (n k + 1),
        descBinom (ε * pStar B₀ (toIntVec n) k) r *
          X.coeff (n - r • (Pi.single k 1 : I → ℕ))
    else 0
  coeff_zero := by simp [X.coeff_zero]
  zero_of_gt n h := by simp [not_le.mpr h]

/-- Coefficient formula for `adInitWallLie B₀ L k ε X` at exponent `n`. -/
theorem adInitWallLie_coeff {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ) (L : ℕ)
    (k : I) (ε : ℤ) (X : ScatteringLie I L) (n : I → ℕ) :
    (adInitWallLie B₀ L k ε X).coeff n =
      if expDeg n ≤ L then
        ∑ r ∈ Finset.range (n k + 1),
          descBinom (ε * pStar B₀ (toIntVec n) k) r *
            X.coeff (n - r • (Pi.single k 1 : I → ℕ))
      else 0 := rfl

private theorem sum_range_mul_descBinom_add (q₁ q₂ : ℤ) (r : ℕ) :
    ∑ t ∈ Finset.range (r + 1),
      (t : ℚ) * descBinom q₁ (r - t) * descBinom q₂ t =
      if r = 0 then 0 else (q₂ : ℚ) * descBinom (q₁ + q₂ - 1) (r - 1) := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hstep : ∀ t ∈ Finset.range (r + 1),
        ((t + 1 : ℕ) : ℚ) * descBinom q₁ (r + 1 - (t + 1)) * descBinom q₂ (t + 1) =
          (q₂ : ℚ) * (descBinom q₁ (r - t) * descBinom (q₂ - 1) t) := by
      intro t _
      rw [Nat.succ_sub_succ]
      have hm := mul_descBinom_sub_one q₂ t
      calc ((t + 1 : ℕ) : ℚ) * descBinom q₁ (r - t) * descBinom q₂ (t + 1)
          = descBinom q₁ (r - t) * (((t + 1 : ℕ) : ℚ) * descBinom q₂ (t + 1)) := by ring
        _ = descBinom q₁ (r - t) * ((q₂ : ℚ) * descBinom (q₂ - 1) t) := by rw [← hm]
        _ = (q₂ : ℚ) * (descBinom q₁ (r - t) * descBinom (q₂ - 1) t) := by ring
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
    have hcv := descBinom_add q₁ (q₂ - 1) r
    have hsub : q₁ + (q₂ - 1) = q₁ + q₂ - 1 := by ring
    rw [hsub] at hcv
    rw [hcv]
    congr 1
    rw [← Finset.sum_range_reflect (fun t ↦ descBinom q₁ t * descBinom (q₂ - 1) (r - t)) (r + 1)]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsub1 : r + 1 - 1 - t = r - t := by omega
    have hsub2 : r - (r - t) = t := by omega
    rw [hsub1, hsub2]

private theorem conj_exp_smul_initWallLie_lieOp {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (L : ℕ) (k : I)
    (ε : ℤ) (X : ScatteringLie I L) :
    TruncOp1.exp (lieOp B₀ d L ((ε : ℚ) • initWallLie d L k)) * lieOp B₀ d L X *
        TruncOp1.exp (lieOp B₀ d L (((-ε : ℤ) : ℚ) • initWallLie d L k)) =
      lieOp B₀ d L (adInitWallLie B₀ L k ε X) := by
  set Gp := TruncOp1.exp (lieOp B₀ d L ((ε : ℚ) • initWallLie d L k))
  set Gm := TruncOp1.exp (lieOp B₀ d L (((-ε : ℤ) : ℚ) • initWallLie d L k))
  have hGp : ∀ a m', Gp.toFun a m' =
      if a = a k • (Pi.single k 1 : I → ℕ) ∧ a k ≤ L then descBinom (ε * m' k) (a k) else 0 :=
    fun a m' ↦ exp_smul_initWallLie_apply hB₀ L k ε a m'
  have hGm : ∀ a m', Gm.toFun a m' =
      if a = a k • (Pi.single k 1 : I → ℕ) ∧ a k ≤ L then
        descBinom (-ε * m' k) (a k)
      else 0 :=
    fun a m' ↦ exp_smul_initWallLie_apply hB₀ L k (-ε) a m'
  ext n m
  rw [TruncOp1.mul_apply, lieOp_apply, adInitWallLie_coeff]
  by_cases hL : expDeg n ≤ L
  · simp only [hL, ↓reduceIte]
    rw [sum_boxFinset_single_left n k
      (fun c ↦ Gm.toFun c m * (Gp * lieOp B₀ d L X).toFun (n - c) (m + pStar B₀ (toIntVec c)))
      (fun c hc ↦ by
        rw [hGm]; have hne : c ≠ c k • (Pi.single k 1 : I → ℕ) := hc (c k)
        simp only [hne, false_and, ↓reduceIte, zero_mul])]
    have hinner : ∀ r₂ ∈ Finset.range (n k + 1),
        Gm.toFun (r₂ • (Pi.single k 1 : I → ℕ)) m *
          (Gp * lieOp B₀ d L X).toFun (n - r₂ • (Pi.single k 1 : I → ℕ))
            (m + pStar B₀ (toIntVec (r₂ • (Pi.single k 1 : I → ℕ)))) =
        ∑ r₁ ∈ Finset.range (n k - r₂ + 1),
          descBinom (ε * (m k + pStar B₀ (toIntVec n) k)) r₁ *
            descBinom (-ε * m k) r₂ *
            X.coeff (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ)) *
            ((weightedDot d (toIntVec (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ))) m : ℚ) -
              (r₂ : ℚ) * (d k : ℚ) * (pStar B₀ (toIntVec n) k : ℚ)) := by
      intro r₂ hr₂
      have hr₂_le : r₂ ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
      have hnkL : n k ≤ L := by
        have := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        exact le_trans this hL
      have hr₂L : r₂ ≤ L := le_trans hr₂_le hnkL
      set b := n - r₂ • (Pi.single k 1 : I → ℕ)
      have hb_le : b ≤ n := fun i ↦ Nat.sub_le _ _
      have hbL : expDeg b ≤ L := le_trans (expDeg_le_of_le hb_le) hL
      have hbk : b k = n k - r₂ := by simp [b]
      have hr₂k : (r₂ • (Pi.single k 1 : I → ℕ)) k = r₂ := by simp
      have hGm_r₂ : Gm.toFun (r₂ • (Pi.single k 1 : I → ℕ)) m = descBinom (-ε * m k) r₂ := by
        rw [hGm]; simp only [hr₂k, hr₂L, and_self, ↓reduceIte]
      rw [hGm_r₂, TruncOp1.mul_apply]
      simp only [hbL, ↓reduceIte]
      rw [Finset.mul_sum]
      rw [sum_boxFinset_single_right b k
        (fun c a ↦ descBinom (-ε * m k) r₂ *
          ((lieOp B₀ d L X).toFun c (m + pStar B₀ (toIntVec (r₂ • (Pi.single k 1 : I → ℕ)))) *
            Gp.toFun a (m + pStar B₀ (toIntVec (r₂ • (Pi.single k 1 : I → ℕ))) +
              pStar B₀ (toIntVec c))))
        (fun c a ha ↦ by
          rw [hGp]; have hne : a ≠ a k • (Pi.single k 1 : I → ℕ) := ha (a k)
          simp only [hne, false_and, ↓reduceIte, mul_zero])]
      rw [hbk]
      refine Finset.sum_congr rfl fun r₁ hr₁ ↦ ?_
      have hr₁_le : r₁ ≤ n k - r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
      have hr₁L : r₁ ≤ L := by omega
      have hsub_eq : b - r₁ • (Pi.single k 1 : I → ℕ) =
          n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ) := by
        ext i
        by_cases hi : i = k
        · subst hi; simp only [b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            mul_one]; omega
        · simp [b, hi]
      have hpr₂ : pStar B₀ (toIntVec (r₂ • (Pi.single k 1 : I → ℕ))) k = 0 :=
        pStar_smul_single_self hB₀ k r₂
      have hpb : pStar B₀ (toIntVec (b - r₁ • (Pi.single k 1 : I → ℕ))) k =
          pStar B₀ (toIntVec n) k := by
        rw [hsub_eq]; exact pStar_sub_smul_single_self hB₀ n k (by omega)
      have hr₁k : (r₁ • (Pi.single k 1 : I → ℕ)) k = r₁ := by simp
      have hGp_r₁ : Gp.toFun (r₁ • (Pi.single k 1 : I → ℕ))
          (m + pStar B₀ (toIntVec (r₂ • (Pi.single k 1 : I → ℕ))) +
            pStar B₀ (toIntVec (b - r₁ • (Pi.single k 1 : I → ℕ)))) =
          descBinom (ε * (m k + pStar B₀ (toIntVec n) k)) r₁ := by
        rw [hGp]
        simp only [hr₁k, hr₁L, and_self, ↓reduceIte, Pi.add_apply, hpr₂, add_zero, hpb]
      have hdot : weightedDot d (toIntVec (b - r₁ • (Pi.single k 1 : I → ℕ)))
            (m + pStar B₀ (toIntVec (r₂ • (Pi.single k 1 : I → ℕ)))) =
          weightedDot d (toIntVec (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ))) m -
            (r₂ : ℤ) * d k * pStar B₀ (toIntVec n) k := by
        rw [hsub_eq, weightedDot_add_right, weightedDot_pStar_eq_scSkewForm hB₀,
          scSkewForm_skew hB₀, ← weightedDot_pStar_eq_scSkewForm hB₀, toIntVec_smul_single,
          weightedDot_smul_left, weightedDot_single_left,
          pStar_sub_smul_single_self hB₀ n k (by omega)]
        ring
      rw [hGp_r₁, lieOp_apply, hdot, hsub_eq]
      push_cast
      ring
    rw [Finset.sum_congr rfl hinner]
    set F : ℕ → ℕ → ℚ := fun r r₂ ↦
      descBinom (ε * (m k + pStar B₀ (toIntVec n) k)) (r - r₂) *
        descBinom (-ε * m k) r₂ *
        X.coeff (n - r • (Pi.single k 1 : I → ℕ)) *
        ((weightedDot d (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) m : ℚ) -
          (r₂ : ℚ) * (d k : ℚ) * (pStar B₀ (toIntVec n) k : ℚ))
    have hreidx : ∑ r₂ ∈ Finset.range (n k + 1), ∑ r₁ ∈ Finset.range (n k - r₂ + 1),
          descBinom (ε * (m k + pStar B₀ (toIntVec n) k)) r₁ *
            descBinom (-ε * m k) r₂ *
            X.coeff (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ)) *
            ((weightedDot d (toIntVec (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ))) m : ℚ) -
              (r₂ : ℚ) * (d k : ℚ) * (pStar B₀ (toIntVec n) k : ℚ)) =
        ∑ r ∈ Finset.range (n k + 1), ∑ r₂ ∈ Finset.range (r + 1), F r r₂ := by
      have h1 : ∀ r₂ ∈ Finset.range (n k + 1),
          ∑ r₁ ∈ Finset.range (n k - r₂ + 1),
            descBinom (ε * (m k + pStar B₀ (toIntVec n) k)) r₁ *
              descBinom (-ε * m k) r₂ *
              X.coeff (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ)) *
              ((weightedDot d (toIntVec (n - (r₁ + r₂) • (Pi.single k 1 : I → ℕ))) m : ℚ) -
                (r₂ : ℚ) * (d k : ℚ) * (pStar B₀ (toIntVec n) k : ℚ)) =
          ∑ r ∈ Finset.range (n k + 1), if r₂ ≤ r then F r r₂ else 0 := by
        intro r₂ hr₂
        have hr₂_le : r₂ ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
        set S : Finset ℕ := (Finset.range (n k - r₂ + 1)).image (fun r₁ ↦ r₁ + r₂)
        have hsub : S ⊆ Finset.range (n k + 1) := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨r₁, hr₁, rfl⟩
          have := Finset.mem_range.mp hr₁
          exact Finset.mem_range.mpr (by omega)
        have htrim : ∑ r ∈ Finset.range (n k + 1), (if r₂ ≤ r then F r r₂ else 0) =
            ∑ r ∈ S, (if r₂ ≤ r then F r r₂ else 0) := by
          symm
          refine Finset.sum_subset hsub fun r hr hnot ↦ ?_
          have hlt := Finset.mem_range.mp hr
          by_cases hle : r₂ ≤ r
          · exfalso
            exact hnot (Finset.mem_image.mpr
              ⟨r - r₂, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hle⟩)
          · simp only [hle, ↓reduceIte]
        rw [htrim, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        have hle : r₂ ≤ r₁ + r₂ := Nat.le_add_left r₂ r₁
        simp only [F, hle, ↓reduceIte, Nat.add_sub_cancel]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_le : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      symm
      have hsub := Finset.sum_subset (f := fun r₂ ↦ if r₂ ≤ r then F r r₂ else 0)
        (Finset.range_mono (by omega : r + 1 ≤ n k + 1)) fun r₂ _ hnot ↦ by
          have hgt : ¬(r₂ ≤ r) := by
            intro hle; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
          simp only [hgt, ↓reduceIte]
      rw [← hsub]
      refine Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
      have hle : r₂ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
      simp only [hle, ↓reduceIte]
    rw [hreidx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    set q₁ : ℤ := ε * (m k + pStar B₀ (toIntVec n) k)
    set q₂ : ℤ := -ε * m k
    set c : ℤ := pStar B₀ (toIntVec n) k
    have hqadd : q₁ + q₂ = ε * c := by simp only [q₁, q₂, c]; ring
    have hsplit : ∑ r₂ ∈ Finset.range (r + 1), F r r₂ =
        X.coeff (n - r • (Pi.single k 1 : I → ℕ)) *
          ((weightedDot d (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) m : ℚ) *
              (∑ r₂ ∈ Finset.range (r + 1), descBinom q₁ (r - r₂) * descBinom q₂ r₂) -
            (d k : ℚ) * (c : ℚ) *
              (∑ r₂ ∈ Finset.range (r + 1),
                (r₂ : ℚ) * descBinom q₁ (r - r₂) * descBinom q₂ r₂)) := by
      simp only [F, q₁, q₂, c, Finset.mul_sum, mul_sub]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
    rw [hsplit]
    have hcv1 : ∑ r₂ ∈ Finset.range (r + 1), descBinom q₁ (r - r₂) * descBinom q₂ r₂ =
        descBinom (ε * c) r := by
      rw [← hqadd, descBinom_add]
      rw [← Finset.sum_range_reflect (fun t ↦ descBinom q₁ t * descBinom q₂ (r - t)) (r + 1)]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 : r + 1 - 1 - t = r - t := by omega
      have h2 : r - (r - t) = t := by omega
      rw [h1, h2]
    have hcv2 : (d k : ℚ) * (c : ℚ) *
        (∑ r₂ ∈ Finset.range (r + 1),
          (r₂ : ℚ) * descBinom q₁ (r - r₂) * descBinom q₂ r₂) =
        -((d k : ℚ) * (r : ℚ) * (m k : ℚ) * descBinom (ε * c) r) := by
      rw [sum_range_mul_descBinom_add, hqadd]
      cases r with
      | zero => simp
      | succ r' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hm := mul_descBinom_sub_one (ε * c) r'
        simp only [q₂, Int.cast_mul, Int.cast_neg]
        calc (d k : ℚ) * (c : ℚ) * ((-(ε : ℚ) * (m k : ℚ)) * descBinom (ε * c - 1) r')
            = -((d k : ℚ) * (m k : ℚ) *
                (((ε * c : ℤ) : ℚ) * descBinom (ε * c - 1) r')) := by
                push_cast; ring
          _ = -((d k : ℚ) * (m k : ℚ) * (((r' + 1 : ℕ) : ℚ) * descBinom (ε * c) (r' + 1))) := by
                rw [hm]
          _ = -((d k : ℚ) * ((r' + 1 : ℕ) : ℚ) * (m k : ℚ) * descBinom (ε * c) (r' + 1)) := by
                ring
    have hdot_add : weightedDot d (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) m +
        d k * (r : ℤ) * m k = weightedDot d (toIntVec n) m := by
      have hadd := natVec_add_sub_cancel ((smul_single_le_iff n k r).mpr hr_le)
      have h1 := congrArg (fun x ↦ weightedDot d (toIntVec x) m) hadd
      rw [toIntVec_add, weightedDot_add_left, toIntVec_smul_single, weightedDot_smul_left,
        weightedDot_single_left] at h1
      linarith
    rw [hcv1, hcv2]
    have hdot_q : (weightedDot d (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) m : ℚ) +
        (d k : ℚ) * (r : ℚ) * (m k : ℚ) = (weightedDot d (toIntVec n) m : ℚ) := by
      exact_mod_cast hdot_add
    calc X.coeff (n - r • (Pi.single k 1 : I → ℕ)) *
          ((weightedDot d (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) m : ℚ) *
              descBinom (ε * c) r -
            -((d k : ℚ) * (r : ℚ) * (m k : ℚ) * descBinom (ε * c) r))
        = descBinom (ε * c) r * X.coeff (n - r • (Pi.single k 1 : I → ℕ)) *
            ((weightedDot d (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) m : ℚ) +
              (d k : ℚ) * (r : ℚ) * (m k : ℚ)) := by ring
      _ = descBinom (ε * c) r * X.coeff (n - r • (Pi.single k 1 : I → ℕ)) *
            (weightedDot d (toIntVec n) m : ℚ) := by rw [hdot_q]
  · simp [hL]

/-- Conjugation of `h ∈ ScatteringGroup B₀ d L` by `initWallElem hB₀ hU L k` acts on `logMap h`
as `adInitWallLie B₀ L k 1`. -/
theorem logMap_conj_initWallElem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (k : I)
    (h : ScatteringGroup B₀ d L) :
    logMap (initWallElem hB₀ hU L k * h * (initWallElem hB₀ hU L k)⁻¹) =
      adInitWallLie B₀ L k 1 (logMap h) := by
  set g := initWallElem hB₀ hU L k
  apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
  rw [lieOp_logMap hB₀ hU, ScatteringGroup.mul_op, ScatteringGroup.mul_op,
    TruncOp1.log_conj (g.op_mul_inv) (g.op_inv_mul), ← lieOp_logMap hB₀ hU h]
  have h1 := conj_exp_smul_initWallLie_lieOp hB₀ L k 1 (logMap h)
  have hg : g.op = TruncOp1.exp (lieOp B₀ d L (((1 : ℤ) : ℚ) • initWallLie d L k)) := by
    simp [g, initWallElem, expMap_op]
  have hginv : g⁻¹.op = TruncOp1.exp (lieOp B₀ d L (((-1 : ℤ) : ℚ) • initWallLie d L k)) := by
    have hinv : g⁻¹ = expMap hB₀ hU (-initWallLie d L k) := by
      simp [g, initWallElem, expMap_neg]
    rw [hinv, expMap_op]; simp
  simpa [hg, hginv] using h1

/-- Conjugation of `h ∈ ScatteringGroup B₀ d L` by `(initWallElem hB₀ hU L k)⁻¹` acts on
`logMap h` as `adInitWallLie B₀ L k (-1)`. -/
theorem logMap_conj_initWallElem_inv {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) {L : ℕ} (k : I)
    (h : ScatteringGroup B₀ d L) :
    logMap ((initWallElem hB₀ hU L k)⁻¹ * h * initWallElem hB₀ hU L k) =
      adInitWallLie B₀ L k (-1) (logMap h) := by
  set g := initWallElem hB₀ hU L k
  apply lieOp_injective (B₀ := B₀) (L := L) hB₀.pos
  rw [lieOp_logMap hB₀ hU, ScatteringGroup.mul_op, ScatteringGroup.mul_op,
    TruncOp1.log_conj (g.op_inv_mul) (g.op_mul_inv), ← lieOp_logMap hB₀ hU h]
  have h1 := conj_exp_smul_initWallLie_lieOp hB₀ L k (-1) (logMap h)
  have hg : g.op = TruncOp1.exp (lieOp B₀ d L (((-(-1 : ℤ) : ℤ) : ℚ) • initWallLie d L k)) := by
    simp [g, initWallElem, expMap_op]
  have hginv : g⁻¹.op = TruncOp1.exp (lieOp B₀ d L (((-1 : ℤ) : ℚ) • initWallLie d L k)) := by
    have hinv : g⁻¹ = expMap hB₀ hU (-initWallLie d L k) := by
      simp [g, initWallElem, expMap_neg]
    rw [hinv, expMap_op]; simp
  simpa [hg, hginv] using h1

/-! ### 4. Bounded-Coordinate Subgroups and Finite-Polynomial Conjugation Closure -/

/-- Support predicate `S_+(B₀, k)`: `(n k : ℤ) ≤ ∑ j, (B₀ k j)⁻ * n j`, equivalently
`0 ≤ mutPrimalPos B₀ k (toIntVec n) k`. -/
@[expose]
def boundedPosPred {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) : Prop :=
  (n k : ℤ) ≤ ∑ j : I, (B₀ k j)⁻ * (n j : ℤ)

/-- Support predicate `S_-(B₀, k)`: `(n k : ℤ) ≤ ∑ j, (B₀ k j)⁺ * n j`, equivalently
`0 ≤ mutPrimalNeg B₀ k (toIntVec n) k`. -/
@[expose]
def boundedNegPred {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) : Prop :=
  (n k : ℤ) ≤ ∑ j : I, (B₀ k j)⁺ * (n j : ℤ)

/-- Equivalence unfolding `boundedPosPred B₀ k n`. -/
theorem boundedPosPred_def {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    boundedPosPred B₀ k n ↔ (n k : ℤ) ≤ ∑ j : I, (B₀ k j)⁻ * (n j : ℤ) := by exact Iff.rfl

/-- Equivalence unfolding `boundedNegPred B₀ k n`. -/
theorem boundedNegPred_def {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    boundedNegPred B₀ k n ↔ (n k : ℤ) ≤ ∑ j : I, (B₀ k j)⁺ * (n j : ℤ) := by exact Iff.rfl

/-- The zero exponent vector satisfies `boundedPosPred B₀ k`. -/
@[simp] theorem boundedPosPred_zero {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) :
    boundedPosPred B₀ k 0 := by
  rw [boundedPosPred_def]; simp

/-- The zero exponent vector satisfies `boundedNegPred B₀ k`. -/
@[simp] theorem boundedNegPred_zero {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (k : I) :
    boundedNegPred B₀ k 0 := by
  rw [boundedNegPred_def]; simp

/-- Closure of `boundedPosPred B₀ k` under pointwise addition of exponent vectors. -/
theorem boundedPosPred_add {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {k : I} {a b : I → ℕ}
    (ha : boundedPosPred B₀ k a) (hb : boundedPosPred B₀ k b) :
    boundedPosPred B₀ k (a + b) := by
  unfold boundedPosPred at ha hb ⊢
  simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  linarith

/-- Closure of `boundedNegPred B₀ k` under pointwise addition of exponent vectors. -/
theorem boundedNegPred_add {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {k : I} {a b : I → ℕ}
    (ha : boundedNegPred B₀ k a) (hb : boundedNegPred B₀ k b) :
    boundedNegPred B₀ k (a + b) := by
  unfold boundedNegPred at ha hb ⊢
  simp only [Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  linarith

/-- Equivalence between `boundedPosPred B₀ k n` and nonnegativity of the `k`-th coordinate of
`mutPrimalPos B₀ k (toIntVec n)`. -/
theorem boundedPosPred_iff_mutPrimalPos_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    boundedPosPred B₀ k n ↔ 0 ≤ mutPrimalPos B₀ k (toIntVec n) k := by
  simp only [boundedPosPred, mutPrimalPos_apply, ↓reduceIte, toIntVec_apply]
  omega

/-- Equivalence between `boundedNegPred B₀ k n` and nonnegativity of the `k`-th coordinate of
`mutPrimalNeg B₀ k (toIntVec n)`. -/
theorem boundedNegPred_iff_mutPrimalNeg_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (B₀ : Matrix I I ℤ) (k : I) (n : I → ℕ) :
    boundedNegPred B₀ k n ↔ 0 ≤ mutPrimalNeg B₀ k (toIntVec n) k := by
  simp only [boundedNegPred, mutPrimalNeg_apply, ↓reduceIte, toIntVec_apply]
  omega

/-- For `1 ≤ r`, the ray vector `r • e_k` does not satisfy `boundedPosPred B₀ k`. -/
theorem not_boundedPosPred_smul_single {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) {r : ℕ} (hr : 1 ≤ r) :
    ¬boundedPosPred B₀ k (r • (Pi.single k 1 : I → ℕ)) := by
  unfold boundedPosPred
  have hsum : ∑ j : I, (B₀ k j)⁻ * (((r • (Pi.single k 1 : I → ℕ)) j : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj; simp [hB₀.apply_self j]
    · simp [hj]
  rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, not_le]
  exact_mod_cast (by omega : 0 < r)

/-- For `1 ≤ r`, the ray vector `r • e_k` does not satisfy `boundedNegPred B₀ k`. -/
theorem not_boundedNegPred_smul_single {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) {r : ℕ} (hr : 1 ≤ r) :
    ¬boundedNegPred B₀ k (r • (Pi.single k 1 : I → ℕ)) := by
  unfold boundedNegPred
  have hsum : ∑ j : I, (B₀ k j)⁺ * (((r • (Pi.single k 1 : I → ℕ)) j : ℕ) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = k
    · subst hj; simp [hB₀.apply_self j]
    · simp [hj]
  rw [hsum]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, not_le]
  exact_mod_cast (by omega : 0 < r)

/-- Every unit basis vector `e_i` with `i ≠ k` satisfies `boundedPosPred B₀ k`. -/
theorem single_boundedPosPred_of_ne {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    {k i : I} (h : i ≠ k) : boundedPosPred B₀ k (Pi.single i 1) := by
  unfold boundedPosPred
  rw [Pi.single_eq_of_ne (Ne.symm h), Nat.cast_zero]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (negPart_nonneg _) (Int.natCast_nonneg _)

/-- Every unit basis vector `e_i` with `i ≠ k` satisfies `boundedNegPred B₀ k`. -/
theorem single_boundedNegPred_of_ne {I : Type*} [Fintype I] [DecidableEq I] (B₀ : Matrix I I ℤ)
    {k i : I} (h : i ≠ k) : boundedNegPred B₀ k (Pi.single i 1) := by
  unfold boundedNegPred
  rw [Pi.single_eq_of_ne (Ne.symm h), Nat.cast_zero]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg (posPart_nonneg _) (Int.natCast_nonneg _)

/-- Bounded-coordinate subgroup on the positive half-space `H_{e_k}^+`:
supported on `{n | n k ≤ ∑ j, (B₀ k j)⁻ * n j}`. -/
@[expose]
noncomputable def boundedPosSubgroup {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) :
    Subgroup (ScatteringGroup B₀ d L) :=
  supportSubgroup hB₀ hU (boundedPosPred B₀ k) (fun _ _ ha hb _ ↦ boundedPosPred_add ha hb)

/-- Bounded-coordinate subgroup on the negative half-space `H_{e_k}^-`:
supported on `{n | n k ≤ ∑ j, (B₀ k j)⁺ * n j}`. -/
@[expose]
noncomputable def boundedNegSubgroup {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I) :
    Subgroup (ScatteringGroup B₀ d L) :=
  supportSubgroup hB₀ hU (boundedNegPred B₀ k) (fun _ _ ha hb _ ↦ boundedNegPred_add ha hb)

/-- Membership characterization for `boundedPosSubgroup hB₀ hU k`. -/
theorem mem_boundedPosSubgroup {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    (g : ScatteringGroup B₀ d L) :
    g ∈ boundedPosSubgroup hB₀ hU k ↔ ∀ n, (logMap g).coeff n ≠ 0 → boundedPosPred B₀ k n :=
  Iff.rfl

/-- Membership characterization for `boundedNegSubgroup hB₀ hU k`. -/
theorem mem_boundedNegSubgroup {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (k : I)
    (g : ScatteringGroup B₀ d L) :
    g ∈ boundedNegSubgroup hB₀ hU k ↔ ∀ n, (logMap g).coeff n ≠ 0 → boundedNegPred B₀ k n :=
  Iff.rfl

/-- Finite-polynomial conjugation closure: if `h` is supported on `S_+(B₀, k)` with
`-p*(n)_k ≥ 0`, then `g_k⁻¹ * h * g_k ∈ boundedNegSubgroup`. -/
theorem conj_initWallElem_inv_mem_boundedNeg {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (k : I) {h : ScatteringGroup B₀ d L}
    (hh : ∀ n, (logMap h).coeff n ≠ 0 →
      boundedPosPred B₀ k n ∧ 0 ≤ -pStar B₀ (toIntVec n) k) :
    (initWallElem hB₀ hU L k)⁻¹ * h * initWallElem hB₀ hU L k ∈
      boundedNegSubgroup hB₀ hU k := by
  intro n hne
  rw [logMap_conj_initWallElem_inv hB₀ hU, adInitWallLie_coeff] at hne
  split_ifs at hne with hL
  · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdb : descBinom (-1 * pStar B₀ (toIntVec n) k) r ≠ 0 := left_ne_zero_of_mul hterm
    have ha_ne : (logMap h).coeff (n - r • (Pi.single k 1 : I → ℕ)) ≠ 0 :=
      right_ne_zero_of_mul hterm
    obtain ⟨ha_pos, ha_sign⟩ := hh _ ha_ne
    have hp_eq : pStar B₀ (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) k =
        pStar B₀ (toIntVec n) k := pStar_sub_smul_single_self hB₀ n k hrnk
    rw [hp_eq] at ha_sign
    set N : ℕ := (-pStar B₀ (toIntVec n) k).toNat
    have hN : (N : ℤ) = -pStar B₀ (toIntVec n) k := Int.toNat_of_nonneg ha_sign
    have hrN : r ≤ N := by
      by_contra hgt
      apply hdb
      have harg : -1 * pStar B₀ (toIntVec n) k = (N : ℤ) := by rw [hN]; ring
      rw [harg]
      exact descBinom_eq_zero_of_gt (by omega)
    have hsum_eq : ∑ j : I, (B₀ k j)⁻ * (((n - r • (Pi.single k 1 : I → ℕ)) j : ℕ) : ℤ) =
        ∑ j : I, (B₀ k j)⁻ * (n j : ℤ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj; simp [hB₀.apply_self j]
      · simp [hj]
    have hdiff : ∑ j : I, (B₀ k j)⁺ * (n j : ℤ) - ∑ j : I, (B₀ k j)⁻ * (n j : ℤ) =
        -pStar B₀ (toIntVec n) k := by
      rw [← Finset.sum_sub_distrib, pStar_apply, neg_neg]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := posPart_sub_negPart (B₀ k j)
      calc (B₀ k j)⁺ * (n j : ℤ) - (B₀ k j)⁻ * (n j : ℤ)
          = ((B₀ k j)⁺ - (B₀ k j)⁻) * (n j : ℤ) := by ring
        _ = B₀ k j * (n j : ℤ) := by rw [h]
    unfold boundedPosPred at ha_pos
    rw [hsum_eq] at ha_pos
    have hsub_k : (((n - r • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) = (n k : ℤ) - (r : ℤ) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact Nat.cast_sub hrnk
    rw [hsub_k] at ha_pos
    have hr_le : (r : ℤ) ≤ -pStar B₀ (toIntVec n) k := by
      rw [← hN]; exact_mod_cast hrN
    unfold boundedNegPred
    linarith
  · exact absurd rfl hne

/-- Finite-polynomial conjugation closure: if `h` is supported on `S_-(B₀, k)` with
`p*(n)_k ≥ 0`, then `g_k * h * g_k⁻¹ ∈ boundedPosSubgroup`. -/
theorem conj_initWallElem_mem_boundedPos {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (k : I) {h : ScatteringGroup B₀ d L}
    (hh : ∀ n, (logMap h).coeff n ≠ 0 →
      boundedNegPred B₀ k n ∧ 0 ≤ pStar B₀ (toIntVec n) k) :
    initWallElem hB₀ hU L k * h * (initWallElem hB₀ hU L k)⁻¹ ∈
      boundedPosSubgroup hB₀ hU k := by
  intro n hne
  rw [logMap_conj_initWallElem hB₀ hU, adInitWallLie_coeff] at hne
  split_ifs at hne with hL
  · obtain ⟨r, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hrnk : r ≤ n k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hdb : descBinom (1 * pStar B₀ (toIntVec n) k) r ≠ 0 := left_ne_zero_of_mul hterm
    have ha_ne : (logMap h).coeff (n - r • (Pi.single k 1 : I → ℕ)) ≠ 0 :=
      right_ne_zero_of_mul hterm
    obtain ⟨ha_neg, ha_sign⟩ := hh _ ha_ne
    have hp_eq : pStar B₀ (toIntVec (n - r • (Pi.single k 1 : I → ℕ))) k =
        pStar B₀ (toIntVec n) k := pStar_sub_smul_single_self hB₀ n k hrnk
    rw [hp_eq] at ha_sign
    set N : ℕ := (pStar B₀ (toIntVec n) k).toNat
    have hN : (N : ℤ) = pStar B₀ (toIntVec n) k := Int.toNat_of_nonneg ha_sign
    have hrN : r ≤ N := by
      by_contra hgt
      apply hdb
      have harg : 1 * pStar B₀ (toIntVec n) k = (N : ℤ) := by rw [hN]; ring
      rw [harg]
      exact descBinom_eq_zero_of_gt (by omega)
    have hsum_eq : ∑ j : I, (B₀ k j)⁺ * (((n - r • (Pi.single k 1 : I → ℕ)) j : ℕ) : ℤ) =
        ∑ j : I, (B₀ k j)⁺ * (n j : ℤ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j = k
      · subst hj; simp [hB₀.apply_self j]
      · simp [hj]
    have hdiff : ∑ j : I, (B₀ k j)⁻ * (n j : ℤ) - ∑ j : I, (B₀ k j)⁺ * (n j : ℤ) =
        pStar B₀ (toIntVec n) k := by
      rw [← Finset.sum_sub_distrib, pStar_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := posPart_sub_negPart (B₀ k j)
      calc (B₀ k j)⁻ * (n j : ℤ) - (B₀ k j)⁺ * (n j : ℤ)
          = -(((B₀ k j)⁺ - (B₀ k j)⁻) * (n j : ℤ)) := by ring
        _ = -(B₀ k j * (n j : ℤ)) := by rw [h]
    unfold boundedNegPred at ha_neg
    rw [hsum_eq] at ha_neg
    have hsub_k : (((n - r • (Pi.single k 1 : I → ℕ)) k : ℕ) : ℤ) = (n k : ℤ) - (r : ℤ) := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      exact Nat.cast_sub hrnk
    rw [hsub_k] at ha_neg
    have hr_le : (r : ℤ) ≤ pStar B₀ (toIntVec n) k := by
      rw [← hN]; exact_mod_cast hrN
    unfold boundedPosPred
    linarith
  · exact absurd rfl hne

/-! ### 5. Non-Vacuity and Separation Witnesses -/

/-- Nonzero witness satisfying `boundedPosPred B₀ k` for nontrivial `I`. -/
theorem exists_ne_zero_boundedPosPred {I : Type*} [Fintype I] [Nontrivial I]
    (B₀ : Matrix I I ℤ) (k : I) : ∃ n : I → ℕ, n ≠ 0 ∧ boundedPosPred B₀ k n := by
  classical
  obtain ⟨i, hi⟩ := exists_ne k
  exact ⟨Pi.single i 1, fun h ↦ by have h0 := congr_fun h i; simp at h0,
    single_boundedPosPred_of_ne B₀ hi⟩

/-- Failure witness for `boundedPosPred B₀ k` under skew-symmetrizability. -/
theorem exists_not_boundedPosPred {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) :
    ∃ n : I → ℕ, ¬ boundedPosPred B₀ k n := by
  classical
  exact ⟨Pi.single k 1, by simpa using not_boundedPosPred_smul_single hB₀ k le_rfl⟩

/-- Nonzero witness satisfying `boundedNegPred B₀ k` for nontrivial `I`. -/
theorem exists_ne_zero_boundedNegPred {I : Type*} [Fintype I] [Nontrivial I]
    (B₀ : Matrix I I ℤ) (k : I) : ∃ n : I → ℕ, n ≠ 0 ∧ boundedNegPred B₀ k n := by
  classical
  obtain ⟨i, hi⟩ := exists_ne k
  exact ⟨Pi.single i 1, fun h ↦ by have h0 := congr_fun h i; simp at h0,
    single_boundedNegPred_of_ne B₀ hi⟩

/-- Failure witness for `boundedNegPred B₀ k` under skew-symmetrizability. -/
theorem exists_not_boundedNegPred {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (k : I) :
    ∃ n : I → ℕ, ¬ boundedNegPred B₀ k n := by
  classical
  exact ⟨Pi.single k 1, by simpa using not_boundedNegPred_smul_single hB₀ k le_rfl⟩

private theorem logMap_initWallElem_single_ne_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    {L : ℕ} (hL : 1 ≤ L) (k : I) :
    (logMap (initWallElem hB₀ hU L k)).coeff (Pi.single k 1) ≠ 0 := by
  rw [logMap_initWallElem, initWallLie_coeff]
  have hdk : (d k : ℚ) ≠ 0 := by exact_mod_cast (hB₀.pos k).ne'
  simp only [Pi.single_eq_same, one_smul, le_refl, hL, and_self, ↓reduceIte, tsub_self, pow_zero,
    Nat.cast_one, one_pow, div_one, mul_one]
  exact inv_ne_zero hdk

/-- Non-identity witness in `boundedPosSubgroup hB₀ hU k` for nontrivial `I` and `1 ≤ L`. -/
theorem exists_ne_one_mem_boundedPosSubgroup {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (hL : 1 ≤ L) (k : I) :
    ∃ g ∈ boundedPosSubgroup (L := L) hB₀ hU k, g ≠ 1 := by
  obtain ⟨i, hi⟩ := exists_ne k
  refine ⟨initWallElem hB₀ hU L i, fun n hne ↦ ?_, initWallElem_ne_one hB₀ hU hL i⟩
  obtain ⟨r, rfl⟩ := initWallElem_mem_raySubgroup hB₀ hU L i n hne
  rw [boundedPosPred_def, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero, Nat.cast_zero]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (negPart_nonneg _) (Int.natCast_nonneg _)

/-- Non-membership witness `initWallElem hB₀ hU L k ∉ boundedPosSubgroup hB₀ hU k`. -/
theorem initWallElem_notMem_boundedPosSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (hL : 1 ≤ L) (k : I) :
    initWallElem hB₀ hU L k ∉ boundedPosSubgroup hB₀ hU k := by
  intro hmem
  exact not_boundedPosPred_smul_single hB₀ k le_rfl <| by
    simpa using (mem_boundedPosSubgroup hB₀ hU k _).mp hmem _
      (logMap_initWallElem_single_ne_zero hB₀ hU hL k)

/-- Non-identity witness in `boundedNegSubgroup hB₀ hU k` for nontrivial `I` and `1 ≤ L`. -/
theorem exists_ne_one_mem_boundedNegSubgroup {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (hL : 1 ≤ L) (k : I) :
    ∃ g ∈ boundedNegSubgroup (L := L) hB₀ hU k, g ≠ 1 := by
  obtain ⟨i, hi⟩ := exists_ne k
  refine ⟨initWallElem hB₀ hU L i, fun n hne ↦ ?_, initWallElem_ne_one hB₀ hU hL i⟩
  obtain ⟨r, rfl⟩ := initWallElem_mem_raySubgroup hB₀ hU L i n hne
  rw [boundedNegPred_def, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hi), smul_zero, Nat.cast_zero]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (posPart_nonneg _) (Int.natCast_nonneg _)

/-- Non-membership witness `initWallElem hB₀ hU L k ∉ boundedNegSubgroup hB₀ hU k`. -/
theorem initWallElem_notMem_boundedNegSubgroup {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {L : ℕ} (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det)
    (hL : 1 ≤ L) (k : I) :
    initWallElem hB₀ hU L k ∉ boundedNegSubgroup hB₀ hU k := by
  intro hmem
  exact not_boundedNegPred_smul_single hB₀ k le_rfl <| by
    simpa using (mem_boundedNegSubgroup hB₀ hU k _).mp hmem _
      (logMap_initWallElem_single_ne_zero hB₀ hU hL k)

/-- Separation witness on `Fin 2`: for the skew-symmetric unimodular type-$A_2$ exchange matrix
`B₀ 0 1 = 1, B₀ 1 0 = -1`, `(1, 1)` satisfies `boundedNegPred B₀ 0` and fails
`boundedPosPred B₀ 0`. -/
theorem exists_boundedNegPred_not_boundedPosPred_fin_two :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ) (n : Fin 2 → ℕ),
      B₀.IsSkewSymmetrizer d ∧ IsUnit B₀.det ∧ n ≠ 0 ∧
      boundedNegPred B₀ 0 n ∧ ¬ boundedPosPred B₀ 0 n := by
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let d : Fin 2 → ℤ := fun _ ↦ 1
  let n : Fin 2 → ℕ := fun _ ↦ 1
  have hB₀ : B₀.IsSkewSymmetrizer d :=
    ⟨fun _ ↦ zero_lt_one, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀, d]⟩
  have hU : IsUnit B₀.det := by rw [Matrix.det_fin_two]; simp [B₀]
  have hn0 : n ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; simp [n] at h0
  exact ⟨B₀, d, n, hB₀, hU, hn0,
    by rw [boundedNegPred_def, Fin.sum_univ_two]; simp [B₀, n],
    by rw [boundedPosPred_def, Fin.sum_univ_two]; simp [B₀, n]⟩

/-! ### 6. Action at `m = 0` and Slice Uniqueness -/

/-- Every scattering group automorphism acts as the identity on `z^0 = 1`. -/
theorem op_apply_zero_right {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} (g : ScatteringGroup B₀ d L) (n : I → ℕ) :
    g.op.toFun n 0 = if n = 0 then 1 else 0 := by
  suffices h : ∀ D : ℕ, ∀ n : I → ℕ, expDeg n = D → g.op.toFun n 0 = if n = 0 then 1 else 0 from
    h (expDeg n) n rfl
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro n hdeg
    by_cases hn : n = 0
    · subst hn; simp [g.map_zero]
    · simp only [hn, ↓reduceIte]
      by_cases hL : expDeg n ≤ L
      · have hadd := g.map_add n 0 0
        rw [add_zero] at hadd
        simp only [hL, ↓reduceIte] at hadd
        have hsplit : ∑ b ∈ boxFinset n, g.op.toFun b 0 * g.op.toFun (n - b) 0 =
            g.op.toFun 0 0 * g.op.toFun n 0 + g.op.toFun n 0 * g.op.toFun 0 0 := by
          have h0_mem : (0 : I → ℕ) ∈ boxFinset n := mem_boxFinset.mpr (fun _ ↦ Nat.zero_le _)
          have hn_mem : n ∈ (boxFinset n).erase 0 :=
            Finset.mem_erase.mpr ⟨hn, mem_boxFinset.mpr le_rfl⟩
          rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hn_mem]
          have hsub0 : n - 0 = n := by ext i; simp
          have hsubn : n - n = 0 := by ext i; simp
          rw [hsub0, hsubn]
          have hrest : ∑ b ∈ ((boxFinset n).erase 0).erase n,
              g.op.toFun b 0 * g.op.toFun (n - b) 0 = 0 := by
            refine Finset.sum_eq_zero fun b hb ↦ ?_
            have hbn : b ≠ n := (Finset.mem_erase.mp hb).1
            have hb' := Finset.mem_erase.mp (Finset.mem_erase.mp hb).2
            have hb0 : b ≠ 0 := hb'.1
            have hble : b ≤ n := mem_boxFinset.mp hb'.2
            have hnb0 : n - b ≠ 0 := by
              intro h0
              have := natVec_add_sub_cancel hble
              rw [h0, add_zero] at this
              exact hbn this
            have hblt : expDeg b < D := by
              have h1 := expDeg_add_sub hble
              have h2 : 0 < expDeg (n - b) := expDeg_pos_iff.mpr hnb0
              omega
            rw [ih (expDeg b) hblt b rfl]
            simp only [hb0, ↓reduceIte, zero_mul]
          rw [hrest, add_zero]
        rw [hsplit, g.map_zero, one_mul, mul_one] at hadd
        linarith
      · exact g.op.zero_of_gt n 0 (not_le.mp hL)

/-- Slice uniqueness: two elements of `ScatteringGroup B₀ d L` that agree on all characters
`m` with `m k = a` or `m k = a + 1` are equal. -/
theorem eq_of_eq_on_slice {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {d : I → ℤ} {L : ℕ} {g₁ g₂ : ScatteringGroup B₀ d L} (k : I) (a : ℤ)
    (hslice : ∀ n m, (m k = a ∨ m k = a + 1) → g₁.op.toFun n m = g₂.op.toFun n m) :
    g₁ = g₂ := by
  let S : AddSubgroup (I → ℤ) :=
    { carrier := {m | ∀ n, g₁.op.toFun n m = g₂.op.toFun n m}
      zero_mem' := fun n ↦ by rw [op_apply_zero_right, op_apply_zero_right]
      add_mem' := fun {m₁ m₂} h₁ h₂ n ↦ by
        rw [g₁.map_add, g₂.map_add]
        split_ifs
        · exact Finset.sum_congr rfl fun b _ ↦ by rw [h₁ b, h₂ (n - b)]
        · rfl
      neg_mem' := fun {m} hm ↦ by
        suffices h : ∀ D : ℕ, ∀ n : I → ℕ, expDeg n = D →
            g₁.op.toFun n (-m) = g₂.op.toFun n (-m) from fun n ↦ h (expDeg n) n rfl
        intro D
        induction D using Nat.strong_induction_on with
        | ind D ih =>
          intro n hdeg
          by_cases hL : expDeg n ≤ L
          · have heq : g₁.op.toFun n (m + -m) = g₂.op.toFun n (m + -m) := by
              rw [add_neg_cancel, op_apply_zero_right, op_apply_zero_right]
            rw [g₁.map_add, g₂.map_add] at heq
            simp only [hL, ↓reduceIte] at heq
            have h0 : (0 : I → ℕ) ∈ boxFinset n := mem_boxFinset.mpr (fun _ ↦ Nat.zero_le _)
            rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0] at heq
            have hsub0 : n - 0 = n := by ext i; simp
            rw [hsub0] at heq
            simp only [g₁.map_zero, g₂.map_zero, one_mul] at heq
            have hrest : ∑ b ∈ (boxFinset n).erase 0, g₁.op.toFun b m * g₁.op.toFun (n - b) (-m) =
                ∑ b ∈ (boxFinset n).erase 0, g₂.op.toFun b m * g₂.op.toFun (n - b) (-m) := by
              refine Finset.sum_congr rfl fun b hb ↦ ?_
              have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
              have hble : b ≤ n := mem_boxFinset.mp (Finset.mem_erase.mp hb).2
              have hlt : expDeg (n - b) < D := by
                have h1 := expDeg_add_sub hble
                have h2 : 0 < expDeg b := expDeg_pos_iff.mpr hb0
                omega
              rw [hm b, ih (expDeg (n - b)) hlt (n - b) rfl]
            rw [hrest] at heq
            exact add_right_cancel heq
          · rw [g₁.op.zero_of_gt n (-m) (not_le.mp hL), g₂.op.zero_of_gt n (-m) (not_le.mp hL)] }
  have hmem_a : ∀ m : I → ℤ, m k = a → m ∈ S := fun m hm n ↦ hslice n m (Or.inl hm)
  have hmem_a1 : ∀ m : I → ℤ, m k = a + 1 → m ∈ S := fun m hm n ↦ hslice n m (Or.inr hm)
  have hek : (Pi.single k 1 : I → ℤ) ∈ S := by
    have h1 : ((a + 1) • (Pi.single k 1 : I → ℤ)) ∈ S := hmem_a1 _ (by simp)
    have h2 : (a • (Pi.single k 1 : I → ℤ)) ∈ S := hmem_a _ (by simp)
    have hsub : (a + 1) • (Pi.single k 1 : I → ℤ) - a • (Pi.single k 1 : I → ℤ) =
        Pi.single k 1 := by
      ext i; by_cases hi : i = k <;> simp [hi]
    rw [← hsub]
    exact S.sub_mem h1 h2
  have hmem_all : ∀ m : I → ℤ, m ∈ S := by
    intro m
    set m0 : I → ℤ := m - m k • (Pi.single k 1 : I → ℤ)
    have hm0k : m0 k = 0 := by simp [m0]
    have hm0 : m0 ∈ S := by
      have h1 : m0 + a • (Pi.single k 1 : I → ℤ) ∈ S := hmem_a _ (by simp [hm0k])
      have h2 : a • (Pi.single k 1 : I → ℤ) ∈ S := hmem_a _ (by simp)
      have hsub : (m0 + a • (Pi.single k 1 : I → ℤ)) - a • (Pi.single k 1 : I → ℤ) = m0 := by
        simp
      rw [← hsub]
      exact S.sub_mem h1 h2
    have hmul : m k • (Pi.single k 1 : I → ℤ) ∈ S := S.zsmul_mem hek (m k)
    have hdecomp : m0 + m k • (Pi.single k 1 : I → ℤ) = m := sub_add_cancel _ _
    rw [← hdecomp]
    exact S.add_mem hm0 hmul
  ext n m
  exact hmem_all m n

end InitialWallSection

end TauCeti
