module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta.MultiratePartitionedRK

/-!
# Kraaijevanger Algebraic Absolute Monotonicity for Runge–Kutta Methods

This module formalizes Kraaijevanger's algebraic absolute monotonicity condition for general
`s`-stage Runge–Kutta methods represented by `ButcherTableau s`, together with its structural
consequences for linear positivity preservation, entrywise tableau non-negativity, explicit
positive-weight necessity, and verification on the optimal 3-stage, 3rd-order Shu–Osher tableau.

## Main definitions

- `PaperLib.NumericalAnalysis.RungeKutta.IsKraaijevangerAbsolutelyMonotonicAt`: the six-condition
  Kraaijevanger algebraic absolute monotonicity predicate for a Butcher tableau `T` at step ratio
  `r : ℝ`.

## Main results

- `PaperLib.NumericalAnalysis.RungeKutta.isKraaijevangerAbsolutelyMonotonicAt_iff`: unfolding
  characterization of `IsKraaijevangerAbsolutelyMonotonicAt`.
- `PaperLib.NumericalAnalysis.RungeKutta.IsKraaijevangerAbsolutelyMonotonicAt.nonneg`,
  `IsKraaijevangerAbsolutelyMonotonicAt.isUnit_det`,
  `IsKraaijevangerAbsolutelyMonotonicAt.stageMatrix_nonneg`,
  `IsKraaijevangerAbsolutelyMonotonicAt.stageWeight_nonneg`,
  `IsKraaijevangerAbsolutelyMonotonicAt.outputMatrix_nonneg`,
  `IsKraaijevangerAbsolutelyMonotonicAt.outputWeight_nonneg`: componentwise projections of the six
  defining conditions.
- `PaperLib.NumericalAnalysis.RungeKutta.isKraaijevangerAbsolutelyMonotonicAt_zero_iff`: at
  `r = 0`, algebraic absolute monotonicity is equivalent to `A ≥ 0` and `b ≥ 0`.
- `PaperLib.NumericalAnalysis.RungeKutta.dahlquist_stage_and_step_nonneg`: non-negativity of all
  stages and the step output on the real Dahlquist test equation `y' = λ y` whenever
  `-r ≤ h * λ ≤ 0` and `0 ≤ y₀`.
- `PaperLib.NumericalAnalysis.RungeKutta.not_isKraaijevangerAbsolutelyMonotonicAt_of_neg_matrix`:
  any negative coefficient `a_{ij} < 0` unconditionally precludes algebraic absolute monotonicity
  at every `r : ℝ`, whether the tableau is explicit or implicit.
- `PaperLib.NumericalAnalysis.RungeKutta.kraaijevanger_positive_weights_necessary_of_explicit`:
  for an explicit tableau that is algebraically absolutely monotonic at some `r > 0`, we have
  `A ≥ 0`, `b ≥ 0`, and every active stage has strictly positive weight `0 < b_k`.
- `shuOsherRK3Tableau_isKraaijevangerAbsolutelyMonotonicAt_one`: the explicit 3-stage, 3rd-order
  Shu–Osher tableau is Kraaijevanger absolutely monotonic at `r = 1`.

## References

- J. F. B. M. Kraaijevanger, *Contractivity of Runge–Kutta methods*, BIT Numerical Mathematics
  **31** (1991), 482–528, DOI `10.1007/BF01933264`.
- I. Higueras, *Representations of Runge–Kutta methods and strong stability preserving methods*,
  SIAM Journal on Numerical Analysis **43** (2005/2006), 924–948,
  DOI `10.1137/S0036142903427068`.
- S. Gottlieb, D. Ketcheson, and C.-W. Shu, *Strong Stability Preserving Runge–Kutta and Multistep
  Time Discretizations*, World Scientific, 2011, ISBN `978-981-4289-26-9`.
-/

public section

namespace PaperLib.NumericalAnalysis.RungeKutta

open ButcherTableau
open scoped Matrix

/-- Kraaijevanger algebraic absolute monotonicity of an `s`-stage Butcher tableau `T` at step ratio
`r : ℝ`: `0 ≤ r`, `I + r A` is invertible, `(I + r A)⁻¹ A ≥ 0`, `(I + r A)⁻¹ 1 ≥ 0`,
`bᵀ (I + r A)⁻¹ ≥ 0`, and `r bᵀ (I + r A)⁻¹ 1 ≤ 1`. -/
def IsKraaijevangerAbsolutelyMonotonicAt {s : ℕ} (T : ButcherTableau s) (r : ℝ) : Prop :=
  0 ≤ r ∧
  IsUnit (1 + r • T.matrix).det ∧
  (∀ i j : Fin s, 0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) i j) ∧
  (∀ i : Fin s, 0 ≤ ((1 + r • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i) ∧
  (∀ k : Fin s, 0 ≤ Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k) ∧
  r * (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ ⬝ᵥ (1 : Fin s → ℝ)) ≤ 1

/-- Characterization of Kraaijevanger algebraic absolute monotonicity of `T` at step ratio `r`. -/
theorem isKraaijevangerAbsolutelyMonotonicAt_iff {s : ℕ} {T : ButcherTableau s} {r : ℝ} :
    IsKraaijevangerAbsolutelyMonotonicAt T r ↔
      0 ≤ r ∧
      IsUnit (1 + r • T.matrix).det ∧
      (∀ i j : Fin s, 0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) i j) ∧
      (∀ i : Fin s, 0 ≤ ((1 + r • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i) ∧
      (∀ k : Fin s, 0 ≤ Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k) ∧
      r * (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ ⬝ᵥ (1 : Fin s → ℝ)) ≤ 1 :=
  Iff.rfl

/-- Kraaijevanger algebraic absolute monotonicity at `r` requires `0 ≤ r`. -/
theorem IsKraaijevangerAbsolutelyMonotonicAt.nonneg {s : ℕ} {T : ButcherTableau s} {r : ℝ}
    (h : IsKraaijevangerAbsolutelyMonotonicAt T r) : 0 ≤ r :=
  h.1

/-- Kraaijevanger algebraic absolute monotonicity at `r` ensures `I + r A` is invertible. -/
theorem IsKraaijevangerAbsolutelyMonotonicAt.isUnit_det {s : ℕ} {T : ButcherTableau s} {r : ℝ}
    (h : IsKraaijevangerAbsolutelyMonotonicAt T r) : IsUnit (1 + r • T.matrix).det :=
  h.2.1

/-- Non-negativity of the Kraaijevanger stage matrix `(I + r A)⁻¹ A`. -/
theorem IsKraaijevangerAbsolutelyMonotonicAt.stageMatrix_nonneg {s : ℕ} {T : ButcherTableau s}
    {r : ℝ} (h : IsKraaijevangerAbsolutelyMonotonicAt T r) (i j : Fin s) :
    0 ≤ ((1 + r • T.matrix)⁻¹ * T.matrix) i j :=
  h.2.2.1 i j

/-- Non-negativity of the Kraaijevanger stage weight vector `(I + r A)⁻¹ 1`. -/
theorem IsKraaijevangerAbsolutelyMonotonicAt.stageWeight_nonneg {s : ℕ} {T : ButcherTableau s}
    {r : ℝ} (h : IsKraaijevangerAbsolutelyMonotonicAt T r) (i : Fin s) :
    0 ≤ ((1 + r • T.matrix)⁻¹ *ᵥ (1 : Fin s → ℝ)) i :=
  h.2.2.2.1 i

/-- Non-negativity of the Kraaijevanger output row `bᵀ (I + r A)⁻¹`. -/
theorem IsKraaijevangerAbsolutelyMonotonicAt.outputMatrix_nonneg {s : ℕ} {T : ButcherTableau s}
    {r : ℝ} (h : IsKraaijevangerAbsolutelyMonotonicAt T r) (k : Fin s) :
    0 ≤ Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ k :=
  h.2.2.2.2.1 k

/-- Non-negativity of the Kraaijevanger output weight `1 - r bᵀ (I + r A)⁻¹ 1`. -/
theorem IsKraaijevangerAbsolutelyMonotonicAt.outputWeight_nonneg {s : ℕ} {T : ButcherTableau s}
    {r : ℝ} (h : IsKraaijevangerAbsolutelyMonotonicAt T r) :
    0 ≤ 1 - r * (Matrix.vecMul T.weights (1 + r • T.matrix)⁻¹ ⬝ᵥ (1 : Fin s → ℝ)) :=
  sub_nonneg.mpr h.2.2.2.2.2

/-- At `r = 0`, Kraaijevanger algebraic absolute monotonicity is equivalent to entrywise
non-negativity of `T.matrix` and `T.weights`. -/
theorem isKraaijevangerAbsolutelyMonotonicAt_zero_iff {s : ℕ} {T : ButcherTableau s} :
    IsKraaijevangerAbsolutelyMonotonicAt T 0 ↔
      (∀ i j : Fin s, 0 ≤ T.matrix i j) ∧ (∀ k : Fin s, 0 ≤ T.weights k) := by
  rw [isKraaijevangerAbsolutelyMonotonicAt_iff]
  have h1inv : (1 : Matrix (Fin s) (Fin s) ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (one_mul 1)
  simp only [le_refl, zero_smul, add_zero, Matrix.det_one, isUnit_one, h1inv, one_mul,
    Matrix.one_mulVec, Pi.one_apply, zero_le_one, implies_true, Matrix.vecMul_one, zero_mul,
    true_and, and_true]

/-- **Dahlquist Stage and Step Non-Negativity**: if `T` is Kraaijevanger absolutely monotonic at
`r`, then for any step size `h` and linear rate `lam` satisfying `-r ≤ h * lam ≤ 0`, any stage
solution `Y` of `y' = lam * y` starting from `0 ≤ y₀` satisfies `0 ≤ Y i` for all stages `i` and
produces a non-negative step output `0 ≤ T.stageOut (fun y ↦ lam * y) h y₀ Y`. -/
theorem dahlquist_stage_and_step_nonneg {s : ℕ} {T : ButcherTableau s} {r h lam y₀ : ℝ}
    {Y : Fin s → ℝ} (hAM : IsKraaijevangerAbsolutelyMonotonicAt T r)
    (hz_ge : -r ≤ h * lam) (hz_le : h * lam ≤ 0) (hy₀ : 0 ≤ y₀)
    (hY : T.IsStageSolution (fun y ↦ lam * y) h y₀ Y) :
    (∀ i : Fin s, 0 ≤ Y i) ∧ 0 ≤ T.stageOut (fun y ↦ lam * y) h y₀ Y := by
  let z : ℝ := h * lam
  let M : Matrix (Fin s) (Fin s) ℝ := 1 + r • T.matrix
  let P : Matrix (Fin s) (Fin s) ℝ := M⁻¹ * T.matrix
  let v : Fin s → ℝ := M⁻¹ *ᵥ (1 : Fin s → ℝ)
  let q : Fin s → ℝ := Matrix.vecMul T.weights M⁻¹
  have hY_eq : Y = y₀ • (1 : Fin s → ℝ) + z • (T.matrix *ᵥ Y) := by
    ext i
    have hi := (isStageSolution_iff_forall.mp hY i).symm
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, z, Matrix.mulVec,
      dotProduct] at hi ⊢
    rw [hi, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hMY : M *ᵥ Y = y₀ • (1 : Fin s → ℝ) + (r + z) • (T.matrix *ᵥ Y) := by
    calc
      M *ᵥ Y = Y + r • (T.matrix *ᵥ Y) := by
        simp [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      _ = y₀ • (1 : Fin s → ℝ) + (r + z) • (T.matrix *ᵥ Y) := by
        nth_rw 1 [hY_eq]
        rw [add_assoc, ← add_smul, add_comm z r]
  have hY_rep : Y = y₀ • v + (r + z) • (P *ᵥ Y) := by
    have hinv : M⁻¹ *ᵥ (M *ᵥ Y) = Y := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAM.isUnit_det, Matrix.one_mulVec]
    nth_rw 1 [← hinv]
    rw [hMY, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hrow : ∀ i : Fin s, v i + r * (P *ᵥ (1 : Fin s → ℝ)) i = 1 := by
    have hvec : v + r • (P *ᵥ (1 : Fin s → ℝ)) = (1 : Fin s → ℝ) := by
      calc
        v + r • (P *ᵥ (1 : Fin s → ℝ))
            = M⁻¹ *ᵥ (1 : Fin s → ℝ) + M⁻¹ *ᵥ (r • (T.matrix *ᵥ (1 : Fin s → ℝ))) := by
              simp [v, P, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
        _ = M⁻¹ *ᵥ (M *ᵥ (1 : Fin s → ℝ)) := by
              rw [← Matrix.mulVec_add]
              congr 1
              simp [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
        _ = (1 : Fin s → ℝ) := by
              rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAM.isUnit_det, Matrix.one_mulVec]
    intro i
    have hi := congrFun hvec i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
  have hY_nonneg : ∀ i : Fin s, 0 ≤ Y i := by
    rcases hz_le.eq_or_lt with hz0 | hz_neg
    · intro i
      have hi := congrFun hY_eq i
      simp [hz0, z] at hi
      linarith
    · intro i
      have hr_pos : 0 < r := by linarith
      have hrz_nonneg : 0 ≤ r + z := by linarith
      have hrz_lt : r + z < r := by linarith
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ Y ⟨i, Finset.mem_univ i⟩
      suffices 0 ≤ Y i₀ from le_trans this (hi₀_min i (Finset.mem_univ i))
      by_contra hlt
      have hm_neg : Y i₀ < 0 := lt_of_not_ge hlt
      have hPY : (P *ᵥ (1 : Fin s → ℝ)) i₀ * Y i₀ ≤ (P *ᵥ Y) i₀ := by
        simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hi₀_min j (Finset.mem_univ j))
            (hAM.stageMatrix_nonneg i₀ j)
      have hrP1_le : r * (P *ᵥ (1 : Fin s → ℝ)) i₀ ≤ 1 := by
        linarith [hrow i₀, hAM.stageWeight_nonneg i₀]
      have hcoeff_lt : (r + z) * (P *ᵥ (1 : Fin s → ℝ)) i₀ < 1 := by
        have hmul : r * ((r + z) * (P *ᵥ (1 : Fin s → ℝ)) i₀) < r * 1 := by
          calc
            r * ((r + z) * (P *ᵥ (1 : Fin s → ℝ)) i₀)
                = (r + z) * (r * (P *ᵥ (1 : Fin s → ℝ)) i₀) := by ring
            _ ≤ (r + z) * 1 := mul_le_mul_of_nonneg_left hrP1_le hrz_nonneg
            _ < r * 1 := by linarith [hrz_lt]
        exact lt_of_mul_lt_mul_left hmul hr_pos.le
      have hrep_i₀ := congrFun hY_rep i₀
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrep_i₀
      have hv_nonneg : 0 ≤ y₀ * v i₀ := mul_nonneg hy₀ (hAM.stageWeight_nonneg i₀)
      have hge : ((r + z) * (P *ᵥ (1 : Fin s → ℝ)) i₀) * Y i₀ ≤ Y i₀ := by
        have hmul := mul_le_mul_of_nonneg_left hPY hrz_nonneg
        rw [← mul_assoc] at hmul
        linarith
      nlinarith [hm_neg]
  refine ⟨hY_nonneg, ?_⟩
  have hqM : Matrix.vecMul q M = T.weights := by
    dsimp only [q]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hAM.isUnit_det, Matrix.vecMul_one]
  have hqMY : q ⬝ᵥ (M *ᵥ Y) = T.weights ⬝ᵥ Y := by
    rw [Matrix.dotProduct_mulVec, hqM]
  have hsub : z • (T.matrix *ᵥ Y) = Y - y₀ • (1 : Fin s → ℝ) := by
    conv_rhs => rw [hY_eq]
    rw [add_sub_cancel_left]
  have hout_eq :
      T.stageOut (fun y ↦ lam * y) h y₀ Y =
        (1 - r * (q ⬝ᵥ (1 : Fin s → ℝ))) * y₀ + (r + z) * (q ⬝ᵥ Y) := by
    have hstageOut : T.stageOut (fun y ↦ lam * y) h y₀ Y = y₀ + z * (T.weights ⬝ᵥ Y) := by
      simp only [stageOut_apply, smul_eq_mul, dotProduct, z]
      rw [mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hz_dot : z * (T.weights ⬝ᵥ Y) =
        z * (q ⬝ᵥ Y) + r * (q ⬝ᵥ (Y - y₀ • (1 : Fin s → ℝ))) := by
      rw [← hqMY]
      have hM_expand : M *ᵥ Y = Y + r • (T.matrix *ᵥ Y) := by
        simp [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      rw [hM_expand, dotProduct_add, mul_add, dotProduct_smul, smul_eq_mul,
        ← hsub, dotProduct_smul, smul_eq_mul]
      ring
    rw [hstageOut, hz_dot, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    ring
  rw [hout_eq]
  have hqY_nonneg : 0 ≤ q ⬝ᵥ Y := by
    rw [dotProduct]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hAM.outputMatrix_nonneg k) (hY_nonneg k)
  exact add_nonneg (mul_nonneg hAM.outputWeight_nonneg hy₀) (mul_nonneg (by linarith) hqY_nonneg)

/-- Elementary M-matrix inverse positivity: if `B ≥ 0`, every row sum of `B` is at most `1`, and
`I - B` is invertible, then `(I - B)⁻¹` is entrywise non-negative. -/
private lemma inv_one_sub_nonneg {s : ℕ} {B : Matrix (Fin s) (Fin s) ℝ}
    (hB : ∀ i j : Fin s, 0 ≤ B i j) (hrow : ∀ i : Fin s, (∑ j : Fin s, B i j) ≤ 1)
    (hdet : IsUnit (1 - B).det) :
    ∀ i j : Fin s, 0 ≤ (1 - B)⁻¹ i j := by
  classical
  intro i₀ j₀
  let x : Fin s → ℝ := fun i ↦ (1 - B)⁻¹ i j₀
  have hx_ge : ∀ i : Fin s, (∑ j : Fin s, B i j * x j) ≤ x i := fun i ↦ by
    have hmul : ((1 - B) *ᵥ x) i = (1 : Matrix (Fin s) (Fin s) ℝ) i j₀ := by
      change ∑ k : Fin s, (1 - B) i k * (1 - B)⁻¹ k j₀ = _
      rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hdet]
    have hone : (0 : ℝ) ≤ (1 : Matrix (Fin s) (Fin s) ℝ) i j₀ := by
      by_cases hij : i = j₀ <;> simp [Matrix.one_apply, hij]
    have hsub : ((1 - B) *ᵥ x) i = x i - ∑ j : Fin s, B i j * x j := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    linarith
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ x ⟨i₀, Finset.mem_univ i₀⟩
  suffices 0 ≤ x imin from le_trans this (himin i₀ (Finset.mem_univ i₀))
  by_contra hlt
  have hm_neg : x imin < 0 := lt_of_not_ge hlt
  let m : ℝ := x imin
  let S : Finset (Fin s) := Finset.univ.filter fun i ↦ x i = m
  have himin_mem : imin ∈ S := by simp [S, m]
  have hS_props : ∀ i ∈ S, (∑ j : Fin s, B i j) = 1 ∧ ∀ j ∉ S, B i j = 0 := by
    intro i hi
    have hxi : x i = m := (Finset.mem_filter.mp hi).2
    have hdecomp :
        (∑ j : Fin s, B i j * x j) =
          (∑ j : Fin s, B i j) * m + ∑ j : Fin s, B i j * (x j - m) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hterm_nn : ∀ j : Fin s, 0 ≤ B i j * (x j - m) := fun j ↦
      mul_nonneg (hB i j) (sub_nonneg.mpr (himin j (Finset.mem_univ j)))
    have hsum_nn : 0 ≤ ∑ j : Fin s, B i j * (x j - m) := Finset.sum_nonneg fun j _ ↦ hterm_nn j
    have hrow_mul : m ≤ (∑ j : Fin s, B i j) * m := by nlinarith [hrow i, hm_neg]
    have hge_i : (∑ j : Fin s, B i j) * m + ∑ j : Fin s, B i j * (x j - m) ≤ m := by
      rw [← hdecomp, ← hxi]; exact hx_ge i
    have hrow_eq_mul : (∑ j : Fin s, B i j) * m = m := by linarith
    have hrow_eq : (∑ j : Fin s, B i j) = 1 := by
      have : ((∑ j : Fin s, B i j) - 1) * m = 0 := by linarith [hrow_eq_mul]
      rcases mul_eq_zero.mp this with h1 | h2
      · linarith
      · exact absurd h2 hm_neg.ne
    have hdiff_zero : (∑ j : Fin s, B i j * (x j - m)) = 0 := by linarith [hrow_eq_mul]
    refine ⟨hrow_eq, fun j hj ↦ ?_⟩
    have hj_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hdiff_zero j (Finset.mem_univ j)
    have hxj_ne : x j - m ≠ 0 := sub_ne_zero.mpr fun hEq ↦ hj (by simp [S, hEq])
    exact (mul_eq_zero.mp hj_zero).resolve_right hxj_ne
  have hzero_out : ∀ i ∈ S, ∀ j ∉ S, (1 - B) i j = 0 := fun i hi j hj ↦ by
    have hij : i ≠ j := fun hEq ↦ hj (hEq ▸ hi)
    simp [Matrix.sub_apply, hij, (hS_props i hi).2 j hj]
  let D : Matrix S S ℝ := Matrix.submatrix (1 - B) Subtype.val Subtype.val
  have hD_one : D *ᵥ (1 : S → ℝ) = 0 := by
    ext ⟨i, hi⟩
    simp only [D, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.one_apply, mul_one,
      Pi.zero_apply]
    have hsum_eq : (∑ j : S, (1 - B) i j.1) = ∑ j : Fin s, (1 - B) i j := by
      rw [Finset.sum_coe_sort S (fun j ↦ (1 - B) i j)]
      exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hzero_out i hi j hj
    rw [hsum_eq]
    have h1 : (∑ j : Fin s, (1 - B) i j) = 1 - ∑ j : Fin s, B i j := by
      simp [Matrix.sub_apply, Matrix.one_apply]
    rw [h1, (hS_props i hi).1, sub_self]
  have hD_det : D.det = 0 := by
    by_contra hne
    have hunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hne
    have h1 : (1 : S → ℝ) = 0 := by
      calc
        (1 : S → ℝ) = D⁻¹ *ᵥ (D *ᵥ (1 : S → ℝ)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = 0 := by rw [hD_one, Matrix.mulVec_zero]
    have h01 : (1 : ℝ) = 0 := congrFun h1 ⟨imin, himin_mem⟩
    norm_num at h01
  have hDt_det : Dᵀ.det = 0 := by rw [Matrix.det_transpose, hD_det]
  obtain ⟨u, hu_ne, hu_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDt_det
  let U : Fin s → ℝ := fun i ↦ if hi : i ∈ S then u ⟨i, hi⟩ else 0
  have hU_ne : U ≠ 0 := by
    intro hU0
    apply hu_ne
    ext ⟨i, hi⟩
    have := congrFun hU0 i
    simpa [U, hi] using this
  have hU_ker : (1 - B)ᵀ *ᵥ U = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have hsum_S : (∑ i : Fin s, (1 - B) i j * U i) = ∑ i : S, (1 - B) i.1 j * u i := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [U, hi]),
        ← Finset.sum_coe_sort S (fun i ↦ (1 - B) i j * U i)]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [U, i.2]
    rw [hsum_S]
    by_cases hj : j ∈ S
    · have := congrFun hu_ker ⟨j, hj⟩
      simpa [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.submatrix_apply] using this
    · exact Finset.sum_eq_zero fun i _ ↦ by rw [hzero_out i.1 i.2 j hj, zero_mul]
  have hdet0 : (1 - B).det = 0 := by
    rw [← Matrix.det_transpose]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨U, hU_ne, hU_ker⟩
  exact hdet.ne_zero hdet0

/-- Kraaijevanger algebraic absolute monotonicity implies entrywise non-negativity of `I + r A`,
`A`, and `b` for arbitrary (explicit or implicit) Butcher tableaus. -/
private lemma matrix_and_weights_nonneg_of_isAM {s : ℕ} {T : ButcherTableau s} {r : ℝ}
    (hAM : IsKraaijevangerAbsolutelyMonotonicAt T r) :
    (∀ i j : Fin s, 0 ≤ T.matrix i j) ∧ (∀ k : Fin s, 0 ≤ T.weights k) := by
  let M : Matrix (Fin s) (Fin s) ℝ := 1 + r • T.matrix
  let P : Matrix (Fin s) (Fin s) ℝ := M⁻¹ * T.matrix
  let B : Matrix (Fin s) (Fin s) ℝ := r • P
  have h1subB : 1 - B = M⁻¹ := by
    have hmul : M⁻¹ + B = 1 := by
      calc
        M⁻¹ + B = M⁻¹ * (1 + r • T.matrix) := by
          rw [mul_add, mul_one, Matrix.mul_smul]
        _ = 1 := Matrix.nonsing_inv_mul M hAM.isUnit_det
    exact (eq_sub_of_add_eq hmul).symm
  have hB_nn : ∀ i j : Fin s, 0 ≤ B i j := fun i j ↦
    mul_nonneg hAM.nonneg (hAM.stageMatrix_nonneg i j)
  have hB_row : ∀ i : Fin s, (∑ j : Fin s, B i j) ≤ 1 := fun i ↦ by
    have hv : ((1 - B) *ᵥ (1 : Fin s → ℝ)) i = 1 - ∑ j : Fin s, B i j := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp [Matrix.mulVec, dotProduct]
    have hnn : 0 ≤ ((1 - B) *ᵥ (1 : Fin s → ℝ)) i := by
      rw [h1subB]; exact hAM.stageWeight_nonneg i
    linarith
  have h1subB_unit : IsUnit (1 - B).det := by
    rw [h1subB, isUnit_iff_ne_zero]
    exact left_ne_zero_of_mul_eq_one (b := M.det) (by
      rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hAM.isUnit_det, Matrix.det_one])
  have hM_nn : ∀ i j : Fin s, 0 ≤ M i j := by
    have hinv_eq : (1 - B)⁻¹ = M := by
      rw [h1subB]
      exact Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul M hAM.isUnit_det)
    intro i j
    rw [← hinv_eq]
    exact inv_one_sub_nonneg hB_nn hB_row h1subB_unit i j
  constructor
  · intro i j
    have hA_eq : T.matrix = M * P := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hAM.isUnit_det, one_mul]
    rw [hA_eq, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hM_nn i k) (hAM.stageMatrix_nonneg k j)
  · intro k
    have hb_eq : T.weights = Matrix.vecMul (Matrix.vecMul T.weights M⁻¹) M := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul M hAM.isUnit_det, Matrix.vecMul_one]
    rw [hb_eq, Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hAM.outputMatrix_nonneg i) (hM_nn i k)

/-- **Negative Matrix-Entry Obstruction**: if a Butcher tableau has a strictly negative entry
`T.matrix i j < 0`, then it cannot be Kraaijevanger algebraically absolutely monotonic at any
`r : ℝ`. -/
theorem not_isKraaijevangerAbsolutelyMonotonicAt_of_neg_matrix {s : ℕ} {T : ButcherTableau s}
    {r : ℝ} {i j : Fin s} (hneg : T.matrix i j < 0) :
    ¬ IsKraaijevangerAbsolutelyMonotonicAt T r := fun hAM ↦
  not_le_of_gt hneg ((matrix_and_weights_nonneg_of_isAM hAM).1 i j)

/-- Downward monotonicity in `r`: if `T` is Kraaijevanger absolutely monotonic at `r`, then it is
also Kraaijevanger absolutely monotonic at every `t ∈ [0, r]`. -/
private lemma isKraaijevangerAbsolutelyMonotonicAt_of_le {s : ℕ} {T : ButcherTableau s} {r t : ℝ}
    (hAM : IsKraaijevangerAbsolutelyMonotonicAt T r) (ht0 : 0 ≤ t) (htr : t ≤ r) :
    IsKraaijevangerAbsolutelyMonotonicAt T t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · exact isKraaijevangerAbsolutelyMonotonicAt_zero_iff.mpr
      (matrix_and_weights_nonneg_of_isAM hAM)
  · have hr_pos : 0 < r := lt_of_lt_of_le ht_pos htr
    let M : Matrix (Fin s) (Fin s) ℝ := 1 + r • T.matrix
    let P : Matrix (Fin s) (Fin s) ℝ := M⁻¹ * T.matrix
    let v : Fin s → ℝ := M⁻¹ *ᵥ (1 : Fin s → ℝ)
    let q : Fin s → ℝ := Matrix.vecMul T.weights M⁻¹
    let B : Matrix (Fin s) (Fin s) ℝ := (r - t) • P
    have hB_nn : ∀ i j : Fin s, 0 ≤ B i j := fun i j ↦
      mul_nonneg (sub_nonneg.mpr htr) (hAM.stageMatrix_nonneg i j)
    have hP_row : ∀ i : Fin s, v i + r * (∑ j : Fin s, P i j) = 1 := by
      have hvec : v + r • (P *ᵥ (1 : Fin s → ℝ)) = (1 : Fin s → ℝ) := by
        calc
          v + r • (P *ᵥ (1 : Fin s → ℝ))
              = M⁻¹ *ᵥ (1 : Fin s → ℝ) + M⁻¹ *ᵥ (r • (T.matrix *ᵥ (1 : Fin s → ℝ))) := by
                simp [v, P, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
          _ = M⁻¹ *ᵥ (M *ᵥ (1 : Fin s → ℝ)) := by
                rw [← Matrix.mulVec_add]; congr 1
                simp [M, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
          _ = (1 : Fin s → ℝ) := by
                rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAM.isUnit_det,
                  Matrix.one_mulVec]
      intro i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] using
        congrFun hvec i
    have hB_row_lt : ∀ i : Fin s, (∑ j : Fin s, B i j) < 1 := fun i ↦ by
      have hsum : (∑ j : Fin s, B i j) = (r - t) * ∑ j : Fin s, P i j := by
        simp [B, Finset.mul_sum]
      rw [hsum]
      have hmul : r * ((r - t) * ∑ j : Fin s, P i j) < r * 1 := by
        have hP_le : r * (∑ j : Fin s, P i j) ≤ 1 := by
          linarith [hP_row i, hAM.stageWeight_nonneg i]
        calc
          r * ((r - t) * ∑ j : Fin s, P i j) = (r - t) * (r * ∑ j : Fin s, P i j) := by ring
          _ ≤ (r - t) * 1 := mul_le_mul_of_nonneg_left hP_le (sub_nonneg.mpr htr)
          _ < r * 1 := by linarith
      exact lt_of_mul_lt_mul_left hmul hr_pos.le
    have h1subB_unit : IsUnit (1 - B).det := by
      rw [isUnit_iff_ne_zero]
      intro hdet0
      obtain ⟨x, hx_ne, hx_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hne_i : ∃ i : Fin s, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (funext hall)
      obtain ⟨i₁, hi₁⟩ := hne_i
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ |x i|) ⟨i₁, Finset.mem_univ i₁⟩
      have hM_pos : 0 < |x i₀| :=
        lt_of_lt_of_le (abs_pos.mpr hi₁) (hi₀ i₁ (Finset.mem_univ i₁))
      have hx_eq : x i₀ = ∑ j : Fin s, B i₀ j * x j := by
        have h0 : ((1 - B) *ᵥ x) i₀ = 0 := congrFun hx_ker i₀
        rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h0
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at h0
        linarith
      have habs : |x i₀| ≤ (∑ j : Fin s, B i₀ j) * |x i₀| := by
        calc
          |x i₀| = |∑ j : Fin s, B i₀ j * x j| := by rw [hx_eq]
          _ ≤ ∑ j : Fin s, |B i₀ j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin s, B i₀ j * |x j| :=
            Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hB_nn i₀ j)]
          _ ≤ ∑ j : Fin s, B i₀ j * |x i₀| :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (hB_nn i₀ j)
          _ = (∑ j : Fin s, B i₀ j) * |x i₀| := by rw [Finset.sum_mul]
      nlinarith [hB_row_lt i₀, hM_pos]
    have hinv_nn : ∀ i j : Fin s, 0 ≤ (1 - B)⁻¹ i j :=
      inv_one_sub_nonneg hB_nn (fun i ↦ (hB_row_lt i).le) h1subB_unit
    have hMt_eq : 1 + t • T.matrix = M * (1 - B) := Eq.symm <| by
      calc
        M * (1 - B) = M - (r - t) • (M * (M⁻¹ * T.matrix)) := by
          rw [mul_sub, mul_one, Matrix.mul_smul]
        _ = (1 + r • T.matrix) - (r - t) • T.matrix := by
          rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hAM.isUnit_det, one_mul]
        _ = 1 + t • T.matrix := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    have hMt_eq' : 1 + t • T.matrix = (1 - B) * M := Eq.symm <| by
      have hAM_comm : T.matrix * M = M * T.matrix := by
        simp only [M, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul]
      calc
        (1 - B) * M = M - (r - t) • (M⁻¹ * (T.matrix * M)) := by
          rw [sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = M - (r - t) • (M⁻¹ * (M * T.matrix)) := by rw [hAM_comm]
        _ = (1 + r • T.matrix) - (r - t) • T.matrix := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hAM.isUnit_det, one_mul]
        _ = 1 + t • T.matrix := by
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    have hMt_unit : IsUnit (1 + t • T.matrix).det := by
      rw [hMt_eq, Matrix.det_mul]
      exact hAM.isUnit_det.mul h1subB_unit
    have hMt_inv_left : (1 + t • T.matrix)⁻¹ = (1 - B)⁻¹ * M⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hMt_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - B) (1 - B)⁻¹ M⁻¹,
        Matrix.mul_nonsing_inv _ h1subB_unit, one_mul, Matrix.mul_nonsing_inv _ hAM.isUnit_det]
    have hMt_inv_right : (1 + t • T.matrix)⁻¹ = M⁻¹ * (1 - B)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hMt_eq', Matrix.mul_assoc, ← Matrix.mul_assoc M M⁻¹ (1 - B)⁻¹,
        Matrix.mul_nonsing_inv _ hAM.isUnit_det, one_mul, Matrix.mul_nonsing_inv _ h1subB_unit]
    refine ⟨ht0, hMt_unit, ?_, ?_, ?_, ?_⟩
    · intro i j
      rw [hMt_inv_left, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hinv_nn i k) (hAM.stageMatrix_nonneg k j)
    · intro i
      rw [hMt_inv_left, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hinv_nn i k) (hAM.stageWeight_nonneg k)
    · intro k
      rw [hMt_inv_right, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hAM.outputMatrix_nonneg i) (hinv_nn i k)
    · have hvec_le : (t / r) • (1 : Fin s → ℝ) ≤ (1 - B) *ᵥ (1 : Fin s → ℝ) := fun i ↦ by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.sub_apply, Matrix.mulVec,
          dotProduct, B, Matrix.smul_apply, ← Finset.mul_sum]
        have hr_eq := hP_row i
        have hv_nn := hAM.stageWeight_nonneg i
        have hmul : r * (t / r) ≤ r * (1 - (r - t) * ∑ j : Fin s, P i j) := by
          rw [mul_div_cancel₀ _ hr_pos.ne']
          have : r * (1 - (r - t) * ∑ j : Fin s, P i j) = t + (r - t) * v i := by
            have hP_sum : r * (∑ j : Fin s, P i j) = 1 - v i := by linarith
            calc
              r * (1 - (r - t) * ∑ j : Fin s, P i j)
                  = r - (r - t) * (r * ∑ j : Fin s, P i j) := by ring
              _ = r - (r - t) * (1 - v i) := by rw [hP_sum]
              _ = t + (r - t) * v i := by ring
          rw [this]
          nlinarith [hv_nn, htr]
        exact le_of_mul_le_mul_left hmul hr_pos
      have hinv_le : (t / r) • ((1 - B)⁻¹ *ᵥ (1 : Fin s → ℝ)) ≤ (1 : Fin s → ℝ) := fun i ↦ by
        have h1 : ((1 - B)⁻¹ *ᵥ ((t / r) • (1 : Fin s → ℝ))) i ≤
            ((1 - B)⁻¹ *ᵥ ((1 - B) *ᵥ (1 : Fin s → ℝ))) i := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvec_le j) (hinv_nn i j)
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ h1subB_unit, Matrix.one_mulVec] at h1
        exact h1
      have hdot_le :
          (t / r) * (Matrix.vecMul T.weights (1 + t • T.matrix)⁻¹ ⬝ᵥ (1 : Fin s → ℝ)) ≤
            q ⬝ᵥ (1 : Fin s → ℝ) := by
        rw [hMt_inv_right, ← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
        change (t / r) * (q ⬝ᵥ ((1 - B)⁻¹ *ᵥ (1 : Fin s → ℝ))) ≤ q ⬝ᵥ (1 : Fin s → ℝ)
        rw [← smul_eq_mul, ← dotProduct_smul, dotProduct, dotProduct]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hinv_le i) (hAM.outputMatrix_nonneg i)
      have hmul_r := mul_le_mul_of_nonneg_left hdot_le hr_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne'] at hmul_r
      exact hmul_r.trans hAM.2.2.2.2.2

/-- **Kraaijevanger Positive-Weight Necessity for Explicit Methods**: if an explicit Butcher
tableau `T` is Kraaijevanger algebraically absolutely monotonic at some `r > 0`, then `A ≥ 0`,
`b ≥ 0`, and every active stage `k` (`b_k ≠ 0` or `∃ m ≥ 1, (bᵀ A^m)_k ≠ 0`) has strictly positive
weight `0 < b_k`. -/
theorem kraaijevanger_positive_weights_necessary_of_explicit {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsExplicit) {r : ℝ} (hr : 0 < r) (hAM : IsKraaijevangerAbsolutelyMonotonicAt T r) :
    (∀ i j : Fin s, 0 ≤ T.matrix i j) ∧ (∀ i : Fin s, 0 ≤ T.weights i) ∧
    (∀ k : Fin s,
      (T.weights k ≠ 0 ∨ ∃ m : ℕ, 1 ≤ m ∧ Matrix.vecMul T.weights (T.matrix ^ m) k ≠ 0) →
      0 < T.weights k) :=
  ButcherTableau.kraaijevanger_positive_weights_necessary hT hr fun _ ht ↦
    isKraaijevangerAbsolutelyMonotonicAt_of_le hAM ht.1.le ht.2.le

private lemma shuOsherRK3_matrix_eq :
    shuOsherRK3Tableau.matrix = ![![0, 0, 0], ![1, 0, 0], ![1 / 4, 1 / 4, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact shuOsherRK3Tableau_matrix_of_le (by decide)
  · exact shuOsherRK3Tableau_matrix_of_le (by decide)
  · exact shuOsherRK3Tableau_matrix_of_le (by decide)
  · exact shuOsherRK3Tableau_matrix_one_zero
  · exact shuOsherRK3Tableau_matrix_of_le (by decide)
  · exact shuOsherRK3Tableau_matrix_of_le (by decide)
  · exact shuOsherRK3Tableau_matrix_two_zero
  · exact shuOsherRK3Tableau_matrix_two_one
  · exact shuOsherRK3Tableau_matrix_of_le (by decide)

private lemma shuOsherRK3_weights_eq :
    shuOsherRK3Tableau.weights = ![1 / 6, 1 / 6, 2 / 3] := by
  ext i
  fin_cases i
  · exact shuOsherRK3Tableau_weights_zero
  · exact shuOsherRK3Tableau_weights_one
  · exact shuOsherRK3Tableau_weights_two

/-- The explicit 3-stage, 3rd-order Shu–Osher Butcher tableau is Kraaijevanger algebraically
absolutely monotonic at step ratio `r = 1`. -/
theorem shuOsherRK3Tableau_isKraaijevangerAbsolutelyMonotonicAt_one :
    IsKraaijevangerAbsolutelyMonotonicAt shuOsherRK3Tableau 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := 1 + (1 : ℝ) • shuOsherRK3Tableau.matrix
  let MInv : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![-1, 1, 0], ![0, -(1 / 4), 1]]
  have hMMInv : M * MInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
    rw [shuOsherRK3_matrix_eq]
    fin_cases i <;> fin_cases j <;> norm_num [MInv]
  have hdet : M.det = 1 :=
    (ButcherTableau.pencil_inv_of_isExplicit shuOsherRK3Tableau_isExplicit 1).1
  have hunit : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hinv : M⁻¹ = MInv := Matrix.inv_eq_right_inv hMMInv
  refine ⟨zero_le_one, hunit, ?_, ?_, ?_, ?_⟩
  · intro i j
    change 0 ≤ (M⁻¹ * shuOsherRK3Tableau.matrix) i j
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_three, shuOsherRK3_matrix_eq]
    fin_cases i <;> fin_cases j <;> norm_num [MInv]
  · intro i
    change 0 ≤ (M⁻¹ *ᵥ (1 : Fin 3 → ℝ)) i
    rw [hinv]
    fin_cases i <;> norm_num [MInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro k
    change 0 ≤ Matrix.vecMul shuOsherRK3Tableau.weights M⁻¹ k
    rw [hinv, shuOsherRK3_weights_eq]
    fin_cases k <;>
      norm_num [MInv, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  · change 1 * (Matrix.vecMul shuOsherRK3Tableau.weights M⁻¹ ⬝ᵥ (1 : Fin 3 → ℝ)) ≤ 1
    rw [hinv, shuOsherRK3_weights_eq]
    norm_num [MInv, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Sharpness of condition (4) `(I + r A)⁻¹ 1 ≥ 0`: the explicit, node-consistent, order-2
2-stage tableau with `A = ![![0, 0], ![2, 0]]`, `b = ![3 / 4, 1 / 4]`, `c = ![0, 2]` satisfies all
five remaining Kraaijevanger conditions at `r = 1`, yet `((I + A)⁻¹ *ᵥ 1) 1 = -1` and therefore
`¬ IsKraaijevangerAbsolutelyMonotonicAt T 1`. -/
example :
    let T : ButcherTableau 2 := ⟨![![0, 0], ![2, 0]], ![3 / 4, 1 / 4], ![0, 2]⟩
    T.IsExplicit ∧ T.IsNodeConsistent ∧ T.IsOrderTwo ∧
    (0 : ℝ) ≤ 1 ∧
    IsUnit (1 + (1 : ℝ) • T.matrix).det ∧
    (∀ i j : Fin 2, 0 ≤ ((1 + (1 : ℝ) • T.matrix)⁻¹ * T.matrix) i j) ∧
    (∀ k : Fin 2, 0 ≤ Matrix.vecMul T.weights (1 + (1 : ℝ) • T.matrix)⁻¹ k) ∧
    (1 : ℝ) * (Matrix.vecMul T.weights (1 + (1 : ℝ) • T.matrix)⁻¹ ⬝ᵥ (1 : Fin 2 → ℝ)) ≤ 1 ∧
    ((1 + (1 : ℝ) • T.matrix)⁻¹ *ᵥ (1 : Fin 2 → ℝ)) 1 = -1 ∧
    ¬ IsKraaijevangerAbsolutelyMonotonicAt T 1 := by
  let T : ButcherTableau 2 := ⟨![![0, 0], ![2, 0]], ![3 / 4, 1 / 4], ![0, 2]⟩
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 + (1 : ℝ) • T.matrix
  let MInv : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![-2, 1]]
  have hexp : T.IsExplicit := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [T]
  have hnc : T.IsNodeConsistent := fun i ↦ by
    fin_cases i <;> norm_num [T, Fin.sum_univ_two]
  have hord2 : T.IsOrderTwo := by
    rw [isOrderTwo_iff, isOrderOne_iff]
    constructor <;> norm_num [T, Fin.sum_univ_two]
  have hMMInv : M * MInv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [M, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
    fin_cases i <;> fin_cases j <;> norm_num [MInv, T]
  have hdet : M.det = 1 := (ButcherTableau.pencil_inv_of_isExplicit hexp 1).1
  have hunit : IsUnit M.det := by rw [hdet]; exact isUnit_one
  have hinv : M⁻¹ = MInv := Matrix.inv_eq_right_inv hMMInv
  have hneg_stage : (M⁻¹ *ᵥ (1 : Fin 2 → ℝ)) 1 = -1 := by
    rw [hinv]
    norm_num [MInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨hexp, hnc, hord2, zero_le_one, hunit, ?_, ?_, ?_, hneg_stage, fun hAM ↦ ?_⟩
  · intro i j
    change 0 ≤ (M⁻¹ * T.matrix) i j
    rw [hinv, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num [MInv, T]
  · intro k
    change 0 ≤ Matrix.vecMul T.weights M⁻¹ k
    rw [hinv]
    fin_cases k <;> norm_num [MInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, T]
  · change (1 : ℝ) * (Matrix.vecMul T.weights M⁻¹ ⬝ᵥ (1 : Fin 2 → ℝ)) ≤ 1
    rw [hinv]
    norm_num [MInv, Matrix.vecMul, dotProduct, Fin.sum_univ_two, T]
  · have hnn := hAM.stageWeight_nonneg 1
    change 0 ≤ (M⁻¹ *ᵥ (1 : Fin 2 → ℝ)) 1 at hnn
    linarith

end PaperLib.NumericalAnalysis.RungeKutta
