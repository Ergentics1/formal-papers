/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.Optimization.Complementarity.Basic

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact

/-!
# P-Matrix Coercivity Constants and Linear Complementarity Solution Norm Bounds

This module develops the coercivity constant `Matrix.pMatrixConstant` (`β(A)`) of a real square
matrix with respect to the `ℓ∞` norm, establishes the Mathias–Pang two-sided norm bounds for
solutions of P-matrix linear complementarity problems, and proves Ostrowski-type lower bounds on
`β(A)` for H-matrices with positive diagonal entries:

1. **Induced `ℓ∞` operator norm extensions**: entrywise bound `Matrix.norm_apply_le_linftyOpNorm`,
   diagonal specialization `Matrix.linftyOpNorm_diagonal`, and matrix-vector bounds
   `Matrix.norm_mulVec_le_linftyOpNorm` and `Matrix.abs_mulVec_apply_le_linftyOpNorm` for
   `Matrix.linftyOpNorm`.
2. **Quadratic maximum functional and P-matrix constant**: `Matrix.quadMax`
   (`max_i z_i (A *ᵥ z)_i`) and `Matrix.pMatrixConstant` (`β(A) = inf_{‖z‖ = 1} quadMax A z`),
   compactness attainment (`Matrix.exists_isMinOn_sphere_quadMax`), scaling inequality
   `Matrix.pMatrixConstant_mul_norm_sq_le_quadMax`, strict positivity for P-matrices
   (`Matrix.pMatrixConstant_pos_of_isPMatrix`), closure of P-matrices under inversion
   (`Matrix.IsPMatrix.inv`), and exact formulas for positive diagonal matrices and their inverses
   (`Matrix.pMatrixConstant_diagonal`, `Matrix.pMatrixConstant_inv_diagonal`).
3. **Mathias–Pang LCP solution norm bounds**: two-sided bounds
   `Complementarity.IsLCPSolution.pMatrixConstant_inv_mul_le_norm` and
   `Complementarity.IsLCPSolution.norm_le_pMatrixConstant_inv_mul` relating `‖z‖` to `‖(-q)_+‖` via
   `β(A⁻¹)` and `β(A)⁻¹`.
4. **H-matrix lower bounds**: positive comparison-inverse action
   `Matrix.IsHMatrix.comparisonMatrix_inv_mulVec_pos`, the lower bound
   `Matrix.IsHMatrix.pMatrixConstant_ge_of_diag_pos`, and the resulting P-matrix criterion
   `Matrix.IsHMatrix.isPMatrix_of_diag_pos`.
5. **Sharpness and separation witnesses**: explicit witnesses demonstrating exact attainment for
   diagonal P-matrices and strict positivity of `β(A)` for non-diagonally-dominant H-matrices.

## Main declarations

- `Matrix.norm_apply_le_linftyOpNorm`, `Matrix.linftyOpNorm_diagonal`,
  `Matrix.norm_mulVec_le_linftyOpNorm`, `Matrix.abs_mulVec_apply_le_linftyOpNorm`.
- `Matrix.quadMax`, `Matrix.quadMax_def`, `Matrix.quadMax_smul`, `Matrix.quadMax_pos_of_isPMatrix`,
  `Matrix.pMatrixConstant`, `Matrix.pMatrixConstant_def`,
  `Matrix.pMatrixConstant_mul_norm_sq_le_quadMax`, `Matrix.pMatrixConstant_pos_of_isPMatrix`,
  `Matrix.IsPMatrix.inv`, `Matrix.pMatrixConstant_diagonal`, `Matrix.pMatrixConstant_inv_diagonal`.
- `Complementarity.IsLCPSolution.norm_le_pMatrixConstant_inv_mul`,
  `Complementarity.IsLCPSolution.pMatrixConstant_inv_mul_le_norm`.
- `Matrix.IsHMatrix.comparisonMatrix_inv_mulVec_pos`,
  `Matrix.IsHMatrix.pMatrixConstant_ge_of_diag_pos`, `Matrix.IsHMatrix.isPMatrix_of_diag_pos`.
- `Matrix.exists_pMatrixConstant_diagonal_sharp`,
  `Matrix.exists_isHMatrix_not_diagDominant_pMatrixConstant_pos`.
-/

public section

open scoped NNReal

namespace Matrix

/-! ### 1. Induced `ℓ∞` operator norm extensions -/

section LinftyOpNorm

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma linftyOpNorm_eq_norm_linftyOp (A : Matrix m n ℝ) :
    A.linftyOpNorm = @Norm.norm (Matrix m n ℝ) Matrix.linftyOpSeminormedAddCommGroup.toNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.linftyOpSeminormedAddCommGroup
  rw [linftyOpNorm_def]
  exact (Matrix.linfty_opNorm_def A).symm

/-- Every entry norm is bounded by `Matrix.linftyOpNorm`. -/
theorem norm_apply_le_linftyOpNorm (A : Matrix m n ℝ) (i : m) (j : n) :
    ‖A i j‖ ≤ A.linftyOpNorm := by
  let _ : SeminormedAddCommGroup (Matrix m n ℝ) := Matrix.linftyOpSeminormedAddCommGroup
  rw [linftyOpNorm_eq_norm_linftyOp]
  exact Matrix.norm_apply_le_linfty_opNorm A i j

/-- The `ℓ∞` operator norm of a diagonal matrix equals the sup norm of its diagonal vector. -/
@[simp]
theorem linftyOpNorm_diagonal [DecidableEq m] (v : m → ℝ) :
    (diagonal v).linftyOpNorm = ‖v‖ := by
  let _ : SeminormedAddCommGroup (Matrix m m ℝ) := Matrix.linftyOpSeminormedAddCommGroup
  rw [linftyOpNorm_eq_norm_linftyOp]
  exact Matrix.linfty_opNorm_diagonal v

/-- Submultiplicativity of `Matrix.linftyOpNorm` with respect to the `ℓ∞` vector norm. -/
private theorem norm_mulVec_le_linftyOpNorm (A : Matrix m n ℝ) (v : n → ℝ) :
    ‖A *ᵥ v‖ ≤ A.linftyOpNorm * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (linftyOpNorm_nonneg A) (norm_nonneg v))]
  intro i
  simp only [mulVec, dotProduct]
  have hsum : ‖∑ j : n, A i j * v j‖ ≤ ∑ j : n, ‖A i j‖ * ‖v‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))
  rw [← Finset.sum_mul] at hsum
  have hrow : ∑ j : n, ‖A i j‖ ≤ A.linftyOpNorm := by
    have h1 : (∑ j : n, ‖A i j‖₊) ≤ (Finset.univ : Finset m).sup fun k ↦ ∑ j : n, ‖A k j‖₊ :=
      Finset.le_sup (f := fun k ↦ ∑ j : n, ‖A k j‖₊) (Finset.mem_univ i)
    have h2 : ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ) ≤ A.linftyOpNorm := by
      rw [linftyOpNorm_def]
      exact NNReal.coe_le_coe.mpr h1
    simpa [NNReal.coe_sum] using h2
  exact hsum.trans (mul_le_mul_of_nonneg_right hrow (norm_nonneg v))

/-- Entrywise bound `|(A *ᵥ v) i| ≤ A.linftyOpNorm * ‖v‖` for real matrices. -/
theorem abs_mulVec_apply_le_linftyOpNorm (A : Matrix m n ℝ) (v : n → ℝ) (i : m) :
    |(A *ᵥ v) i| ≤ A.linftyOpNorm * ‖v‖ :=
  (Real.norm_eq_abs _ ▸ norm_le_pi_norm (A *ᵥ v) i).trans (norm_mulVec_le_linftyOpNorm A v)

end LinftyOpNorm

/-! ### 2. Quadratic maximum functional and P-matrix constant -/

section PMatrixConstant

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- For a real square matrix `A` and vector `z`, `quadMax A z = max_i z_i * (A *ᵥ z)_i`. -/
@[expose] def quadMax (A : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i * (A *ᵥ z) i

/-- Definitional expansion of `Matrix.quadMax`. -/
theorem quadMax_def (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    A.quadMax z = Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i * (A *ᵥ z) i := rfl

/-- Each coordinate product `z_i * (A *ᵥ z)_i` is at most `quadMax A z`. -/
theorem le_quadMax (A : Matrix ι ι ℝ) (z : ι → ℝ) (i : ι) :
    z i * (A *ᵥ z) i ≤ A.quadMax z :=
  Finset.le_sup' (fun j ↦ z j * (A *ᵥ z) j) (Finset.mem_univ i)

/-- `quadMax A z ≤ c` iff `z_i * (A *ᵥ z)_i ≤ c` for every coordinate `i`. -/
theorem quadMax_le_iff {A : Matrix ι ι ℝ} {z : ι → ℝ} {c : ℝ} :
    A.quadMax z ≤ c ↔ ∀ i : ι, z i * (A *ᵥ z) i ≤ c := by
  simp [quadMax_def]

/-- Quadratic homogeneity of `quadMax`: `quadMax A (c • z) = c ^ 2 * quadMax A z`. -/
theorem quadMax_smul (A : Matrix ι ι ℝ) (c : ℝ) (z : ι → ℝ) :
    A.quadMax (c • z) = c ^ 2 * A.quadMax z := by
  apply le_antisymm
  · rw [quadMax_le_iff]
    intro i
    have hmul : (c • z) i * (A *ᵥ (c • z)) i = c ^ 2 * (z i * (A *ᵥ z) i) := by
      simp [mulVec_smul]; ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left (le_quadMax A z i) (sq_nonneg c)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ z j * (A *ᵥ z) j)
    rw [quadMax_def, hi]
    have hmul : c ^ 2 * (z i * (A *ᵥ z) i) = (c • z) i * (A *ᵥ (c • z)) i := by
      simp [mulVec_smul]; ring
    rw [hmul]
    exact le_quadMax A (c • z) i

private lemma continuous_finset_sup' {κ α : Type*} [TopologicalSpace α]
    {f : κ → α → ℝ} (hf : ∀ i : κ, Continuous (f i)) :
    ∀ (s : Finset κ) (hs : s.Nonempty), Continuous fun x ↦ s.sup' hs (fun i ↦ f i x) := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a
    · have heq : (fun x ↦ (insert a s).sup' (Finset.insert_nonempty a s) (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (s.sup' hs' (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert (f := fun i ↦ f i x) hs'
      rw [heq]
      exact (hf a).max (ih hs')

private lemma continuous_finset_sum' {κ α : Type*} [TopologicalSpace α]
    {f : κ → α → ℝ} (hf : ∀ i : κ, Continuous (f i)) (s : Finset κ) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a).add ih

/-- `quadMax A` is continuous on `ι → ℝ`. -/
theorem continuous_quadMax (A : Matrix ι ι ℝ) : Continuous (A.quadMax) := by
  unfold quadMax
  refine continuous_finset_sup' (fun i ↦ ?_) Finset.univ Finset.univ_nonempty
  have hcoord : Continuous fun x : ι → ℝ ↦ x i := continuous_apply i
  have hmv : Continuous fun x : ι → ℝ ↦ (A *ᵥ x) i := by
    simp only [mulVec, dotProduct]
    exact continuous_finset_sum' (fun j ↦ continuous_const.mul (continuous_apply j)) _
  exact hcoord.mul hmv

/-- For a P-matrix `A` and any nonzero vector `z`, `quadMax A z > 0`. -/
theorem quadMax_pos_of_isPMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {z : ι → ℝ} (hz : z ≠ 0) : 0 < A.quadMax z := by
  obtain ⟨i, hi⟩ := hA.exists_mul_mulVec_pos hz
  exact hi.trans_le (le_quadMax A z i)

/-- The P-matrix coercivity constant `β(A) = inf_{‖z‖ = 1} max_i z_i * (A *ᵥ z)_i`. -/
@[expose] noncomputable def pMatrixConstant (A : Matrix ι ι ℝ) : ℝ :=
  sInf (A.quadMax '' Metric.sphere (0 : ι → ℝ) 1)

/-- Definitional expansion of `Matrix.pMatrixConstant`. -/
theorem pMatrixConstant_def (A : Matrix ι ι ℝ) :
    A.pMatrixConstant = sInf (A.quadMax '' Metric.sphere (0 : ι → ℝ) 1) := rfl

private lemma sphere_nonempty : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
  rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
  have h1 : ((Finset.univ : Finset ι).sup fun _ : ι ↦ ‖(1 : ℝ)‖₊) = 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun _ _ ↦ by simp
    · exact le_trans (by simp) (Finset.le_sup (f := fun _ : ι ↦ ‖(1 : ℝ)‖₊) (Finset.mem_univ i₀))
  rw [h1]
  norm_num

/-- Compactness attainment: `quadMax A` attains `pMatrixConstant A` on the unit `ℓ∞` sphere. -/
theorem exists_isMinOn_sphere_quadMax (A : Matrix ι ι ℝ) :
    ∃ z ∈ Metric.sphere (0 : ι → ℝ) 1,
      IsMinOn A.quadMax (Metric.sphere (0 : ι → ℝ) 1) z ∧ A.quadMax z = A.pMatrixConstant := by
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn sphere_nonempty
      (continuous_quadMax A).continuousOn
  refine ⟨z, hz, hmin, ?_⟩
  apply le_antisymm
  · refine le_csInf (sphere_nonempty.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hmin hw
  · exact csInf_le ⟨A.quadMax z, by rintro _ ⟨w, hw, rfl⟩; exact hmin hw⟩ ⟨z, hz, rfl⟩

/-- `pMatrixConstant A ≤ quadMax A z` whenever `‖z‖ = 1`. -/
theorem pMatrixConstant_le_quadMax_of_norm_eq_one (A : Matrix ι ι ℝ) {z : ι → ℝ} (hz : ‖z‖ = 1) :
    A.pMatrixConstant ≤ A.quadMax z := by
  obtain ⟨w, hw, hmin, hEq⟩ := exists_isMinOn_sphere_quadMax A
  rw [← hEq]
  exact hmin (by simpa [Metric.mem_sphere, dist_zero_right] using hz)

/-- `c ≤ pMatrixConstant A` if `c ≤ quadMax A z` for every unit vector `z`. -/
theorem le_pMatrixConstant_of_forall_sphere (A : Matrix ι ι ℝ) {c : ℝ}
    (hc : ∀ z : ι → ℝ, ‖z‖ = 1 → c ≤ A.quadMax z) :
    c ≤ A.pMatrixConstant := by
  obtain ⟨w, hw, _, hEq⟩ := exists_isMinOn_sphere_quadMax A
  rw [← hEq]
  exact hc w (by simpa [Metric.mem_sphere, dist_zero_right] using hw)

/-- Fundamental inequality `β(A) * ‖z‖ ^ 2 ≤ max_i z_i * (A *ᵥ z)_i` for all `z : ι → ℝ`. -/
theorem pMatrixConstant_mul_norm_sq_le_quadMax (A : Matrix ι ι ℝ) (z : ι → ℝ) :
    A.pMatrixConstant * ‖z‖ ^ 2 ≤ A.quadMax z := by
  by_cases hz : z = 0
  · subst hz
    have h0 : A.quadMax 0 = 0 := by simp [quadMax_def]
    simp [h0]
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set u : ι → ℝ := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hz_eq : z = ‖z‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    calc
      A.pMatrixConstant * ‖z‖ ^ 2 = ‖z‖ ^ 2 * A.pMatrixConstant := by ring
      _ ≤ ‖z‖ ^ 2 * A.quadMax u :=
        mul_le_mul_of_nonneg_left (pMatrixConstant_le_quadMax_of_norm_eq_one A hu) (sq_nonneg _)
      _ = A.quadMax (‖z‖ • u) := (quadMax_smul A ‖z‖ u).symm
      _ = A.quadMax z := by rw [← hz_eq]

/-- For every P-matrix `A` on a nonempty finite index set, `0 < pMatrixConstant A`. -/
theorem pMatrixConstant_pos_of_isPMatrix [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    0 < A.pMatrixConstant := by
  obtain ⟨z, hz, _, hEq⟩ := exists_isMinOn_sphere_quadMax A
  rw [← hEq]
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz
    norm_num at hz
  exact quadMax_pos_of_isPMatrix hA hz_ne

omit [Nonempty ι] in
/-- If `A` is a real P-matrix, then its inverse `A⁻¹` is also a P-matrix. -/
theorem IsPMatrix.inv [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsPMatrix) :
    A⁻¹.IsPMatrix := by
  rw [isPMatrix_iff_forall_exists_mul_mulVec_pos]
  intro x hx
  have hunit : IsUnit A := hA.isUnit
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hunit)
  set y : ι → ℝ := A⁻¹ *ᵥ x
  have hAy : A *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    rw [← hAy, hy0, mulVec_zero]
  obtain ⟨i, hi⟩ := hA.exists_mul_mulVec_pos hy
  refine ⟨i, ?_⟩
  rw [hAy, mul_comm] at hi
  exact hi

private lemma pi_norm_eq_sup'_abs (z : ι → ℝ) :
    ‖z‖ = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |z i| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg]
    · intro i
      exact le_trans (by simp [Real.norm_eq_abs])
        (Finset.le_sup' (fun j ↦ |z j|) (Finset.mem_univ i))
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (abs_nonneg (z i₀)).trans (Finset.le_sup' (fun j ↦ |z j|) (Finset.mem_univ i₀))
  · rw [Finset.sup'_le_iff]
    intro i _
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z i

/-- For a diagonal matrix with strictly positive diagonal `d`, `β(diagonal d) = min_i d i`. -/
theorem pMatrixConstant_diagonal [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d).pMatrixConstant = Finset.univ.inf' Finset.univ_nonempty d := by
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
    rw [hi₀]
    set e : ι → ℝ := Pi.single i₀ 1
    have he : ‖e‖ = 1 := by
      rw [pi_norm_eq_sup'_abs]
      apply le_antisymm
      · rw [Finset.sup'_le_iff]
        intro i _
        by_cases h : i = i₀
        · subst h; simp [e]
        · simp [e, h]
      · exact le_trans (by simp [e]) (Finset.le_sup' (fun i ↦ |e i|) (Finset.mem_univ i₀))
    refine (pMatrixConstant_le_quadMax_of_norm_eq_one (diagonal d) he).trans ?_
    rw [quadMax_le_iff]
    intro i
    by_cases h : i = i₀
    · subst h; simp [e]
    · simp [e, h, (hd i₀).le]
  · refine le_pMatrixConstant_of_forall_sphere (diagonal d) fun z hz ↦ ?_
    have hinf_nonneg : 0 ≤ Finset.univ.inf' Finset.univ_nonempty d := by
      rw [Finset.le_inf'_iff]; intro i _; exact (hd i).le
    have h1 : (Finset.univ.inf' Finset.univ_nonempty d) * ‖z‖ ^ 2 ≤ (diagonal d).quadMax z := by
      have hsq : ‖z‖ ^ 2 = Finset.univ.sup' Finset.univ_nonempty fun i ↦ z i ^ 2 := by
        rw [hz, one_pow]
        have hsup := pi_norm_eq_sup'_abs z
        obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |z i|)
        have habs1 : |z i₁| = 1 := by linarith
        apply le_antisymm
        · exact le_trans (by nlinarith [sq_abs (z i₁)])
            (Finset.le_sup' (fun i ↦ z i ^ 2) (Finset.mem_univ i₁))
        · rw [Finset.sup'_le_iff]
          intro i _
          have hle : |z i| ≤ 1 := by simpa [Real.norm_eq_abs, hz] using norm_le_pi_norm z i
          nlinarith [sq_abs (z i), abs_nonneg (z i)]
      rw [hsq]
      obtain ⟨i₁, _, hi₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ z i ^ 2)
      rw [hi₁]
      have hmin_le : Finset.univ.inf' Finset.univ_nonempty d ≤ d i₁ :=
        Finset.inf'_le d (Finset.mem_univ i₁)
      have hterm : d i₁ * z i₁ ^ 2 = z i₁ * ((diagonal d) *ᵥ z) i₁ := by
        simp [mulVec_diagonal]; ring
      calc
        (Finset.univ.inf' Finset.univ_nonempty d) * z i₁ ^ 2 ≤ d i₁ * z i₁ ^ 2 :=
          mul_le_mul_of_nonneg_right hmin_le (sq_nonneg _)
        _ = z i₁ * ((diagonal d) *ᵥ z) i₁ := hterm
        _ ≤ (diagonal d).quadMax z := le_quadMax (diagonal d) z i₁
    simpa [hz] using h1

/-- For a diagonal matrix with strictly positive diagonal `d`,
`β((diagonal d)⁻¹) = (max_i d i)⁻¹`. -/
theorem pMatrixConstant_inv_diagonal [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (diagonal d)⁻¹.pMatrixConstant = (Finset.univ.sup' Finset.univ_nonempty d)⁻¹ := by
  have hinv_eq : (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i).ne']
    · simp [hij]
  rw [hinv_eq, pMatrixConstant_diagonal (fun i ↦ inv_pos.mpr (hd i))]
  apply le_antisymm
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    rw [hi₀]
    exact Finset.inf'_le (fun i ↦ (d i)⁻¹) (Finset.mem_univ i₀)
  · rw [Finset.le_inf'_iff]
    intro i _
    exact inv_anti₀ (hd i) (Finset.le_sup' d (Finset.mem_univ i))

end PMatrixConstant

end Matrix

/-! ### 3. Mathias–Pang LCP solution norm bounds -/

namespace Complementarity

open Matrix

section MathiasPang

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Mathias–Pang upper norm bound**: if `A` is a P-matrix and `z` solves `LCP(A, q)`, then
`‖z‖ ≤ β(A)⁻¹ * ‖(-q)_+‖`. -/
theorem IsLCPSolution.norm_le_pMatrixConstant_inv_mul {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) :
    ‖z‖ ≤ A.pMatrixConstant⁻¹ * ‖fun i ↦ max 0 (-q i)‖ := by
  have hβ_pos : 0 < A.pMatrixConstant := A.pMatrixConstant_pos_of_isPMatrix hA
  by_cases hz0 : z = 0
  · subst hz0
    rw [norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hβ_pos.le) (norm_nonneg _)
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hquad_le : A.quadMax z ≤ ‖z‖ * ‖fun i ↦ max 0 (-q i)‖ := by
      rw [quadMax_le_iff]
      intro i
      have hcomp : z i * (A *ᵥ z + q) i = 0 := hz.mul_eq_zero i
      have hzi_nonneg : 0 ≤ z i := hz.nonneg i
      have hzi_le : z i ≤ ‖z‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hzi_nonneg] using norm_le_pi_norm z i
      have hmul_eq : z i * (A *ᵥ z) i = z i * (-q i) := by
        have hadd : z i * (A *ᵥ z) i + z i * q i = 0 := by
          have : z i * ((A *ᵥ z) i + q i) = 0 := by simpa using hcomp
          linarith
        linarith
      rw [hmul_eq]
      by_cases hq_sign : 0 ≤ -q i
      · have hneg_q_le : -q i ≤ ‖fun j ↦ max 0 (-q j)‖ := by
          have h1 : -q i ≤ max 0 (-q i) := le_max_right 0 (-q i)
          have h2 : max 0 (-q i) ≤ ‖fun j ↦ max 0 (-q j)‖ := by
            have hnn : 0 ≤ max 0 (-q i) := le_max_left 0 (-q i)
            simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using
              norm_le_pi_norm (fun j ↦ max 0 (-q j)) i
          exact h1.trans h2
        exact mul_le_mul hzi_le hneg_q_le hq_sign (norm_nonneg z)
      · push Not at hq_sign
        exact (mul_nonpos_of_nonneg_of_nonpos hzi_nonneg hq_sign.le).trans
          (mul_nonneg (norm_nonneg z) (norm_nonneg _))
    have hmain : A.pMatrixConstant * ‖z‖ ^ 2 ≤ ‖z‖ * ‖fun i ↦ max 0 (-q i)‖ :=
      (A.pMatrixConstant_mul_norm_sq_le_quadMax z).trans hquad_le
    have hdiv : A.pMatrixConstant * ‖z‖ ≤ ‖fun i ↦ max 0 (-q i)‖ := by
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀ hβ_pos]
    linarith

/-- **Mathias–Pang lower norm bound**: if `A` is a P-matrix and `z` solves `LCP(A, q)`, then
`β(A⁻¹) * ‖(-q)_+‖ ≤ ‖z‖`. -/
theorem IsLCPSolution.pMatrixConstant_inv_mul_le_norm {A : Matrix ι ι ℝ} (hA : A.IsPMatrix)
    {q z : ι → ℝ} (hz : IsLCPSolution A q z) :
    A⁻¹.pMatrixConstant * ‖fun i ↦ max 0 (-q i)‖ ≤ ‖z‖ := by
  have hAinv : A⁻¹.IsPMatrix := hA.inv
  have hβinv_pos : 0 < A⁻¹.pMatrixConstant := A⁻¹.pMatrixConstant_pos_of_isPMatrix hAinv
  have hq_le_Az : ‖fun i ↦ max 0 (-q i)‖ ≤ ‖A *ᵥ z‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    have hnn : 0 ≤ max 0 (-q i) := le_max_left 0 (-q i)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, max_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    have hfeas : 0 ≤ (A *ᵥ z + q) i := hz.map_nonneg i
    have hAz_i : |(A *ᵥ z) i| ≤ ‖A *ᵥ z‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (A *ᵥ z) i
    have hle_abs : (A *ᵥ z) i ≤ |(A *ᵥ z) i| := le_abs_self _
    simp only [Pi.add_apply] at hfeas
    linarith
  by_cases hAz0 : A *ᵥ z = 0
  · have hq0 : ‖fun i ↦ max 0 (-q i)‖ = 0 :=
      le_antisymm (hq_le_Az.trans (by simp [hAz0])) (norm_nonneg _)
    simp [hq0, norm_nonneg]
  · have hAz_pos : 0 < ‖A *ᵥ z‖ := norm_pos_iff.mpr hAz0
    have hunit : IsUnit A := hA.isUnit
    have hmul : A⁻¹ * A = 1 := nonsing_inv_mul A ((isUnit_iff_isUnit_det A).mp hunit)
    have hquad_le : A⁻¹.quadMax (A *ᵥ z) ≤ ‖z‖ * ‖A *ᵥ z‖ := by
      rw [quadMax_le_iff]
      intro i
      have hinv_Az : (A⁻¹ *ᵥ (A *ᵥ z)) i = z i := by
        rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rw [hinv_Az]
      have hcomp : z i * (A *ᵥ z + q) i = 0 := hz.mul_eq_zero i
      have hzi_nonneg : 0 ≤ z i := hz.nonneg i
      have hzi_le : z i ≤ ‖z‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg hzi_nonneg] using norm_le_pi_norm z i
      have hmul_eq : (A *ᵥ z) i * z i = z i * (-q i) := by
        have hadd : z i * (A *ᵥ z) i + z i * q i = 0 := by
          have : z i * ((A *ᵥ z) i + q i) = 0 := by simpa using hcomp
          linarith
        linarith
      rw [hmul_eq]
      by_cases hq_sign : 0 ≤ -q i
      · have hneg_q_le : -q i ≤ ‖A *ᵥ z‖ := by
          have h1 : -q i ≤ max 0 (-q i) := le_max_right 0 (-q i)
          have h2 : max 0 (-q i) ≤ ‖fun j ↦ max 0 (-q j)‖ := by
            have hnn : 0 ≤ max 0 (-q i) := le_max_left 0 (-q i)
            simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using
              norm_le_pi_norm (fun j ↦ max 0 (-q j)) i
          exact (h1.trans h2).trans hq_le_Az
        exact mul_le_mul hzi_le hneg_q_le hq_sign (norm_nonneg z)
      · push Not at hq_sign
        exact (mul_nonpos_of_nonneg_of_nonpos hzi_nonneg hq_sign.le).trans
          (mul_nonneg (norm_nonneg z) (norm_nonneg _))
    have hmain : A⁻¹.pMatrixConstant * ‖A *ᵥ z‖ ^ 2 ≤ ‖z‖ * ‖A *ᵥ z‖ :=
      (A⁻¹.pMatrixConstant_mul_norm_sq_le_quadMax (A *ᵥ z)).trans hquad_le
    have hdiv : A⁻¹.pMatrixConstant * ‖A *ᵥ z‖ ≤ ‖z‖ := by nlinarith
    exact (mul_le_mul_of_nonneg_left hq_le_Az hβinv_pos.le).trans hdiv

end MathiasPang

end Complementarity

/-! ### 4. Ostrowski H-matrix lower bounds on `β(A)` -/

namespace Matrix

section HMatrixLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- For an H-matrix `A` and any strictly positive vector `e > 0`, `A.comparisonMatrix⁻¹ *ᵥ e` is
strictly positive in every coordinate. -/
theorem IsHMatrix.comparisonMatrix_inv_mulVec_pos {A : Matrix ι ι ℝ} (hA : A.IsHMatrix)
    {e : ι → ℝ} (he : ∀ i, 0 < e i) (i : ι) :
    0 < (A.comparisonMatrix⁻¹ *ᵥ e) i := by
  obtain ⟨hunit, hinv_nonneg⟩ := ((isHMatrix_tfae A).out 1 4).mp hA
  have hrow_ne_zero : ∃ k : ι, A.comparisonMatrix⁻¹ i k ≠ 0 := by
    by_contra! hall
    have hmul : A.comparisonMatrix⁻¹ * A.comparisonMatrix = 1 :=
      nonsing_inv_mul A.comparisonMatrix ((isUnit_iff_isUnit_det _).mp hunit)
    have h1 : (A.comparisonMatrix⁻¹ * A.comparisonMatrix) i i = 1 := by simp [hmul]
    rw [Matrix.mul_apply] at h1
    simp [hall] at h1
  obtain ⟨k, hk⟩ := hrow_ne_zero
  have hk_pos : 0 < A.comparisonMatrix⁻¹ i k :=
    lt_of_le_of_ne (hinv_nonneg.apply i k) (Ne.symm hk)
  simp only [mulVec, dotProduct]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hinv_nonneg.apply i j) (he j).le)
    ⟨k, Finset.mem_univ k, mul_pos hk_pos (he k)⟩

/-- **Ostrowski H-matrix lower bound on `β(A)`**: if `A` is an H-matrix with positive diagonal
entries and `e > 0`, then `e₁ = A.comparisonMatrix⁻¹ *ᵥ e > 0` and
`β(A) ≥ (min_i e_i) * (min_i (e₁)_i) / (max_j (e₁)_j) ^ 2`. -/
theorem IsHMatrix.pMatrixConstant_ge_of_diag_pos {A : Matrix ι ι ℝ} (hA : A.IsHMatrix)
    (hdiag : ∀ i, 0 < A i i) {e : ι → ℝ} (he : ∀ i, 0 < e i) :
    let e₁ : ι → ℝ := A.comparisonMatrix⁻¹ *ᵥ e
    (Finset.univ.inf' Finset.univ_nonempty e * Finset.univ.inf' Finset.univ_nonempty e₁) /
      (Finset.univ.sup' Finset.univ_nonempty e₁) ^ 2 ≤ A.pMatrixConstant := by
  intro e₁
  have he₁_pos : ∀ i, 0 < e₁ i := fun i ↦ hA.comparisonMatrix_inv_mulVec_pos he i
  have hunit : IsUnit A.comparisonMatrix := hA.isNonsingularMMatrix.isUnit
  have hAe₁ : A.comparisonMatrix *ᵥ e₁ = e := by
    have hmul : A.comparisonMatrix * A.comparisonMatrix⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A.comparisonMatrix ((isUnit_iff_isUnit_det _).mp hunit)
    dsimp only [e₁]
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  set eMin : ℝ := Finset.univ.inf' Finset.univ_nonempty e
  set e₁Min : ℝ := Finset.univ.inf' Finset.univ_nonempty e₁
  set e₁Max : ℝ := Finset.univ.sup' Finset.univ_nonempty e₁
  have heMin_pos : 0 < eMin := by
    rw [Finset.lt_inf'_iff]; intro i _; exact he i
  have he₁Min_pos : 0 < e₁Min := by
    rw [Finset.lt_inf'_iff]; intro i _; exact he₁_pos i
  have he₁Max_pos : 0 < e₁Max := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact (he₁_pos j₀).trans_le (Finset.le_sup' e₁ (Finset.mem_univ j₀))
  refine le_pMatrixConstant_of_forall_sphere A fun z hz ↦ ?_
  set w : ι → ℝ := fun i ↦ |z i| / e₁ i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  have hw_le : ∀ j, w j ≤ w i₀ := fun j ↦ hi₀ ▸ Finset.le_sup' w (Finset.mem_univ j)
  have hz_le_w : ∀ j, |z j| ≤ w i₀ * e₁ j := by
    intro j
    have h := hw_le j
    rw [div_le_iff₀ (he₁_pos j)] at h
    exact h
  have hw_nonneg : 0 ≤ w i₀ := div_nonneg (abs_nonneg _) (he₁_pos i₀).le
  have h1_le_w_e₁Max : 1 ≤ w i₀ * e₁Max := by
    have hex : ∃ j, |z j| = 1 := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ |z k|)
      have hsup := pi_norm_eq_sup'_abs z
      exact ⟨j, by linarith⟩
    obtain ⟨j, hj⟩ := hex
    calc
      1 = |z j| := hj.symm
      _ ≤ w i₀ * e₁ j := hz_le_w j
      _ ≤ w i₀ * e₁Max :=
        mul_le_mul_of_nonneg_left (Finset.le_sup' e₁ (Finset.mem_univ j)) hw_nonneg
  have hinv_le_w : e₁Max⁻¹ ≤ w i₀ := by
    rw [inv_le_iff_one_le_mul₀ he₁Max_pos]
    exact h1_le_w_e₁Max
  have hcomp_row : A i₀ i₀ * e₁ i₀ - ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j = e i₀ := by
    have hrow := congrFun hAe₁ i₀
    simp only [mulVec, dotProduct] at hrow
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ A.comparisonMatrix i₀ j * e₁ j)
      (Finset.mem_univ i₀), comparisonMatrix_apply_self, Real.norm_eq_abs,
      abs_of_pos (hdiag i₀)] at hrow
    have hoff : ∑ j ∈ Finset.univ.erase i₀, A.comparisonMatrix i₀ j * e₁ j =
        -∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [comparisonMatrix_apply_ne A (Finset.mem_erase.mp hj).1.symm, Real.norm_eq_abs, neg_mul]
    linarith
  have hzi₀_abs : |z i₀| = w i₀ * e₁ i₀ := (div_mul_cancel₀ _ (he₁_pos i₀).ne').symm
  have hterm : w i₀ ^ 2 * (e₁ i₀ * e i₀) ≤ z i₀ * (A *ᵥ z) i₀ := by
    have hsplit : (A *ᵥ z) i₀ = A i₀ i₀ * z i₀ + ∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j := by
      simp only [mulVec, dotProduct]
      exact (Finset.add_sum_erase Finset.univ (fun j ↦ A i₀ j * z j) (Finset.mem_univ i₀)).symm
    have hsum_bound : |∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j| ≤
        w i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j := by
      calc
        |∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j| ≤
            ∑ j ∈ Finset.univ.erase i₀, |A i₀ j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * |z j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * (w i₀ * e₁ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (hz_le_w j) (abs_nonneg _)
        _ = w i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hdiag_term : z i₀ * (A i₀ i₀ * z i₀) = w i₀ ^ 2 * (A i₀ i₀ * e₁ i₀ ^ 2) := by
      have hsq : z i₀ ^ 2 = (w i₀ * e₁ i₀) ^ 2 := by rw [← sq_abs, hzi₀_abs]
      calc
        z i₀ * (A i₀ i₀ * z i₀) = A i₀ i₀ * z i₀ ^ 2 := by ring
        _ = A i₀ i₀ * (w i₀ * e₁ i₀) ^ 2 := by rw [hsq]
        _ = w i₀ ^ 2 * (A i₀ i₀ * e₁ i₀ ^ 2) := by ring
    have hoff_term : -(w i₀ ^ 2 * (e₁ i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j)) ≤
        z i₀ * ∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j := by
      have habs_mul : -(w i₀ * e₁ i₀ * (w i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j)) ≤
          z i₀ * ∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j := by
        have h1 : |z i₀ * ∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j| ≤
            w i₀ * e₁ i₀ * (w i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j) := by
          rw [abs_mul, hzi₀_abs]
          exact mul_le_mul_of_nonneg_left hsum_bound (mul_nonneg hw_nonneg (he₁_pos i₀).le)
        exact (neg_le_neg h1).trans (neg_abs_le _)
      linarith [show w i₀ * e₁ i₀ * (w i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j) =
        w i₀ ^ 2 * (e₁ i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j) by ring]
    have halg : w i₀ ^ 2 * (e₁ i₀ * e i₀) =
        w i₀ ^ 2 * (A i₀ i₀ * e₁ i₀ ^ 2) -
          w i₀ ^ 2 * (e₁ i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j) := by
      rw [← hcomp_row]; ring
    calc
      w i₀ ^ 2 * (e₁ i₀ * e i₀) =
          w i₀ ^ 2 * (A i₀ i₀ * e₁ i₀ ^ 2) -
            w i₀ ^ 2 * (e₁ i₀ * ∑ j ∈ Finset.univ.erase i₀, |A i₀ j| * e₁ j) := halg
      _ ≤ z i₀ * (A i₀ i₀ * z i₀) + z i₀ * ∑ j ∈ Finset.univ.erase i₀, A i₀ j * z j := by
        linarith
      _ = z i₀ * (A *ᵥ z) i₀ := by rw [hsplit]; ring
  have hnum_le : eMin * e₁Min ≤ e₁ i₀ * e i₀ := by
    rw [mul_comm eMin e₁Min]
    exact mul_le_mul (Finset.inf'_le e₁ (Finset.mem_univ i₀))
      (Finset.inf'_le e (Finset.mem_univ i₀)) heMin_pos.le (he₁_pos i₀).le
  have hsq_le : (e₁Max ^ 2)⁻¹ ≤ w i₀ ^ 2 := by
    rw [← inv_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_pos (inv_pos.mpr he₁Max_pos), abs_of_nonneg hw_nonneg]
      exact hinv_le_w)
  calc
    (eMin * e₁Min) / e₁Max ^ 2 = (e₁Max ^ 2)⁻¹ * (eMin * e₁Min) := by ring
    _ ≤ w i₀ ^ 2 * (e₁ i₀ * e i₀) :=
      mul_le_mul hsq_le hnum_le (mul_nonneg heMin_pos.le he₁Min_pos.le) (sq_nonneg _)
    _ ≤ z i₀ * (A *ᵥ z) i₀ := hterm
    _ ≤ A.quadMax z := le_quadMax A z i₀

/-- Every real H-matrix with strictly positive diagonal entries is a P-matrix. -/
theorem IsHMatrix.isPMatrix_of_diag_pos {A : Matrix ι ι ℝ} (hA : A.IsHMatrix)
    (hdiag : ∀ i, 0 < A i i) : A.IsPMatrix := by
  rw [isPMatrix_iff_forall_exists_mul_mulVec_pos]
  intro x hx
  have hβ_bound :=
    hA.pMatrixConstant_ge_of_diag_pos hdiag (e := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  dsimp only at hβ_bound
  set e₁ : ι → ℝ := A.comparisonMatrix⁻¹ *ᵥ fun _ ↦ (1 : ℝ)
  have he₁_pos : ∀ i, 0 < e₁ i :=
    fun i ↦ hA.comparisonMatrix_inv_mulVec_pos (fun _ ↦ zero_lt_one) i
  have heMin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun _ : ι ↦ (1 : ℝ)) := by
    rw [Finset.lt_inf'_iff]; intro _ _; exact zero_lt_one
  have he₁Min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty e₁ := by
    rw [Finset.lt_inf'_iff]; intro i _; exact he₁_pos i
  have he₁Max_pos : 0 < Finset.univ.sup' Finset.univ_nonempty e₁ := by
    obtain ⟨j₀⟩ := ‹Nonempty ι›
    exact (he₁_pos j₀).trans_le (Finset.le_sup' e₁ (Finset.mem_univ j₀))
  have hβ_pos : 0 < A.pMatrixConstant :=
    (div_pos (mul_pos heMin_pos he₁Min_pos) (sq_pos_of_pos he₁Max_pos)).trans_le hβ_bound
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hquad_pos : 0 < A.quadMax x :=
    (mul_pos hβ_pos (sq_pos_of_pos hnorm_pos)).trans_le (A.pMatrixConstant_mul_norm_sq_le_quadMax x)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ x j * (A *ᵥ x) j)
  exact ⟨i, by rw [quadMax_def, hi] at hquad_pos; exact hquad_pos⟩

end HMatrixLowerBound

/-! ### 5. Sharpness and separation witnesses -/

section Witnesses

/-- Sharpness witness: for `D = diagonal ![2, 5]`, `β(D) = 2` and `β(D⁻¹) = 1 / 5`. -/
theorem exists_pMatrixConstant_diagonal_sharp :
    ∃ D : Matrix (Fin 2) (Fin 2) ℝ,
      D.IsPMatrix ∧ D.pMatrixConstant = 2 ∧ D⁻¹.pMatrixConstant = 1 / 5 := by
  refine ⟨diagonal ![2, 5], ?_, ?_, ?_⟩
  · rw [isPMatrix_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  · rw [pMatrixConstant_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp)
    · rw [Finset.le_inf'_iff]; intro i _; fin_cases i <;> norm_num
  · rw [pMatrixConstant_inv_diagonal (fun i ↦ by fin_cases i <;> norm_num)]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (![(2 : ℝ), 5]) = 5 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num
      · exact le_trans (by simp) (Finset.le_sup' _ (Finset.mem_univ (1 : Fin 2)))
    rw [hsup]
    norm_num

/-- Separation witness: the non-diagonally-dominant `2 × 2` H-matrix `![![1, 2], ![1/4, 1]]` has
positive diagonal entries, is a P-matrix, and admits a positive lower bound on `β(A)`. -/
theorem exists_isHMatrix_not_diagDominant_pMatrixConstant_pos :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsHMatrix ∧ (∀ i, 0 < A i i) ∧ ¬ A.IsRowDiagDominant ∧ A.IsPMatrix ∧
        0 < A.pMatrixConstant := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![1 / 4, 1]]
  have hH : A.IsHMatrix := by
    rw [isHMatrix_finTwo_iff]
    norm_num [A]
  have hdiag : ∀ i, 0 < A i i := by
    intro i; fin_cases i <;> norm_num [A]
  have hnotdom : ¬ A.IsRowDiagDominant := by
    rw [isRowDiagDominant_iff]
    push Not
    refine ⟨0, ?_⟩
    simp [offDiagRowSum_def, Fin.sum_univ_two, A]
  have hP : A.IsPMatrix := hH.isPMatrix_of_diag_pos hdiag
  exact ⟨A, hH, hdiag, hnotdom, hP, A.pMatrixConstant_pos_of_isPMatrix hP⟩

end Witnesses

end Matrix
