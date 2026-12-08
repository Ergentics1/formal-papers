/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FractionalCalculus.MatignonStability
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import PaperLib.LinearAlgebra.Matrix.SymmetricBlock
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Matignon Sectorial Stability, Kaslik's Planar Criterion, and Critical Fractional Orders

Develops the spectral stability theory for commensurate Caputo-type fractional linear systems
${}^C D_0^\beta X = M X$ (`0 < β ≤ 1`) on finite-dimensional real spaces, extending
`Matrix.IsMatignonStable` from `PaperLib.Analysis.FractionalCalculus.MatignonStability`:

1. **Matignon sectorial stability and saddle instability**: complexified characteristic polynomial
   characterization (`Matrix.isMatignonStable_iff_map_ofReal`), singularity obstruction
   (`Matrix.IsMatignonStable.det_ne_zero`), reindexing invariance, and the dual saddle predicate
   `Matrix.IsMatignonSaddle` (`μ ≠ 0` and `|arg μ| < β π / 2`) with order monotonicity, classical
   `β = 1` equivalence, zero/nonpositive-diagonal non-saddle theorems, and mutual exclusivity.
2. **Symmetric coupled block reduction**: exact sectorial stability and saddle equivalence for
   `fromBlocks A B B A` (`Matrix.isMatignonStable_fromBlocks_symm_iff`,
   `Matrix.isMatignonSaddle_fromBlocks_symm_iff`) and `Fin (m + m)` reindexings via
   `Matrix.charpoly_fromBlocks_symm`.
3. **Kaslik's planar (`2 × 2`) characterization and critical fractional order**:
   for any `M : Matrix (Fin 2) (Fin 2) ℝ` and `β ∈ [0, 1]`,
   `Matrix.isMatignonStable_fin_two_iff` proves
   `M.IsMatignonStable β ↔ 0 < M.det ∧ M.trace < 2 * √M.det * cos (β π / 2)`, together with
   order-independent Hurwitz stability (`M.trace < 0`), negative-determinant saddle instability
   (`Matrix.isMatignonSaddle_fin_two_of_det_neg`), and the sharp critical Hopf order
   `Matrix.matignonCriticalOrder` (`Matrix.isMatignonStable_fin_two_iff_lt_criticalOrder`).
4. **Concrete `2 × 2` and `4 × 4` stabilization witnesses**: an explicit `2 × 2` focus with
   `τ = 1`, `δ = 1`, and critical order `β* = 2 / 3` separating `β = 1 / 2` (Matignon-stable) from
   `β = 2 / 3` and `β = 1` (unstable), negative-determinant and zero-determinant sharpness
   witnesses (including a fold witness that is neither Matignon-stable nor a Matignon saddle), and
   a `4 × 4` symmetric coupled block stabilization witness.

## Main declarations

* `Matrix.isMatignonStable_iff_map_ofReal`, `Matrix.IsMatignonStable.det_ne_zero`,
  `Matrix.not_isMatignonStable_of_det_eq_zero`, `Matrix.isMatignonStable_reindex_iff`.
* `Matrix.IsMatignonSaddle`, `Matrix.isMatignonSaddle_def`, `Matrix.isMatignonSaddle_iff`,
  `Matrix.isMatignonSaddle_iff_map_ofReal`, `Matrix.IsMatignonSaddle.not_isMatignonStable`,
  `Matrix.IsMatignonSaddle.mono`, `Matrix.isMatignonSaddle_one_iff`,
  `Matrix.not_isMatignonSaddle_zero`, `Matrix.isMatignonSaddle_diagonal_iff`,
  `Matrix.not_isMatignonSaddle_diagonal_of_nonpos`, `Matrix.isMatignonSaddle_reindex_iff`.
* `Matrix.isMatignonStable_fromBlocks_symm_iff`, `Matrix.isMatignonSaddle_fromBlocks_symm_iff`,
  `Matrix.isMatignonStable_reindex_fromBlocks_symm_iff`,
  `Matrix.isMatignonSaddle_reindex_fromBlocks_symm_iff`.
* `Matrix.isMatignonStable_fin_two_iff`, `Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos`,
  `Matrix.isMatignonStable_fin_two_of_trace_nonpos_of_det_pos_of_lt_one`,
  `Matrix.isMatignonSaddle_fin_two_of_det_neg`, `Matrix.matignonCriticalOrder`,
  `Matrix.matignonCriticalOrder_def`, `Matrix.matignonCriticalOrder_nonneg`,
  `Matrix.matignonCriticalOrder_le_one_of_nonneg`, `Matrix.matignonCriticalOrder_zero`,
  `Matrix.isMatignonStable_fin_two_iff_lt_criticalOrder`.
* `Matrix.exists_fin_two_matignon_order_transition_witness`,
  `Matrix.exists_fin_two_matignon_saddle_and_fold_witnesses`,
  `Matrix.exists_fin_two_matignon_fold_witness`,
  `Matrix.exists_fin_four_symm_block_matignon_witness`.
-/

@[expose] public section

namespace Matrix

open Polynomial Real

section MatignonDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma aeval_charpoly_eq_eval_map_ofReal (M : Matrix ι ι ℝ) (μ : ℂ) :
    aeval μ M.charpoly = (M.map Complex.ofReal).charpoly.eval μ := by
  rw [show (M.map Complex.ofReal) = M.map (algebraMap ℝ ℂ) from rfl,
    Matrix.charpoly_map, Polynomial.aeval_def, Polynomial.eval_map]

/-- Characterization of `Matrix.IsMatignonStable` in terms of roots of the complexified matrix
characteristic polynomial `(M.map Complex.ofReal).charpoly`. -/
theorem isMatignonStable_iff_map_ofReal {M : Matrix ι ι ℝ} {β : ℝ} :
    M.IsMatignonStable β ↔
      ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 →
        β * Real.pi / 2 < |Complex.arg μ| := by
  simp_rw [isMatignonStable_iff, aeval_charpoly_eq_eval_map_ofReal, mul_comm Real.pi β]

/-- A real square matrix `M` is a **Matignon saddle of fractional order `β`** if it admits a
nonzero complex eigenvalue `μ ≠ 0` inside the open unstable sector
`|Complex.arg μ| < β * Real.pi / 2`. -/
def IsMatignonSaddle (M : Matrix ι ι ℝ) (β : ℝ) : Prop :=
  ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ μ ≠ 0 ∧ |Complex.arg μ| < β * Real.pi / 2

/-- Definitional unfolding of `Matrix.IsMatignonSaddle`. -/
theorem isMatignonSaddle_def (M : Matrix ι ι ℝ) (β : ℝ) :
    IsMatignonSaddle M β =
      (∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ μ ≠ 0 ∧ |Complex.arg μ| < β * Real.pi / 2) := rfl

/-- Equational characterization of `Matrix.IsMatignonSaddle`. -/
@[grind =]
theorem isMatignonSaddle_iff {M : Matrix ι ι ℝ} {β : ℝ} :
    IsMatignonSaddle M β ↔
      ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ μ ≠ 0 ∧ |Complex.arg μ| < β * Real.pi / 2 := Iff.rfl

/-- Characterization of `Matrix.IsMatignonSaddle` in terms of roots of
`(M.map Complex.ofReal).charpoly`. -/
theorem isMatignonSaddle_iff_map_ofReal {M : Matrix ι ι ℝ} {β : ℝ} :
    IsMatignonSaddle M β ↔
      ∃ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ∧ μ ≠ 0 ∧
        |Complex.arg μ| < β * Real.pi / 2 := by
  simp_rw [isMatignonSaddle_iff, aeval_charpoly_eq_eval_map_ofReal]

/-- A Matignon saddle cannot be Matignon-stable at the same fractional order. -/
theorem IsMatignonSaddle.not_isMatignonStable {M : Matrix ι ι ℝ} {β : ℝ}
    (h : M.IsMatignonSaddle β) : ¬ M.IsMatignonStable β := by
  intro hstab
  obtain ⟨μ, hμ, _, hlt⟩ := h
  exact not_lt_of_gt hlt (by simpa [mul_comm Real.pi β] using hstab μ hμ)

/-- Increasing the fractional order preserves Matignon saddle instability. -/
theorem IsMatignonSaddle.mono {M : Matrix ι ι ℝ} {β₁ β₂ : ℝ} (hle : β₁ ≤ β₂)
    (h : M.IsMatignonSaddle β₁) : M.IsMatignonSaddle β₂ :=
  let ⟨μ, hμ, hne, hlt⟩ := h
  ⟨μ, hμ, hne, lt_of_lt_of_le hlt (by gcongr)⟩

/-- At classical order `β = 1`, `M` is a Matignon saddle if and only if it admits a complex
eigenvalue with strictly positive real part. -/
theorem isMatignonSaddle_one_iff {M : Matrix ι ι ℝ} :
    M.IsMatignonSaddle 1 ↔ ∃ μ : ℂ, aeval μ M.charpoly = 0 ∧ 0 < μ.re := by
  rw [isMatignonSaddle_iff]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [one_mul]
  constructor
  · rintro ⟨hne, hlt⟩
    have hcos_pos : 0 < Real.cos (Complex.arg μ) :=
      Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt)
    rw [Complex.cos_arg hne, div_pos_iff_of_pos_right (norm_pos_iff.mpr hne)] at hcos_pos
    exact hcos_pos
  · intro hre
    have hne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hre
    refine ⟨hne, ?_⟩
    have hcos_pos : 0 < Real.cos |Complex.arg μ| := by
      rw [Real.cos_abs, Complex.cos_arg hne]
      exact div_pos hre (norm_pos_iff.mpr hne)
    by_contra hle
    have hge : Real.pi / 2 ≤ |Complex.arg μ| := not_lt.mp hle
    have hcos_le : Real.cos |Complex.arg μ| ≤ Real.cos (Real.pi / 2) :=
      Real.antitoneOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨abs_nonneg _, Complex.abs_arg_le_pi μ⟩ hge
    rw [Real.cos_pi_div_two] at hcos_le
    linarith

/-- The zero matrix is never a Matignon saddle, since its only possible eigenvalue is `0`. -/
theorem not_isMatignonSaddle_zero (β : ℝ) :
    ¬ (0 : Matrix ι ι ℝ).IsMatignonSaddle β := by
  rintro ⟨μ, hμ, hne, _⟩
  have hzero : (0 : Matrix ι ι ℝ) = Matrix.diagonal (0 : ι → ℝ) := by simp
  rw [hzero, Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  simp only [Pi.zero_apply, aeval_X, map_zero, sub_zero] at hi
  exact hne hi

/-- Diagonal matrix characterization of Matignon saddle instability for `0 < β ≤ 2`. -/
theorem isMatignonSaddle_diagonal_iff {β : ℝ} (hβ0 : 0 < β) (hβ2 : β ≤ 2) (d : ι → ℝ) :
    (Matrix.diagonal d).IsMatignonSaddle β ↔ ∃ i, 0 < d i := by
  rw [isMatignonSaddle_iff]
  constructor
  · rintro ⟨μ, hμ, hne, hlt⟩
    rw [Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff] at hμ
    obtain ⟨i, _, hi⟩ := hμ
    simp only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] at hi
    refine ⟨i, ?_⟩
    subst hi
    have hdi_ne : d i ≠ 0 := by simpa using hne
    rcases lt_or_gt_of_ne hdi_ne with hneg | hpos
    · rw [Complex.arg_ofReal_of_neg hneg, abs_of_pos Real.pi_pos] at hlt
      nlinarith [Real.pi_pos]
    · exact hpos
  · rintro ⟨i, hpos⟩
    refine ⟨(d i : ℂ), ?_, Complex.ofReal_ne_zero.mpr hpos.ne', ?_⟩
    · rw [Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff]
      exact ⟨i, Finset.mem_univ i, by simp⟩
    · rw [Complex.arg_ofReal_of_nonneg hpos.le, abs_zero]
      positivity

/-- A diagonal matrix with nonpositive entries is not a Matignon saddle for any `β ≤ 2`. -/
theorem not_isMatignonSaddle_diagonal_of_nonpos {d : ι → ℝ} (hd : ∀ i, d i ≤ 0)
    {β : ℝ} (hβ : β ≤ 2) : ¬ (Matrix.diagonal d).IsMatignonSaddle β := by
  rintro ⟨μ, hμ, hne, hlt⟩
  rw [Matrix.charpoly_diagonal, map_prod, Finset.prod_eq_zero_iff] at hμ
  obtain ⟨i, _, hi⟩ := hμ
  simp only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] at hi
  subst hi
  have hdi_ne : d i ≠ 0 := by simpa using hne
  have hneg : d i < 0 := lt_of_le_of_ne (hd i) hdi_ne
  rw [Complex.arg_ofReal_of_neg hneg, abs_of_pos Real.pi_pos] at hlt
  nlinarith [Real.pi_pos]

/-- For any `β ≥ 0`, Matignon stability forces `M.det ≠ 0`. -/
theorem IsMatignonStable.det_ne_zero {M : Matrix ι ι ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (h : M.IsMatignonStable β) : M.det ≠ 0 := by
  intro hdet
  have hzero : aeval (0 : ℂ) M.charpoly = 0 := by
    have hd : (M.map Complex.ofReal).det = 0 := by
      change (Complex.ofRealHom.mapMatrix M).det = 0
      rw [← RingHom.map_det, hdet, map_zero]
    rw [aeval_charpoly_eq_eval_map_ofReal, Matrix.eval_charpoly]
    simp [Matrix.scalar_apply, Matrix.det_neg, hd]
  have hgt := h 0 hzero
  have hnn : 0 ≤ Real.pi * β / 2 := by positivity
  simp only [Complex.arg_zero, abs_zero] at hgt
  linarith

/-- Whenever `M.det = 0` and `β ≥ 0`, `M` is not Matignon-stable of order `β`. -/
theorem not_isMatignonStable_of_det_eq_zero {M : Matrix ι ι ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (hdet : M.det = 0) : ¬ M.IsMatignonStable β :=
  fun h ↦ h.det_ne_zero hβ hdet

/-- Matignon stability is invariant under index reindexing. -/
theorem isMatignonStable_reindex_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix ι ι ℝ) (β : ℝ) :
    (M.reindex e e).IsMatignonStable β ↔ M.IsMatignonStable β := by
  simp only [isMatignonStable_iff, Matrix.charpoly_reindex]

/-- Matignon saddle instability is invariant under index reindexing. -/
theorem isMatignonSaddle_reindex_iff {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (M : Matrix ι ι ℝ) (β : ℝ) :
    (M.reindex e e).IsMatignonSaddle β ↔ M.IsMatignonSaddle β := by
  simp only [isMatignonSaddle_iff, Matrix.charpoly_reindex]

/-- A symmetric `2 × 2` block matrix `fromBlocks A B B A` is Matignon-stable of order `β` if and
only if both `A + B` and `A - B` are Matignon-stable of order `β`. -/
theorem isMatignonStable_fromBlocks_symm_iff (A B : Matrix ι ι ℝ) (β : ℝ) :
    (fromBlocks A B B A).IsMatignonStable β ↔
      (A + B).IsMatignonStable β ∧ (A - B).IsMatignonStable β := by
  simp only [isMatignonStable_iff, Matrix.charpoly_fromBlocks_symm, map_mul, mul_eq_zero]
  aesop

/-- A symmetric `2 × 2` block matrix `fromBlocks A B B A` is a Matignon saddle of order `β` if and
only if either `A + B` or `A - B` is a Matignon saddle of order `β`. -/
theorem isMatignonSaddle_fromBlocks_symm_iff (A B : Matrix ι ι ℝ) (β : ℝ) :
    (fromBlocks A B B A).IsMatignonSaddle β ↔
      (A + B).IsMatignonSaddle β ∨ (A - B).IsMatignonSaddle β := by
  simp only [isMatignonSaddle_iff, Matrix.charpoly_fromBlocks_symm, map_mul, mul_eq_zero]
  aesop

/-- Reindexed `Fin (m + m)` specialization of `Matrix.isMatignonStable_fromBlocks_symm_iff`. -/
theorem isMatignonStable_reindex_fromBlocks_symm_iff {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (β : ℝ) :
    ((fromBlocks A B B A).reindex finSumFinEquiv finSumFinEquiv).IsMatignonStable β ↔
      (A + B).IsMatignonStable β ∧ (A - B).IsMatignonStable β := by
  rw [isMatignonStable_reindex_iff, isMatignonStable_fromBlocks_symm_iff]

/-- Reindexed `Fin (m + m)` specialization of `Matrix.isMatignonSaddle_fromBlocks_symm_iff`. -/
theorem isMatignonSaddle_reindex_fromBlocks_symm_iff {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (β : ℝ) :
    ((fromBlocks A B B A).reindex finSumFinEquiv finSumFinEquiv).IsMatignonSaddle β ↔
      (A + B).IsMatignonSaddle β ∨ (A - B).IsMatignonSaddle β := by
  rw [isMatignonSaddle_reindex_iff, isMatignonSaddle_fromBlocks_symm_iff]

end MatignonDefs

section PlanarKaslik

private lemma isPlanarCharRoot_eq_charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (μ : ℂ) :
    aeval μ M.charpoly = 0 ↔
      ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) μ := by
  rw [aeval_charpoly_eq_eval_map_ofReal, ODE.isPlanarCharRoot_iff_charpoly]

private lemma trace_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.trace = M 0 0 + M 1 1 := Matrix.trace_fin_two M

private lemma det_fin_two_eq (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := Matrix.det_fin_two M

/-- **Kaslik's 2D Matignon Stability Criterion**: for any `2 × 2` real matrix `M` and fractional
order `β ∈ [0, 1]`, `M` is Matignon-stable of order `β` if and only if
`0 < M.det` and `M.trace < 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2)`. -/
theorem isMatignonStable_fin_two_iff (M : Matrix (Fin 2) (Fin 2) ℝ) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) :
    M.IsMatignonStable β ↔
      0 < M.det ∧ M.trace < 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2) := by
  have hβ0 : 0 ≤ β := hβ.1
  have hβ1 : β ≤ 1 := hβ.2
  have hangle_mem : β * Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hcos_nonneg : 0 ≤ Real.cos (β * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hangle_mem.1, Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  simp_rw [isMatignonStable_iff, isPlanarCharRoot_eq_charpoly_fin_two, mul_comm Real.pi β]
  constructor
  · intro hstab
    have hdet_pos : 0 < M.det := by
      rcases lt_trichotomy M.det 0 with hneg | hzero | hpos
      · have hneg' : M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0 := by rwa [← det_fin_two_eq]
        obtain ⟨r, hr_pos, hr_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hneg'
        have hgt := hstab (r : ℂ) hr_root
        rw [Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero] at hgt
        linarith [hangle_mem.1]
      · have hroot0 : ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) 0 := by
          rw [ODE.isPlanarCharRoot_iff, ← det_fin_two_eq, hzero]
          simp
        have hgt := hstab 0 hroot0
        simp only [Complex.arg_zero, abs_zero] at hgt
        linarith [hangle_mem.1]
      · exact hpos
    refine ⟨hdet_pos, ?_⟩
    by_cases hdisc : M.trace ^ 2 - 4 * M.det < 0
    · set y : ℝ := Real.sqrt (4 * M.det - M.trace ^ 2) / 2
      have hy_pos : 0 < y := div_pos (Real.sqrt_pos.mpr (by linarith)) zero_lt_two
      have hy_sq : y ^ 2 = M.det - M.trace ^ 2 / 4 := by
        dsimp [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; ring
      set μ : ℂ := ⟨M.trace / 2, y⟩
      have hμ_root : ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1) μ := by
        rw [ODE.isPlanarCharRoot_iff, ← trace_fin_two_eq, ← det_fin_two_eq]
        apply Complex.ext
        · simp only [μ, sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero]
          linarith [hy_sq]
        · simp only [μ, sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero]
          ring
      have harg_gt : β * Real.pi / 2 < |Complex.arg μ| := hstab μ hμ_root
      have harg_pos : 0 < Complex.arg μ :=
        lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hy_pos.le)
          fun h0 ↦ hy_pos.ne' (Complex.arg_eq_zero_iff.mp h0.symm).2
      have harg_lt_pi : Complex.arg μ < Real.pi :=
        Complex.arg_lt_pi_iff.mpr (Or.inr hy_pos.ne')
      rw [abs_of_pos harg_pos] at harg_gt
      have hcos_lt : Real.cos (Complex.arg μ) < Real.cos (β * Real.pi / 2) :=
        Real.strictAntiOn_cos hangle_mem ⟨harg_pos.le, harg_lt_pi.le⟩ harg_gt
      have hμ_ne : μ ≠ 0 := fun h0 ↦ by
        have him := congrArg Complex.im h0
        simp [μ] at him
        linarith
      have hnorm_sq : Complex.normSq μ = M.det := by
        simp only [Complex.normSq_apply, μ]
        linarith [hy_sq]
      have hnorm : ‖μ‖ = Real.sqrt M.det := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        simpa [Complex.normSq_apply, sq] using hnorm_sq
      rw [Complex.cos_arg hμ_ne, hnorm] at hcos_lt
      have hsqrt_pos : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet_pos
      calc M.trace = 2 * Real.sqrt M.det * ((M.trace / 2) / Real.sqrt M.det) := by
            field_simp [hsqrt_pos.ne']
        _ < 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2) := by
            gcongr
    · have hnn : 0 ≤ M.trace ^ 2 - 4 * M.det := not_lt.mp hdisc
      set s : ℝ := Real.sqrt (M.trace ^ 2 - 4 * M.det)
      have hs : s ^ 2 = M.trace ^ 2 - 4 * M.det := Real.sq_sqrt hnn
      have hr1 : ((M.trace + s) / 2) ^ 2 - M.trace * ((M.trace + s) / 2) + M.det = 0 := by
        linear_combination (1 / 4 : ℝ) * hs
      have htr_neg : M.trace < 0 := by
        by_contra htr_nn
        have htr_ge : 0 ≤ M.trace := not_lt.mp htr_nn
        have htr_pos : 0 < M.trace := lt_of_le_of_ne htr_ge fun h0 ↦ by
          rw [← h0] at hnn; linarith
        have hr_pos : 0 < (M.trace + s) / 2 := by positivity
        have hroot : ODE.IsPlanarCharRoot (M 0 0) (M 0 1) (M 1 0) (M 1 1)
            (((M.trace + s) / 2 : ℝ) : ℂ) := by
          rw [ODE.isPlanarCharRoot_iff, ← trace_fin_two_eq, ← det_fin_two_eq]
          exact_mod_cast hr1
        have hgt := hstab (((M.trace + s) / 2 : ℝ) : ℂ) hroot
        rw [Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero] at hgt
        linarith [hangle_mem.1]
      have hsqrt_nn : 0 ≤ Real.sqrt M.det := Real.sqrt_nonneg _
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.sqrt M.det) hcos_nonneg]
  · rintro ⟨hdet_pos, htr_lt⟩ μ hμ
    rw [ODE.isPlanarCharRoot_iff, ← trace_fin_two_eq, ← det_fin_two_eq] at hμ
    have hre : μ.re ^ 2 - μ.im ^ 2 - M.trace * μ.re + M.det = 0 := by
      simpa [sq, Complex.add_re, Complex.sub_re, Complex.mul_re] using congrArg Complex.re hμ
    have him : (2 * μ.re - M.trace) * μ.im = 0 := by
      have h0 := congrArg Complex.im hμ
      simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, zero_mul, add_zero] at h0
      linarith
    by_cases him0 : μ.im = 0
    · have hre_eq : μ.re ^ 2 - M.trace * μ.re + M.det = 0 := by
        rw [him0] at hre; linarith
      have hdisc_nn : 0 ≤ M.trace ^ 2 - 4 * M.det := by
        nlinarith [sq_nonneg (2 * μ.re - M.trace)]
      have hsqrt_pos : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet_pos
      have htr_lt_two : M.trace < 2 * Real.sqrt M.det := by
        have hcos1 : Real.cos (β * Real.pi / 2) ≤ 1 := Real.cos_le_one _
        nlinarith
      have htr_neg : M.trace < 0 := by
        by_contra hle
        have hnn : 0 ≤ M.trace := not_lt.mp hle
        nlinarith [Real.sq_sqrt hdet_pos.le]
      have hμre_neg : μ.re < 0 := by
        have hpos_sum : 0 < μ.re ^ 2 + M.det := by positivity
        nlinarith
      have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him0
      rw [hμ_eq, Complex.arg_ofReal_of_neg hμre_neg, abs_of_pos Real.pi_pos]
      nlinarith [Real.pi_pos]
    · have hμre_eq : μ.re = M.trace / 2 := by
        rcases mul_eq_zero.mp him with hlin | h0
        · linarith
        · exact absurd h0 him0
      have him_sq : μ.im ^ 2 = M.det - M.trace ^ 2 / 4 := by
        rw [hμre_eq] at hre; linarith
      have hnorm_sq : Complex.normSq μ = M.det := by
        rw [Complex.normSq_apply, hμre_eq]; linarith [him_sq]
      have hnorm : ‖μ‖ = Real.sqrt M.det := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        simpa [Complex.normSq_apply, sq] using hnorm_sq
      have hμ_ne : μ ≠ 0 := fun h0 ↦ him0 (by simp [h0])
      have hcos_lt : Real.cos |Complex.arg μ| < Real.cos (β * Real.pi / 2) := by
        rw [Real.cos_abs, Complex.cos_arg hμ_ne, hnorm, hμre_eq]
        have hsqrt_pos : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet_pos
        rw [div_lt_iff₀ hsqrt_pos]
        linarith
      have habs_mem : |Complex.arg μ| ∈ Set.Icc 0 Real.pi :=
        ⟨abs_nonneg _, Complex.abs_arg_le_pi μ⟩
      by_contra hle
      have hle' : |Complex.arg μ| ≤ β * Real.pi / 2 := not_lt.mp hle
      have hcos_ge := Real.antitoneOn_cos habs_mem hangle_mem hle'
      linarith

/-- If `0 < M.det` and `M.trace < 0`, then `M` is Matignon-stable for every `β ∈ [0, 1]`. -/
theorem isMatignonStable_fin_two_of_trace_neg_of_det_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace < 0) {β : ℝ} (hβ : β ∈ Set.Icc 0 1) :
    M.IsMatignonStable β := by
  rw [isMatignonStable_fin_two_iff M hβ]
  have hbp : 0 ≤ β * Real.pi / 2 := mul_nonneg (by positivity) hβ.1 |> fun _ ↦ by
    exact div_nonneg (mul_nonneg hβ.1 Real.pi_pos.le) zero_le_two
  have hcos : 0 ≤ Real.cos (β * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [hβ.2, Real.pi_pos]⟩
  have hnn : 0 ≤ 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2) := by positivity
  exact ⟨hdet, lt_of_lt_of_le htr hnn⟩

/-- If `0 < M.det` and `M.trace ≤ 0`, then `M` is Matignon-stable for every `β ∈ [0, 1)`. -/
theorem isMatignonStable_fin_two_of_trace_nonpos_of_det_pos_of_lt_one {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : 0 < M.det) (htr : M.trace ≤ 0) {β : ℝ} (hβ : β ∈ Set.Ico 0 1) :
    M.IsMatignonStable β := by
  rw [isMatignonStable_fin_two_iff M ⟨hβ.1, hβ.2.le⟩]
  have hbp : 0 ≤ β * Real.pi / 2 := div_nonneg (mul_nonneg hβ.1 Real.pi_pos.le) zero_le_two
  have hcos_pos : 0 < Real.cos (β * Real.pi / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by nlinarith [hβ.2, Real.pi_pos]⟩
  have hpos : 0 < 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2) := by
    have : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet
    positivity
  exact ⟨hdet, lt_of_le_of_lt htr hpos⟩

/-- A `2 × 2` real matrix with `M.det < 0` is a Matignon saddle for every `β > 0`. -/
theorem isMatignonSaddle_fin_two_of_det_neg {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det < 0)
    {β : ℝ} (hβ : 0 < β) : M.IsMatignonSaddle β := by
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 < 0 := by rwa [← det_fin_two_eq]
  obtain ⟨r, hr_pos, hr_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet'
  refine ⟨(r : ℂ), (isPlanarCharRoot_eq_charpoly_fin_two M (r : ℂ)).mpr hr_root,
    Complex.ofReal_ne_zero.mpr hr_pos.ne', ?_⟩
  rw [Complex.arg_ofReal_of_nonneg hr_pos.le, abs_zero]
  positivity

/-- Critical fractional order `β*(τ, δ) = (2 / π) * arccos (min 1 (τ / (2 √δ)))` governing the
Hopf-type stability threshold of a `2 × 2` real matrix with trace `τ` and determinant `δ > 0`. -/
noncomputable def matignonCriticalOrder (τ δ : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arccos (min 1 (τ / (2 * Real.sqrt δ)))

/-- Definitional unfolding of `Matrix.matignonCriticalOrder`. -/
theorem matignonCriticalOrder_def (τ δ : ℝ) :
    matignonCriticalOrder τ δ =
      (2 / Real.pi) * Real.arccos (min 1 (τ / (2 * Real.sqrt δ))) := rfl

/-- Critical fractional order `matignonCriticalOrder τ δ` is always nonnegative. -/
theorem matignonCriticalOrder_nonneg (τ δ : ℝ) :
    0 ≤ matignonCriticalOrder τ δ := by
  rw [matignonCriticalOrder_def]
  have h1 : 0 ≤ (2 / Real.pi) := by positivity
  have h2 : 0 ≤ Real.arccos (min 1 (τ / (2 * Real.sqrt δ))) := Real.arccos_nonneg _
  positivity

/-- When `0 ≤ τ`, the critical fractional order `matignonCriticalOrder τ δ` is at most `1`. -/
theorem matignonCriticalOrder_le_one_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (δ : ℝ) :
    matignonCriticalOrder τ δ ≤ 1 := by
  rw [matignonCriticalOrder_def]
  have harg_nn : 0 ≤ min 1 (τ / (2 * Real.sqrt δ)) := by
    exact le_min zero_le_one (div_nonneg hτ (by positivity))
  have harc_le : Real.arccos (min 1 (τ / (2 * Real.sqrt δ))) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr harg_nn
  calc (2 / Real.pi) * Real.arccos (min 1 (τ / (2 * Real.sqrt δ)))
      ≤ (2 / Real.pi) * (Real.pi / 2) := by gcongr
    _ = 1 := by field_simp [Real.pi_ne_zero]

/-- At trace `τ = 0`, the critical fractional order equals `1`. -/
@[simp]
theorem matignonCriticalOrder_zero (δ : ℝ) :
    matignonCriticalOrder 0 δ = 1 := by
  rw [matignonCriticalOrder_def]
  simp only [zero_div, min_eq_right zero_le_one, Real.arccos_zero]
  field_simp [Real.pi_ne_zero]

/-- For any `2 × 2` real matrix `M` with `0 < M.det` and fractional order `β ∈ (0, 1]`,
`M` is Matignon-stable of order `β` if and only if `β < Matrix.matignonCriticalOrder M.trace M.det`.
-/
theorem isMatignonStable_fin_two_iff_lt_criticalOrder (M : Matrix (Fin 2) (Fin 2) ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioc 0 1) :
    0 < M.det → (M.IsMatignonStable β ↔ β < matignonCriticalOrder M.trace M.det) := by
  intro hdet
  rw [isMatignonStable_fin_two_iff M ⟨hβ.1.le, hβ.2⟩, and_iff_right hdet,
    matignonCriticalOrder_def]
  have hsqrt_pos : 0 < Real.sqrt M.det := Real.sqrt_pos.mpr hdet
  have hbp_pos : 0 < β * Real.pi / 2 := div_pos (mul_pos hβ.1 Real.pi_pos) zero_lt_two
  have hangle_mem : β * Real.pi / 2 ∈ Set.Icc 0 Real.pi :=
    ⟨hbp_pos.le, by nlinarith [hβ.2, Real.pi_pos]⟩
  set r : ℝ := M.trace / (2 * Real.sqrt M.det)
  have hlt_cos_iff : M.trace < 2 * Real.sqrt M.det * Real.cos (β * Real.pi / 2) ↔
      r < Real.cos (β * Real.pi / 2) := by
    dsimp [r]; rw [div_lt_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hlt_cos_iff]
  by_cases hr_ge : 1 ≤ r
  · have hmin : min 1 r = 1 := min_eq_left hr_ge
    rw [hmin, Real.arccos_one, mul_zero]
    constructor
    · intro hlt
      exfalso
      have hle : Real.cos (β * Real.pi / 2) ≤ 1 := Real.cos_le_one _
      linarith
    · intro hlt; exfalso; linarith [hβ.1]
  · have hr_lt1 : r < 1 := not_le.mp hr_ge
    have hmin : min 1 r = r := min_eq_right hr_lt1.le
    rw [hmin]
    by_cases hr_le_neg1 : r ≤ -1
    · have harc : Real.arccos r = Real.pi := Real.arccos_of_le_neg_one hr_le_neg1
      rw [harc]
      constructor
      · intro _
        have htwo : (2 / Real.pi) * Real.pi = 2 := by field_simp [Real.pi_ne_zero]
        linarith [hβ.2]
      · intro _
        have hcos_gt : -1 < Real.cos (β * Real.pi / 2) := by
          have hcos_nn : 0 ≤ Real.cos (β * Real.pi / 2) :=
            Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith [hβ.2, Real.pi_pos]⟩
          linarith
        linarith
    · have hr_gt_neg1 : -1 < r := not_le.mp hr_le_neg1
      have harc_mem : Real.arccos r ∈ Set.Icc 0 Real.pi :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcos_arc : Real.cos (Real.arccos r) = r := Real.cos_arccos hr_gt_neg1.le hr_lt1.le
      constructor
      · intro hr_lt_cos
        have hcos_lt : Real.cos (Real.arccos r) < Real.cos (β * Real.pi / 2) := by
          rwa [hcos_arc]
        have hangle_lt : β * Real.pi / 2 < Real.arccos r := by
          by_contra hle
          have hle' := not_lt.mp hle
          linarith [Real.antitoneOn_cos harc_mem hangle_mem hle']
        calc β = (2 / Real.pi) * (β * Real.pi / 2) := by field_simp [Real.pi_ne_zero]
          _ < (2 / Real.pi) * Real.arccos r := by gcongr
      · intro hβ_lt
        have hangle_lt : β * Real.pi / 2 < Real.arccos r := by
          calc β * Real.pi / 2 < (2 / Real.pi * Real.arccos r) * Real.pi / 2 := by
                gcongr
            _ = Real.arccos r := by field_simp [Real.pi_ne_zero]
        have hcos_lt := Real.strictAntiOn_cos hangle_mem harc_mem hangle_lt
        rwa [hcos_arc] at hcos_lt

end PlanarKaslik

section Witnesses

/-- Concrete `2 × 2` focus matrix with `trace = 1`, `det = 1`, and critical fractional order
`β* = 2 / 3`, demonstrating Matignon stability at `β = 1 / 2`, instability at `β = 2 / 3` and
`β = 1`, and failure of classical Hurwitz stability. -/
theorem exists_fin_two_matignon_order_transition_witness :
    ∃ M : Matrix (Fin 2) (Fin 2) ℝ,
      M.trace = 1 ∧ M.det = 1 ∧
      matignonCriticalOrder M.trace M.det = 2 / 3 ∧
      M.IsMatignonStable (1 / 2) ∧
      ¬ M.IsMatignonStable (2 / 3) ∧
      ¬ M.IsMatignonStable 1 ∧
      ¬ M.IsHurwitzStable := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![1, -1],
    ![1, 0]
  ]
  have htr : M.trace = 1 := by simp [M, Matrix.trace_fin_two]
  have hdet : M.det = 1 := by simp [M, Matrix.det_fin_two]
  have hcrit : matignonCriticalOrder M.trace M.det = 2 / 3 := by
    rw [matignonCriticalOrder_def, htr, hdet]
    have hpi3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
    have harc : Real.arccos (1 / 2 : ℝ) = Real.pi / 3 := by
      rw [← hpi3, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    simp only [Real.sqrt_one, mul_one, show min (1 : ℝ) (1 / 2) = 1 / 2 by norm_num, harc]
    field_simp [Real.pi_ne_zero]
  have hstab : M.IsMatignonStable (1 / 2) := by
    rw [isMatignonStable_fin_two_iff_lt_criticalOrder M ⟨by norm_num, by norm_num⟩ (by linarith),
      hcrit]
    norm_num
  have hnot_crit : ¬ M.IsMatignonStable (2 / 3) := by
    rw [isMatignonStable_fin_two_iff_lt_criticalOrder M ⟨by norm_num, by norm_num⟩ (by linarith),
      hcrit]
    norm_num
  have hnot_one : ¬ M.IsMatignonStable 1 := by
    rw [isMatignonStable_fin_two_iff_lt_criticalOrder M ⟨by norm_num, by norm_num⟩ (by linarith),
      hcrit]
    norm_num
  have hnot_hur : ¬ M.IsHurwitzStable := by
    rwa [← isMatignonStable_one_iff_isHurwitzStable]
  exact ⟨M, htr, hdet, hcrit, hstab, hnot_crit, hnot_one, hnot_hur⟩

/-- Concrete `2 × 2` negative-determinant saddle witness and zero-determinant fold witness. -/
theorem exists_fin_two_matignon_saddle_and_fold_witnesses :
    ∃ M_saddle M_fold : Matrix (Fin 2) (Fin 2) ℝ,
      M_saddle.det < 0 ∧ M_saddle.IsMatignonSaddle (1 / 2) ∧ ¬ M_saddle.IsMatignonStable (1 / 2) ∧
      M_fold.det = 0 ∧ ¬ M_fold.IsMatignonStable (1 / 2) := by
  let M_saddle : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![1, 0],
    ![0, -1]
  ]
  let M_fold : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![-1, 0],
    ![0, 0]
  ]
  have hdet_s : M_saddle.det < 0 := by simp [M_saddle, Matrix.det_fin_two]
  have hsaddle := isMatignonSaddle_fin_two_of_det_neg hdet_s (by norm_num : (0 : ℝ) < 1 / 2)
  have hdet_f : M_fold.det = 0 := by simp [M_fold, Matrix.det_fin_two]
  exact ⟨M_saddle, M_fold, hdet_s, hsaddle, hsaddle.not_isMatignonStable, hdet_f,
    not_isMatignonStable_of_det_eq_zero (by norm_num) hdet_f⟩

/-- Concrete `2 × 2` zero-determinant Lyapunov-stable fold witness `diag(-1, 0)` that is
neither Matignon-stable nor a Matignon saddle for any fractional order `β ∈ [0, 1]`. -/
theorem exists_fin_two_matignon_fold_witness :
    ∃ M_fold : Matrix (Fin 2) (Fin 2) ℝ,
      M_fold.det = 0 ∧
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        ¬ M_fold.IsMatignonStable β ∧ ¬ M_fold.IsMatignonSaddle β := by
  let d : Fin 2 → ℝ := ![-1, 0]
  let M_fold : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hdet : M_fold.det = 0 := by
    simp [M_fold, d, Matrix.det_diagonal]
  have hd : ∀ i : Fin 2, d i ≤ 0 := by
    intro i; fin_cases i <;> norm_num [d]
  refine ⟨M_fold, hdet, fun β hβ ↦ ⟨not_isMatignonStable_of_det_eq_zero hβ.1 hdet,
    not_isMatignonSaddle_diagonal_of_nonpos hd (by linarith [hβ.2])⟩⟩

/-- Concrete `4 × 4` symmetric coupled block witness with nonzero coupling matrix `B`,
demonstrating stabilization at `β = 1 / 2` despite instability at `β = 1`. -/
theorem exists_fin_four_symm_block_matignon_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      B ≠ 0 ∧
      ((fromBlocks A B B A).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).IsMatignonStable (1 / 2) ∧
      ¬ ((fromBlocks A B B A).reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
        (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)).IsMatignonStable 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![1 / 2, -1],
    ![1, 0]
  ]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![
    ![1 / 2, 0],
    ![0, 0]
  ]
  have hB : B ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [B] at h00
  have hplus_stab : (A + B).IsMatignonStable (1 / 2) := by
    rw [isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩]
    simp only [A, B, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.of_apply,
      Fin.isValue]
    norm_num
    rw [show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hminus_stab : (A - B).IsMatignonStable (1 / 2) := by
    rw [isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩]
    simp only [A, B, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.of_apply,
      Fin.isValue]
    norm_num
    rw [show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  have hplus_not1 : ¬ (A + B).IsMatignonStable 1 := by
    rw [isMatignonStable_fin_two_iff _ ⟨by norm_num, by norm_num⟩]
    simp only [A, B, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.add_apply, Matrix.of_apply,
      Fin.isValue]
    norm_num
  refine ⟨A, B, hB, ?_, ?_⟩
  · rw [isMatignonStable_reindex_fromBlocks_symm_iff]
    exact ⟨hplus_stab, hminus_stab⟩
  · rw [isMatignonStable_reindex_fromBlocks_symm_iff]
    exact fun h ↦ hplus_not1 h.1

end Witnesses

end Matrix
