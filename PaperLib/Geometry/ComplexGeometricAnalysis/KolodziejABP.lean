/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejIntegrability
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure

import PaperLib.Geometry.ComplexGeometricAnalysis.SlopeStability.HermitianEinstein
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic
import TauCeti.Analysis.PDE.MaximumPrinciple.ContactSet
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure

/-!
# Błocki's Aleksandrov–Bakelman–Pucci $C^0$ Estimate for Kähler Potentials

Pure-proof under standard Lean axioms of Błocki's $C^0$ a priori estimate for smooth Kähler
potentials on compact
connected Kähler manifolds, combining the uniform $L^1$ bound from `KolodziejIntegrability` with
the Aleksandrov–Bakelman–Pucci contact-set measure estimate (`TauCeti.PDE.ContactSet`).

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.exists_c0_bound_of_maRatio_le`:
  uniform $C^0$ bound `-C ≤ φ x ≤ 0` for all smooth Kähler potentials `φ ∈ σ.kahlerPotentials`
  normalized by `sSup (Set.range φ) = 0` whose Monge–Ampère ratio satisfies `maRatio ≤ B`.
- `TauCeti.SmoothTwoForm.IsKahler.exists_c0_bound_of_maRatio_exp`:
  convenience corollary when `maRatio (σ.perturbedForm φ) = Real.exp ∘ F` with `F ≤ M₀`.
-/

@[expose] public section
noncomputable section

open Bundle Complex Filter InnerProductSpace Matrix MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient Manifold RealInnerProductSpace Topology
  TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Real Euclidean chart model and Hessian determinant bound on contact sets -/

section ComplexEuclideanABP

/-- Fixed `ℝ`-linear homeomorphism identifying an `n`-dimensional complex normed space `E` with
`EuclideanSpace ℝ (Fin (2 * n))` via real and imaginary parts of a complex basis. -/
private def equivEuclideanReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n) :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let bC : Module.Basis (Fin n) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hn)
  let eC : E ≃ₗ[ℂ] (Fin n → ℂ) := bC.equivFun
  let eIdx : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
  let L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
    { toFun := fun z ↦ (EuclideanSpace.equiv (Fin (2 * n)) ℝ).symm fun k ↦
        match eIdx.symm k with
        | (0, j) => (eC z j).re
        | (1, j) => (eC z j).im
      invFun := fun v ↦ eC.symm fun j ↦
        ⟨v (eIdx (0, j)), v (eIdx (1, j))⟩
      left_inv := fun z ↦ by
        apply eC.injective; funext j; apply Complex.ext <;> simp
      right_inv := fun v ↦ by
        ext k
        rcases h : eIdx.symm k with ⟨a, j⟩
        have hk : k = eIdx (a, j) := (Equiv.symm_apply_eq eIdx).mp h
        fin_cases a <;> simp [hk]
      map_add' := fun x y ↦ by
        ext k; rcases h : eIdx.symm k with ⟨a, j⟩; fin_cases a <;> simp [h]
      map_smul' := fun r x ↦ by
        ext k; rcases h : eIdx.symm k with ⟨a, j⟩
        have hsm : eC (r • x) j = (r : ℂ) * eC x j := by
          rw [show r • x = (r : ℂ) • x from (Complex.coe_smul r x).symm, map_smul,
            Pi.smul_apply, smul_eq_mul]
        fin_cases a <;> simp [h, hsm] }
  L.toContinuousLinearEquiv

/-- The complex structure `I • ·` transferred to `EuclideanSpace ℝ (Fin (2 * n))` via
`equivEuclideanReal`. -/
private def modelJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℝ (Fin (2 * n)) :=
  fun v ↦ equivEuclideanReal hn (Complex.I • (equivEuclideanReal hn).symm v)

private lemma equivEuclideanReal_symm_modelJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (v : EuclideanSpace ℝ (Fin (2 * n))) :
    (equivEuclideanReal hn).symm (modelJ hn v) = Complex.I • (equivEuclideanReal hn).symm v := by
  simp [modelJ]

private lemma norm_modelJ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n)
    (v : EuclideanSpace ℝ (Fin (2 * n))) : ‖modelJ hn v‖ = ‖v‖ := by
  have hsq : ‖modelJ hn v‖ ^ 2 = ‖v‖ ^ 2 := by
    let bC : Module.Basis (Fin n) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hn)
    let eC : E ≃ₗ[ℂ] (Fin n → ℂ) := bC.equivFun
    let eIdx : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
    have hcoeff (z : E) (j : Fin n) :
        equivEuclideanReal hn z (eIdx (0, j)) = (eC z j).re ∧
        equivEuclideanReal hn z (eIdx (1, j)) = (eC z j).im := by
      constructor
      · change (match eIdx.symm (eIdx (0, j)) with
          | (0, j) => (eC z j).re | (1, j) => (eC z j).im) = (eC z j).re
        rw [Equiv.symm_apply_apply]
      · change (match eIdx.symm (eIdx (1, j)) with
          | (0, j) => (eC z j).re | (1, j) => (eC z j).im) = (eC z j).im
        rw [Equiv.symm_apply_apply]
    have hsymm (j : Fin n) :
        eC ((equivEuclideanReal hn).symm v) j = ⟨v (eIdx (0, j)), v (eIdx (1, j))⟩ := by
      change eC (eC.symm fun j ↦ ⟨v (eIdx (0, j)), v (eIdx (1, j))⟩) j = _
      rw [LinearEquiv.apply_symm_apply]
    have h0 (j : Fin n) : modelJ hn v (eIdx (0, j)) = -v (eIdx (1, j)) := by
      rw [modelJ, (hcoeff _ j).1, map_smul, Pi.smul_apply, smul_eq_mul, hsymm j]
      simp
    have h1 (j : Fin n) : modelJ hn v (eIdx (1, j)) = v (eIdx (0, j)) := by
      rw [modelJ, (hcoeff _ j).2, map_smul, Pi.smul_apply, smul_eq_mul, hsymm j]
      simp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← eIdx.sum_comp, ← eIdx.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, h0, h1, neg_sq]
    ring
  nlinarith [norm_nonneg (modelJ hn v), norm_nonneg v]

/-- Second Fréchet derivative of `y ↦ ‖y - z₀‖ ^ 2` on a real inner product space. -/
private lemma fderiv_fderiv_norm_sq_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z₀ z v : V) : fderiv ℝ (fderiv ℝ (fun y : V ↦ ‖y - z₀‖ ^ 2)) z v v = 2 * ‖v‖ ^ 2 := by
  have h1 : fderiv ℝ (fun y : V ↦ ‖y - z₀‖ ^ 2) =
      fun y ↦ (2 : ℝ) • innerSL ℝ (y - z₀) := by
    funext y
    have hsub : HasFDerivAt (fun x : V ↦ x - z₀) (ContinuousLinearMap.id ℝ V) y :=
      (hasFDerivAt_id y).sub_const z₀
    have hsq : HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - z₀)) (y - z₀) := by
      have h := (hasFDerivAt_id (y - z₀)).inner ℝ (hasFDerivAt_id (y - z₀))
      convert h using 1
      · funext t; exact (real_inner_self_eq_norm_sq t).symm
      · ext w
        simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq]
        rw [real_inner_comm (y - z₀) w]; ring
    have hcomp : HasFDerivAt ((fun x : V ↦ ‖x‖ ^ 2) ∘ fun x : V ↦ x - z₀)
        (((2 : ℝ) • innerSL ℝ (y - z₀)).comp (ContinuousLinearMap.id ℝ V)) y :=
      hsq.comp y hsub
    simpa [Function.comp_def] using hcomp.fderiv
  rw [h1]
  let L : V →L[ℝ] (V →L[ℝ] ℝ) := (2 : ℝ) • innerSL ℝ
  have h2 : HasFDerivAt (fun y : V ↦ (2 : ℝ) • innerSL ℝ (y - z₀)) L z := by
    have heq : (fun y : V ↦ (2 : ℝ) • innerSL ℝ (y - z₀)) = fun y ↦ L y - L z₀ := by
      funext y; simp [L, map_sub, smul_sub]
    rw [heq]
    exact L.hasFDerivAt.sub_const (L z₀)
  rw [h2.fderiv]
  change (2 : ℝ) * ⟪v, v⟫_ℝ = 2 * ‖v‖ ^ 2
  rw [real_inner_self_eq_norm_sq]

/-- Matrix `M * Mᵀ` is positive semidefinite for every real square matrix `M`. -/
private lemma posSemidef_mul_transpose_self {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) : (M * Mᵀ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp [Matrix.mul_apply, mul_comm]
  · have heq : star x ⬝ᵥ (M * Mᵀ) *ᵥ x = ∑ k : ι, (∑ i : ι, x i * M i k) ^ 2 := by
      calc star x ⬝ᵥ (M * Mᵀ) *ᵥ x
          = ∑ i : ι, x i * ∑ j : ι, (∑ k : ι, M i k * M j k) * x j := by
              simp [dotProduct, Matrix.mulVec, Matrix.mul_apply]
        _ = ∑ i : ι, ∑ j : ι, ∑ k : ι, x i * M i k * (x j * M j k) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, x i * M i k * (x j * M j k) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : ι, ∑ i : ι, ∑ j : ι, x i * M i k * (x j * M j k) := Finset.sum_comm
        _ = ∑ k : ι, (∑ i : ι, x i * M i k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [heq]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- On the upper contact set of a `C²` function `u` on `EuclideanSpace ℝ (Fin (2 * n))`, if
`b_τ` is a real basis whose coordinate determinant satisfies `|b_std.det b_τ * R_val| = 1` and
whose summed negated directional second derivatives satisfy `∑ k, -D²u(z)(b_τ k, b_τ k) ≤ 2 * n`,
then `|(hessianOperator u z).det| ≤ R_val ^ 2`. -/
private lemma abs_det_hessianOperator_le_of_basis {n : ℕ} (hn0 : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {z : EuclideanSpace ℝ (Fin (2 * n))} (hz : z ∈ PDE.upperContactSet u Ω)
    (b_τ : Fin (2 * n) → EuclideanSpace ℝ (Fin (2 * n))) {R_val : ℝ}
    (hdet : |(EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis.det b_τ * R_val| = 1)
    (htr : ∑ k : Fin (2 * n), -fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k) ≤ (2 * n : ℝ)) :
    |(hessianOperator u z).det| ≤ R_val ^ 2 := by
  let b_std := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis
  let M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := fun i j ↦ b_τ j i
  have hM_det : M.det = b_std.det b_τ := by
    rw [Module.Basis.det_apply]
    rfl
  let A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := M * Mᵀ
  have hA_psd : A.PosSemidef := posSemidef_mul_transpose_self M
  have hA_det : A.det = M.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  have hsum_eq : -∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
      A i j * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      ∑ k : Fin (2 * n), -fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k) := by
    have hexpand (k : Fin (2 * n)) :
        fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k) =
          ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
            (b_τ k i * b_τ k j) *
              fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) := by
      have hrep : b_τ k = ∑ i : Fin (2 * n), b_τ k i • EuclideanSpace.single i (1 : ℝ) := by
        have h := (b_std.sum_repr (b_τ k)).symm
        simpa [b_std, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using h
      calc fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k)
          = fderiv ℝ (fderiv ℝ u) z
              (∑ i : Fin (2 * n), b_τ k i • EuclideanSpace.single i (1 : ℝ))
              (∑ j : Fin (2 * n), b_τ k j • EuclideanSpace.single j (1 : ℝ)) := by rw [← hrep]
        _ = ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
              (b_τ k i * b_τ k j) *
                fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) := by
            simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hpos : ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        A i j * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ k : Fin (2 * n), fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k) := by
      calc ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
              A i j * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)
          = ∑ i : Fin (2 * n), ∑ j : Fin (2 * n), ∑ k : Fin (2 * n),
              (b_τ k i * b_τ k j) * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show A i j = ∑ k : Fin (2 * n), b_τ k i * b_τ k j from
                Matrix.mul_apply, Finset.sum_mul]
        _ = ∑ i : Fin (2 * n), ∑ k : Fin (2 * n), ∑ j : Fin (2 * n),
              (b_τ k i * b_τ k j) * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : Fin (2 * n), ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
              (b_τ k i * b_τ k j) * fderiv ℝ (fderiv ℝ u) z (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) := Finset.sum_comm
        _ = ∑ k : Fin (2 * n), fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k) :=
              Finset.sum_congr rfl fun k _ ↦ (hexpand k).symm
    rw [hpos, ← Finset.sum_neg_distrib]
  have hmul := PDE.abs_det_hessianOperator_mul_det_le_of_mem_upperContactSet hΩ hu hz hA_psd
  rw [hA_det, hM_det, hsum_eq, Fintype.card_fin] at hmul
  have hnn_sum : 0 ≤ ∑ k : Fin (2 * n), -fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k) :=
    Finset.sum_nonneg fun k _ ↦
      neg_nonneg.mpr (PDE.fderiv_fderiv_self_nonpos_of_mem_upperContactSet hΩ hu hz (b_τ k))
  have hcard_pos : (0 : ℝ) < (2 * n : ℕ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have hle1 : |(hessianOperator u z).det| * (b_std.det b_τ) ^ 2 ≤ 1 := by
    refine hmul.trans ?_
    have hdiv : (∑ k : Fin (2 * n), -fderiv ℝ (fderiv ℝ u) z (b_τ k) (b_τ k)) /
        ((2 * n : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hcard_pos]; push_cast; exact htr
    exact (pow_le_pow_left₀ (div_nonneg hnn_sum hcard_pos.le) hdiv _).trans (by rw [one_pow])
  have hsq1 : (b_std.det b_τ) ^ 2 * R_val ^ 2 = 1 := by
    rw [← mul_pow, ← sq_abs, hdet, one_pow]
  calc |(hessianOperator u z).det|
      = |(hessianOperator u z).det| * ((b_std.det b_τ) ^ 2 * R_val ^ 2) := by rw [hsq1, mul_one]
    _ = (|(hessianOperator u z).det| * (b_std.det b_τ) ^ 2) * R_val ^ 2 := by ring
    _ ≤ 1 * R_val ^ 2 := mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
    _ = R_val ^ 2 := one_mul _

/-- In any holomorphic chart around `p`, a Kähler form `τ` admits at every target point `z` a
`ℂ`-basis `v : Fin n → E` whose `(v_j, I • v_j)` pairing is a `τ`-Darboux frame at `z`:
`τ.inChartAt p z ![v j, I • v j] = 1` and `|(τ.volumeForm n).inChartAt p z (pair v)| = 1`. -/
private lemma exists_darboux_inChartAt {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) p).target) :
    ∃ v : Fin n → E,
      (∀ j : Fin n, RoughForm.inChartAt τ.1 p z ![v j, Complex.I • v j] = 1) ∧
      |RoughForm.inChartAt (τ.volumeForm n).1 p z
        (fun k : Fin (2 * n) ↦
          match (finProdFinEquiv (m := 2) (n := n)).symm k with
          | (0, j) => v j
          | (1, j) => Complex.I • v j)| = 1 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hnR : Module.finrank ℝ E = 2 * n :=
    (_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)
  set x := (extChartAt 𝓘(ℂ, E) p).symm z
  have hx_src : x ∈ (extChartAt 𝓘(ℂ, E) p).source := (extChartAt 𝓘(ℂ, E) p).map_target hz
  have hx_inv : extChartAt 𝓘(ℂ, E) p x = z := (extChartAt 𝓘(ℂ, E) p).right_inv hz
  let _ : Bundle.RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hτ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : InnerProductSpace ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangentInnerProductSpace hτ x
  let _ : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := kahlerTangent_finiteDimensional hτ x
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    AlmostComplexStructure.complexInnerProductSpace_isScalarTower _ _
  have hfinC : Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) = n := by
    have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) =
        2 * Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) x) := by
      simpa [Complex.finrank_real_complex] using
        (Module.finrank_mul_finrank ℝ ℂ (TangentSpace 𝓘(ℝ, E) x)).symm
    have h2' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := hnR
    omega
  let bC : OrthonormalBasis (Fin n) ℂ (TangentSpace 𝓘(ℝ, E) x) :=
    (stdOrthonormalBasis ℂ (TangentSpace 𝓘(ℝ, E) x)).reindex (finCongr hfinC)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let D : TangentSpace 𝓘(ℝ, E) x →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x
  let Dinv : E →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (range 𝓘(ℝ, E)) z
  have hDinvD (w : TangentSpace 𝓘(ℝ, E) x) : Dinv (D w) = w := by
    have hcomp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω)) (x := p)).mdifferentiableOn
        (by simp) z hz).mdifferentiableAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds hz)
    have hx_chart : x ∈ (chartAt E p).source := by rwa [← extChartAt_source (I := 𝓘(ℝ, E))]
    have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p) x :=
      ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω)) (x := p)).mdifferentiableOn
        (by simp) x hx_chart).mdifferentiableAt ((chartAt E p).open_source.mem_nhds hx_chart)
    have hx_invR : extChartAt 𝓘(ℝ, E) p x = z := hx_inv
    have hcomp' : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
        (extChartAt 𝓘(ℝ, E) p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z) := by
      rw [hx_invR]; exact hcomp.hasMFDerivAt
    have hchain_has := hcomp'.comp x hf.hasMFDerivAt
    have hid : ((extChartAt 𝓘(ℝ, E) p).symm ∘ extChartAt 𝓘(ℝ, E) p) =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds hx_src] with y hy
      exact (extChartAt 𝓘(ℝ, E) p).left_inv hy
    have hid_has : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
        ((extChartAt 𝓘(ℝ, E) p).symm ∘ extChartAt 𝓘(ℝ, E) p) x
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) :=
      (hasMFDerivAt_id (I := 𝓘(ℝ, E)) x).congr_of_eventuallyEq hid
    have hchain : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z).comp D =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      hchain_has.mfderiv.symm.trans hid_has.mfderiv
    have hDinv_eq : Dinv = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm z := by
      dsimp only [Dinv]
      rw [show range 𝓘(ℝ, E) = univ by simp, mfderivWithin_univ]
    rw [hDinv_eq]
    exact congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L w) hchain
  have hDinv_I (u : E) : Dinv (Complex.I • u) = J x (Dinv u) :=
    ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x (Dinv u)).trans
      (mfderivWithin_extChartAt_symm_smul (x := p) ℝ (𝕜' := ℂ) hz Complex.I u).symm).symm
  let v : Fin n → E := fun j ↦ D (bC j)
  have hDinv_v (j : Fin n) : Dinv (v j) = bC j := hDinvD (bC j)
  have hDinv_Iv (j : Fin n) : Dinv (Complex.I • v j) = J x (bC j) := by
    rw [hDinv_I, hDinv_v]
  refine ⟨v, fun j ↦ ?_, ?_⟩
  · rw [RoughForm.inChartAt_apply]
    have hp : (fun k : Fin 2 ↦ Dinv ((![v j, Complex.I • v j] : Fin 2 → E) k)) =
        ![bC j, J x (bC j)] := by
      ext k; fin_cases k
      · exact hDinv_v j
      · exact hDinv_Iv j
    change τ.1 x (fun k : Fin 2 ↦ Dinv ((![v j, Complex.I • v j] : Fin 2 → E) k)) = 1
    rw [hp, ← SmoothBundleForm.eval₂_apply,
      ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ,
      ← kahlerTangentInnerProductSpace_re_inner hτ x, inner_self_eq_norm_sq_to_K,
      bC.orthonormal.1 j]
    norm_num
  · let vPair : Fin n × Fin 2 → TangentSpace 𝓘(ℝ, E) x := fun q ↦
      match q.2 with
      | 0 => bC q.1
      | 1 => J x (bC q.1)
    have hinner_00 (i j : Fin n) :
        hτ.toContMDiffRiemannianMetric.inner x (bC i) (bC j) = if i = j then 1 else 0 := by
      rw [← kahlerTangentInnerProductSpace_re_inner hτ x]
      by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
      · rw [ite_eq_right h, bC.orthonormal.2 h]; simp
    have hinner_01 (i j : Fin n) :
        hτ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) = 0 := by
      rw [← kahlerTangentInnerProductSpace_re_inner hτ x,
        ← kahlerTangentInnerProductSpace_I_smul hτ x, inner_smul_right]
      by_cases h : i = j
      · subst h; rw [inner_self_eq_norm_sq_to_K, bC.orthonormal.1 i]; norm_num
      · rw [bC.orthonormal.2 h]; simp
    have hinner_11 (i j : Fin n) :
        hτ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (J x (bC j)) =
          if i = j then 1 else 0 := by
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ,
        SmoothTwoForm.invariant_iff.mp hτ.invariant x (bC i) _,
        ← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ, hinner_00]
    have horthPair : Orthonormal ℝ vPair := by
      rw [orthonormal_iff_ite]; rintro ⟨i, a⟩ ⟨j, b⟩
      fin_cases a <;> fin_cases b
      · simp only [Fin.mk_zero, Fin.isValue, vPair, Prod.mk.injEq, and_true]
        exact hinner_00 i j
      · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
          Fin.zero_ne_one, and_false, ↓reduceIte]
        exact hinner_01 i j
      · simp only [Fin.mk_zero, Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq,
          Fin.zero_ne_one.symm, and_false, ↓reduceIte]
        change hτ.toContMDiffRiemannianMetric.inner x (J x (bC i)) (bC j) = 0
        rw [← kahlerTangentInnerProductSpace_re_inner hτ x,
          ← kahlerTangentInnerProductSpace_I_smul hτ x, ← inner_conj_symm, Complex.conj_re,
          inner_smul_right]
        by_cases h : j = i
        · subst h; rw [inner_self_eq_norm_sq_to_K, bC.orthonormal.1 j]; norm_num
        · rw [bC.orthonormal.2 h]; simp
      · simp only [Fin.mk_one, Fin.isValue, vPair, Prod.mk.injEq, and_true]
        exact hinner_11 i j
    have hcard : Fintype.card (Fin n × Fin 2) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) := by
      simp [hnR, mul_comm]
    let bPair : Module.Basis (Fin n × Fin 2) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      Module.Basis.mk horthPair.linearIndependent
        (Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card horthPair.linearIndependent).trans hcard)).ge
    have hDarboux : (hτ.isNondegenerate.symplecticFormAt x).IsDarbouxBasis bPair := by
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, bPair,
          Module.Basis.coe_mk, vPair]
        have h4 : τ.eval₂ x (bC i) (bC j) =
            -hτ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) := by
          rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ, J.apply_apply,
            SmoothBundleForm.eval₂_neg_right, neg_neg]
        rw [h4, hinner_01, neg_zero]
      · simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, bPair,
          Module.Basis.coe_mk, vPair]
        rw [SmoothTwoForm.invariant_iff.mp hτ.invariant x (bC i) (bC j)]
        have h4 : τ.eval₂ x (bC i) (bC j) =
            -hτ.toContMDiffRiemannianMetric.inner x (bC i) (J x (bC j)) := by
          rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ, J.apply_apply,
            SmoothBundleForm.eval₂_neg_right, neg_neg]
        rw [h4, hinner_01, neg_zero]
      · simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, bPair,
          Module.Basis.coe_mk, vPair]
        rw [← SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner hτ]
        exact hinner_00 i j
    let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
      finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
    have hvol1 : (τ.volumeForm n).1 x (bPair.reindex eIdx) = 1 :=
      hτ.isNondegenerate.volumeForm_apply_reindex hDarboux
    let e2 : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
    let σ_perm : Equiv.Perm (Fin (2 * n)) :=
      e2.symm.trans ((Equiv.prodComm (Fin 2) (Fin n)).trans eIdx)
    have harg : (fun k : Fin (2 * n) ↦
        Dinv (match e2.symm k with | (0, j) => v j | (1, j) => Complex.I • v j)) =
        (bPair.reindex eIdx) ∘ σ_perm := by
      funext k
      rcases hk : e2.symm k with ⟨a, j⟩
      have hσk : σ_perm k = eIdx (j, a) := by simp [σ_perm, hk]
      rw [Function.comp_apply, hσk, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      fin_cases a
      · simpa [bPair, vPair] using hDinv_v j
      · simpa [bPair, vPair] using hDinv_Iv j
    rw [RoughForm.inChartAt_apply]
    change |(τ.volumeForm n).1 x (fun k : Fin (2 * n) ↦
      Dinv (match e2.symm k with | (0, j) => v j | (1, j) => Complex.I • v j))| = 1
    rw [harg]
    change |((τ.volumeForm n).1 x).toAlternatingMap ((bPair.reindex eIdx) ∘ σ_perm)| = 1
    rw [AlternatingMap.map_perm, Units.smul_def, zsmul_eq_mul, abs_mul]
    change |(Equiv.Perm.sign σ_perm : ℝ)| * |(τ.volumeForm n).1 x (bPair.reindex eIdx)| = 1
    rw [hvol1, abs_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ_perm) with h | h <;> simp [h]

/-! ### Part 2: Local ABP contact-set measure lower bound on a Euclidean ball -/

/-- Local Błocki ABP lemma on a Euclidean ball `Ω = ball z₀ r₀`: if `u(z) = -g(z) - ε ‖z - z₀‖²`
where `g` attains its minimum on `closure Ω` at `z₀` and `|det(hessianOperator u z)| ≤ C_det` on
`upperContactSet u Ω`, then the truncated contact set `Γ' ⊆ Ω` has measure bounded below by
`μ (ball 0 (ε * r₀ / 2)) / C_det` and satisfies `-g z ≥ -g z₀ - ε * r₀² / 2` on `Γ'`. -/
private lemma exists_contact_subset_measure_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {z₀ : V} {r₀ ε C_det : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε)
    {g : V → ℝ} (hg_cont : ContinuousOn g (closedBall z₀ r₀))
    (hg_c2 : ContDiffOn ℝ 2 g (ball z₀ r₀))
    (hg_min : ∀ z ∈ closedBall z₀ r₀, g z₀ ≤ g z)
    (hdet : ∀ z ∈ PDE.upperContactSet (fun y ↦ -g y - ε * ‖y - z₀‖ ^ 2) (ball z₀ r₀),
      |(hessianOperator (fun y ↦ -g y - ε * ‖y - z₀‖ ^ 2) z).det| ≤ C_det) :
    ∃ Γ' : Set V, MeasurableSet Γ' ∧ Γ' ⊆ ball z₀ r₀ ∧
      μ (ball (0 : V) (ε * r₀ / 2)) ≤ ENNReal.ofReal C_det * μ Γ' ∧
      ∀ z ∈ Γ', -g z₀ - ε * r₀ ^ 2 / 2 ≤ -g z := by
  let Ω : Set V := ball z₀ r₀
  let u : V → ℝ := fun y ↦ -g y - ε * ‖y - z₀‖ ^ 2
  have hΩ_open : IsOpen Ω := isOpen_ball
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_ball
  have hcl_sub : closure Ω ⊆ closedBall z₀ r₀ := closure_ball_subset_closedBall
  have hu_cont : ContinuousOn u (closure Ω) :=
    ((hg_cont.mono hcl_sub).neg).sub
      (continuousOn_const.mul ((continuous_id.sub continuous_const).norm.pow 2).continuousOn)
  have hsq_c2 : ContDiff ℝ 2 (fun y : V ↦ ‖y - z₀‖ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
  have hu_c2 : ContDiffOn ℝ 2 u Ω :=
    hg_c2.neg.sub (contDiffOn_const.mul hsq_c2.contDiffOn)
  have hu_diff : DifferentiableOn ℝ u Ω := hu_c2.differentiableOn two_ne_zero
  have hm_fr : ∀ z ∈ frontier Ω, u z ≤ -g z₀ - ε * r₀ ^ 2 := by
    intro z hz
    have hmem_cb : z ∈ closedBall z₀ r₀ := hcl_sub hz.1
    have hdist : ‖z - z₀‖ = r₀ := by
      have h1 : z ∈ sphere z₀ r₀ := frontier_ball_subset_sphere hz
      simpa [mem_sphere, dist_eq_norm] using h1
    have hmin := hg_min z hmem_cb
    dsimp only [u]; rw [hdist]; linarith
  have hdiam_le : Metric.diam Ω ≤ 2 * r₀ := Metric.diam_ball hr₀.le
  have hdiam_pos : 0 < Metric.diam Ω := by
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hnv : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    let z₁ : V := z₀ + (r₀ / 2 / ‖v₀‖) • v₀
    have hz₁_dist : dist z₁ z₀ = r₀ / 2 := by
      rw [dist_eq_norm, show z₁ - z₀ = (r₀ / 2 / ‖v₀‖) • v₀ by simp [z₁], norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnv.ne']
    have hz₁_mem : z₁ ∈ Ω := by rw [mem_ball, hz₁_dist]; linarith
    calc (0 : ℝ) < r₀ / 2 := by positivity
      _ = dist z₁ z₀ := hz₁_dist.symm
      _ ≤ Metric.diam Ω := Metric.dist_le_diam_of_mem hΩ_bdd hz₁_mem (mem_ball_self hr₀)
  have hball_sub : ball (0 : V) (ε * r₀ / 2) ⊆
      ball (0 : V) ((u z₀ - (-g z₀ - ε * r₀ ^ 2)) / Metric.diam Ω) := by
    have huz0 : u z₀ = -g z₀ := by simp [u]
    rw [huz0, show -g z₀ - (-g z₀ - ε * r₀ ^ 2) = ε * r₀ ^ 2 by ring]
    refine ball_subset_ball ?_
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdiam_pos]
    nlinarith [mul_pos hε hr₀]
  let Γ' : Set V := PDE.upperContactSet u Ω ∩ (∇ u) ⁻¹' ball (0 : V) (ε * r₀ / 2)
  have hgrad_cont : ContinuousOn (∇ u) Ω := fun z hz ↦
    ((hu_c2.contDiffAt (hΩ_open.mem_nhds hz)).gradient_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hΓ'_meas : MeasurableSet Γ' := by
    have huc := PDE.measurableSet_upperContactSet hΩ_open (hu_c2.of_le (by norm_num))
    have hpre : MeasurableSet (Ω ∩ (∇ u) ⁻¹' ball (0 : V) (ε * r₀ / 2)) :=
      (hgrad_cont.isOpen_inter_preimage hΩ_open isOpen_ball).measurableSet
    have heq : Γ' = PDE.upperContactSet u Ω ∩ (Ω ∩ (∇ u) ⁻¹' ball (0 : V) (ε * r₀ / 2)) := by
      ext y; simp only [Γ', mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, PDE.upperContactSet_subset h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
    rw [heq]; exact huc.inter hpre
  refine ⟨Γ', hΓ'_meas, inter_subset_left.trans PDE.upperContactSet_subset, ?_, fun z hz ↦ ?_⟩
  · have himg : ball (0 : V) (ε * r₀ / 2) ⊆ ∇ u '' Γ' := by
      intro p hp
      have hp' := PDE.ball_subset_image_gradient_upperContactSet hΩ_bdd hΩ_open hu_cont hu_diff
        hm_fr (mem_ball_self hr₀) (hball_sub hp)
      rcases hp' with ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy, hp⟩, rfl⟩
    calc μ (ball (0 : V) (ε * r₀ / 2))
        ≤ μ (∇ u '' Γ') := measure_mono himg
      _ ≤ ∫⁻ z in Γ', ENNReal.ofReal |(hessianOperator u z).det| ∂μ :=
          addHaar_image_le_lintegral_abs_det_fderiv μ hΓ'_meas fun z hz ↦
            (hu_c2.contDiffAt (hΩ_open.mem_nhds
              (PDE.upperContactSet_subset hz.1))).hasFDerivAt_gradient.hasFDerivWithinAt
      _ ≤ ∫⁻ _ in Γ', ENNReal.ofReal C_det ∂μ :=
          setLIntegral_mono' hΓ'_meas fun z hz ↦ ENNReal.ofReal_le_ofReal (hdet z hz.1)
      _ = ENNReal.ofReal C_det * μ Γ' := setLIntegral_const _ _
  · have hsupp := ((PDE.mem_upperContactSet_iff_gradient hΩ_open hu_diff).mp hz.1).2 z₀
      (mem_ball_self hr₀)
    have hgrad_lt : ‖∇ u z‖ < ε * r₀ / 2 := mem_ball_zero_iff.mp hz.2
    have hdist_lt : ‖z₀ - z‖ < r₀ := by
      rw [norm_sub_rev]; simpa [Ω, mem_ball, dist_eq_norm] using PDE.upperContactSet_subset hz.1
    have hcs : ⟪∇ u z, z₀ - z⟫_ℝ ≤ ε * r₀ ^ 2 / 2 :=
      (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (∇ u z), norm_nonneg (z₀ - z)])
    have huz0 : u z₀ = -g z₀ := by simp [u]
    have huz_le : u z ≤ -g z := by
      dsimp only [u]; linarith [mul_nonneg hε.le (sq_nonneg ‖z - z₀‖)]
    linarith

end ComplexEuclideanABP

/-! ### Part 3: Global Błocki ABP $C^0$ estimate on compact connected Kähler manifolds -/

namespace SmoothTwoForm.IsKahler

/-- **Błocki's Aleksandrov–Bakelman–Pucci $C^0$ estimate for smooth Kähler potentials**:
on a compact connected Kähler manifold `(M, σ)` of positive complex dimension `n`, for every upper
bound `B` on the Monge–Ampère ratio `maRatio`, there exists a uniform constant `C ≥ 0` such that
every smooth Kähler potential `φ ∈ σ.kahlerPotentials` normalized by `sSup (Set.range φ) = 0` and
satisfying `maRatio (σ.perturbedForm φ) ≤ B` everywhere obeys `-C ≤ φ x ≤ 0` for all `x : M`. -/
theorem exists_c0_bound_of_maRatio_le
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ σ.kahlerPotentials, sSup (Set.range φ) = 0 →
        (∀ x, hσ.maRatio (σ.perturbedForm φ) hn x ≤ B) →
        ∀ x, -C ≤ φ x ∧ φ x ≤ 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    ⟨hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContinuousRiemannianBundle
      hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let V := EuclideanSpace ℝ (Fin (2 * n))
  have _ : Nontrivial V := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : V ↦ v ⟨0, by omega⟩) h
    simp at h0
  let eR : E ≃L[ℝ] V := equivEuclideanReal hn
  let μE : Measure E := (Module.finBasis ℝ E).addHaar
  let μV : Measure V := Measure.map eR μE
  have _ : μV.IsAddHaarMeasure := eR.isAddHaarMeasure_map μE
  let b_std := (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).toBasis
  -- Step 1: Uniform L¹ bound from `KolodziejIntegrability`.
  obtain ⟨L, hL_nn, hL_bound⟩ :=
    hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup (Q := 1) le_rfl
  -- Step 2: Finite holomorphic chart cover with Euclidean balls inside chart targets.
  have hrad : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      closedBall (eR (extChartAt 𝓘(ℂ, E) p p)) (2 * r) ⊆
        eR '' (extChartAt 𝓘(ℂ, E) p).target := fun p ↦ by
    have hopen : IsOpen (eR '' (extChartAt 𝓘(ℂ, E) p).target) :=
      eR.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target (I := 𝓘(ℂ, E)) p)
    have hmem : eR (extChartAt 𝓘(ℂ, E) p p) ∈ eR '' (extChartAt 𝓘(ℂ, E) p).target :=
      ⟨extChartAt 𝓘(ℂ, E) p p, mem_extChartAt_target p, rfl⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hopen _ hmem
    refine ⟨δ / 3, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hsub
  let r₀ : M → ℝ := fun p ↦ (hrad p).choose
  have hr₀_pos : ∀ p, 0 < r₀ p := fun p ↦ (hrad p).choose_spec.1
  have hr₀_sub : ∀ p, closedBall (eR (extChartAt 𝓘(ℂ, E) p p)) (2 * r₀ p) ⊆
      eR '' (extChartAt 𝓘(ℂ, E) p).target := fun p ↦ (hrad p).choose_spec.2
  let V₀ : M → Set M := fun p ↦
    (extChartAt 𝓘(ℂ, E) p).source ∩
      (eR ∘ extChartAt 𝓘(ℂ, E) p) ⁻¹' ball (eR (extChartAt 𝓘(ℂ, E) p p)) (r₀ p)
  have hV₀_open : ∀ p, IsOpen (V₀ p) := fun p ↦
    (eR.continuous.comp_continuousOn
      (continuousOn_extChartAt (I := 𝓘(ℂ, E)) (x := p))).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := 𝓘(ℂ, E)) p)
      (isOpen_ball : IsOpen (ball (eR (extChartAt 𝓘(ℂ, E) p p)) (r₀ p)))
  have hV₀_mem : ∀ p, p ∈ V₀ p := fun p ↦
    ⟨mem_extChartAt_source p,
      by simpa [Function.comp_apply] using
        mem_ball_self (x := eR (extChartAt 𝓘(ℂ, E) p p)) (hr₀_pos p)⟩
  obtain ⟨t, -, ht_cover⟩ := isCompact_univ.elim_nhds_subcover V₀
    (fun p _ ↦ (hV₀_open p).mem_nhds (hV₀_mem p))
  let m := t.card
  let eFin : Fin m ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let p : Fin m → M := fun i ↦ (eFin i).1
  let r : Fin m → ℝ := fun i ↦ r₀ (p i)
  let V_cov : Fin m → Set M := fun i ↦ V₀ (p i)
  have hcover : ∀ x : M, ∃ i : Fin m, x ∈ V_cov i := fun x ↦ by
    obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.mp (ht_cover (mem_univ x))
    exact ⟨eFin.symm ⟨q, hqt⟩, by simpa [V_cov, p] using hxq⟩
  -- Step 3: Per-chart uniform positivity/volume/density bounds on the compact ball `K_i`.
  let K : Fin m → Set V := fun i ↦ closedBall (eR (extChartAt 𝓘(ℂ, E) (p i) (p i))) (2 * r i)
  have hK_tgt : ∀ i, ∀ z ∈ K i, eR.symm z ∈ (extChartAt 𝓘(ℂ, E) (p i)).target := by
    intro i z hz
    rcases hr₀_sub (p i) hz with ⟨y, hy, rfl⟩
    simpa using hy
  have hchart_data : ∀ i : Fin m, ∃ (ε_i C_σ c_d : ℝ), 0 < ε_i ∧ 0 < C_σ ∧ 0 < c_d ∧
      (∀ z ∈ K i, ∀ v : V, 2 * ε_i * ‖v‖ ^ 2 ≤
        RoughForm.inChartAt σ.1 (p i) (eR.symm z) ![eR.symm v, Complex.I • eR.symm v]) ∧
      (∀ z ∈ K i, |RoughForm.inChartAt (σ.volumeForm n).1 (p i) (eR.symm z)
        (fun k ↦ eR.symm (b_std k))| ≤ C_σ) ∧
      (∀ z ∈ K i, c_d ≤
        chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm z))) := by
    intro i
    have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
      rw [show (∞ : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) by simp]; infer_instance
    have hK_compact : IsCompact (K i) := isCompact_closedBall _ _
    have hK_sub_tgt : eR.symm '' K i ⊆ (extChartAt 𝓘(ℝ, E) (p i)).target := by
      rintro _ ⟨z, hz, rfl⟩; exact hK_tgt i z hz
    have hopenR : IsOpen (extChartAt 𝓘(ℝ, E) (p i)).target := isOpen_extChartAt_target (p i)
    -- (a) Uniform ellipticity `ε_i > 0` of `σ` on `K i × sphere 0 1`.
    have hσ_cont : ContinuousOn (RoughForm.inChartAt σ.1 (p i)) (eR.symm '' K i) := by
      have hsm := σ.isSmoothForm.contDiffOn_inChartAt_interior_target (p i)
      rw [hopenR.interior_eq] at hsm
      exact hsm.continuousOn.mono hK_sub_tgt
    let f_ell : V × V → ℝ := fun q ↦
      RoughForm.inChartAt σ.1 (p i) (eR.symm q.1) ![eR.symm q.2, Complex.I • eR.symm q.2]
    have hf_ell_cont : ContinuousOn f_ell (K i ×ˢ sphere (0 : V) 1) := by
      have h1 : ContinuousOn (fun q : V × V ↦ RoughForm.inChartAt σ.1 (p i) (eR.symm q.1))
          (K i ×ˢ sphere (0 : V) 1) :=
        hσ_cont.comp (eR.symm.continuous.comp continuous_fst).continuousOn
          fun q hq ↦ ⟨q.1, hq.1, rfl⟩
      have h2 : Continuous (fun q : V × V ↦
          (![eR.symm q.2, Complex.I • eR.symm q.2] : Fin 2 → E)) := by
        refine continuous_pi fun k ↦ ?_
        fin_cases k
        · exact eR.symm.continuous.comp continuous_snd
        · exact continuous_const.smul (eR.symm.continuous.comp continuous_snd)
      exact continuous_eval.comp_continuousOn (h1.prodMk h2.continuousOn)
    have hne_prod : (K i ×ˢ sphere (0 : V) 1).Nonempty :=
      ⟨(eR (extChartAt 𝓘(ℂ, E) (p i) (p i)), EuclideanSpace.single ⟨0, by omega⟩ 1),
        mem_closedBall_self (by have := hr₀_pos (p i); positivity),
        by rw [mem_sphere_zero_iff_norm, PiLp.norm_single]; norm_num⟩
    obtain ⟨q₀, hq₀, hq₀_min⟩ :=
      (hK_compact.prod (isCompact_sphere (0 : V) 1)).exists_isMinOn hne_prod hf_ell_cont
    have hq₀_pos : 0 < f_ell q₀ := by
      have hzt : eR.symm q₀.1 ∈ (extChartAt 𝓘(ℂ, E) (p i)).target := hK_tgt i q₀.1 hq₀.1
      have hv0 : eR.symm q₀.2 ≠ 0 := by
        intro h0
        have hq2 : q₀.2 = 0 := by simpa using congrArg eR h0
        have h1 : ‖q₀.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq₀.2
        rw [hq2, norm_zero] at h1; norm_num at h1
      dsimp only [f_ell]; rw [RoughForm.inChartAt_apply]
      let w := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
        (range 𝓘(ℝ, E)) (eR.symm q₀.1) (eR.symm q₀.2)
      have hw0 : w ≠ 0 := by
        intro hw
        have hx_src := (extChartAt 𝓘(ℝ, E) (p i)).map_target hzt
        have hx_chart : (extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm q₀.1) ∈ (chartAt E (p i)).source :=
          by rwa [← extChartAt_source (I := 𝓘(ℝ, E))]
        have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i))
            ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm q₀.1)) :=
          ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω)) (x := p i)).mdifferentiableOn
            (by simp) _ hx_chart).mdifferentiableAt ((chartAt E (p i)).open_source.mem_nhds
              hx_chart)
        have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
            (eR.symm q₀.1) :=
          ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω))
            (x := p i)).mdifferentiableOn (by simp) _ hzt).mdifferentiableAt
            (hopenR.mem_nhds hzt)
        have hid : (extChartAt 𝓘(ℝ, E) (p i) ∘ (extChartAt 𝓘(ℝ, E) (p i)).symm) =ᶠ[𝓝 (eR.symm q₀.1)]
            id := by
          filter_upwards [hopenR.mem_nhds hzt] with y hy
          exact (extChartAt 𝓘(ℝ, E) (p i)).right_inv hy
        have hcomp_has := hmd1.hasMFDerivAt.comp (eR.symm q₀.1) hmd2.hasMFDerivAt
        have hid_has : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E)
            (extChartAt 𝓘(ℝ, E) (p i) ∘ (extChartAt 𝓘(ℝ, E) (p i)).symm) (eR.symm q₀.1)
            (ContinuousLinearMap.id ℝ E) :=
          (hasMFDerivAt_id (I := 𝓘(ℝ, E)) (eR.symm q₀.1)).congr_of_eventuallyEq hid
        have hcomp := hcomp_has.mfderiv.symm.trans hid_has.mfderiv
        have heq := congrArg (fun L ↦ L (eR.symm q₀.2)) hcomp
        change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i))
            ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm q₀.1))
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm q₀.1)
              (eR.symm q₀.2)) = eR.symm q₀.2 at heq
        have hw' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm q₀.1)
            (eR.symm q₀.2) = 0 := by
          have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm (range 𝓘(ℝ, E))
              (eR.symm q₀.1) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
                (eR.symm q₀.1) := by
            rw [show range 𝓘(ℝ, E) = univ by simp, mfderivWithin_univ]
          rw [← hmf]; exact hw
        rw [hw', map_zero] at heq
        exact hv0 heq.symm
      have hpair : (fun k : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (p i)).symm
          (range 𝓘(ℝ, E)) (eR.symm q₀.1)
          ((![eR.symm q₀.2, Complex.I • eR.symm q₀.2] : Fin 2 → E) k)) =
          ![w, SmoothAlmostComplexStructure.ofComplexManifold E M
            ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm q₀.1)) w] := by
        ext k; fin_cases k
        · rfl
        · exact ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ _).trans
            (mfderivWithin_extChartAt_symm_smul (x := p i) ℝ (𝕜' := ℂ) hzt Complex.I
              (eR.symm q₀.2)).symm).symm
      rw [hpair, ← SmoothBundleForm.eval₂_apply]
      exact SmoothTwoForm.tames_iff.mp hσ.tames _ w hw0
    -- (b) Upper bound `C_σ > 0` on `|(σ.volumeForm n).inChartAt p_i (eR.symm z) ...|`.
    have hvol_cont : ContinuousOn (fun z : V ↦
        RoughForm.inChartAt (σ.volumeForm n).1 (p i) (eR.symm z) (fun k ↦ eR.symm (b_std k)))
        (K i) := by
      have hsm := (σ.volumeForm n).isSmoothForm.contDiffOn_inChartAt_interior_target (p i)
      rw [hopenR.interior_eq] at hsm
      have hc1 : ContinuousOn (fun z : V ↦ RoughForm.inChartAt (σ.volumeForm n).1 (p i) (eR.symm z))
          (K i) := (hsm.continuousOn.mono hK_sub_tgt).comp eR.symm.continuous.continuousOn
            fun z hz ↦ ⟨z, hz, rfl⟩
      exact continuous_eval.comp_continuousOn (hc1.prodMk continuousOn_const)
    obtain ⟨C₀, hC₀⟩ := hK_compact.exists_bound_of_continuousOn hvol_cont
    -- (c) Lower bound `c_d > 0` on `chartVolumeDensity p_i ((extChartAt p_i).symm (eR.symm z))`.
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    have hdens_cont : ContinuousOn
        (fun z : V ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)
          ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm z))) (K i) := by
      have hcd : ContinuousOn (chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)) (chartAt E (p i)).source :=
        (contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := (∞ : ℕ∞ω)) (p i)).continuousOn
      refine hcd.comp ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).comp
        eR.symm.continuous.continuousOn fun z hz ↦ hK_tgt i z hz) fun z hz ↦ ?_
      rw [← extChartAt_source (I := 𝓘(ℝ, E))]
      exact (extChartAt 𝓘(ℝ, E) (p i)).map_target (hK_tgt i z hz)
    obtain ⟨z_d, hz_d, hz_d_min⟩ := hK_compact.exists_isMinOn
      ⟨eR (extChartAt 𝓘(ℂ, E) (p i) (p i)),
        mem_closedBall_self (by have := hr₀_pos (p i); positivity)⟩ hdens_cont
    have hc_d_pos : 0 < chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)
        ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm z_d)) :=
      chartVolumeDensity_pos (I := 𝓘(ℝ, E)) (p i) (by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓘(ℝ, E))]
        exact (extChartAt 𝓘(ℝ, E) (p i)).map_target (hK_tgt i z_d hz_d))
    refine ⟨f_ell q₀ / 2, max C₀ 1, chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)
        ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm z_d)),
      half_pos hq₀_pos, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hc_d_pos,
      fun z hz v ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · by_cases hv0 : v = 0
      · subst hv0
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          map_zero, smul_zero]
        rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) rfl]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : V := ‖v‖⁻¹ • v
        have hu : u ∈ sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv.ne']
        have hmin : f_ell q₀ ≤ f_ell (z, u) :=
          hq₀_min (show (z, u) ∈ K i ×ˢ sphere (0 : V) 1 from ⟨hz, hu⟩)
        have hscale : RoughForm.inChartAt σ.1 (p i) (eR.symm z)
            ![eR.symm v, Complex.I • eR.symm v] =
            ‖v‖ ^ 2 * f_ell (z, u) := by
          have hv_eq : eR.symm v = ‖v‖ • eR.symm u := by
            rw [map_smul, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
          have hpair : (![eR.symm v, Complex.I • eR.symm v] : Fin 2 → E) =
              fun k ↦ ‖v‖ • (![eR.symm u, Complex.I • eR.symm u] : Fin 2 → E) k := by
            ext k; fin_cases k
            · exact hv_eq
            · change Complex.I • eR.symm v = ‖v‖ • (Complex.I • eR.symm u)
              rw [hv_eq, smul_comm]
          rw [hpair, ContinuousAlternatingMap.map_smul_univ]
          simp only [f_ell, sq, Fin.prod_univ_two, smul_eq_mul]
        rw [hscale]
        nlinarith [sq_nonneg ‖v‖, hmin]
    · exact (hC₀ z hz).trans (le_max_left _ _)
    · exact hz_d_min hz
  let ε_c : Fin m → ℝ := fun i ↦ (hchart_data i).choose
  let C_σ : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose
  let c_d : Fin m → ℝ := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose
  have hε_pos : ∀ i, 0 < ε_c i := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.1
  have hCσ_pos : ∀ i, 0 < C_σ i := fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.1
  have hcd_pos : ∀ i, 0 < c_d i := fun i ↦
    (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.1
  have hell : ∀ i, ∀ z ∈ K i, ∀ v : V, 2 * ε_c i * ‖v‖ ^ 2 ≤
      RoughForm.inChartAt σ.1 (p i) (eR.symm z) ![eR.symm v, Complex.I • eR.symm v] :=
    fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.2.1
  have hvol_le : ∀ i, ∀ z ∈ K i, |RoughForm.inChartAt (σ.volumeForm n).1 (p i) (eR.symm z)
      (fun k ↦ eR.symm (b_std k))| ≤ C_σ i :=
    fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hdens_ge : ∀ i, ∀ z ∈ K i, c_d i ≤
      chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((extChartAt 𝓘(ℝ, E) (p i)).symm (eR.symm z)) :=
    fun i ↦ (hchart_data i).choose_spec.choose_spec.choose_spec.2.2.2.2.2
  -- Step 4: Uniform constant `C` over the finite cover.
  let B₁ : ℝ := max B 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C_det : Fin m → ℝ := fun i ↦ (B₁ * C_σ i) ^ 2
  have hCdet_pos : ∀ i, 0 < C_det i := fun i ↦ sq_pos_of_pos (mul_pos hB₁_pos (hCσ_pos i))
  let v_ball : Fin m → ℝ := fun i ↦ (μV (ball (0 : V) (ε_c i * r i / 2))).toReal
  have hv_ball_pos : ∀ i, 0 < v_ball i := fun i ↦
    ENNReal.toReal_pos
      (Measure.IsOpenPosMeasure.open_pos (ball (0 : V) (ε_c i * r i / 2)) isOpen_ball
        (nonempty_ball.mpr (by have := hε_pos i; have := hr₀_pos (p i); positivity)))
      measure_ball_lt_top.ne
  let C_chart : Fin m → ℝ := fun i ↦
    ε_c i * r i ^ 2 / 2 + L * C_det i / (c_d i * v_ball i)
  let C : ℝ := Finset.univ.fold max 0 C_chart
  have hC_nn : 0 ≤ C :=
    (Finset.le_fold_max (b := (0 : ℝ)) (s := Finset.univ) (f := C_chart) (c := 0)).mpr
      (Or.inl le_rfl)
  have hC_ge : ∀ i : Fin m, C_chart i ≤ C := fun i ↦
    (Finset.le_fold_max (b := (0 : ℝ)) (s := Finset.univ) (f := C_chart) (c := C_chart i)).mpr
      (Or.inr ⟨i, Finset.mem_univ _, le_rfl⟩)
  -- Step 5: Apply the local ABP lemma at a global minimum `x₀` of `φ`.
  refine ⟨C, hC_nn, fun φ hφ hsSup hma ↦ ?_⟩
  have hφ_le : ∀ x : M, φ x ≤ 0 := fun x ↦ by
    rw [← hsSup, ← Set.image_univ]
    exact le_csSup (isCompact_univ.image φ.contMDiff.continuous).bddAbove
      (mem_image_of_mem _ (mem_univ x))
  obtain ⟨x₀, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty φ.contMDiff.continuous.continuousOn
  have hmin_le : ∀ x : M, φ x₀ ≤ φ x := fun x ↦ hmin (mem_univ x)
  suffices hneg_le : -φ x₀ ≤ C from fun x ↦ ⟨by linarith [hmin_le x], hφ_le x⟩
  obtain ⟨i, hx₀⟩ := hcover x₀
  set z₀ : V := eR (extChartAt 𝓘(ℂ, E) (p i) x₀)
  have hcb_sub_K : closedBall z₀ (r i) ⊆ K i := by
    intro z hz
    have hz0 : ‖z₀ - eR (extChartAt 𝓘(ℂ, E) (p i) (p i))‖ < r i := by
      simpa [z₀, V_cov, V₀, mem_ball, dist_eq_norm] using hx₀.2
    have hzz0 : ‖z - z₀‖ ≤ r i := by simpa [mem_closedBall, dist_eq_norm] using hz
    rw [mem_closedBall, dist_eq_norm]
    calc ‖z - eR (extChartAt 𝓘(ℂ, E) (p i) (p i))‖
        = ‖(z - z₀) + (z₀ - eR (extChartAt 𝓘(ℂ, E) (p i) (p i)))‖ := by abel_nf
      _ ≤ ‖z - z₀‖ + ‖z₀ - eR (extChartAt 𝓘(ℂ, E) (p i) (p i))‖ := norm_add_le _ _
      _ ≤ 2 * r i := by linarith
  let g : V → ℝ := fun z ↦ φ ((extChartAt 𝓘(ℂ, E) (p i)).symm (eR.symm z))
  have hg_c2_tgt : ContDiffOn ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)
      (extChartAt 𝓘(ℂ, E) (p i)).target :=
    (contMDiffOn_iff_contDiffOn.mp
      (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)))).of_le
      (by simp)
  have hg_c2 : ContDiffOn ℝ 2 g (ball z₀ (r i)) :=
    hg_c2_tgt.comp eR.symm.contDiff.contDiffOn fun z hz ↦
      hK_tgt i z (hcb_sub_K (ball_subset_closedBall hz))
  have hg_cont : ContinuousOn g (closedBall z₀ (r i)) :=
    hg_c2_tgt.continuousOn.comp eR.symm.continuous.continuousOn fun z hz ↦
      hK_tgt i z (hcb_sub_K hz)
  have hgz₀ : g z₀ = φ x₀ := by
    simp only [g, z₀, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt 𝓘(ℂ, E) (p i)).left_inv hx₀.1]
  have hg_min : ∀ z ∈ closedBall z₀ (r i), g z₀ ≤ g z := fun z _ ↦ by
    rw [hgz₀]; exact hmin_le _
  have hτ : (σ.perturbedForm φ).IsKahlerForm E :=
    (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  -- Hessian determinant bound on `upperContactSet u (ball z₀ (r i))`.
  have hdet_bound : ∀ z ∈ PDE.upperContactSet (fun y ↦ -g y - ε_c i * ‖y - z₀‖ ^ 2)
      (ball z₀ (r i)),
      |(hessianOperator (fun y ↦ -g y - ε_c i * ‖y - z₀‖ ^ 2) z).det| ≤ C_det i := by
    intro z hz
    have hz_ball : z ∈ ball z₀ (r i) := PDE.upperContactSet_subset hz
    have hz_K : z ∈ K i := hcb_sub_K (ball_subset_closedBall hz_ball)
    have hz_tgt : eR.symm z ∈ (extChartAt 𝓘(ℂ, E) (p i)).target := hK_tgt i z hz_K
    obtain ⟨vE, hvE_diag, hvE_vol⟩ := exists_darboux_inChartAt hτ hn (p i) hz_tgt
    let e2 : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv
    let b_τ : Fin (2 * n) → V := fun k ↦
      match e2.symm k with
      | (0, j) => eR (vE j)
      | (1, j) => modelJ hn (eR (vE j))
    have hb_symm (k : Fin (2 * n)) : eR.symm (b_τ k) =
        match e2.symm k with | (0, j) => vE j | (1, j) => Complex.I • vE j := by
      rcases h : e2.symm k with ⟨a, j⟩
      fin_cases a
      · simp [b_τ, h]
      · simp only [b_τ, h]
        exact (equivEuclideanReal_symm_modelJ hn (eR (vE j))).trans (by simp [eR])
    set x_z := (extChartAt 𝓘(ℂ, E) (p i)).symm (eR.symm z)
    let R_val : ℝ :=
      hσ.maRatio (σ.perturbedForm φ) hn x_z *
        RoughForm.inChartAt (σ.volumeForm n).1 (p i) (eR.symm z) (fun k ↦ eR.symm (b_std k))
    have hdet_eq : |b_std.det b_τ * R_val| = 1 := by
      let η : V [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
        (RoughForm.inChartAt ((σ.perturbedForm φ).volumeForm n).1 (p i)
          (eR.symm z)).compContinuousLinearMap (eR.symm : V →L[ℝ] E)
      have hη_bτ : |η b_τ| = 1 := by
        change |RoughForm.inChartAt ((σ.perturbedForm φ).volumeForm n).1 (p i) (eR.symm z)
          (fun k ↦ eR.symm (b_τ k))| = 1
        simp only [hb_symm]
        exact hvE_vol
      have hη_std : η b_std = R_val := by
        change RoughForm.inChartAt ((σ.perturbedForm φ).volumeForm n).1 (p i) (eR.symm z)
          (fun k ↦ eR.symm (b_std k)) = R_val
        rw [RoughForm.inChartAt_apply]
        have hvf := volumeForm_eq_maRatio_smul hσ (σ.perturbedForm φ) hn x_z
        change (((σ.perturbedForm φ).volumeForm n).1 x_z) _ = _
        rw [hvf]
        simp only [R_val, RoughForm.inChartAt_apply]
        rfl
      have happ := ContinuousAlternatingMap.apply_eq_det_mul η b_std b_τ
      rw [hη_std] at happ
      rw [← happ, hη_bτ]
    have htr_le : ∑ k : Fin (2 * n),
        -fderiv ℝ (fderiv ℝ (fun y ↦ -g y - ε_c i * ‖y - z₀‖ ^ 2)) z (b_τ k) (b_τ k) ≤
        (2 * n : ℝ) := by
      have hu_neg_eq : (fun y ↦ -g y - ε_c i * ‖y - z₀‖ ^ 2) =
          -(fun y ↦ g y + ε_c i * ‖y - z₀‖ ^ 2) := by
        funext y; simp [sub_eq_add_neg]; ring
      have hg_at : ContDiffAt ℝ 2 g z := hg_c2.contDiffAt (isOpen_ball.mem_nhds hz_ball)
      have hsq_at : ContDiffAt ℝ 2 (fun y : V ↦ ε_c i * ‖y - z₀‖ ^ 2) z :=
        contDiffAt_const.mul
          (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le
            (by exact_mod_cast le_top)).contDiffAt
      have hd2_eq (w : V) :
          -fderiv ℝ (fderiv ℝ (fun y ↦ -g y - ε_c i * ‖y - z₀‖ ^ 2)) z w w =
            fderiv ℝ (fderiv ℝ g) z w w + 2 * ε_c i * ‖w‖ ^ 2 := by
        have hfneg : fderiv ℝ (-(fun y ↦ g y + ε_c i * ‖y - z₀‖ ^ 2)) =
            -fderiv ℝ (fun y ↦ g y + ε_c i * ‖y - z₀‖ ^ 2) := by
          funext y; exact fderiv_neg
        rw [hu_neg_eq, hfneg, fderiv_neg]
        simp only [neg_apply, neg_neg]
        have hadd : fderiv ℝ (fderiv ℝ (fun y ↦ g y + ε_c i * ‖y - z₀‖ ^ 2)) z w w =
            fderiv ℝ (fderiv ℝ g) z w w +
              fderiv ℝ (fderiv ℝ (fun y ↦ ε_c i * ‖y - z₀‖ ^ 2)) z w w := by
          have h1 : fderiv ℝ (fun y ↦ g y + ε_c i * ‖y - z₀‖ ^ 2) =ᶠ[𝓝 z]
              fun y ↦ fderiv ℝ g y + fderiv ℝ (fun y ↦ ε_c i * ‖y - z₀‖ ^ 2) y := by
            filter_upwards [(hg_at.eventually (by simp)).and (hsq_at.eventually (by simp))]
              with y ⟨hgy, hsy⟩
            exact fderiv_add (hgy.differentiableAt two_ne_zero) (hsy.differentiableAt two_ne_zero)
          rw [h1.fderiv_eq,
            fderiv_fun_add
              ((hg_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
              ((hsq_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
          simp
        rw [hadd]
        have hcm : fderiv ℝ (fderiv ℝ (fun y ↦ ε_c i * ‖y - z₀‖ ^ 2)) z w w =
            2 * ε_c i * ‖w‖ ^ 2 := by
          have h1 : fderiv ℝ (fun y ↦ ε_c i * ‖y - z₀‖ ^ 2) =
              fun y ↦ ε_c i • fderiv ℝ (fun y ↦ ‖y - z₀‖ ^ 2) y := by
            funext y; exact fderiv_const_mul
              ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le
                (by exact_mod_cast le_top)).differentiable two_ne_zero y) _
          have hd_sq : DifferentiableAt ℝ (fderiv ℝ (fun y : V ↦ ‖y - z₀‖ ^ 2)) z :=
            ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le (m := 2)
              (by exact_mod_cast le_top)).fderiv_right (m := 1) (by norm_num)).differentiable
              one_ne_zero z
          rw [h1, fderiv_fun_const_smul hd_sq]
          simp only [smul_apply, smul_eq_mul, fderiv_fderiv_norm_sq_sub]
          ring
        rw [hcm]
      simp only [hd2_eq]
      rw [← e2.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      have hpair_le (j : Fin n) :
          (fderiv ℝ (fderiv ℝ g) z (b_τ (e2 (0, j))) (b_τ (e2 (0, j))) +
              2 * ε_c i * ‖b_τ (e2 (0, j))‖ ^ 2) +
            (fderiv ℝ (fderiv ℝ g) z (b_τ (e2 (1, j))) (b_τ (e2 (1, j))) +
              2 * ε_c i * ‖b_τ (e2 (1, j))‖ ^ 2) ≤ 2 := by
        have hb0 : b_τ (e2 (0, j)) = eR (vE j) := by simp [b_τ]
        have hb1 : b_τ (e2 (1, j)) = modelJ hn (eR (vE j)) := by simp [b_τ]
        rw [hb0, hb1, norm_modelJ]
        have hchain (w : V) : fderiv ℝ (fderiv ℝ g) z w w =
            fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)) (eR.symm z)
              (eR.symm w) (eR.symm w) := by
          have h1 : fderiv ℝ g =ᶠ[𝓝 z] fun y ↦
              (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm) (eR.symm y)).comp
                (eR.symm : V →L[ℝ] E) := by
            filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℂ, E)) (p i)).preimage
              eR.symm.continuous |>.mem_nhds hz_tgt] with y hy
            have hc := fderiv_comp y ((hg_c2_tgt.contDiffAt
              ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) (p i)).mem_nhds hy)).differentiableAt
              two_ne_zero) eR.symm.differentiableAt
            change fderiv ℝ ((φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm) ∘ eR.symm) y = _
            simpa only [ContinuousLinearEquiv.fderiv] using hc
          rw [h1.fderiv_eq]
          let compL : (E →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
            (ContinuousLinearMap.compL ℝ V E ℝ).flip (eR.symm : V →L[ℝ] E)
          have hcomp2 : (fun y ↦ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)
              (eR.symm y)).comp (eR.symm : V →L[ℝ] E)) =
              compL ∘ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm)) ∘ eR.symm := rfl
          have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) (p i)).symm))
              (eR.symm z) :=
            ((hg_c2_tgt.contDiffAt ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) (p i)).mem_nhds
              hz_tgt)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
          rw [hcomp2, fderiv_comp z compL.differentiableAt
            (hd_fderiv.comp z eR.symm.differentiableAt),
            fderiv_comp z hd_fderiv eR.symm.differentiableAt]
          rw [ContinuousLinearMap.fderiv, ContinuousLinearEquiv.fderiv]
          simp only [compL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.compL_apply]
          rfl
        rw [hchain (eR (vE j)), hchain (modelJ hn (eR (vE j))),
          equivEuclideanReal_symm_modelJ, ContinuousLinearEquiv.symm_apply_apply]
        have hddbar := inChartAt_realIDelDelBar_apply_I_smul φ (p i) hz_tgt (vE j)
        rw [re_leviForm_apply] at hddbar
        have hσ_low := hell i z hz_K (eR (vE j))
        rw [ContinuousLinearEquiv.symm_apply_apply] at hσ_low
        have hsplit : RoughForm.inChartAt (σ.perturbedForm φ).1 (p i) (eR.symm z)
            ![vE j, Complex.I • vE j] =
            RoughForm.inChartAt σ.1 (p i) (eR.symm z) ![vE j, Complex.I • vE j] +
              RoughForm.inChartAt (realIDelDelBar E φ).1 (p i) (eR.symm z)
                ![vE j, Complex.I • vE j] := by
          simp [SmoothTwoForm.perturbedForm_def, RoughForm.inChartAt_apply]
        have hdiag := hvE_diag j
        rw [hsplit] at hdiag
        linarith
      calc ∑ j : Fin n, ((fderiv ℝ (fderiv ℝ g) z (b_τ (e2 (0, j))) (b_τ (e2 (0, j))) +
              2 * ε_c i * ‖b_τ (e2 (0, j))‖ ^ 2) +
            (fderiv ℝ (fderiv ℝ g) z (b_τ (e2 (1, j))) (b_τ (e2 (1, j))) +
              2 * ε_c i * ‖b_τ (e2 (1, j))‖ ^ 2))
          ≤ ∑ _j : Fin n, (2 : ℝ) := Finset.sum_le_sum fun j _ ↦ hpair_le j
        _ = (2 * n : ℝ) := by simp [mul_comm]
    have hdet_le := abs_det_hessianOperator_le_of_basis hn0 isOpen_ball
      (hg_c2.neg.sub (contDiffOn_const.mul
        (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).of_le
          (by exact_mod_cast le_top)).contDiffOn)) hz b_τ hdet_eq htr_le
    refine hdet_le.trans ?_
    have hma_nn : 0 ≤ hσ.maRatio (σ.perturbedForm φ) hn x_z := (maRatio_pos hσ hτ hn x_z).le
    have hma_le : hσ.maRatio (σ.perturbedForm φ) hn x_z ≤ B₁ :=
      (hma x_z).trans (le_max_left _ _)
    have hR_abs : |R_val| ≤ B₁ * C_σ i := by
      dsimp only [R_val]
      rw [abs_mul, abs_of_nonneg hma_nn]
      exact mul_le_mul hma_le (hvol_le i z hz_K) (abs_nonneg _) hB₁_pos.le
    rw [← sq_abs R_val]
    exact pow_le_pow_left₀ (abs_nonneg _) hR_abs 2
  -- Apply Part 2 to get the contact subset `Γ' ⊆ ball z₀ (r i)`.
  obtain ⟨Γ', hΓ'_meas, hΓ'_sub, hμΓ', hφ_ge⟩ :=
    exists_contact_subset_measure_ge μV (hr₀_pos (p i)) (hε_pos i)
      hg_cont hg_c2 hg_min hdet_bound
  -- Integrate `-φ` over `S = (extChartAt p_i).symm '' (eR.symm '' Γ')` against `kahlerVolMeasure`.
  let S_E : Set E := eR.symm '' Γ'
  have hS_E_meas : MeasurableSet S_E := by
    have heq : S_E = eR ⁻¹' Γ' := by
      ext y; simp only [S_E, mem_image, mem_preimage]
      exact ⟨fun ⟨v, hv, h⟩ ↦ by simpa [← h] using hv, fun h ↦ ⟨eR y, h, by simp⟩⟩
    rw [heq]; exact hΓ'_meas.preimage eR.continuous.measurable
  have hS_E_tgt : S_E ⊆ (extChartAt 𝓘(ℝ, E) (p i)).target := by
    rintro _ ⟨z, hz, rfl⟩; exact hK_tgt i z (hcb_sub_K (ball_subset_closedBall (hΓ'_sub hz)))
  let S_M : Set M := (extChartAt 𝓘(ℝ, E) (p i)).symm '' S_E
  have hS_M_sub : S_M ⊆ (chartAt E (p i)).source := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]
    exact (extChartAt 𝓘(ℝ, E) (p i)).map_target (hS_E_tgt hy)
  have hS_M_meas : MeasurableSet S_M := by
    have heq : S_M = (extChartAt 𝓘(ℝ, E) (p i)).source ∩ extChartAt 𝓘(ℝ, E) (p i) ⁻¹' S_E := by
      ext x; simp only [S_M, mem_image, mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(extChartAt 𝓘(ℝ, E) (p i)).map_target (hS_E_tgt hy),
          by rw [(extChartAt 𝓘(ℝ, E) (p i)).right_inv (hS_E_tgt hy)]; exact hy⟩
      · rintro ⟨hx, hmem⟩
        exact ⟨extChartAt 𝓘(ℝ, E) (p i) x, hmem, (extChartAt 𝓘(ℝ, E) (p i)).left_inv hx⟩
    rw [heq]
    have hpre_all : ∀ U : Set E, MeasurableSet[borel E] U →
        MeasurableSet ((extChartAt 𝓘(ℝ, E) (p i)).source ∩ extChartAt 𝓘(ℝ, E) (p i) ⁻¹' U) := by
      have hopen_src : IsOpen (extChartAt 𝓘(ℝ, E) (p i)).source :=
        isOpen_extChartAt_source (I := 𝓘(ℝ, E)) (p i)
      have hcont_src : ContinuousOn (extChartAt 𝓘(ℝ, E) (p i))
          (extChartAt 𝓘(ℝ, E) (p i)).source :=
        continuousOn_extChartAt (I := 𝓘(ℝ, E)) (x := p i)
      intro U hU
      induction hU with
      | basic u hu => exact (hcont_src.isOpen_inter_preimage hopen_src hu).measurableSet
      | empty => simp
      | compl u _ ih =>
        have heq' : (extChartAt 𝓘(ℝ, E) (p i)).source ∩ extChartAt 𝓘(ℝ, E) (p i) ⁻¹' uᶜ =
            (extChartAt 𝓘(ℝ, E) (p i)).source \
              ((extChartAt 𝓘(ℝ, E) (p i)).source ∩ extChartAt 𝓘(ℝ, E) (p i) ⁻¹' u) := by
          ext x; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, Set.mem_sdiff]; tauto
        rw [heq']; exact hopen_src.measurableSet.diff ih
      | iUnion f _ ih =>
        rw [preimage_iUnion, inter_iUnion]; exact MeasurableSet.iUnion ih
    exact hpre_all S_E hS_E_meas
  have himg_eq : extChartAt 𝓘(ℝ, E) (p i) '' S_M = S_E := by
    ext y; simp only [S_M, mem_image]
    constructor
    · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
      rwa [(extChartAt 𝓘(ℝ, E) (p i)).right_inv (hS_E_tgt hy')]
    · intro hy
      exact ⟨(extChartAt 𝓘(ℝ, E) (p i)).symm y, ⟨y, hy, rfl⟩,
        (extChartAt 𝓘(ℝ, E) (p i)).right_inv (hS_E_tgt hy)⟩
  have hμE_SE : μE S_E = μV Γ' := by
    have heq : S_E = eR ⁻¹' Γ' := by
      ext y; simp only [S_E, mem_image, mem_preimage]
      exact ⟨fun ⟨v, hv, h⟩ ↦ by simpa [← h] using hv, fun h ↦ ⟨eR y, h, by simp⟩⟩
    rw [heq, ← Measure.map_apply eR.continuous.measurable hΓ'_meas]
  have hL_lint : (∫⁻ x, ENNReal.ofReal (-φ x) ∂riemannianVolume 𝓘(ℝ, E) M) ≤ ENNReal.ofReal L := by
    have hL1 := hL_bound φ hφ hsSup
    have hmeas_eq := kahlerVolMeasure_eq_riemannianVolume hσ
    change ∫ x, (-φ x) ^ (1 : ℝ) ∂hσ.kahlerVolMeasure ≤ L at hL1
    rw [hmeas_eq] at hL1
    simp only [Real.rpow_one] at hL1
    have hint : Integrable (fun x : M ↦ -φ x) (riemannianVolume 𝓘(ℝ, E) M) :=
      φ.contMDiff.continuous.neg.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ neg_nonneg.mpr (hφ_le x))]
    exact ENNReal.ofReal_le_ofReal hL1
  let δ_val : ℝ := -φ x₀ - ε_c i * r i ^ 2 / 2
  by_cases hδ_le : δ_val ≤ 0
  · have hle : -φ x₀ ≤ C_chart i := by
      have : 0 ≤ L * C_det i / (c_d i * v_ball i) :=
        div_nonneg (mul_nonneg hL_nn (hCdet_pos i).le) (mul_pos (hcd_pos i) (hv_ball_pos i)).le
      dsimp only [C_chart, δ_val] at hδ_le ⊢; linarith
    exact hle.trans (hC_ge i)
  · push Not at hδ_le
    have hlower : ENNReal.ofReal δ_val * (ENNReal.ofReal (c_d i) * μV Γ') ≤ ENNReal.ofReal L := by
      calc ENNReal.ofReal δ_val * (ENNReal.ofReal (c_d i) * μV Γ')
          = ENNReal.ofReal (c_d i * δ_val) * μE S_E := by
              rw [hμE_SE, ENNReal.ofReal_mul (hcd_pos i).le]; ring
        _ = ∫⁻ _ in S_E, ENNReal.ofReal (c_d i * δ_val) ∂μE := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in S_E, ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) (p i)
              ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) *
              ENNReal.ofReal (-φ ((extChartAt 𝓘(ℝ, E) (p i)).symm y)) ∂μE := by
              refine setLIntegral_mono' hS_E_meas fun y hy ↦ ?_
              rcases hy with ⟨z, hz, rfl⟩
              have hz_K : z ∈ K i := hcb_sub_K (ball_subset_closedBall (hΓ'_sub hz))
              rw [ENNReal.ofReal_mul (hcd_pos i).le]
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hdens_ge i z hz_K))
                (ENNReal.ofReal_le_ofReal ?_)
              have h1 := hφ_ge z hz
              rwa [hgz₀] at h1
        _ = ∫⁻ x in S_M, ENNReal.ofReal (-φ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
              rw [setLIntegral_riemannianVolume_of_subset hS_M_sub hS_M_meas, himg_eq]
        _ ≤ ∫⁻ x, ENNReal.ofReal (-φ x) ∂riemannianVolume 𝓘(ℝ, E) M :=
              setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal L := hL_lint
    have hmul_det : ENNReal.ofReal (δ_val * c_d i * v_ball i) ≤ ENNReal.ofReal (L * C_det i) := by
      have h1 : ENNReal.ofReal (δ_val * c_d i * v_ball i) =
          ENNReal.ofReal δ_val * (ENNReal.ofReal (c_d i) *
            μV (ball (0 : V) (ε_c i * r i / 2))) := by
        rw [ENNReal.ofReal_mul (mul_nonneg hδ_le.le (hcd_pos i).le),
          ENNReal.ofReal_mul hδ_le.le, mul_assoc,
          ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      rw [h1]
      calc ENNReal.ofReal δ_val * (ENNReal.ofReal (c_d i) * μV (ball (0 : V) (ε_c i * r i / 2)))
          ≤ ENNReal.ofReal δ_val * (ENNReal.ofReal (c_d i) * (ENNReal.ofReal (C_det i) * μV Γ')) :=
            by gcongr
        _ = ENNReal.ofReal (C_det i) * (ENNReal.ofReal δ_val * (ENNReal.ofReal (c_d i) * μV Γ')) :=
            by ring
        _ ≤ ENNReal.ofReal (C_det i) * ENNReal.ofReal L := by gcongr
        _ = ENNReal.ofReal (L * C_det i) := by
            rw [← ENNReal.ofReal_mul (hCdet_pos i).le, mul_comm]
    have hreal : δ_val * c_d i * v_ball i ≤ L * C_det i :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL_nn (hCdet_pos i).le)).mp hmul_det
    have hδ_bound : δ_val ≤ L * C_det i / (c_d i * v_ball i) := by
      rw [le_div_iff₀ (mul_pos (hcd_pos i) (hv_ball_pos i))]
      linarith
    have hchart_le : -φ x₀ ≤ C_chart i := by dsimp only [C_chart, δ_val] at hδ_bound ⊢; linarith
    exact hchart_le.trans (hC_ge i)

/-- Convenience corollary of `exists_c0_bound_of_maRatio_le` when the Monge–Ampère ratio is given
in exponential form `maRatio (σ.perturbedForm φ) = Real.exp ∘ F` with `F ≤ M₀`. -/
theorem exists_c0_bound_of_maRatio_exp
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (M₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (F : M → ℝ),
        φ ∈ σ.kahlerPotentials → sSup (Set.range φ) = 0 →
        (∀ x, F x ≤ M₀) →
        (∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = Real.exp (F x)) →
        ∀ x, -C ≤ φ x ∧ φ x ≤ 0 := by
  obtain ⟨C, hC_nn, hC⟩ := hσ.exists_c0_bound_of_maRatio_le hn hn0 (Real.exp M₀)
  exact ⟨C, hC_nn, fun φ F hφ hsSup hF hma ↦
    hC φ hφ hsSup fun x ↦ by rw [hma x]; exact Real.exp_le_exp.mpr (hF x)⟩

end SmoothTwoForm.IsKahler

end TauCeti
