/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejRankOne
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSchauder
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.LeviForm
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejHolder
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow

/-!
# Higher-Order Elliptic Schauder Bootstrap for the Complex Monge–Ampère Equation

standard Lean axioms $C^{2,\alpha} \to C^\infty$ elliptic Schauder bootstrap for the complex
Monge–Ampère
equation in Euclidean space and on finite-dimensional Kähler manifolds (building on
`KolodziejSchauder`):

1. **Euclidean complex Monge–Ampère bootstrap** (`TauCeti.complexMongeAmpere_contDiffOn_infty`):
   any local $C^{2,\alpha}$ (`0 < α < 1`) strictly plurisubharmonic solution of
   $\log\det(\partial\bar\partial u) = G$ with smooth $G$ on an open subset of $\mathbb{C}^n$ is
   $C^\infty$.
2. **Pointwise $C^2$ Levi form** (`TauCeti.leviTwoForm`) agreeing with `realIDelDelBar` on smooth
   functions and pulling back holomorphically in preferred charts.
3. **Manifold complex Monge–Ampère bootstrap**
   (`TauCeti.SmoothTwoForm.IsKahler.contMDiff_infty_of_mongeAmpere_c2alpha`): any local
   $C^{2,\alpha}$ solution of $(\sigma + i\partial\bar\partial \varphi)^n = e^F \sigma^n$ with
   $\sigma + i\partial\bar\partial \varphi > 0$ and smooth $F$ on a Kähler manifold is $C^\infty$.
-/

@[expose] public section
noncomputable section

open Metric Set Filter Topology MeasureTheory Bundle Manifold
open scoped ContDiff NNReal ENNReal Matrix ComplexOrder RealInnerProductSpace
  TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Matrix calculus & real-coordinate helpers for Euclidean Monge–Ampère -/

section EuclideanMAHelpers

private lemma continuous_pi_det (n : ℕ) :
    Continuous (fun M : Fin n → Fin n → ℂ ↦ (Matrix.of M).det) := by
  have heq : (fun M : Fin n → Fin n → ℂ ↦ (Matrix.of M).det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, M (σ i) i := by
    ext M; exact Matrix.det_apply' (Matrix.of M)
  rw [heq]
  exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul <|
    continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp (continuous_apply (σ i))

private lemma continuousOn_pi_matrix_inv (n : ℕ) :
    ContinuousOn (fun M : Fin n → Fin n → ℂ ↦ fun i j ↦ (Matrix.of M)⁻¹ i j)
      {M : Fin n → Fin n → ℂ | (Matrix.of M).det ≠ 0} := by
  rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
  have heq : (fun M : Fin n → Fin n → ℂ ↦ (Matrix.of M)⁻¹ i j) =
      fun M ↦ ((Matrix.of M).det)⁻¹ * (Matrix.of M).adjugate i j := by
    ext M; simp [Matrix.inv_def, smul_eq_mul]
  rw [heq]
  refine ((continuous_pi_det n).continuousOn.inv₀ fun M hM ↦ hM).mul ?_
  have hadj : (fun M : Fin n → Fin n → ℂ ↦ (Matrix.of M).adjugate i j) =
      (fun N : Fin n → Fin n → ℂ ↦ (Matrix.of N).det) ∘
        fun M : Fin n → Fin n → ℂ ↦ fun r s ↦
          if r = j then (if s = i then (1 : ℂ) else 0) else M r s := by
    ext M; rw [Function.comp_apply, Matrix.adjugate_apply]; congr 1; ext r s
    by_cases hr : r = j
    · subst hr; simp [Matrix.updateRow_self, Pi.single_apply]
    · simp [hr]
  rw [hadj]
  exact (continuous_pi_det n).continuousOn.comp (continuous_pi fun r ↦ continuous_pi fun s ↦ by
    by_cases hr : r = j
    · subst hr; simp only [↓reduceIte]; exact continuous_const
    · simp only [hr, ↓reduceIte]
      exact (continuous_apply s).comp (continuous_apply r)).continuousOn (mapsTo_univ _ _)

private lemma log_det_slope_squeeze {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hB : B.PosDef) {d : ℝ} (hd : d ≠ 0) :
    min (d⁻¹ * (Matrix.trace (A⁻¹ * (B - A))).re) (d⁻¹ * (Matrix.trace (B⁻¹ * (B - A))).re) ≤
      d⁻¹ * (Real.log B.det.re - Real.log A.det.re) ∧
    d⁻¹ * (Real.log B.det.re - Real.log A.det.re) ≤
      max (d⁻¹ * (Matrix.trace (A⁻¹ * (B - A))).re) (d⁻¹ * (Matrix.trace (B⁻¹ * (B - A))).re) := by
  have h1 := log_det_sub_log_det_le_trace_inv_mul_sub hA hB
  have h2 := log_det_sub_log_det_le_trace_inv_mul_sub hB hA
  have hneg : (Matrix.trace (B⁻¹ * (A - B))).re = -(Matrix.trace (B⁻¹ * (B - A))).re := by
    rw [show A - B = -(B - A) by abel, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [hneg] at h2
  have h2' : (Matrix.trace (B⁻¹ * (B - A))).re ≤ Real.log B.det.re - Real.log A.det.re := by
    linarith
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · have hi := (inv_lt_zero.mpr hlt).le
    exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_left h1 hi),
      (mul_le_mul_of_nonpos_left h2' hi).trans (le_max_right _ _)⟩
  · have hi := (inv_pos.mpr hgt).le
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_left h2' hi),
      (mul_le_mul_of_nonneg_left h1 hi).trans (le_max_left _ _)⟩

/-- **Jacobi's formula along a `PosDef` curve** via squeezing
`log_det_sub_log_det_le_trace_inv_mul_sub`. -/
private lemma hasDerivAt_log_det_re_of_posDef {n : ℕ} {γ : ℝ → Fin n → Fin n → ℂ}
    {D : Fin n → Fin n → ℂ} {t : ℝ}
    (hpd : ∀ᶠ s in 𝓝 t, (Matrix.of (γ s)).PosDef) (hderiv : HasDerivAt γ D t) :
    HasDerivAt (fun s ↦ Real.log (Matrix.of (γ s)).det.re)
      (Matrix.trace ((Matrix.of (γ t))⁻¹ * Matrix.of D)).re t := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hpd_t : (Matrix.of (γ t)).PosDef := hpd.self_of_nhds
  have hdet_ne : (Matrix.of (γ t)).det ≠ 0 := by
    rw [hpd_t.1.det_eq_prod_eigenvalues]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (hpd_t.eigenvalues_pos i).ne'
  have hinv_cont : ContinuousAt (fun s ↦ fun i j ↦ (Matrix.of (γ s))⁻¹ i j) t :=
    ((continuousOn_pi_matrix_inv n).continuousAt
      ((isOpen_ne.preimage (continuous_pi_det n)).mem_nhds hdet_ne)).comp hderiv.continuousAt
  let trRe : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) → ℝ :=
    fun p ↦ ∑ i, ∑ j, (p.1 i j * p.2 j i).re
  have htrRe_eq (A B : Matrix (Fin n) (Fin n) ℂ) :
      (Matrix.trace (A * B)).re = trRe (fun i j ↦ A i j, fun i j ↦ B i j) := by
    simp [trRe, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  have hcont_tr : Continuous trRe :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      Complex.continuous_re.comp <|
        Continuous.mul (f := fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) ↦ p.1 i j)
          (g := fun p : (Fin n → Fin n → ℂ) × (Fin n → Fin n → ℂ) ↦ p.2 j i)
          ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
          ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))
  have hslope_lim : Tendsto (slope γ t) (𝓝[≠] t) (𝓝 D) := hasDerivAt_iff_tendsto_slope.mp hderiv
  let g₁ : ℝ → ℝ := fun s ↦ trRe (fun i j ↦ (Matrix.of (γ t))⁻¹ i j, slope γ t s)
  let g₂ : ℝ → ℝ := fun s ↦ trRe (fun i j ↦ (Matrix.of (γ s))⁻¹ i j, slope γ t s)
  have hg₁ : Tendsto g₁ (𝓝[≠] t) (𝓝 (trRe (fun i j ↦ (Matrix.of (γ t))⁻¹ i j, D))) :=
    (hcont_tr.tendsto (fun i j ↦ (Matrix.of (γ t))⁻¹ i j, D)).comp
      (tendsto_const_nhds.prodMk_nhds hslope_lim)
  have hg₂ : Tendsto g₂ (𝓝[≠] t) (𝓝 (trRe (fun i j ↦ (Matrix.of (γ t))⁻¹ i j, D))) :=
    (hcont_tr.tendsto (fun i j ↦ (Matrix.of (γ t))⁻¹ i j, D)).comp
      ((hinv_cont.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hslope_lim)
  have hsq : ∀ᶠ s in 𝓝[≠] t,
      min (g₁ s) (g₂ s) ≤ slope (fun s ↦ Real.log (Matrix.of (γ s)).det.re) t s ∧
      slope (fun s ↦ Real.log (Matrix.of (γ s)).det.re) t s ≤ max (g₁ s) (g₂ s) := by
    filter_upwards [nhdsWithin_le_nhds hpd, self_mem_nhdsWithin] with s hs hne
    have hsub_tr (M : Matrix (Fin n) (Fin n) ℂ) :
        trRe (fun i j ↦ M i j, slope γ t s) =
          (s - t)⁻¹ * (Matrix.trace (M * (Matrix.of (γ s) - Matrix.of (γ t)))).re := by
      have hsc : Matrix.of (slope γ t s) =
          ((s - t)⁻¹ : ℝ) • (Matrix.of (γ s) - Matrix.of (γ t)) := by
        ext i j; simp [slope_def_module, Complex.real_smul]
      calc trRe (fun i j ↦ M i j, slope γ t s)
          = (Matrix.trace (M * Matrix.of (slope γ t s))).re :=
            (htrRe_eq M (Matrix.of (slope γ t s))).symm
        _ = (s - t)⁻¹ * (Matrix.trace (M * (Matrix.of (γ s) - Matrix.of (γ t)))).re := by
            rw [hsc, Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    rw [slope_def_field, div_eq_inv_mul]
    have hpt := log_det_slope_squeeze hpd_t hs (sub_ne_zero.mpr hne)
    rw [← hsub_tr (Matrix.of (γ t))⁻¹, ← hsub_tr (Matrix.of (γ s))⁻¹] at hpt
    exact hpt
  rw [htrRe_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hg₁.min hg₂)
    (by simpa using hg₁.max hg₂) (hsq.mono fun _ h ↦ h.1) (hsq.mono fun _ h ↦ h.2)

private def idxEquiv {n : ℕ} (hn : 0 < n) : Fin n × Fin 2 ≃ Fin ((2 * n - 1) + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

private def realCoordFin {n : ℕ} (hn : 0 < n) :
    EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearIsometryEquiv.trans
    { toFun := fun x ↦ WithLp.toLp 2 fun p ↦ x.ofLp (idxEquiv hn p)
      invFun := fun y ↦ WithLp.toLp 2 fun k ↦ y.ofLp ((idxEquiv hn).symm k)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ by ext k; simp
      right_inv := fun y ↦ by ext p; simp
      norm_map' := fun x ↦ by
        simp only [EuclideanSpace.norm_eq]
        congr 1; exact (idxEquiv hn).sum_comp (fun k ↦ ‖x.ofLp k‖ ^ 2) }
    (realCoordEquiv n)

private def realEllipticMatFin {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin ((2 * n - 1) + 1)) (Fin ((2 * n - 1) + 1)) ℝ :=
  Matrix.of fun p q ↦ realEllipticMatrix A ((idxEquiv hn).symm p) ((idxEquiv hn).symm q)

private lemma realCoordFin_single {n : ℕ} (hn : 0 < n) (p : Fin n × Fin 2) :
    realCoordFin hn (EuclideanSpace.single (idxEquiv hn p) (1 : ℝ)) =
      realCoordEquiv n (EuclideanSpace.single p (1 : ℝ)) := by
  dsimp only [realCoordFin, LinearIsometryEquiv.trans_apply]; congr 1; ext q
  change (EuclideanSpace.single (idxEquiv hn p) (1 : ℝ)).ofLp (idxEquiv hn q) =
    (EuclideanSpace.single p (1 : ℝ)).ofLp q
  simp

private lemma realEllipticMatFin_quad_bilin {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (η ξ : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))) :
    (realEllipticMatFin hn A).toQuadraticForm' (WithLp.ofLp ξ) =
      (star (WithLp.ofLp (realCoordFin hn ξ)) ⬝ᵥ
        (A *ᵥ WithLp.ofLp (realCoordFin hn ξ))).re / 4 ∧
    WithLp.ofLp η ⬝ᵥ (realEllipticMatFin hn A *ᵥ WithLp.ofLp ξ) =
      (star (WithLp.ofLp (realCoordFin hn η)) ⬝ᵥ
        (A *ᵥ WithLp.ofLp (realCoordFin hn ξ))).re / 4 := by
  have hbil (u v : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))) :
      WithLp.ofLp u ⬝ᵥ (realEllipticMatFin hn A *ᵥ WithLp.ofLp v) =
        (star (WithLp.ofLp (realCoordFin hn u)) ⬝ᵥ
          (A *ᵥ WithLp.ofLp (realCoordFin hn v))).re / 4 := by
    let u' : EuclideanSpace ℝ (Fin n × Fin 2) := WithLp.toLp 2 fun p ↦ u.ofLp (idxEquiv hn p)
    let v' : EuclideanSpace ℝ (Fin n × Fin 2) := WithLp.toLp 2 fun p ↦ v.ofLp (idxEquiv hn p)
    rw [show realCoordFin hn u = realCoordEquiv n u' from rfl,
      show realCoordFin hn v = realCoordEquiv n v' from rfl,
      ← realEllipticMatrix_dotProduct_mulVec A u' v']
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← (idxEquiv hn).sum_comp]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← (idxEquiv hn).sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ by simp [realEllipticMatFin, u', v']
  refine ⟨?_, hbil η ξ⟩
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply, ← hbil ξ ξ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma leviMatrix_entry_eq_real {n : ℕ} (hn : 0 < n) (f : EuclideanSpace ℂ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))) (i j : Fin n) :
    (leviMatrix f (realCoordFin hn x) i j).re =
      (fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x (EuclideanSpace.single (idxEquiv hn (i, 0)) 1)
          (EuclideanSpace.single (idxEquiv hn (j, 0)) 1) +
        fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x (EuclideanSpace.single (idxEquiv hn (i, 1)) 1)
          (EuclideanSpace.single (idxEquiv hn (j, 1)) 1)) / 4 ∧
    (leviMatrix f (realCoordFin hn x) i j).im =
      (fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x (EuclideanSpace.single (idxEquiv hn (i, 1)) 1)
          (EuclideanSpace.single (idxEquiv hn (j, 0)) 1) -
        fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x (EuclideanSpace.single (idxEquiv hn (i, 0)) 1)
          (EuclideanSpace.single (idxEquiv hn (j, 1)) 1)) / 4 := by
  have hcomp (p q : Fin ((2 * n - 1) + 1)) :
      fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
        fderiv ℝ (fderiv ℝ f) (realCoordFin hn x)
          (realCoordFin hn (EuclideanSpace.single p 1))
          (realCoordFin hn (EuclideanSpace.single q 1)) :=
    (realCoordFin hn).toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply f x _ _
  constructor <;>
    simp only [hcomp, realCoordFin_single hn, realCoordEquiv_single_zero,
      realCoordEquiv_single_one, leviMatrix_apply, re_leviForm_apply, im_leviForm_apply]

private lemma isCkAlphaLoc_leviMatrix_entry {n k : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {V : Set (EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)))} (hV : IsOpen V)
    {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (huR : IsCkAlphaLoc (k + 2) α (u ∘ realCoordFin hn) V) (i j : Fin n) :
    IsCkAlphaLoc k α (fun x ↦ leviMatrix u (realCoordFin hn x) i j) V := by
  have hpair (p q : Fin ((2 * n - 1) + 1)) := huR.fderiv_fderiv_single hα1 hV p q
  have hre : IsCkAlphaLoc k α (fun x ↦ (leviMatrix u (realCoordFin hn x) i j).re) V :=
    (((hpair (idxEquiv hn (i, 0)) (idxEquiv hn (j, 0))).add hV
      (hpair (idxEquiv hn (i, 1)) (idxEquiv hn (j, 1)))).const_smul hV (1 / 4 : ℝ)).congr hV
      fun x _ ↦ by rw [(leviMatrix_entry_eq_real hn u x i j).1]; simp only [smul_eq_mul]; ring
  have him : IsCkAlphaLoc k α (fun x ↦ (leviMatrix u (realCoordFin hn x) i j).im) V :=
    (((hpair (idxEquiv hn (i, 1)) (idxEquiv hn (j, 0))).sub hV
      (hpair (idxEquiv hn (i, 0)) (idxEquiv hn (j, 1)))).const_smul hV (1 / 4 : ℝ)).congr hV
      fun x _ ↦ by rw [(leviMatrix_entry_eq_real hn u x i j).2]; simp only [smul_eq_mul]; ring
  exact ((hre.comp_clm_left hV Complex.ofRealCLM).add hV
    ((him.comp_clm_left hV Complex.ofRealCLM).comp_clm_left hV
      (ContinuousLinearMap.mul ℝ ℂ Complex.I))).congr hV fun x _ ↦ by apply Complex.ext <;> simp

private lemma realEllipticMatrix_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    realEllipticMatrix A (i, 0) (j, 0) = (A i j).re / 4 ∧
    realEllipticMatrix A (i, 0) (j, 1) = -(A i j).im / 4 ∧
    realEllipticMatrix A (i, 1) (j, 0) = (A i j).im / 4 ∧
    realEllipticMatrix A (i, 1) (j, 1) = (A i j).re / 4 := ⟨rfl, rfl, rfl, rfl⟩

private lemma sum_realEllipticMatFin_fderiv_fderiv {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) {f : EuclideanSpace ℂ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))} (hf : ContDiffAt ℝ 2 f (realCoordFin hn x)) :
    ∑ p, ∑ q, realEllipticMatFin hn A p q •
        fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      (Matrix.trace (A * leviMatrix f (realCoordFin hn x))).re := by
  have hcomp (p q : Fin ((2 * n - 1) + 1)) :
      fderiv ℝ (fderiv ℝ (f ∘ realCoordFin hn)) x (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1) =
        fderiv ℝ (fderiv ℝ f) (realCoordFin hn x) (realCoordFin hn (EuclideanSpace.single p 1))
          (realCoordFin hn (EuclideanSpace.single q 1)) :=
    (realCoordFin hn).toContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply f x _ _
  simp_rw [hcomp, smul_eq_mul]; rw [← (idxEquiv hn).sum_comp]
  have hinner (p : Fin n × Fin 2) :
      ∑ q, realEllipticMatFin hn A (idxEquiv hn p) q *
          fderiv ℝ (fderiv ℝ f) (realCoordFin hn x)
            (realCoordFin hn (EuclideanSpace.single (idxEquiv hn p) 1))
            (realCoordFin hn (EuclideanSpace.single q 1)) =
        ∑ q : Fin n × Fin 2, realEllipticMatrix A p q *
          fderiv ℝ (fderiv ℝ f) (realCoordFin hn x)
            (realCoordEquiv n (EuclideanSpace.single p 1))
            (realCoordEquiv n (EuclideanSpace.single q 1)) := by
    rw [← (idxEquiv hn).sum_comp]
    refine Finset.sum_congr rfl fun q _ ↦ by
      dsimp only [realEllipticMatFin, Matrix.of_apply]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, realCoordFin_single hn,
        realCoordFin_single hn]
  simp_rw [hinner]; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have he := realEllipticMatrix_entry A j k
  rw [he.1, he.2.1, he.2.2.1, he.2.2.2]
  simp only [realCoordEquiv_single_zero, realCoordEquiv_single_one, Complex.mul_re,
    leviMatrix_apply, re_leviForm_apply, im_leviForm_apply]
  rw [hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single k 1) (EuclideanSpace.single j 1),
    hf.isSymmSndFDerivAt (by simp) (Complex.I • EuclideanSpace.single k 1)
      (Complex.I • EuclideanSpace.single j 1),
    hf.isSymmSndFDerivAt (by simp) (Complex.I • EuclideanSpace.single k 1)
      (EuclideanSpace.single j 1),
    hf.isSymmSndFDerivAt (by simp) (EuclideanSpace.single k 1)
      (Complex.I • EuclideanSpace.single j 1)]; ring

private lemma re_dotProduct_integral_matrix {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hQ : ∀ i j, ContinuousOn (fun t : ℝ ↦ Q t i j) (Icc 0 1)) (u v : EuclideanSpace ℂ (Fin n)) :
    (star (WithLp.ofLp u) ⬝ᵥ
        ((Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, Q t i j) *ᵥ WithLp.ofLp v)).re =
      ∫ t in (0 : ℝ)..1, (star (WithLp.ofLp u) ⬝ᵥ (Q t *ᵥ WithLp.ofLp v)).re := by
  have hint_c (i j : Fin n) :
      IntervalIntegrable (fun t : ℝ ↦ star (u.ofLp i) * (Q t i j * v.ofLp j)) volume 0 1 :=
    (((hQ i j).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable.mul_const _).const_mul _
  have hint_r (i j : Fin n) :
      IntervalIntegrable (fun t : ℝ ↦ (star (u.ofLp i) * (Q t i j * v.ofLp j)).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      ((continuousOn_const.mul ((hQ i j).mul continuousOn_const)).mono
        (by rw [uIcc_of_le zero_le_one]))).intervalIntegrable
  have hlhs : (star (WithLp.ofLp u) ⬝ᵥ
        ((Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, Q t i j) *ᵥ WithLp.ofLp v)).re =
      ∑ i, ∑ j, (star (u.ofLp i) * ((∫ t in (0 : ℝ)..1, Q t i j) * v.ofLp j)).re := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Complex.re_sum, Finset.mul_sum]
    rfl
  have hrhs : (∫ t in (0 : ℝ)..1, (star (WithLp.ofLp u) ⬝ᵥ (Q t *ᵥ WithLp.ofLp v)).re) =
      ∫ t in (0 : ℝ)..1, ∑ i, ∑ j, (star (u.ofLp i) * (Q t i j * v.ofLp j)).re := by
    congr 1; ext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
  have hint_row (i : Fin n) : IntervalIntegrable
      (fun t : ℝ ↦ ∑ j, (star (u.ofLp i) * (Q t i j * v.ofLp j)).re) volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_r i j using 1; ext t; simp
  rw [hlhs, hrhs, intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i t ↦ ∑ j, (star (u.ofLp i) * (Q t i j * v.ofLp j)).re) fun i _ ↦ hint_row i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j t ↦ (star (u.ofLp i) * (Q t i j * v.ofLp j)).re) fun j _ ↦ hint_r i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hint_c i j)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const] at hre
  exact hre.symm

private lemma norm_inv_sub_le_of_loewner {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {lam Lam : ℝ} (hlam : 0 < lam) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAlo : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re)
    (hAhi : ∀ v : EuclideanSpace ℂ (Fin n),
      (star (WithLp.ofLp v) ⬝ᵥ (A *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
    (hBlo : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (B *ᵥ WithLp.ofLp v)).re)
    (hBhi : ∀ v : EuclideanSpace ℂ (Fin n),
      (star (WithLp.ofLp v) ⬝ᵥ (B *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
    (i j : Fin n) : ‖A⁻¹ i j - B⁻¹ i j‖ ≤ 4 * lam⁻¹ ^ 2 * ∑ a, ∑ b, ‖A a b - B a b‖ := by
  have hent (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
      (hlo : ∀ v : EuclideanSpace ℂ (Fin n),
        lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v)).re)
      (hhi : ∀ v : EuclideanSpace ℂ (Fin n),
        (star (WithLp.ofLp v) ⬝ᵥ (M *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
      (a b : Fin n) : ‖M⁻¹ a b‖ ≤ 2 * lam⁻¹ := by
    have hbil := (posDef_and_inv_bounds_of_loewner hlam hM hlo hhi).2.2.2.2
    have hre : |(M⁻¹ a b).re| ≤ lam⁻¹ := by
      simpa [EuclideanSpace.single, PiLp.norm_single, Matrix.mulVec_single, dotProduct_single] using
        hbil (EuclideanSpace.single a (1 : ℂ)) (EuclideanSpace.single b (1 : ℂ))
    have him : |(M⁻¹ a b).im| ≤ lam⁻¹ := by
      have h := hbil (EuclideanSpace.single a (1 : ℂ)) (Complex.I • EuclideanSpace.single b (1 : ℂ))
      have hv : (star (WithLp.ofLp (EuclideanSpace.single a (1 : ℂ))) ⬝ᵥ
          (M⁻¹ *ᵥ WithLp.ofLp (Complex.I • EuclideanSpace.single b (1 : ℂ)))).re =
          -(M⁻¹ a b).im := by
        simp [EuclideanSpace.single, Matrix.mulVec_smul, Matrix.mulVec_single, Complex.mul_re]
      rw [hv, abs_neg, norm_smul, Complex.norm_I, one_mul] at h
      simpa [PiLp.norm_single] using h
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := (posDef_and_inv_bounds_of_loewner hlam hA hAlo hAhi).2.1
    rw [h0] at this; simp at this
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have := (posDef_and_inv_bounds_of_loewner hlam hB hBlo hBhi).2.1
    rw [h0] at this; simp at this
  have hres : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    calc A⁻¹ - B⁻¹ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
          rw [Matrix.mul_nonsing_inv B hBu, Matrix.nonsing_inv_mul A hAu, mul_one, one_mul]
      _ = A⁻¹ * B * B⁻¹ - A⁻¹ * A * B⁻¹ := by rw [← Matrix.mul_assoc A⁻¹ B B⁻¹]
      _ = A⁻¹ * (B - A) * B⁻¹ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [show A⁻¹ i j - B⁻¹ i j = (A⁻¹ - B⁻¹) i j from rfl, hres]
  simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
  calc ‖∑ b, ∑ a, A⁻¹ i a * (B a b - A a b) * B⁻¹ b j‖
      ≤ ∑ b, ∑ a, ‖A⁻¹ i a * (B a b - A a b) * B⁻¹ b j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ b, ∑ a, (2 * lam⁻¹) * ‖A a b - B a b‖ * (2 * lam⁻¹) :=
        Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ by
          rw [norm_mul, norm_mul, norm_sub_rev]
          exact mul_le_mul
            (mul_le_mul (hent A hA hAlo hAhi i a) le_rfl (norm_nonneg _) (by positivity))
            (hent B hB hBlo hBhi b j) (norm_nonneg _) (by positivity)
    _ = 4 * lam⁻¹ ^ 2 * ∑ a, ∑ b, ‖A a b - B a b‖ := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring

private lemma loewner_bounds_of_posDef {n : ℕ} (hn : 0 < n) {α : ℝ≥0} (hα1 : α ≤ 1)
    {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U) {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : IsCkAlphaLoc 2 α u U) (hpd : ∀ z ∈ U, (leviMatrix u z).PosDef)
    {x₀ : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1))} (hx₀ : x₀ ∈ realCoordFin hn ⁻¹' U) :
    ∃ r > 0, ∃ lam Lam : ℝ, 0 < lam ∧ lam ≤ Lam ∧
      closedBall x₀ (4 * r) ⊆ realCoordFin hn ⁻¹' U ∧
      ∀ x ∈ closedBall x₀ (4 * r), ∀ v : EuclideanSpace ℂ (Fin n),
        lam * ‖v‖ ^ 2 ≤
          (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u (realCoordFin hn x) *ᵥ WithLp.ofLp v)).re ∧
        (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u (realCoordFin hn x) *ᵥ WithLp.ofLp v)).re ≤
          Lam * ‖v‖ ^ 2 := by
  set Φ := realCoordFin hn; set V := Φ ⁻¹' U
  have hV : IsOpen V := hU.preimage Φ.continuous
  have huR2 : IsCkAlphaLoc 2 α (u ∘ Φ) V := hu.comp_cle_right Φ.toContinuousLinearEquiv
  obtain ⟨r₀, hr₀, hsub₀⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  set r := r₀ / 8; have hr : 0 < r := by positivity
  have h4r_cb : closedBall x₀ (4 * r) ⊆ V :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hsub₀
  set K := closedBall x₀ (4 * r) ×ˢ sphere (0 : EuclideanSpace ℂ (Fin n)) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKne : K.Nonempty := ⟨(x₀, EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)),
    ⟨mem_closedBall_self (by positivity), by simp⟩⟩
  let q : EuclideanSpace ℝ (Fin ((2 * n - 1) + 1)) × EuclideanSpace ℂ (Fin n) → ℝ :=
    fun p ↦ (star (WithLp.ofLp p.2) ⬝ᵥ (leviMatrix u (Φ p.1) *ᵥ WithLp.ofLp p.2)).re
  have hq_cont : ContinuousOn q K := by
    have hA_cont (i j : Fin n) : ContinuousOn (fun x ↦ leviMatrix u (Φ x) i j) V :=
      (isCkAlphaLoc_leviMatrix_entry hn hα1 hV huR2 i j).1.continuousOn
    have hq_eq : q = fun p ↦
        ∑ i, ∑ j, ((star (p.2.ofLp i)) * (leviMatrix u (Φ p.1) i j * p.2.ofLp j)).re := by
      ext p; simp [q, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    rw [hq_eq]
    exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      Complex.continuous_re.comp_continuousOn <|
        (Complex.continuous_conj.comp
          ((PiLp.continuous_apply 2 _ i).comp continuous_snd)).continuousOn.mul <|
          ((hA_cont i j).comp (continuousOn_fst (s := K)) fun p hp ↦ h4r_cb hp.1).mul
            ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn
  obtain ⟨p₁, hp₁, hmin⟩ := hK.exists_isMinOn hKne hq_cont
  obtain ⟨p₂, hp₂, hmax⟩ := hK.exists_isMaxOn hKne hq_cont
  have hlam_pos : 0 < q p₁ := by
    have hv_ne : WithLp.ofLp p₁.2 ≠ 0 := fun h0 ↦ by
      have h1 : ‖p₁.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp₁.2
      have h2 : p₁.2 = 0 := WithLp.ofLp_injective 2 h0
      rw [h2, norm_zero] at h1; norm_num at h1
    simpa [q] using (hpd (Φ p₁.1) (h4r_cb hp₁.1)).re_dotProduct_pos hv_ne
  refine ⟨r, hr, q p₁, q p₂, hlam_pos, hmin hp₂, h4r_cb, fun x hx v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w : EuclideanSpace ℂ (Fin n) := ‖v‖⁻¹ • v
    have hw : (x, w) ∈ K := ⟨hx, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le),
        inv_mul_cancel₀ hvn.ne']⟩
    have hsc : q (x, v) = ‖v‖ ^ 2 * q (x, w) := by
      have hv_eq : v = ‖v‖ • w := by dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
      conv_lhs => rw [hv_eq]
      simp only [q, WithLp.ofLp_smul, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct,
        dotProduct_smul, Complex.smul_re, smul_eq_mul]; ring
    rw [show (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u (Φ x) *ᵥ WithLp.ofLp v)).re = q (x, v) from rfl,
      hsc]
    exact ⟨(mul_le_mul_of_nonneg_right (hmin hw) (sq_nonneg _)).trans_eq (mul_comm _ _),
      (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hmax hw) (sq_nonneg _))⟩

/-- Properties of the convex segment `P(t) = (1 - t) A₀ + t A₁` between two Hermitian matrices
satisfying uniform Loewner bounds `lam I ≤ A ≤ Lam I`. -/
private lemma convex_hermitian_loewner_cont {n : ℕ} {lam Lam : ℝ} (hlam : 0 < lam)
    {A₀ A₁ : Matrix (Fin n) (Fin n) ℂ} (hH0 : A₀.IsHermitian) (hH1 : A₁.IsHermitian)
    (hlo0 : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
    (hlo1 : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) • A₀ + (t : ℂ) • A₁
    (∀ s : ℝ, (P s).IsHermitian) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (P t *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (P t *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) ∧
    (∀ i j : Fin n, ContinuousOn (fun t : ℝ ↦ (P t)⁻¹ i j) (Icc 0 1)) := by
  intro P
  have hP_herm (s : ℝ) : (P s).IsHermitian := by
    dsimp only [P]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hH0.eq, hH1.eq]
    simp only [Complex.star_def, Complex.conj_ofReal]
  have hP_loew (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (v : EuclideanSpace ℂ (Fin n)) :
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (P t *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (P t *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2 := by
    have hq : (star (WithLp.ofLp v) ⬝ᵥ (P t *ᵥ WithLp.ofLp v)).re =
        (1 - t) * (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re +
        t * (star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re := by
      simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hq]; have h0 := hlo0 v; have h1 := hlo1 v; constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨hP_herm, hP_loew, fun i j ↦ ?_⟩
  have hline : Continuous (fun t : ℝ ↦ fun a b ↦ P t a b) :=
    continuous_pi fun a ↦ continuous_pi fun b ↦
      ((Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
  exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn <|
    (continuousOn_pi_matrix_inv n).comp hline.continuousOn fun t ht h0 ↦ by
      have hp := (posDef_and_inv_bounds_of_loewner hlam (hP_herm t)
        (fun v ↦ (hP_loew t ht v).1) (fun v ↦ (hP_loew t ht v).2)).2.1
      rw [show Matrix.of (fun a b ↦ P t a b) = P t from rfl] at h0; rw [h0] at hp; simp at hp

/-- Integrated Jacobi identity for a single point: `tr(M (A₁ - A₀)) = log det A₁ - log det A₀`. -/
private lemma diffQuot_integrated_jacobi_eq {n : ℕ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    {A₀ A₁ : Matrix (Fin n) (Fin n) ℂ} (hH0 : A₀.IsHermitian) (hH1 : A₁.IsHermitian)
    (hlo0 : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2)
    (hlo1 : ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) :
    let P : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) • A₀ + (t : ℂ) • A₁
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, (P t)⁻¹ i j
    (Matrix.trace (M * (A₁ - A₀))).re = Real.log A₁.det.re - Real.log A₀.det.re := by
  intro P M
  obtain ⟨hP_herm, hP_loew, hP_cont⟩ := convex_hermitian_loewner_cont hlam hH0 hH1 hlo0 hlo1
  set D : Matrix (Fin n) (Fin n) ℂ := A₁ - A₀
  have hP_deriv (t : ℝ) : HasDerivAt (fun s : ℝ ↦ fun i j ↦ P s i j) (fun i j ↦ D i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ by
      have h1 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t))).mul_const (A₀ i j))
      have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_id' t)).mul_const (A₁ i j))
      convert h1.add h2 using 1
      · ext s; simp [P]
      · simp [D, sub_eq_add_neg, add_comm]
  have hP_open_pd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : ∀ᶠ s in 𝓝 t, (P s).PosDef := by
    rw [uIcc_of_le zero_le_one] at ht
    have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hlamLam
    have hδ : 0 < lam / (2 * (2 * Lam + 1)) := by positivity
    filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
    have hHs := hP_herm s
    refine hHs.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
    set v := hHs.eigenvectorBasis i
    have hv1 : ‖v‖ = 1 := hHs.eigenvectorBasis.orthonormal.1 i
    rw [hHs.eigenvalues_eq i, RCLike.re_eq_complex_re]
    have hst : |s - t| < lam / (2 * (2 * Lam + 1)) := by rwa [Metric.mem_ball, Real.dist_eq] at hs
    have hsub : (star (WithLp.ofLp v) ⬝ᵥ (P s *ᵥ WithLp.ofLp v)).re =
        (star (WithLp.ofLp v) ⬝ᵥ (P t *ᵥ WithLp.ofLp v)).re +
        (s - t) * ((star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re -
          (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re) := by
      simp only [P, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]; ring
    rw [hsub]
    have h0 := hlo0 v; have h1 := hlo1 v; have hpt := hP_loew t ht v
    rw [hv1, one_pow, mul_one] at h0 h1 hpt
    have habs : |(star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re -
        (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re| ≤ 2 * Lam + 1 := by
      rw [abs_le]; constructor <;> linarith
    have hmul : |(s - t) * ((star (WithLp.ofLp v) ⬝ᵥ (A₁ *ᵥ WithLp.ofLp v)).re -
        (star (WithLp.ofLp v) ⬝ᵥ (A₀ *ᵥ WithLp.ofLp v)).re)| ≤ lam / 2 := by
      rw [abs_mul]
      calc _ ≤ (lam / (2 * (2 * Lam + 1))) * (2 * Lam + 1) :=
            mul_le_mul hst.le habs (abs_nonneg _) (by positivity)
        _ = lam / 2 := by field_simp [show (2 * Lam + 1 : ℝ) ≠ 0 by linarith]
    linarith [(abs_le.mp hmul).1]
  have hint_c (i j : Fin n) : IntervalIntegrable (fun t : ℝ ↦ (P t)⁻¹ i j * D j i) volume 0 1 :=
    ((hP_cont i j).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable.mul_const _
  have hint_r (i j : Fin n) :
      IntervalIntegrable (fun t : ℝ ↦ ((P t)⁻¹ i j * D j i).re) volume 0 1 :=
    (Complex.continuous_re.comp_continuousOn
      (((hP_cont i j).mul continuousOn_const).mono
        (by rw [uIcc_of_le zero_le_one]))).intervalIntegrable
  have hint_row (i : Fin n) :
      IntervalIntegrable (fun t : ℝ ↦ ∑ j, ((P t)⁻¹ i j * D j i).re) volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_r i j using 1; ext t; simp
  have hftc_int : IntervalIntegrable (fun t : ℝ ↦ (Matrix.trace ((P t)⁻¹ * D)).re) volume 0 1 := by
    have heq_t : (fun t : ℝ ↦ (Matrix.trace ((P t)⁻¹ * D)).re) =
        fun t ↦ ∑ i, ∑ j, ((P t)⁻¹ i j * D j i).re := by
      ext t; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    rw [heq_t]; convert IntervalIntegrable.sum Finset.univ fun i _ ↦ hint_row i using 1
    ext t; simp
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_log_det_re_of_posDef (hP_open_pd t ht) (hP_deriv t)) hftc_int
  change ∫ t in (0 : ℝ)..1, (Matrix.trace ((P t)⁻¹ * D)).re =
    Real.log (P 1).det.re - Real.log (P 0).det.re at hftc
  have hP0 : P 0 = A₀ := by ext i j; simp [P]
  have hP1 : P 1 = A₁ := by ext i j; simp [P]
  rw [hP1, hP0] at hftc; rw [← hftc]
  have hlhs : (Matrix.trace (M * D)).re =
      ∑ i, ∑ j, ((∫ t in (0 : ℝ)..1, (P t)⁻¹ i j) * D j i).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, M, Matrix.of_apply,
      Complex.re_sum]
  have hrhs : (∫ t in (0 : ℝ)..1, (Matrix.trace ((P t)⁻¹ * D)).re) =
      ∫ t in (0 : ℝ)..1, ∑ i, ∑ j, ((P t)⁻¹ i j * D j i).re := by
    congr 1; ext t; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rw [hlhs, hrhs, intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun i t ↦ ∑ j, ((P t)⁻¹ i j * D j i).re) fun i _ ↦ hint_row i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ)
    (f := fun j t ↦ ((P t)⁻¹ i j * D j i).re) fun j _ ↦ hint_r i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hre := Complex.reCLM.intervalIntegral_comp_comm (hint_c i j)
  rw [intervalIntegral.integral_mul_const] at hre; exact hre.symm

/-- Step 1 of the Euclidean Monge–Ampère bootstrap: upgrade `u ∘ realCoordFin hn` from
`C^{2,α}_{loc}` to `C^{3,α}_{loc}` via the integrated difference-quotient linear PDE. -/
private lemma complexMongeAmpere_c3alpha {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {u G : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : IsCkAlphaLoc 2 α u U) (hG : ContDiffOn ℝ ∞ G U)
    (hpd : ∀ z ∈ U, (leviMatrix u z).PosDef)
    (heq : ∀ z ∈ U, Real.log (leviMatrix u z).det.re = G z) :
    IsCkAlphaLoc 3 α (u ∘ realCoordFin hn) (realCoordFin hn ⁻¹' U) := by
  set m : ℕ := 2 * n - 1; set Φ := realCoordFin hn; set V := Φ ⁻¹' U
  have hV : IsOpen V := hU.preimage Φ.continuous
  set uR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := u ∘ Φ
  set GR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := G ∘ Φ
  have huR2 : IsCkAlphaLoc 2 α uR V := hu.comp_cle_right Φ.toContinuousLinearEquiv
  have hGR : ContDiffOn ℝ ∞ GR V := hG.comp Φ.contDiff.contDiffOn (mapsTo_preimage _ _)
  refine (isCkAlphaLoc_succ_iff_partials hα1.le hV).mpr
    ⟨huR2.1.differentiableOn (by norm_num), fun l ↦ isCkAlphaLoc_of_locally fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨r, hr, lam, Lam, hlam, hlamLam, h4r_cb, hloew⟩ :=
    loewner_bounds_of_posDef hn hα1.le hU hu hpd hx₀
  have h4rV : ball x₀ (4 * r) ⊆ V := ball_subset_closedBall.trans h4r_cb
  have h3rV : closedBall x₀ (3 * r) ⊆ V :=
    (closedBall_subset_closedBall (by linarith)).trans h4r_cb
  have hK := isCompact_closedBall x₀ (3 * r)
  set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  choose HA hHA using fun i j ↦
    (isCkAlphaLoc_leviMatrix_entry hn hα1.le hV huR2 i j).holderOnWith_compact_zero hV hK h3rV
  set sumHA : ℝ≥0 := ∑ i, ∑ j, HA i j
  set Ka : ℝ≥0 := ((4 * lam⁻¹ ^ 2 * (sumHA : ℝ)) / 4).toNNReal
  have hDG_reg : IsCkAlphaLoc 0 α (fun x ↦ fderiv ℝ GR x e) V :=
    (((isCkAlphaLoc_succ_iff_partials hα1.le hV).mp
      (isCkAlphaLoc_of_contDiffOn_infty hα1.le hV hGR (k := 1))).2 l)
  obtain ⟨HG, hHG⟩ := hDG_reg.holderOnWith_compact_zero hV hK h3rV
  obtain ⟨BG0, hBG0⟩ := hK.exists_bound_of_continuousOn (hDG_reg.1.continuousOn.mono h3rV)
  have hBG : ∀ y ∈ closedBall x₀ (3 * r), |fderiv ℝ GR y e| ≤ BG0.toNNReal := fun y hy ↦ by
    have h := hBG0 y hy; rw [Real.norm_eq_abs] at h; exact h.trans (Real.le_coe_toNNReal _)
  obtain ⟨hcd_v, Hv, hHv⟩ := core_diffQuot_schauder_step hα hα1 hr l (huR2.mono isOpen_ball h4rV)
    (lam := Lam⁻¹ / 4) (Lam := lam⁻¹ / 4) (Ka := Ka) (K := HG) fun h hh0 hhr ↦ by
      have hshift : MapsTo (fun y ↦ y + h • e) (ball x₀ (2 * r)) (closedBall x₀ (3 * r)) := by
        intro y hy; rw [mem_closedBall]; rw [mem_ball] at hy
        have hd : dist (y + h • e) y = h := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le, he, mul_one]
        linarith [dist_triangle (y + h • e) y x₀]
      let P : EuclideanSpace ℝ (Fin (m + 1)) → ℝ → Matrix (Fin n) (Fin n) ℂ :=
        fun x t ↦ ((1 - t : ℝ) : ℂ) • leviMatrix u (Φ x) +
          (t : ℂ) • leviMatrix u (Φ (x + h • e))
      let Mh : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin n) (Fin n) ℂ :=
        fun x ↦ Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..1, (P x t)⁻¹ i j
      have hP_all (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball x₀ (2 * r)) :=
        convex_hermitian_loewner_cont hlam
          (isHermitian_leviMatrix (hu.1.contDiffAt (hU.mem_nhds
            (h4r_cb (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))))))
          (isHermitian_leviMatrix (hu.1.contDiffAt (hU.mem_nhds
            (h4r_cb (closedBall_subset_closedBall (by linarith) (hshift hx))))))
          (hloew x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)))
          (hloew (x + h • e) (closedBall_subset_closedBall (by linarith) (hshift hx)))
      refine ⟨fun x ↦ realEllipticMatFin hn (Mh x), PDE.uniformlyEllipticOn_iff.mpr ?_,
        fun p q ↦ ?_, ?_⟩
      · have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hlamLam
        refine ⟨by positivity, by gcongr, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
        · obtain ⟨hPh, hPl, hPc⟩ := hP_all x hx
          rw [(realEllipticMatFin_quad_bilin hn (Mh x) ξ ξ).1, ← Φ.norm_map ξ,
            re_dotProduct_integral_matrix hPc]
          have hg_int : IntervalIntegrable
              (fun t ↦ (star (WithLp.ofLp (Φ ξ)) ⬝ᵥ ((P x t)⁻¹ *ᵥ WithLp.ofLp (Φ ξ))).re)
              volume 0 1 := by
            have heq_g : (fun t ↦ (star (WithLp.ofLp (Φ ξ)) ⬝ᵥ
                ((P x t)⁻¹ *ᵥ WithLp.ofLp (Φ ξ))).re) =
                fun t ↦ ∑ i, ∑ j, (star ((Φ ξ).ofLp i) * ((P x t)⁻¹ i j * (Φ ξ).ofLp j)).re := by
              ext t; simp [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
            rw [heq_g]
            exact ((continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
              Complex.continuous_re.comp_continuousOn
                (continuousOn_const.mul ((hPc i j).mul continuousOn_const))).mono
              (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
          have hmono := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            hg_int (f := fun _ ↦ Lam⁻¹ * ‖Φ ξ‖ ^ 2)
            fun t ht ↦ ((posDef_and_inv_bounds_of_loewner hlam (hPh t)
              (fun w ↦ (hPl t ht w).1) (fun w ↦ (hPl t ht w).2)).2.2.2.1 (Φ ξ)).1
          simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hmono; linarith
        · obtain ⟨hPh, hPl, hPc⟩ := hP_all x hx
          rw [(realEllipticMatFin_quad_bilin hn (Mh x) η ξ).2, ← Φ.norm_map η, ← Φ.norm_map ξ,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), re_dotProduct_integral_matrix hPc]
          have hle : |∫ t in (0 : ℝ)..1,
              (star (WithLp.ofLp (Φ η)) ⬝ᵥ ((P x t)⁻¹ *ᵥ WithLp.ofLp (Φ ξ))).re| ≤
              lam⁻¹ * ‖Φ η‖ * ‖Φ ξ‖ := by
            rw [← Real.norm_eq_abs]
            simpa only [sub_zero, abs_one, mul_one] using
              intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
                (C := lam⁻¹ * ‖Φ η‖ * ‖Φ ξ‖) fun t ht ↦ by
                  rw [uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
                  exact (posDef_and_inv_bounds_of_loewner hlam (hPh t)
                    (fun w ↦ (hPl t ⟨ht.1.le, ht.2⟩ w).1)
                    (fun w ↦ (hPl t ⟨ht.1.le, ht.2⟩ w).2)).2.2.2.2 (Φ η) (Φ ξ)
          linarith
      · refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
        obtain ⟨hPhy, hPly, hPcy⟩ := hP_all y hy; obtain ⟨hPhz, hPlz, hPcz⟩ := hP_all z hz
        have hMh_hol (i j : Fin n) :
            ‖Mh y i j - Mh z i j‖ ≤ 4 * lam⁻¹ ^ 2 * (sumHA : ℝ) * dist y z ^ (α : ℝ) := by
          simp only [Mh, Matrix.of_apply]
          rw [← intervalIntegral.integral_sub
            ((hPcy i j).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
            ((hPcz i j).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
          simpa only [sub_zero, abs_one, mul_one] using
            intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
              (C := 4 * lam⁻¹ ^ 2 * (sumHA : ℝ) * dist y z ^ (α : ℝ)) fun t ht ↦ by
                rw [uIoc_of_le zero_le_one] at ht
                have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
                refine (norm_inv_sub_le_of_loewner hlam (hPhy t) (hPhz t)
                  (fun w ↦ (hPly t ht' w).1) (fun w ↦ (hPly t ht' w).2)
                  (fun w ↦ (hPlz t ht' w).1) (fun w ↦ (hPlz t ht' w).2) i j).trans ?_
                rw [mul_assoc (4 * lam⁻¹ ^ 2) (sumHA : ℝ)]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hcb23 : closedBall x₀ (2 * r) ⊆ closedBall x₀ (3 * r) :=
                  closedBall_subset_closedBall (by linarith)
                calc ∑ a, ∑ b, ‖P y t a b - P z t a b‖
                    ≤ ∑ a, ∑ b, (HA a b : ℝ) * dist y z ^ (α : ℝ) :=
                      Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                        have h1 := (hHA a b).dist_le (hcb23 (ball_subset_closedBall hy))
                          (hcb23 (ball_subset_closedBall hz))
                        have h2 := (hHA a b).dist_le (hshift hy) (hshift hz)
                        simp only [dist_add_right] at h2; rw [dist_eq_norm] at h1 h2
                        have hdiff : P y t a b - P z t a b =
                            ((1 - t : ℝ) : ℂ) * (leviMatrix u (Φ y) a b - leviMatrix u (Φ z) a b) +
                            (t : ℂ) * (leviMatrix u (Φ (y + h • e)) a b -
                              leviMatrix u (Φ (z + h • e)) a b) := by dsimp [P]; ring
                        rw [hdiff]
                        calc ‖((1 - t : ℝ) : ℂ) *
                                (leviMatrix u (Φ y) a b - leviMatrix u (Φ z) a b) +
                              (t : ℂ) * (leviMatrix u (Φ (y + h • e)) a b -
                                leviMatrix u (Φ (z + h • e)) a b)‖
                            ≤ ‖((1 - t : ℝ) : ℂ)‖ *
                                ‖leviMatrix u (Φ y) a b - leviMatrix u (Φ z) a b‖ +
                              ‖(t : ℂ)‖ *
                                ‖leviMatrix u (Φ (y + h • e)) a b -
                                  leviMatrix u (Φ (z + h • e)) a b‖ :=
                            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
                          _ ≤ (1 - t) * ((HA a b : ℝ) * dist y z ^ (α : ℝ)) +
                              t * ((HA a b : ℝ) * dist y z ^ (α : ℝ)) := by
                            rw [Complex.norm_of_nonneg (by linarith [ht'.2]),
                              Complex.norm_of_nonneg ht'.1]
                            exact add_le_add
                              (mul_le_mul_of_nonneg_left h1 (by linarith [ht'.2]))
                              (mul_le_mul_of_nonneg_left h2 ht'.1)
                          _ = (HA a b : ℝ) * dist y z ^ (α : ℝ) := by ring
                  _ = (sumHA : ℝ) * dist y z ^ (α : ℝ) := by
                      dsimp [sumHA]; push_cast; simp_rw [Finset.sum_mul]
        rcases hp' : (idxEquiv hn).symm p with ⟨p1, p2⟩
        rcases hq' : (idxEquiv hn).symm q with ⟨q1, q2⟩
        have hbd_part (r : ℝ) (hr_le : |r| ≤ 4 * lam⁻¹ ^ 2 * (sumHA : ℝ) * dist y z ^ (α : ℝ)) :
            |r| / 4 ≤ (Ka : ℝ) * dist y z ^ (α : ℝ) :=
          (div_le_div_of_nonneg_right hr_le (by norm_num)).trans <| by
            rw [show 4 * lam⁻¹ ^ 2 * (sumHA : ℝ) * dist y z ^ (α : ℝ) / 4 =
              (4 * lam⁻¹ ^ 2 * (sumHA : ℝ) / 4) * dist y z ^ (α : ℝ) by ring]
            gcongr; exact Real.le_coe_toNNReal _
        have hbd_re := hbd_part _ (by
          simpa only [Complex.sub_re] using
            (Complex.abs_re_le_norm (Mh y p1 q1 - Mh z p1 q1)).trans (hMh_hol p1 q1))
        have hbd_im := hbd_part _ (by
          simpa only [Complex.sub_im] using
            (Complex.abs_im_le_norm (Mh y p1 q1 - Mh z p1 q1)).trans (hMh_hol p1 q1))
        rw [Real.dist_eq]; dsimp only [realEllipticMatFin, Matrix.of_apply]; rw [hp', hq']
        have h4 : (0 : ℝ) < 4 := by norm_num
        fin_cases p2 <;> fin_cases q2
        · change |(Mh y p1 q1).re / 4 - (Mh z p1 q1).re / 4| ≤ _
          simpa [← sub_div, abs_div, abs_of_pos h4] using hbd_re
        · change |-(Mh y p1 q1).im / 4 - -(Mh z p1 q1).im / 4| ≤ _
          simpa [show -(Mh y p1 q1).im / 4 - -(Mh z p1 q1).im / 4 =
            -(((Mh y p1 q1).im - (Mh z p1 q1).im) / 4) by ring, abs_neg, abs_div,
            abs_of_pos h4] using hbd_im
        · change |(Mh y p1 q1).im / 4 - (Mh z p1 q1).im / 4| ≤ _
          simpa [← sub_div, abs_div, abs_of_pos h4] using hbd_im
        · change |(Mh y p1 q1).re / 4 - (Mh z p1 q1).re / 4| ≤ _
          simpa [← sub_div, abs_div, abs_of_pos h4] using hbd_re
      · have hid (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball x₀ (2 * r)) :
            ∑ p, ∑ q, realEllipticMatFin hn (Mh x) p q •
                fderiv ℝ (fderiv ℝ (fun y ↦ (uR (y + h • e) - uR y) / h)) x
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
              (GR (x + h • e) - GR x) / h := by
          have hx4 : x ∈ closedBall x₀ (4 * r) :=
            closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
          have hxh4 : x + h • e ∈ closedBall x₀ (4 * r) :=
            closedBall_subset_closedBall (by linarith) (hshift hx)
          have hxV : x ∈ V := h4r_cb hx4; have hxhV : x + h • e ∈ V := h4r_cb hxh4
          have hD2 := fderiv_fderiv_diffQuot hV huR2.1 hxV hxhV
          have hsum_lhs : ∑ p, ∑ q, realEllipticMatFin hn (Mh x) p q •
              fderiv ℝ (fderiv ℝ (fun y ↦ (uR (y + h • e) - uR y) / h)) x
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
              h⁻¹ * (Matrix.trace
                (Mh x * (leviMatrix u (Φ (x + h • e)) - leviMatrix u (Φ x)))).re := by
            have h1 := sum_realEllipticMatFin_fderiv_fderiv hn (Mh x) (f := u) (x := x + h • e)
              (hu.1.contDiffAt (hU.mem_nhds hxhV))
            have h2 := sum_realEllipticMatFin_fderiv_fderiv hn (Mh x) (f := u) (x := x)
              (hu.1.contDiffAt (hU.mem_nhds hxV))
            rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← h1, ← h2,
              ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [hD2]; simp only [smul_apply, sub_apply, smul_eq_mul]; ring
          have hJ := diffQuot_integrated_jacobi_eq hlam hlamLam
            (isHermitian_leviMatrix (hu.1.contDiffAt (hU.mem_nhds hxV)))
            (isHermitian_leviMatrix (hu.1.contDiffAt (hU.mem_nhds hxhV)))
            (hloew x hx4) (hloew (x + h • e) hxh4)
          rw [hsum_lhs, hJ, heq _ hxhV, heq _ hxV, div_eq_inv_mul]; rfl
        have hGq := PaperLib.Geometry.ComplexGeometricAnalysis.diffQuot_holder_and_bound he hh0 hhr
          ((hGR.of_le (by simp)).mono h4rV) hBG hHG
        exact HolderOnWith.of_dist_le fun y hy z hz ↦ by
          rw [hid y hy, hid z hz]; exact hGq.2.dist_le hy hz
  refine ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans h4rV,
    hcd_v.mono (ball_subset_ball (by linarith)), fun x hx ↦ ?_⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hρsub, Hv,
    hHv.mono (((closedBall_subset_ball (half_lt_self hρ)).trans hρsub).trans
      ball_subset_closedBall)⟩

/-- Inductive step of the Euclidean Monge–Ampère bootstrap: upgrade `u ∘ realCoordFin hn` from
`C^{k+3,α}_{loc}` to `C^{k+4,α}_{loc}` via `linearElliptic_isCkAlphaLoc`. -/
private lemma complexMongeAmpere_bootstrap_step {n k : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {u G : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : IsCkAlphaLoc 2 α u U) (hG : ContDiffOn ℝ ∞ G U)
    (hpd : ∀ z ∈ U, (leviMatrix u z).PosDef)
    (heq : ∀ z ∈ U, Real.log (leviMatrix u z).det.re = G z)
    (huR3 : IsCkAlphaLoc 3 α (u ∘ realCoordFin hn) (realCoordFin hn ⁻¹' U))
    (ih : IsCkAlphaLoc (k + 3) α (u ∘ realCoordFin hn) (realCoordFin hn ⁻¹' U)) :
    IsCkAlphaLoc (k + 4) α (u ∘ realCoordFin hn) (realCoordFin hn ⁻¹' U) := by
  set m : ℕ := 2 * n - 1
  set Φ := realCoordFin hn; set V := Φ ⁻¹' U
  have hV : IsOpen V := hU.preimage Φ.continuous
  set uR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := u ∘ Φ
  set GR : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := G ∘ Φ
  have huR2 : IsCkAlphaLoc 2 α uR V := hu.comp_cle_right Φ.toContinuousLinearEquiv
  have hGR : ContDiffOn ℝ ∞ GR V := hG.comp Φ.contDiff.contDiffOn (mapsTo_preimage _ _)
  let a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x ↦ realEllipticMatFin hn (leviMatrix u (Φ x))⁻¹
  have hA_reg (i j : Fin n) := isCkAlphaLoc_leviMatrix_entry hn hα1.le hV ih i j
  have hdet_reg : IsCkAlphaLoc (k + 1) α (fun x ↦ (leviMatrix u (Φ x)).det) V := by
    have h : (fun x ↦ (leviMatrix u (Φ x)).det) = fun x ↦
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, leviMatrix u (Φ x) (σ i) i := by
      ext x; exact Matrix.det_apply' _
    rw [h]
    exact IsCkAlphaLoc.sum hα1.le hV fun σ _ ↦ (isCkAlphaLoc_const hα1.le hV _).mul hα1.le hV
      (IsCkAlphaLoc.prod hα1.le hV fun i _ ↦ hA_reg (σ i) i)
  have hAinv_reg (i j : Fin n) :
      IsCkAlphaLoc (k + 1) α (fun x ↦ (leviMatrix u (Φ x))⁻¹ i j) V := by
    have h : (fun x ↦ (leviMatrix u (Φ x))⁻¹ i j) =
        fun x ↦ ((leviMatrix u (Φ x)).det)⁻¹ * (leviMatrix u (Φ x)).adjugate i j := by
      ext x; simp [Matrix.inv_def, smul_eq_mul]
    rw [h]
    refine (hdet_reg.inv hα1.le hV fun x hx ↦ ?_).mul hα1.le hV ?_
    · have hpdx := hpd (Φ x) hx; rw [hpdx.1.det_eq_prod_eigenvalues]
      exact Finset.prod_ne_zero_iff.mpr fun r _ ↦
        Complex.ofReal_ne_zero.mpr (hpdx.eigenvalues_pos r).ne'
    · have hadj : (fun x ↦ (leviMatrix u (Φ x)).adjugate i j) = fun x ↦
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin n, (if σ r = j then (if r = i then (1 : ℂ) else 0)
              else leviMatrix u (Φ x) (σ r) r) := by
        ext x; rw [Matrix.adjugate_apply, Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ (Finset.prod_congr rfl fun r _ ↦ ?_)
        by_cases hr : σ r = j
        · simp [hr, Matrix.updateRow_self, Pi.single_apply]
        · simp [hr]
      rw [hadj]
      exact IsCkAlphaLoc.sum hα1.le hV fun σ _ ↦
        (isCkAlphaLoc_const hα1.le hV _).mul hα1.le hV
          (IsCkAlphaLoc.prod hα1.le hV fun r _ ↦ by
            by_cases hr : σ r = j
            · simp only [hr, ↓reduceIte]; exact isCkAlphaLoc_const hα1.le hV _
            · simp only [hr, ↓reduceIte]; exact hA_reg (σ r) r)
  have ha_reg (p q : Fin (m + 1)) : IsCkAlphaLoc (k + 1) α (fun x ↦ a x p q) V := by
    rcases hp' : (idxEquiv hn).symm p with ⟨p1, p2⟩; rcases hq' : (idxEquiv hn).symm q with ⟨q1, q2⟩
    let B (x : EuclideanSpace ℝ (Fin (m + 1))) := (leviMatrix u (Φ x))⁻¹ p1 q1
    have hre := ((hAinv_reg p1 q1).comp_clm_left hV Complex.reCLM).const_smul hV (1 / 4 : ℝ)
    have him := ((hAinv_reg p1 q1).comp_clm_left hV Complex.imCLM).const_smul hV (1 / 4 : ℝ)
    have ha_eq : (fun x ↦ a x p q) = fun x ↦ realEllipticMatrix (leviMatrix u (Φ x))⁻¹
        (p1, p2) (q1, q2) := by
      ext x; dsimp only [a, realEllipticMatFin, Matrix.of_apply]; rw [hp', hq']
    rw [ha_eq]; fin_cases p2 <;> fin_cases q2
    · exact hre.congr hV fun x _ ↦ by change _ = (B x).re / 4; simp [B]; ring
    · exact (him.const_smul hV (-1)).congr hV fun x _ ↦ by change _ = -(B x).im / 4; simp [B]; ring
    · exact him.congr hV fun x _ ↦ by change _ = (B x).im / 4; simp [B]; ring
    · exact hre.congr hV fun x _ ↦ by change _ = (B x).re / 4; simp [B]; ring
  have ha_ell : ∀ x ∈ V, ∃ r > 0, ∃ lam Lam, closedBall x r ⊆ V ∧
      PDE.UniformlyEllipticOn (ball x r) a lam Lam := fun x₀ hx₀ ↦ by
    obtain ⟨r, hr, lam, Lam, hlam, hlamLam, h4r_cb, hloew⟩ :=
      loewner_bounds_of_posDef hn hα1.le hU hu hpd hx₀
    have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hlamLam
    refine ⟨r, hr, Lam⁻¹ / 4, lam⁻¹ / 4,
      (closedBall_subset_closedBall (by linarith)).trans h4r_cb,
      PDE.uniformlyEllipticOn_iff.mpr
        ⟨by positivity, by gcongr, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
    · have hx4 : x ∈ closedBall x₀ (4 * r) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
      have hH := isHermitian_leviMatrix (hu.1.contDiffAt (hU.mem_nhds (h4r_cb hx4)))
      rw [(realEllipticMatFin_quad_bilin hn _ ξ ξ).1, ← Φ.norm_map ξ]
      linarith [((posDef_and_inv_bounds_of_loewner hlam hH (fun w ↦ (hloew x hx4 w).1)
        (fun w ↦ (hloew x hx4 w).2)).2.2.2.1 (Φ ξ)).1]
    · have hx4 : x ∈ closedBall x₀ (4 * r) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)
      have hH := isHermitian_leviMatrix (hu.1.contDiffAt (hU.mem_nhds (h4r_cb hx4)))
      rw [(realEllipticMatFin_quad_bilin hn _ η ξ).2, ← Φ.norm_map η, ← Φ.norm_map ξ,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith [(posDef_and_inv_bounds_of_loewner hlam hH (fun w ↦ (hloew x hx4 w).1)
        (fun w ↦ (hloew x hx4 w).2)).2.2.2.2 (Φ η) (Φ ξ)]
  refine (isCkAlphaLoc_succ_iff_partials hα1.le hV).mpr
    ⟨huR2.1.differentiableOn (by norm_num), fun l ↦ ?_⟩
  set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l (1 : ℝ)
  refine linearElliptic_isCkAlphaLoc hα hα1 hV ha_ell ha_reg
    (((isCkAlphaLoc_succ_iff_partials hα1.le hV).mp
      (isCkAlphaLoc_of_contDiffOn_infty hα1.le hV hGR (k := k + 2))).2 l)
    (((isCkAlphaLoc_succ_iff_partials hα1.le hV).mp huR3).2 l) fun x hx ↦ ?_
  let γ : ℝ → Fin n → Fin n → ℂ := fun s i j ↦ leviMatrix u (Φ (x + s • e)) i j
  let D : Fin n → Fin n → ℂ :=
    fun i j ↦ leviMatrix ((fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) (Φ x) i j
  have hcont0 : ContinuousAt (fun s : ℝ ↦ x + s • e) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hline0 : HasDerivAt (fun s : ℝ ↦ x + s • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have hγ_pd : ∀ᶠ s in 𝓝 (0 : ℝ), (Matrix.of (γ s)).PosDef := by
    filter_upwards [hcont0.preimage_mem_nhds (by simpa using hV.mem_nhds hx)] with s hs
    exact hpd (Φ (x + s • e)) hs
  have hγ_deriv : HasDerivAt γ D 0 := by
    have huR3_at : ContDiffAt ℝ 3 uR x := huR3.1.contDiffAt (hV.mem_nhds hx)
    have hpair_deriv (p q : Fin (m + 1)) :
        HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ uR) (x + s • e)
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
          (fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ uR y e)) x
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) 0 := by
      have hfd0 : HasFDerivAt
          (fun y ↦ fderiv ℝ (fderiv ℝ uR) y (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1))
          (((fderiv ℝ (fderiv ℝ (fderiv ℝ uR)) x).flip (EuclideanSpace.single p 1)).flip
            (EuclideanSpace.single q 1)) (x + (0 : ℝ) • e) := by
        simpa using hasFDerivAt_fderiv_fderiv_eval huR3_at
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
      have hval :
          (((fderiv ℝ (fderiv ℝ (fderiv ℝ uR)) x).flip (EuclideanSpace.single p 1)).flip
            (EuclideanSpace.single q 1)) e =
          fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ uR y e)) x
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
        rw [← fderiv_fderiv_fderiv_swap huR3_at,
          (hasFDerivAt_fderiv_fderiv_eval huR3_at _ _).fderiv]
      simpa [Function.comp_def, hval] using hfd0.comp_hasDerivAt 0 hline0
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (((hpair_deriv (idxEquiv hn (i, 0)) (idxEquiv hn (j, 0))).add
        (hpair_deriv (idxEquiv hn (i, 1)) (idxEquiv hn (j, 1)))).div_const 4)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
      (((hpair_deriv (idxEquiv hn (i, 1)) (idxEquiv hn (j, 0))).sub
        (hpair_deriv (idxEquiv hn (i, 0)) (idxEquiv hn (j, 1)))).div_const 4)).mul_const
      Complex.I
    have hcancel : ((fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) ∘ Φ = fun y ↦ fderiv ℝ uR y e := by
      ext y; simp
    convert h1.add h2 using 1
    · ext s; apply Complex.ext
      · simpa [γ, uR, Function.comp_def] using (leviMatrix_entry_eq_real hn u (x + s • e) i j).1
      · simpa [γ, uR, Function.comp_def] using (leviMatrix_entry_eq_real hn u (x + s • e) i j).2
    · apply Complex.ext
      · have h := (leviMatrix_entry_eq_real hn ((fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) x i j).1
        rw [hcancel] at h; simpa [D] using h
      · have h := (leviMatrix_entry_eq_real hn ((fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) x i j).2
        rw [hcancel] at h; simpa [D] using h
  have hJ := hasDerivAt_log_det_re_of_posDef hγ_pd hγ_deriv
  have hG_der : HasDerivAt (fun s : ℝ ↦ GR (x + s • e)) (fderiv ℝ GR x e) 0 := by
    have hdg : HasFDerivAt GR (fderiv ℝ GR x) (x + (0 : ℝ) • e) := by
      simpa using ((hGR.differentiableOn (by simp) x hx).differentiableAt
        (hV.mem_nhds hx)).hasFDerivAt
    simpa [Function.comp_def] using hdg.comp_hasDerivAt 0 hline0
  have hev_log : (fun s : ℝ ↦ Real.log (Matrix.of (γ s)).det.re) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ GR (x + s • e) := by
    filter_upwards [hcont0.preimage_mem_nhds (by simpa using hV.mem_nhds hx)] with s hs
    exact heq (Φ (x + s • e)) hs
  have huniq := hJ.unique (hG_der.congr_of_eventuallyEq hev_log)
  have h_c2 : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ uR y e) (Φ.symm (Φ x)) := by
    rw [Φ.symm_apply_apply]
    exact (((isCkAlphaLoc_succ_iff_partials hα1.le hV).mp huR3).2 l).1.contDiffAt (hV.mem_nhds hx)
  have htr := sum_realEllipticMatFin_fderiv_fderiv hn (leviMatrix u (Φ x))⁻¹
    (f := (fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) (x := x)
    (h_c2.comp (Φ x) (Φ.symm.contDiff.contDiffAt (x := Φ x)))
  have hcancel : ((fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) ∘ Φ = fun y ↦ fderiv ℝ uR y e := by
    ext y; simp
  rw [hcancel] at htr
  change ∑ p, ∑ q, realEllipticMatFin hn (leviMatrix u (Φ x))⁻¹ p q • _ = _
  rw [htr]
  have hγ0 : Matrix.of (γ 0) = leviMatrix u (Φ x) := by ext i j; simp [γ]
  have hD0 : Matrix.of D = leviMatrix ((fun y ↦ fderiv ℝ uR y e) ∘ Φ.symm) (Φ x) := rfl
  rwa [hγ0, hD0] at huniq

/-- **Euclidean Complex Monge–Ampère $C^{2,\alpha} \to C^\infty$ Bootstrap**:
if `u ∈ C^{2,α}_{loc}(U)` (`0 < α < 1`) has positive-definite Levi matrix on open `U ⊆ ℂⁿ`
(`0 < n`) and solves `Real.log (leviMatrix u z).det.re = G z` for smooth `G`, then `u` is
`C^∞` on `U`. -/
theorem complexMongeAmpere_contDiffOn_infty {n : ℕ} (hn : 0 < n) {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {U : Set (EuclideanSpace ℂ (Fin n))} (hU : IsOpen U)
    {u G : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu : IsCkAlphaLoc 2 α u U) (hG : ContDiffOn ℝ ∞ G U)
    (hpd : ∀ z ∈ U, (leviMatrix u z).PosDef)
    (heq : ∀ z ∈ U, Real.log (leviMatrix u z).det.re = G z) :
    ContDiffOn ℝ ∞ u U := by
  set Φ := realCoordFin hn; set V := Φ ⁻¹' U
  have huR3 : IsCkAlphaLoc 3 α (u ∘ Φ) V := complexMongeAmpere_c3alpha hn hα hα1 hU hu hG hpd heq
  have huR_all (k : ℕ) : IsCkAlphaLoc (k + 2) α (u ∘ Φ) V := by
    induction k with
    | zero => exact hu.comp_cle_right Φ.toContinuousLinearEquiv
    | succ k ih =>
      cases k with
      | zero => exact huR3
      | succ k => exact complexMongeAmpere_bootstrap_step hn hα hα1 hU hu hG hpd heq huR3 ih
  have huR_inf : ContDiffOn ℝ ∞ (u ∘ Φ) V :=
    contDiffOn_infty.mpr fun k ↦ (huR_all k).1.of_le (by norm_cast; omega)
  exact (huR_inf.comp Φ.symm.contDiff.contDiffOn fun z hz ↦ by simpa [V] using hz).congr
    fun z _ ↦ by simp

end EuclideanMAHelpers

/-! ### Part 2: Pointwise $C^2$ Levi Form and Manifold Complex Monge–Ampère Bootstrap -/

section ManifoldMABootstrap

/-- Pointwise real `(1, 1)`-form `i∂∂̄ φ` at `x : M` for a (potentially non-smooth) real function
`φ : M → ℝ`, defined in the preferred holomorphic chart `extChartAt 𝓘(ℂ, E) x`. On `C²` functions
it evaluates on `![v, w]` to `2 * (leviForm (φ ∘ e_x⁻¹) (e_x x) v w).im` and agrees pointwise with
`(realIDelDelBar E φ).1 x` when `φ` is smooth. -/
def leviTwoForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (φ : M → ℝ) (x : M) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ :=
  let H : E →L[ℝ] E →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm)) (extChartAt 𝓘(ℂ, E) x x)
  AlternatingMap.mkContinuous
    { toFun := fun v : Fin 2 → E ↦
        (2 : ℝ)⁻¹ * (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0))
      map_update_add' := fun v i a b ↦ by fin_cases i <;> simp <;> ring
      map_update_smul' := fun v i r a ↦ by fin_cases i <;> simp [smul_comm Complex.I r] <;> ring
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
          (simp only [Fin.mk_zero, Fin.mk_one] at hv; rw [hv]; ring) }
    ‖H‖ fun v ↦ by
      change |(2 : ℝ)⁻¹ * (H (Complex.I • v 0) (v 1) - H (Complex.I • v 1) (v 0))| ≤ _
      rw [Fin.prod_univ_two, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)]
      have h1 := H.le_opNorm₂ (Complex.I • v 0) (v 1)
      have h2 := H.le_opNorm₂ (Complex.I • v 1) (v 0)
      simp only [Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul] at h1 h2
      linarith [abs_sub (H (Complex.I • v 0) (v 1)) (H (Complex.I • v 1) (v 0))]

/-- Pointwise evaluation of `leviTwoForm E φ x` on `![v, w]` when `φ` is `C²` in the preferred
chart at `x`. -/
theorem leviTwoForm_eval {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {φ : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x))
    (v w : E) :
    leviTwoForm E φ x ![v, w] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) v w).im := by
  change (2 : ℝ)⁻¹ * (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm))
      (extChartAt 𝓘(ℂ, E) x x) (Complex.I • v) w -
    fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm))
      (extChartAt 𝓘(ℂ, E) x x) (Complex.I • w) v) = _
  rw [im_leviForm_apply, hφ.isSymmSndFDerivAt (by norm_num) (Complex.I • w) v]; ring

/-- Pointwise evaluation of `leviTwoForm E φ x` on `![v, Complex.I • w]` when `φ` is `C²` at
`x`. -/
theorem leviTwoForm_eval_I {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] {φ : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x))
    (v w : E) :
    leviTwoForm E φ x ![v, Complex.I • w] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) v w).re := by
  rw [leviTwoForm_eval hφ v (Complex.I • w), map_smul, smul_eq_mul, Complex.mul_im,
    Complex.I_re, Complex.I_im]; ring

/-- On smooth functions `φ`, `leviTwoForm E φ x` agrees pointwise with
`(realIDelDelBar E φ).1 x`. -/
theorem leviTwoForm_eq_realIDelDelBar {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    leviTwoForm E φ x = (realIDelDelBar E φ).1 x := by
  have hφ : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x).symm)
        (extChartAt 𝓘(ℝ, E) x).target :=
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)
    exact ((contMDiffOn_iff_contDiffOn.mp h1).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))).of_le (by simp)
  ext v
  let v0 : E := v 0; let v1 : E := v 1
  have hv : v = ![v0, v1] := by ext i; fin_cases i <;> rfl
  have hself := congrArg (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![v0, v1])
    (RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 x)
  calc leviTwoForm E φ x v = leviTwoForm E φ x ![v0, v1] := congrArg _ hv
    _ = 2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x).symm) (extChartAt 𝓘(ℂ, E) x x) v0 v1).im :=
        leviTwoForm_eval hφ v0 v1
    _ = RoughForm.inChartAt (realIDelDelBar E φ).1 x (extChartAt 𝓘(ℂ, E) x x) ![v0, v1] :=
        (realIDelDelBar_inChartAt_eval φ x (mem_extChartAt_target x) v0 v1).symm
    _ = (realIDelDelBar E φ).1 x ![v0, v1] := hself
    _ = (realIDelDelBar E φ).1 x v := congrArg _ hv.symm

/-- In any holomorphic preferred chart at `x₀`, pulling back `leviTwoForm E φ (e₀⁻¹ z)` along
`mfderivWithin e₀⁻¹` evaluates on `![v, Complex.I • w]` to
`2 * (leviForm (φ ∘ e₀⁻¹) z v w).re`. -/
private lemma leviTwoForm_pullback_eval_I {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {φ : M → ℝ} (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target)
    (hφ : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z) (v w : E) :
    let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
    let L := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
    ((leviTwoForm E φ y).compContinuousLinearMap L) ![v, Complex.I • w] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v w).re := by
  intro y L
  set e₀ := extChartAt 𝓘(ℂ, E) x₀; set ey := extChartAt 𝓘(ℂ, E) y
  have hy_src : y ∈ e₀.source := e₀.map_target hz
  have hmd_e₀_symm_C : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀.symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) x₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) x₀).mem_nhds hz)
  have hmd_ey_symm_C : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ ey.symm (ey y) :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) y).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) y).mem_nhds (mem_extChartAt_target y))
  have htr_C : ContDiffAt ℂ 2 (ey ∘ e₀.symm) z :=
    (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt (I := 𝓘(ℂ, E))).comp z hmd_e₀_symm_C)).of_le (by simp)
  have htr_inv_C : ContDiffAt ℂ 2 (e₀ ∘ ey.symm) (ey y) := by
    have hy_ch : ey.symm (ey y) ∈ (chartAt E x₀).source := by
      rw [ey.left_inv (mem_extChartAt_source y)]; simpa [e₀, extChartAt_source] using hy_src
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) hy_ch).comp (ey y) hmd_ey_symm_C)).of_le (by simp)
  have hφy : ContDiffAt ℝ 2 (φ ∘ ey.symm) (ey y) := by
    have hsrc : ey.symm (ey y) ∈ e₀.source := by
      rw [ey.left_inv (mem_extChartAt_source y)]; exact hy_src
    have hev : (φ ∘ ey.symm) =ᶠ[𝓝 (ey y)] (φ ∘ e₀.symm) ∘ (e₀ ∘ ey.symm) := by
      filter_upwards [hmd_ey_symm_C.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := 𝓘(ℂ, E)) x₀).mem_nhds hsrc)] with u hu
      simp only [Function.comp_apply, e₀.left_inv hu]
    have hpt : (e₀ ∘ ey.symm) (ey y) = z := by
      change e₀ (ey.symm (ey y)) = z
      rw [ey.left_inv (mem_extChartAt_source y)]; exact e₀.right_inv hz
    exact ((hpt ▸ hφ).comp (ey y) (htr_inv_C.restrict_scalars ℝ)).congr_of_eventuallyEq hev
  have hL_apply (u : E) : (L u : E) = fderiv ℂ (ey ∘ e₀.symm) z u := by
    have h1 : fderiv ℝ (ey ∘ e₀.symm) z u = fderiv ℂ (ey ∘ e₀.symm) z u := by
      rw [(htr_C.differentiableAt (by norm_num)).fderiv_restrictScalars ℝ]; rfl
    have hmd_R : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) x₀).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds hz)).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h3 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (ey ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y) y).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z) :=
      mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E y)) hmd_R
    have h5 : L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
      dsimp only [L]; rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
    have h3u := congrArg (fun T : E →L[ℝ] E ↦ T u) (h3.symm.trans mfderiv_eq_fderiv)
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) y) y)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z) u) =
      fderiv ℝ (ey ∘ e₀.symm) z u at h3u
    rw [mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := y)] at h3u
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z) u = _ at h3u
    rw [← h5] at h3u; exact h3u.trans h1
  let Lv : E := L v; let Lw : E := L w
  have hev_φ : (φ ∘ e₀.symm) =ᶠ[𝓝 z] (φ ∘ ey.symm) ∘ (ey ∘ e₀.symm) := by
    filter_upwards [hmd_e₀_symm_C.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℂ, E)) y).mem_nhds (mem_extChartAt_source y))] with u hu
    simp only [Function.comp_apply, ey.left_inv hu]
  have hlevi_eq : leviForm (φ ∘ e₀.symm) z v w = leviForm (φ ∘ ey.symm) (ey y) Lv Lw := by
    have h1 : leviForm (φ ∘ e₀.symm) z v w = leviForm ((φ ∘ ey.symm) ∘ (ey ∘ e₀.symm)) z v w := by
      simp only [leviForm_def, hev_φ.fderiv.fderiv_eq]
    rw [h1, leviForm_comp_apply (f := φ ∘ ey.symm) (g := ey ∘ e₀.symm) hφy htr_C v w]
    change leviForm (φ ∘ ey.symm) (ey y) (fderiv ℂ (ey ∘ e₀.symm) z v)
      (fderiv ℂ (ey ∘ e₀.symm) z w) = _
    rw [← hL_apply v, ← hL_apply w]
  have hpair : (fun i : Fin 2 ↦ L (![v, Complex.I • w] i)) =
      (![Lv, Complex.I • Lw] : Fin 2 → TangentSpace 𝓘(ℝ, E) y) := by
    ext i; fin_cases i
    · rfl
    · change (L (Complex.I • w) : E) = Complex.I • Lw
      rw [hL_apply (Complex.I • w), map_smul]; exact congrArg (Complex.I • ·) (hL_apply w).symm
  calc ((leviTwoForm E φ y).compContinuousLinearMap L) ![v, Complex.I • w]
      = leviTwoForm E φ y (fun i : Fin 2 ↦ L (![v, Complex.I • w] i)) := rfl
    _ = leviTwoForm E φ y ![Lv, Complex.I • Lw] := congrArg _ hpair
    _ = 2 * (leviForm (φ ∘ ey.symm) (ey y) Lv Lw).re := leviTwoForm_eval_I hφy Lv Lw
    _ = 2 * (leviForm (φ ∘ e₀.symm) z v w).re := by rw [hlevi_eq]

/-- **Manifold Complex Monge–Ampère $C^{2,\alpha} \to C^\infty$ Bootstrap**:
on a finite-dimensional complex manifold `M` with Kähler form `σ`, if `φ : M → ℝ` is locally
`C^{2,α}` (`0 < α < 1`) in every preferred holomorphic chart, `F` is smooth, and at every `x : M`
the real `(1, 1)`-form `ω_φ(x) := σ.1 x + leviTwoForm E φ x` is strictly positive and solves
`(ω_φ x).wedgePow n = Real.exp (F x) • (σ.1 x).wedgePow n` (`n = Module.finrank ℂ E`), then `φ`
is `C^∞` on `M`. -/
theorem SmoothTwoForm.IsKahler.contMDiff_infty_of_mongeAmpere_c2alpha
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {φ : M → ℝ} (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hφ_reg : ∀ x₀ : M, IsCkAlphaLoc 2 α (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (extChartAt 𝓘(ℂ, E) x₀).target)
    (hpos : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 →
      0 < (σ.1 x + leviTwoForm E φ x)
        ![v, SmoothAlmostComplexStructure.ofComplexManifold E M x v])
    (hMA : ∀ x : M, (σ.1 x + leviTwoForm E φ x).wedgePow (Module.finrank ℂ E) =
      Real.exp (F x) • (σ.1 x).wedgePow (Module.finrank ℂ E)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set n := Module.finrank ℂ E
  have hcont_of_chart (x₀ : M)
      (hcd : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ x₀)) :
      ContinuousAt φ x₀ := by
    have hev : φ =ᶠ[𝓝 x₀] (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘ extChartAt 𝓘(ℝ, E) x₀ := by
      filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x₀).mem_nhds
        (mem_extChartAt_source x₀)] with y hy
      simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact (hcd.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀)).congr hev.symm
  by_cases hn0 : n = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hn0
    intro x₀
    have hconst : ∀ z : E, (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z = φ x₀ := fun z ↦ by
      rw [Subsingleton.elim z (extChartAt 𝓘(ℝ, E) x₀ x₀), Function.comp_apply,
        (extChartAt 𝓘(ℝ, E) x₀).left_inv (mem_extChartAt_source x₀)]
    refine contMDiffAt_iff.mpr ⟨hcont_of_chart x₀ ((hφ_reg x₀).1.contDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀).mem_nhds (mem_extChartAt_target x₀))), ?_⟩
    simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_def, id_eq]
      using (contDiffAt_const (c := φ x₀).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hconst)).contDiffWithinAt
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    intro x₀; set z₀ : E := extChartAt 𝓘(ℂ, E) x₀ x₀
    obtain ⟨R, ρ, hR, hcb_tgt, hρ_sm, hρ_eq⟩ := hσ.exists_local_kahlerPotential x₀
    let eC : EuclideanSpace ℂ (Fin n) ≃L[ℂ] E :=
      ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).trans
        (Module.finBasis ℂ E).equivFun.symm).toContinuousLinearEquiv
    let eR : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E :=
      { (eC.toLinearEquiv.restrictScalars ℝ) with
        continuous_toFun := eC.continuous_toFun, continuous_invFun := eC.continuous_invFun }
    have heR_I (w : EuclideanSpace ℂ (Fin n)) : eR (Complex.I • w) = Complex.I • eR w :=
      map_smul eC Complex.I w
    set U : Set (EuclideanSpace ℂ (Fin n)) := eR ⁻¹' ball z₀ (4 * R)
    have hU : IsOpen U := isOpen_ball.preimage eR.continuous
    set φ_ch : E → ℝ := φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
    set u₀ : EuclideanSpace ℂ (Fin n) → ℝ := ρ ∘ eR
    set u : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ u₀ y + φ_ch (eR y)
    have hball_tgt : ball z₀ (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target :=
      ball_subset_closedBall.trans hcb_tgt
    have hu_reg : IsCkAlphaLoc 2 α u U :=
      (isCkAlphaLoc_of_contDiffOn_infty hα1.le hU (hρ_sm.comp eR.contDiff).contDiffOn).add hU
        (((hφ_reg x₀).mono isOpen_ball hball_tgt).comp_cle_right eR)
    have hL_props (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) (v : EuclideanSpace ℂ (Fin n)) :
        (v ≠ 0 → mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
          (eR y) (eR v) ≠ 0) ∧
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
          (eR y) (Complex.I • eR v) =
        SmoothAlmostComplexStructure.ofComplexManifold E M
          ((extChartAt 𝓘(ℝ, E) x₀).symm (eR y))
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
            (eR y) (eR v)) := by
      have hytgt : eR y ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hball_tgt hy
      refine ⟨fun hv h0 ↦ ?_, (mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hytgt
        Complex.I (eR v)).trans (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _).symm⟩
      have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (eR y) :=
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hytgt)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hmd2 := mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (extChartAt_source 𝓘(ℝ, E) x₀ ▸
        (extChartAt 𝓘(ℝ, E) x₀).map_target hytgt)
      have hL_eq : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (range 𝓘(ℝ, E)) (eR y) =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (eR y) := by
        rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      have hev : (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 (eR y)] id :=
        Filter.eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hytgt)
          fun w hw ↦ (extChartAt 𝓘(ℝ, E) x₀).right_inv hw
      have hval : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (eR y)) (eR v) = eR v := by
        rw [mfderiv_eq_fderiv, hev.fderiv_eq, fderiv_id]; rfl
      rw [mfderiv_comp (eR y) hmd2 hmd1] at hval
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (eR y)))
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (eR y)) (eR v)) = eR v at hval
      rw [← hL_eq, h0, map_zero] at hval
      exact hv (eR.injective (hval.symm.trans (map_zero eR).symm))
    have hcomp₀ (y v w : EuclideanSpace ℂ (Fin n)) :
        leviForm u₀ y v w = leviForm ρ (eR y) (eR v) (eR w) := by
      have h := leviForm_comp_apply (f := ρ) (g := eC) (hρ_sm.contDiffAt.of_le (by simp))
        (eC.contDiff.contDiffAt (x := y)) v w
      rw [eC.hasFDerivAt.fderiv] at h; exact h
    have hcompφ (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) (v w : EuclideanSpace ℂ (Fin n)) :
        leviForm (φ_ch ∘ eR) y v w = leviForm φ_ch (eR y) (eR v) (eR w) := by
      have hφ_c2 : ContDiffAt ℝ 2 φ_ch (eR y) :=
        (hφ_reg x₀).1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hball_tgt hy))
      have h := leviForm_comp_apply (f := φ_ch) (g := eC) hφ_c2
        (eC.contDiff.contDiffAt (x := y)) v w
      rw [eC.hasFDerivAt.fderiv] at h; exact h
    have hpair_J (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) (v : EuclideanSpace ℂ (Fin n)) :
        (fun j : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (range 𝓘(ℝ, E)) (eR y) (![eR v, Complex.I • eR v] j)) =
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
            (eR y) (eR v),
          SmoothAlmostComplexStructure.ofComplexManifold E M
            ((extChartAt 𝓘(ℝ, E) x₀).symm (eR y))
            (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
              (eR y) (eR v))] := by
      ext j; fin_cases j
      · rfl
      · exact (hL_props y hy v).2
    have hpd_u₀ (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) : (leviMatrix u₀ y).PosDef := by
      have hH : (leviMatrix u₀ y).IsHermitian :=
        isHermitian_leviMatrix ((hρ_sm.comp eR.contDiff).contDiffAt.of_le (by simp))
      refine hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
      set v := hH.eigenvectorBasis i; rw [hH.eigenvalues_eq i, RCLike.re_eq_complex_re]
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at h1; norm_num at h1
      rw [← leviForm_eq_dotProduct_leviMatrix u₀ y v v, hcomp₀]
      have htame := (SmoothTwoForm.tames_iff.mp hσ.tames) ((extChartAt 𝓘(ℝ, E) x₀).symm (eR y))
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (eR y) (eR v))
        ((hL_props y hy v).1 hv_ne)
      have hin := hρ_eq (eR y) hy (eR v) (eR v)
      rw [RoughForm.inChartAt_apply, hpair_J y hy v] at hin
      rw [SmoothBundleForm.eval₂_apply] at htame; dsimp only at hin htame; linarith
    have hadd_levi (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) (v w : EuclideanSpace ℂ (Fin n)) :
        (leviForm u y v w).re = (leviForm u₀ y v w).re + (leviForm (φ_ch ∘ eR) y v w).re := by
      have hfd : fderiv ℝ (fderiv ℝ u) y =
          fderiv ℝ (fderiv ℝ u₀) y + fderiv ℝ (fderiv ℝ (φ_ch ∘ eR)) y := by
        have hφe_cd : ContDiffOn ℝ 2 (φ_ch ∘ eR) U :=
          (hφ_reg x₀).1.comp eR.contDiff.contDiffOn fun z hz ↦ hball_tgt hz
        have hev : fderiv ℝ u =ᶠ[𝓝 y] fun y' ↦ fderiv ℝ u₀ y' + fderiv ℝ (φ_ch ∘ eR) y' := by
          filter_upwards [hU.mem_nhds hy] with y' hy'
          exact fderiv_fun_add ((hρ_sm.comp eR.contDiff).differentiable (by simp) y')
            ((hφe_cd.differentiableOn (by norm_num) y' hy').differentiableAt (hU.mem_nhds hy'))
        rw [hev.fderiv_eq]
        exact fderiv_fun_add
          (((hρ_sm.comp eR.contDiff).fderiv_right (m := 1) (by simp)).differentiable (by simp) y)
          (((hφe_cd.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero y hy
            ).differentiableAt (hU.mem_nhds hy))
      simp only [re_leviForm_apply, hfd, add_apply]; ring
    have hpd_u (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) : (leviMatrix u y).PosDef := by
      have hH : (leviMatrix u y).IsHermitian :=
        isHermitian_leviMatrix (hu_reg.1.contDiffAt (hU.mem_nhds hy))
      refine hH.posDef_iff_eigenvalues_pos.mpr fun i ↦ ?_
      set v := hH.eigenvectorBasis i; rw [hH.eigenvalues_eq i, RCLike.re_eq_complex_re]
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
        rw [h0, norm_zero] at h1; norm_num at h1
      have hφ_c2 : ContDiffAt ℝ 2 φ_ch (eR y) :=
        (hφ_reg x₀).1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hball_tgt hy))
      rw [← leviForm_eq_dotProduct_leviMatrix u y v v, hadd_levi y hy v v, hcomp₀, hcompφ y hy]
      have h1 := hρ_eq (eR y) hy (eR v) (eR v)
      rw [RoughForm.inChartAt_apply, hpair_J y hy v] at h1
      have h2 := leviTwoForm_pullback_eval_I x₀ (hball_tgt hy) hφ_c2 (eR v) (eR v)
      change (leviTwoForm E φ ((extChartAt 𝓘(ℝ, E) x₀).symm (eR y)))
        (fun j : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
          (range 𝓘(ℝ, E)) (eR y) (![eR v, Complex.I • eR v] j)) =
        2 * (leviForm φ_ch (eR y) (eR v) (eR v)).re at h2
      rw [hpair_J y hy v] at h2
      have hpos' := hpos ((extChartAt 𝓘(ℝ, E) x₀).symm (eR y))
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (eR y) (eR v))
        ((hL_props y hy v).1 hv_ne)
      simp only [ContinuousAlternatingMap.add_apply] at hpos'
      dsimp only at h1 h2 hpos'; linarith
    set G : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun y ↦ Real.log (leviMatrix u₀ y).det.re + (F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (eR y)
    have hdet₀_pos (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ U) :
        0 < (leviMatrix u₀ y).det.re := by
      have hpd0 := hpd_u₀ y hy
      rw [hpd0.1.det_eq_prod_eigenvalues]
      change 0 < (∏ i, ((hpd0.1.eigenvalues i : ℝ) : ℂ)).re
      rw [← Complex.ofReal_prod, Complex.ofReal_re]
      exact Finset.prod_pos fun i _ ↦ hpd0.eigenvalues_pos i
    have hG_sm : ContDiffOn ℝ ∞ G U := by
      have hdet_sm : ContDiff ℝ ∞ (fun y ↦ (leviMatrix u₀ y).det.re) := by
        have hA_sm (i j : Fin n) : ContDiff ℝ ∞ (fun y ↦ leviMatrix u₀ y i j) := by
          have hD2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u₀)) :=
            ((hρ_sm.comp eR.contDiff).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
              (by simp)
          have hpair (a b : EuclideanSpace ℂ (Fin n)) :
              ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fderiv ℝ u₀) y a b) :=
            (hD2.clm_apply contDiff_const).clm_apply contDiff_const
          have heq_A : (fun y ↦ leviMatrix u₀ y i j) = fun y ↦
              Complex.ofRealCLM ((fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) +
                fderiv ℝ (fderiv ℝ u₀) y (Complex.I • EuclideanSpace.single i 1)
                  (Complex.I • EuclideanSpace.single j 1)) / 4) +
              Complex.ofRealCLM ((fderiv ℝ (fderiv ℝ u₀) y (Complex.I • EuclideanSpace.single i 1)
                  (EuclideanSpace.single j 1) -
                fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1)
                  (Complex.I • EuclideanSpace.single j 1)) / 4) * Complex.I := by
            ext y; apply Complex.ext <;>
              simp [leviMatrix_apply, re_leviForm_apply, im_leviForm_apply]
          rw [heq_A]
          exact (Complex.ofRealCLM.contDiff.comp (((hpair _ _).add (hpair _ _)).div_const 4)).add
            ((Complex.ofRealCLM.contDiff.comp (((hpair _ _).sub (hpair _ _)).div_const 4)).mul
              contDiff_const)
        have hdet : (fun y ↦ (leviMatrix u₀ y).det) = fun y ↦
            ∑ σ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, leviMatrix u₀ y (σ i) i := by
          ext y; exact Matrix.det_apply' _
        have hcd_c : ContDiff ℝ ∞ (fun y ↦ (leviMatrix u₀ y).det) := by
          rw [hdet]; refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
          have hprod : ∀ s : Finset (Fin n),
              ContDiff ℝ ∞ (fun y ↦ ∏ i ∈ s, leviMatrix u₀ y (σ i) i) := by
            classical
            intro s; induction s using Finset.induction_on with
            | empty => simpa using contDiff_const
            | insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hA_sm (σ a) a).mul ih
          exact hprod Finset.univ
        exact Complex.reCLM.contDiff.comp hcd_c
      have hF_sm : ContDiffOn ℝ ∞ (F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
          (extChartAt 𝓘(ℂ, E) x₀).target :=
        contMDiffOn_iff_contDiffOn.mp
          (F.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      exact (hdet_sm.contDiffOn.log fun y hy ↦ (hdet₀_pos y hy).ne').add
        (hF_sm.comp eR.contDiff.contDiffOn fun y hy ↦ hball_tgt hy)
    have heq_u : ∀ y ∈ U, Real.log (leviMatrix u y).det.re = G y := fun y hy ↦ by
      let L := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (eR y)
      let x := (extChartAt 𝓘(ℝ, E) x₀).symm (eR y)
      let ω₀ : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
        (σ.1 x).compContinuousLinearMap (L.comp eR.toContinuousLinearMap)
      let ω₁ : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
        (σ.1 x + leviTwoForm E φ x).compContinuousLinearMap (L.comp eR.toContinuousLinearMap)
      have hφ_c2 : ContDiffAt ℝ 2 φ_ch (eR y) :=
        (hφ_reg x₀).1.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds (hball_tgt hy))
      have hpair_eR (v w : EuclideanSpace ℂ (Fin n)) :
          (fun j : Fin 2 ↦ (L.comp eR.toContinuousLinearMap) (![v, Complex.I • w] j)) =
            (fun j : Fin 2 ↦ L (![eR v, Complex.I • eR w] j)) := by
        ext j; fin_cases j
        · rfl
        · change L (eR (Complex.I • w)) = L (Complex.I • eR w); rw [heR_I]
      have hω₀_rep (v w : EuclideanSpace ℂ (Fin n)) :
          ω₀ ![v, Complex.I • w] =
            2 * (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp w)).re := by
        rw [← leviForm_eq_dotProduct_leviMatrix u₀ y v w, hcomp₀, ← hρ_eq (eR y) hy (eR v) (eR w),
          RoughForm.inChartAt_apply]
        exact congrArg (σ.1 x) (hpair_eR v w)
      have hω₁_rep (v w : EuclideanSpace ℂ (Fin n)) :
          ω₁ ![v, Complex.I • w] =
            2 * (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp w)).re := by
        have hpull := leviTwoForm_pullback_eval_I x₀ (hball_tgt hy) hφ_c2 (eR v) (eR w)
        dsimp only at hpull
        rw [← leviForm_eq_dotProduct_leviMatrix u y v w, hadd_levi y hy v w, mul_add,
          leviForm_eq_dotProduct_leviMatrix u₀ y v w, ← hω₀_rep v w, hcompφ y hy, ← hpull]
        simp only [ω₁, ω₀, ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.add_apply]
        exact congrArg ((σ.1 x) _ + ·) (congrArg (leviTwoForm E φ x) (hpair_eR v w))
      have hwp₀ := wedgePow_eq_factorial_mul_two_pow_mul_det_re ω₀ (hpd_u₀ y hy).1 (hpd_u₀ y hy)
        hω₀_rep
      have hwp₁ := wedgePow_eq_factorial_mul_two_pow_mul_det_re ω₁ (hpd_u y hy).1 (hpd_u y hy)
        hω₁_rep
      have hwp_eq : ω₁.wedgePow n = Real.exp (F x) • ω₀.wedgePow n := by
        rw [show ω₁.wedgePow n = ((σ.1 x + leviTwoForm E φ x).wedgePow n).compContinuousLinearMap
              (L.comp eR.toContinuousLinearMap) from
            (ContinuousAlternatingMap.wedgePow_compContinuousLinearMap _ _ n).symm,
          show ω₀.wedgePow n = ((σ.1 x).wedgePow n).compContinuousLinearMap
              (L.comp eR.toContinuousLinearMap) from
            (ContinuousAlternatingMap.wedgePow_compContinuousLinearMap _ _ n).symm, hMA x]; rfl
      have hval := congrArg (fun A : EuclideanSpace ℂ (Fin n) [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦
        A (fun r : Fin (2 * n) ↦
          let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
          if p.2 = 0 then EuclideanSpace.single p.1 (1 : ℂ)
          else Complex.I • EuclideanSpace.single p.1 (1 : ℂ))) hwp_eq
      rw [hwp₁, ContinuousAlternatingMap.smul_apply, hwp₀, smul_eq_mul] at hval
      have hdet_eq : (leviMatrix u y).det.re = Real.exp (F x) * (leviMatrix u₀ y).det.re :=
        mul_left_cancel₀ (by positivity : ((n.factorial : ℝ) * (2 : ℝ) ^ n) ≠ 0) (by linarith)
      rw [hdet_eq, Real.log_mul (Real.exp_pos _).ne' (hdet₀_pos y hy).ne', Real.log_exp]
      dsimp [G, x]; ring
    have hu_inf := complexMongeAmpere_contDiffOn_infty hn hα hα1 hU hu_reg hG_sm hpd_u heq_u
    have hφ_inf : ContDiffOn ℝ ∞ φ_ch (ball z₀ (4 * R)) :=
      ((hu_inf.sub (hρ_sm.comp eR.contDiff).contDiffOn).comp eR.symm.contDiff.contDiffOn
        fun z hz ↦ by
          simpa only [U, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz).congr
        fun z _ ↦ by
          dsimp [u, u₀]; simp only [ContinuousLinearEquiv.apply_symm_apply]; ring
    have hφ_at : ContDiffAt ℝ ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀ x₀) :=
      hφ_inf.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
    exact contMDiffAt_iff.mpr ⟨hcont_of_chart x₀ (hφ_at.of_le (by simp)), by
      simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_def, id_eq]
        using hφ_at.contDiffWithinAt⟩

end ManifoldMABootstrap
end TauCeti
end
