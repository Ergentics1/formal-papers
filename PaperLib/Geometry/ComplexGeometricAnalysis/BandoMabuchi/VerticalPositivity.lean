/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.RankOneWedge
public import PaperLib.Geometry.Complex.Automorphism

import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Vertical Semipositivity, Volume Ratio Variation, and Aubin Energy Coercivity

Under standard Lean axioms, manifold consequences of rank-1 `(1, 1)`-form positivity
(`RankOneWedge.lean`):
1. Eigenvalue product formula for `volumeRatioFun`, multiplicativity `volumeRatioFun_mul`, and
   first variation `d/ds|_{s=0} log (volRatio(σ, σ_{φ + s v})) = (1/2) Δ_{σ_φ} v`.
2. Pointwise nonnegativity of `(dv ∧ realHalfDC v) ∧ τ_0 ∧ ⋯ ∧ τ_{n-2}`, yielding unconditional
   all-dimension `IsArchimedeanVerticallySemipositive` on `σ.kahlerPotentials`.
3. Pointwise wedge-trace identity `(dv ∧ realHalfDC v) ∧ τ^m = ((m! / 2) ‖∇_τ v‖²) • τ.volumeForm`,
   energy coercivity `(1 / (2 n)) ∫ ‖∇_{σ_φ} (φ - ψ)‖² dV_{σ_φ} ≤ I_σ(φ, ψ)`, Calabi `t = 0`
   Monge–Ampère uniqueness, and the `dim_ℂ M = 0` base case of Bando–Mabuchi.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

section ManifoldPositivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma hasDerivAt_prod_one_add_mul {ι : Type*} (s : Finset ι) (lam : ι → ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∏ j ∈ s, (1 + t * lam j)) (∑ j ∈ s, lam j) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | insert a s ha ih =>
    have hfa : HasDerivAt (fun t : ℝ ↦ 1 + t * lam a) (lam a) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (lam a)).const_add (1 : ℝ)
      simpa only [one_mul, id_eq] using h
    have hmul := hfa.mul ih
    simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one, one_mul] at hmul
    rw [Finset.sum_insert ha]
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
    exact Finset.prod_insert ha

/-- **Eigenvalue product formula for `volumeRatioFun`**: if `c` is a `σ`-unitary basis at `x`
diagonalizing a `J`-invariant two-form `η` with eigenvalues `lam`, then
`volumeRatioFun σ η hn x = ∏ j, lam j`. -/
theorem volumeRatioFun_eq_prod_eigenvalues {σ η : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M)
    {c : Module.Basis (Fin n) ℂ E} {lam : Fin n → ℝ}
    (hc00 : ∀ i j, σ.eval₂ x (c i) (c j) = 0)
    (hc11 : ∀ i j, σ.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hc01 : ∀ i j, σ.eval₂ x (c i) (Complex.I • c j) = if i = j then 1 else 0)
    (hη00 : ∀ i j, η.eval₂ x (c i) (c j) = 0)
    (hη11 : ∀ i j, η.eval₂ x (Complex.I • c i) (Complex.I • c j) = 0)
    (hη01 : ∀ i j, η.eval₂ x (c i) (Complex.I • c j) = if i = j then lam i else 0) :
    volumeRatioFun σ η hn x = ∏ j : Fin n, lam j := by
  have hσ_diag : formAt σ x = ∑ j : Fin n, (1 : ℝ) • rankOneForm (c.coord j) :=
    eq_sum_rankOneForm_of_diagonal c (formAt σ x) (fun _ ↦ 1)
      (fun i j ↦ (formAt_eval₂ σ x (c i) (c j)).trans (hc00 i j))
      (fun i j ↦ (formAt_eval₂ σ x (Complex.I • c i) (Complex.I • c j)).trans (hc11 i j))
      (fun i j ↦ (formAt_eval₂ σ x (c i) (Complex.I • c j)).trans (hc01 i j))
  have hη_diag : formAt η x = ∑ j : Fin n, lam j • rankOneForm (c.coord j) :=
    eq_sum_rankOneForm_of_diagonal c (formAt η x) lam
      (fun i j ↦ (formAt_eval₂ η x (c i) (c j)).trans (hη00 i j))
      (fun i j ↦ (formAt_eval₂ η x (Complex.I • c i) (Complex.I • c j)).trans (hη11 i j))
      (fun i j ↦ (formAt_eval₂ η x (c i) (Complex.I • c j)).trans (hη01 i j))
  have hratio : formAt (η.volumeForm n) x (unitaryRealBasis (E := E) c) =
      volumeRatioFun σ η hn x * formAt (σ.volumeForm n) x (unitaryRealBasis (E := E) c) := by
    have h := congrArg (fun A : E [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A (unitaryRealBasis (E := E) c))
      (volumeForm_eq_volumeRatioFun_smul hσ hn (τ := η) x)
    exact h
  have hvol_eval (ρ : SmoothTwoForm 𝓘(ℝ, E) M) (w : Fin n → ℝ)
      (hρ : formAt ρ x = ∑ j : Fin n, w j • rankOneForm (c.coord j)) :
      formAt (ρ.volumeForm n) x (unitaryRealBasis (E := E) c) = ∏ j : Fin n, w j := by
    rw [formAt_volumeForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      formAt_wedgePow, hρ, altWedgeProd_const_sum_rankOneForm c w]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  rw [hvol_eval η lam hη_diag, hvol_eval σ (fun _ ↦ 1) hσ_diag, Finset.prod_const_one, mul_one]
    at hratio
  exact hratio.symm

/-- Multiplicativity of `volumeRatioFun` across three two-forms (`σ, τ` Kähler). -/
theorem volumeRatioFun_mul {σ τ η : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hτ : τ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    volumeRatioFun σ η hn x = volumeRatioFun σ τ hn x * volumeRatioFun τ η hn x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have h1 : (η.volumeForm n).1 x =
      (volumeRatioFun σ τ hn x * volumeRatioFun τ η hn x) • (σ.volumeForm n).1 x :=
    calc (η.volumeForm n).1 x
        = volumeRatioFun τ η hn x • (τ.volumeForm n).1 x :=
          volumeForm_eq_volumeRatioFun_smul hτ hn (τ := η) x
      _ = volumeRatioFun τ η hn x • (volumeRatioFun σ τ hn x • (σ.volumeForm n).1 x) := by
          rw [volumeForm_eq_volumeRatioFun_smul hσ hn (τ := τ) x]
      _ = (volumeRatioFun σ τ hn x * volumeRatioFun τ η hn x) • (σ.volumeForm n).1 x := by
          rw [smul_smul, mul_comm (volumeRatioFun τ η hn x)]
  have h3 := volumeForm_eq_volumeRatioFun_smul hσ hn (τ := η) x
  have hdiff : (volumeRatioFun σ η hn x -
      volumeRatioFun σ τ hn x * volumeRatioFun τ η hn x) • (σ.volumeForm n).1 x = 0 := by
    rw [sub_smul, ← h3, ← h1, sub_self]
  have hne : (σ.volumeForm n).1 x ≠ 0 := hσ.isNondegenerate.volumeForm_apply_ne_zero
    ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)

/-- **First variation of the log Monge–Ampère volume ratio**:
`d/ds|_{s=0} log (volRatio(σ, σ_{φ + s v})(x)) = (1/2) Δ_{σ_φ} v(x)`. -/
theorem hasDerivAt_log_volumeRatioFun {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    HasDerivAt
      (fun s : ℝ ↦ Real.log (volumeRatioFun σ (σ.perturbedForm (φ + s • v)) hn x))
      ((2⁻¹ : ℝ) * kahlerLaplacian ((hσ.isKahler_perturbedForm_iff φ).mpr hφ) v x) 0 := by
  let τ := σ.perturbedForm φ
  let hτ : τ.IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  obtain ⟨c, lam, hc00, hc11, hc01, hη00, hη11, hη01⟩ :=
    exists_simultaneousUnitaryBasis hτ (invariant_realIDelDelBar v) hn x
  have hpert (s : ℝ) : σ.perturbedForm (φ + s • v) = τ + s • realIDelDelBar E v := by
    dsimp only [τ]
    rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def, map_add, map_smul]
    abel
  have hvr (s : ℝ) : volumeRatioFun σ (σ.perturbedForm (φ + s • v)) hn x =
      volumeRatioFun σ τ hn x * ∏ j : Fin n, (1 + s * lam j) := by
    rw [volumeRatioFun_mul hσ hτ hn x]
    congr 1
    refine volumeRatioFun_eq_prod_eigenvalues hτ hn x hc00 hc11 hc01
      (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j ↦ ?_)
    · let u : TangentSpace 𝓘(ℝ, E) x := c i
      let w : TangentSpace 𝓘(ℝ, E) x := c j
      change (σ.perturbedForm (φ + s • v)).eval₂ x u w = 0
      rw [hpert s, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul,
        hc00, hη00]; ring
    · let u : TangentSpace 𝓘(ℝ, E) x := Complex.I • c i
      let w : TangentSpace 𝓘(ℝ, E) x := Complex.I • c j
      change (σ.perturbedForm (φ + s • v)).eval₂ x u w = 0
      rw [hpert s, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul,
        hc11, hη11]; ring
    · let u : TangentSpace 𝓘(ℝ, E) x := c i
      let w : TangentSpace 𝓘(ℝ, E) x := Complex.I • c j
      change (σ.perturbedForm (φ + s • v)).eval₂ x u w = if i = j then 1 + s * lam i else 0
      rw [hpert s, SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul, hc01, hη01]
      by_cases hij : i = j <;> simp [hij]
  have hprod_deriv : HasDerivAt (fun s : ℝ ↦ ∏ j : Fin n, (1 + s * lam j))
      (∑ j : Fin n, lam j) 0 :=
    hasDerivAt_prod_one_add_mul Finset.univ lam
  have hmul_deriv : HasDerivAt
      (fun s : ℝ ↦ volumeRatioFun σ τ hn x * ∏ j : Fin n, (1 + s * lam j))
      (volumeRatioFun σ τ hn x * ∑ j : Fin n, lam j) 0 :=
    hprod_deriv.const_mul (volumeRatioFun σ τ hn x)
  have hpos : volumeRatioFun σ τ hn x ≠ 0 := (volumeRatioFun_pos hσ hτ hn x).ne'
  have hlog_deriv : HasDerivAt
      (fun s : ℝ ↦ Real.log (volumeRatioFun σ τ hn x * ∏ j : Fin n, (1 + s * lam j)))
      ((volumeRatioFun σ τ hn x * ∑ j : Fin n, lam j) /
        (volumeRatioFun σ τ hn x * ∏ j : Fin n, (1 + (0 : ℝ) * lam j))) 0 :=
    hmul_deriv.log (by simp [hpos])
  have hsum_eq : ∑ j : Fin n, lam j = (2⁻¹ : ℝ) * kahlerLaplacian hτ v x := by
    have htr := sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian hτ v x hc00 hc11 hc01
    rw [← htr]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa using (hη01 j j).symm
  have hsimp : (volumeRatioFun σ τ hn x * ∑ j : Fin n, lam j) /
      (volumeRatioFun σ τ hn x * ∏ j : Fin n, (1 + (0 : ℝ) * lam j)) =
      (2⁻¹ : ℝ) * kahlerLaplacian hτ v x := by
    simp only [zero_mul, add_zero, Finset.prod_const_one, mul_one,
      mul_div_cancel_left₀ _ hpos, hsum_eq]
  rw [hsimp] at hlog_deriv
  have hfg : (fun s : ℝ ↦ Real.log (volumeRatioFun σ (σ.perturbedForm (φ + s • v)) hn x)) =ᶠ[𝓝 0]
      (fun s : ℝ ↦ Real.log (volumeRatioFun σ τ hn x * ∏ j : Fin n, (1 + s * lam j))) :=
    Filter.Eventually.of_forall fun s ↦ congrArg Real.log (hvr s)
  exact hlog_deriv.congr_of_eventuallyEq hfg

/-- The `ℂ`-linear functional `f_v(u) = ⟨dv(u), -dv(I • u)⟩` whose rank-1 `(1, 1)`-form is
`2 (dv ∧ realHalfDC v)` at `x`. -/
def gradComplexLinear (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : E →ₗ[ℂ] ℂ where
  toFun u := ⟨mvfderiv 𝓘(ℝ, E) v x u, -mvfderiv 𝓘(ℝ, E) v x (Complex.I • u)⟩
  map_add' u₁ u₂ := by
    let dv : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, E) v x
    apply Complex.ext
    · change dv (u₁ + u₂) = dv u₁ + dv u₂
      exact dv.map_add u₁ u₂
    · change -dv (Complex.I • (u₁ + u₂)) = -dv (Complex.I • u₁) + -dv (Complex.I • u₂)
      rw [smul_add, dv.map_add]; ring
  map_smul' z u := by
    let dv : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, E) v x
    have hzu : z • u = z.re • u + z.im • (Complex.I • u) := by
      have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
      conv_lhs => rw [hz]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hIzu : Complex.I • (z • u) = (-z.im) • u + z.re • (Complex.I • u) := by
      rw [hzu, smul_add, smul_comm Complex.I (z.re : ℝ), smul_comm Complex.I (z.im : ℝ),
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, ← neg_smul, add_comm]
    apply Complex.ext
    · simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_re]
      change dv (z • u) = z.re * dv u - z.im * (-dv (Complex.I • u))
      rw [hzu, dv.map_add, dv.map_smul, dv.map_smul, smul_eq_mul, smul_eq_mul]; ring
    · simp only [RingHom.id_apply, smul_eq_mul, Complex.mul_im]
      change -dv (Complex.I • (z • u)) = z.re * (-dv (Complex.I • u)) + z.im * dv u
      rw [hIzu, dv.map_add, dv.map_smul, dv.map_smul, smul_eq_mul, smul_eq_mul]; ring

theorem wedge_du_realHalfDC_eq_half_rankOneForm (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    formAt (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v)) x =
      (2⁻¹ : ℝ) • rankOneForm (gradComplexLinear v x) := by
  ext w
  let w0 : E := w 0
  let w1 : E := w 1
  have hw : w = ![w0, w1] := (FinVec.etaExpand_eq w).symm
  rw [hw, formAt_wedge, ContinuousAlternatingMap.wedge_apply_one_one,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, rankOneForm_apply]
  have hdu (u : E) :
      formAt (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) x ![u] =
        mvfderiv 𝓘(ℝ, E) v x u := by
    let u' : TangentSpace 𝓘(ℝ, E) x := u
    change (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)).1 x ![u'] = mvfderiv 𝓘(ℝ, E) v x u'
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    rfl
  have hdc (u : E) :
      formAt (realHalfDC E v) x ![u] = -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) v x (Complex.I • u) := by
    let u' : TangentSpace 𝓘(ℝ, E) x := u
    change (realHalfDC E v).1 x ![u'] = -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) v x (Complex.I • u)
    rw [realHalfDC_apply]
    have hJ : (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x u' =
        Complex.I • u := SmoothAlmostComplexStructure.ofComplexManifold_apply x u
    dsimp only [Matrix.cons_val_zero]
    rw [hJ]
  rw [hdu w0, hdu w1, hdc w0, hdc w1]
  dsimp only [gradComplexLinear, LinearMap.coe_mk, AddHom.coe_mk]
  ring

/-- Pointwise nonnegativity of `(dv ∧ realHalfDC v) ∧ τ_0 ∧ ⋯ ∧ τ_{n-2}` on positively oriented
complex bases when every `τ_i` is Kähler. -/
theorem wedge_du_realHalfDC_wedgeProd_nonneg {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (τ : Fin m → SmoothTwoForm 𝓘(ℝ, E) M)
    (hτ : ∀ i, (τ i).IsKahlerForm E) (x : M)
    (b : Module.Basis (Fin (2 * (m + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hb : b.orientation = (complexOrientationFin E M hm).orientationAt x) :
    0 ≤ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge
          (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v))
          (SmoothTwoForm.wedgeProd τ))).1 x b := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let c₀ : Module.Basis (Fin (m + 1)) ℂ E := Module.finBasisOfFinrankEq ℂ E hm
  let b₀ : Module.Basis (Fin (2 * (m + 1))) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    unitaryRealBasis (E := E) c₀
  have hb₀_orient : b₀.orientation = (complexOrientationFin E M hm).orientationAt x :=
    unitaryRealBasis_orientation hm c₀ x
  have hdet_pos : 0 < b₀.det b :=
    (b₀.orientation_eq_iff_det_pos b).mp (hb₀_orient.trans hb.symm)
  set Ω := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
    (SmoothForm.wedge
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v))
      (SmoothTwoForm.wedgeProd τ))
  have hb_eval : Ω.1 x b = b₀.det b * formAt Ω x (unitaryRealBasis (E := E) c₀) := by
    have heq := (formAt Ω x).toAlternatingMap.eq_smul_basis_det (unitaryRealBasis (E := E) c₀)
    have hval := congrArg (fun A : E [⋀^Fin (2 * (m + 1))]→ₗ[ℝ] ℝ ↦ A b) heq
    change Ω.1 x b = formAt Ω x (unitaryRealBasis (E := E) c₀) * b₀.det b at hval
    linarith
  rw [hb_eval]
  refine mul_nonneg hdet_pos.le ?_
  have hbasis_i : ∀ i : Fin m, ∃ c : Module.Basis (Fin (m + 1)) ℂ E,
      formAt (τ i) x = ∑ j : Fin (m + 1), rankOneForm (c.coord j) := fun i ↦ by
    obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis (hτ i) hm x
    refine ⟨c, ?_⟩
    simpa only [one_smul] using eq_sum_rankOneForm_of_diagonal c (formAt (τ i) x) (fun _ ↦ 1)
      (fun p q ↦ (formAt_eval₂ (τ i) x (c p) (c q)).trans (hc00 p q))
      (fun p q ↦ (formAt_eval₂ (τ i) x (Complex.I • c p) (Complex.I • c q)).trans (hc11 p q))
      (fun p q ↦ (formAt_eval₂ (τ i) x (c p) (Complex.I • c q)).trans (hc01 p q))
  choose ci hci using hbasis_i
  have hΩ_eq : formAt Ω x (unitaryRealBasis (E := E) c₀) =
      (2⁻¹ : ℝ) * altWedgeProd (E := E)
        (Fin.snoc (fun i : Fin m ↦ ∑ j : Fin (m + 1), rankOneForm ((ci i).coord j))
          (rankOneForm (gradComplexLinear v x))) (unitaryRealBasis (E := E) c₀) := by
    rw [formAt_cast_apply, formAt_wedge, wedge_du_realHalfDC_eq_half_rankOneForm,
      formAt_wedgeProd, ContinuousAlternatingMap.wedge_smul_left,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    congr 1
    rw [ContinuousAlternatingMap.wedge_comm, altWedgeProd_succ, Fin.init_snoc, Fin.snoc_last]
    have hpow : (-1 : ℝ) ^ (2 * (2 * m)) = 1 := by
      rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow, one_smul]
    simp_rw [hci]
    congr 1
  rw [hΩ_eq]
  refine mul_nonneg (by positivity) ?_
  let F : Fin (m + 1) → Fin (m + 1) → (E →ₗ[ℂ] ℂ) := fun i j ↦
    Fin.lastCases (gradComplexLinear v x) (fun k ↦ (ci k).coord j) i
  let w : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j ↦
    Fin.lastCases (if j = 0 then 1 else 0) (fun _ ↦ 1) i
  have hsnoc_eq : Fin.snoc (fun i : Fin m ↦ ∑ j : Fin (m + 1), rankOneForm ((ci i).coord j))
      (rankOneForm (gradComplexLinear v x)) =
      fun i : Fin (m + 1) ↦ ∑ j : Fin (m + 1), w i j • rankOneForm (F i j) := by
    funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
    · simp [Fin.snoc_castSucc, w, F]
    · simp [Fin.snoc_last, w, F]
  rw [hsnoc_eq, altWedgeProd_sum, continuousAlternatingMap_sum_apply]
  refine Finset.sum_nonneg fun g _ ↦ ?_
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine mul_nonneg ?_ (altWedgeProd_rankOneForm_nonneg c₀ fun i ↦ F i (g i))
  refine Finset.prod_nonneg fun i _ ↦ ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
  · simp [w]
  · simp only [w, Fin.lastCases_last]; split_ifs <;> norm_num

/-- **Unconditional all-dimension vertical semipositivity on `σ.kahlerPotentials`**:
for every Kähler form `σ` on a compact Hausdorff complex manifold of ANY complex dimension `n`,
`σ.IsArchimedeanVerticallySemipositive hn σ.kahlerPotentials`. -/
theorem isArchimedeanVerticallySemipositive_kahlerPotentials [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) :
    σ.IsArchimedeanVerticallySemipositive hn σ.kahlerPotentials := by
  rw [SmoothTwoForm.isArchimedeanVerticallySemipositive_def]
  intro hn1 v φ hφ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  set o := complexOrientationFin E M hn
  let Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) :=
    SmoothTwoForm.wedgeProd (fun i : Fin m ↦ σ.perturbedForm (φ i))
  have hΘ_closed : Θ.IsClosed :=
    SmoothTwoForm.wedgeProd_isClosed fun i ↦
      ((hσ.isKahler_perturbedForm_iff (φ i)).mpr (hφ i)).isClosed
  let W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v)
  let W₂ : SmoothForm 𝓘(ℝ, E) M ℝ 2 := SmoothForm.funSMulₗ v (realIDelDelBar E v)
  have hex : SmoothForm.wedge W₁ Θ + SmoothForm.wedge W₂ Θ ∈ exactForms 𝓘(ℝ, E) M (2 + 2 * m) := by
    rw [← LinearMap.map_add₂, ← funSMul_realHalfDC_mextDeriv v v]
    exact SmoothForm.wedge_mem_exactForms_of_left_mem
      (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
      ((mem_closedForms 𝓘(ℝ, E) Θ).mpr (Θ.isClosed_def.mp hΘ_closed))
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  have hcast_ex : L (SmoothForm.wedge W₁ Θ) + L (SmoothForm.wedge W₂ Θ) ∈
      exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
    rw [← map_add]; exact cast_mem_exactForms _ hex
  have hint_ex : integralTopForm o (L (SmoothForm.wedge W₁ Θ) + L (SmoothForm.wedge W₂ Θ)).1 = 0 :=
    integralTopForm_eq_zero_of_mem_exactForms (by omega) o hcast_ex
  have hsum_int : integralTopForm o (L (SmoothForm.wedge W₁ Θ)).1 +
      integralTopForm o (L (SmoothForm.wedge W₂ Θ)).1 = 0 := by
    rw [← integralTopForm_add_of_compactSpace o
      ((L (SmoothForm.wedge W₁ Θ)).isSmoothForm.of_le bot_le)
      ((L (SmoothForm.wedge W₂ Θ)).isSmoothForm.of_le bot_le), ← Submodule.coe_add, hint_ex]
  change 0 ≤ -integralTopForm o (L (SmoothForm.wedge W₂ Θ)).1
  rw [show -integralTopForm o (L (SmoothForm.wedge W₂ Θ)).1 =
      integralTopForm o (L (SmoothForm.wedge W₁ Θ)).1 by linarith]
  have : NeZero (2 * (m + 1)) := ⟨by omega⟩
  refine integralTopForm_nonneg o fun x b hb ↦ ?_
  exact wedge_du_realHalfDC_wedgeProd_nonneg hn v
    (fun i : Fin m ↦ σ.perturbedForm (φ i))
    (fun i ↦ (hσ.isKahler_perturbedForm_iff (φ i)).mpr (hφ i)) x b hb

/-- Pointwise wedge-trace identity for `(dv ∧ realHalfDC v) ∧ τ^m`:
`(dv ∧ realHalfDC v) ∧ τ^m = ((m! / 2) * ‖∇_τ v‖_τ^2) • τ.volumeForm (m + 1)`. -/
theorem wedge_du_realHalfDC_wedgePow_eq {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge
          (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v))
          (τ.wedgePow m))).1 x =
      ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
        ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)‖ ^ 2) •
        (τ.volumeForm (m + 1)).1 x := by
  intro _
  let W₁ : SmoothTwoForm 𝓘(ℝ, E) M :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v)
  have hW₁_inv : W₁.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
    rw [SmoothTwoForm.invariant_iff]
    intro y u w
    let u' : E := u
    let w' : E := w
    have hJu : (SmoothAlmostComplexStructure.ofComplexManifold E M y u) = Complex.I • u' :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply y u'
    have hJw : (SmoothAlmostComplexStructure.ofComplexManifold E M y w) = Complex.I • w' :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply y w'
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hJu, hJw]
    change formAt W₁ y ![Complex.I • u', Complex.I • w'] = formAt W₁ y ![u', w']
    rw [wedge_du_realHalfDC_eq_half_rankOneForm, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, smul_eq_mul, rankOneForm_apply,
      rankOneForm_apply, map_smul, map_smul]
    simp only [smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im]
    ring
  obtain ⟨c, lam, hc00, hc11, hc01, hw00, hw11, hw01⟩ :=
    exists_simultaneousUnitaryBasis hτ hW₁_inv hm x
  have hτ_diag : formAt τ x = ∑ j : Fin (m + 1), rankOneForm (c.coord j) := by
    simpa only [one_smul] using eq_sum_rankOneForm_of_diagonal c (formAt τ x) (fun _ ↦ 1)
      (fun i j ↦ (formAt_eval₂ τ x (c i) (c j)).trans (hc00 i j))
      (fun i j ↦ (formAt_eval₂ τ x (Complex.I • c i) (Complex.I • c j)).trans (hc11 i j))
      (fun i j ↦ (formAt_eval₂ τ x (c i) (Complex.I • c j)).trans (hc01 i j))
  have hW₁_diag : formAt W₁ x = ∑ j : Fin (m + 1), lam j • rankOneForm (c.coord j) :=
    eq_sum_rankOneForm_of_diagonal c (formAt W₁ x) lam
      (fun i j ↦ (formAt_eval₂ W₁ x (c i) (c j)).trans (hw00 i j))
      (fun i j ↦ (formAt_eval₂ W₁ x (Complex.I • c i) (Complex.I • c j)).trans (hw11 i j))
      (fun i j ↦ (formAt_eval₂ W₁ x (c i) (Complex.I • c j)).trans (hw01 i j))
  have hsum_lam : ∑ j : Fin (m + 1), lam j =
      (2⁻¹ : ℝ) * ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)‖ ^ 2 := by
    rw [norm_sq_kahlerGradient_eq_sum hτ v x hc00 hc11 hc01, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : formAt W₁ x ![c j, Complex.I • c j] = lam j := by
      have h := (formAt_eval₂ W₁ x (c j) (Complex.I • c j)).trans (hw01 j j)
      simpa only [↓reduceIte] using h
    rw [wedge_du_realHalfDC_eq_half_rankOneForm, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, rankOneForm_apply, map_smul] at hj
    simp only [smul_eq_mul, Complex.I_mul_re, Complex.I_mul_im] at hj
    have hre : (gradComplexLinear v x (c j)).re = mvfderiv 𝓘(ℝ, E) v x (c j) := rfl
    have him : (gradComplexLinear v x (c j)).im = -mvfderiv 𝓘(ℝ, E) v x (Complex.I • c j) := rfl
    rw [hre, him] at hj
    linarith
  let b : Module.Basis (Fin (2 * (m + 1))) ℝ E := unitaryRealBasis (E := E) c
  have hvol_b : formAt (τ.volumeForm (m + 1)) x b = 1 := by
    rw [formAt_volumeForm, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      formAt_wedgePow, hτ_diag]
    have h1 := altWedgeProd_const_sum_rankOneForm c (fun _ ↦ 1)
    simp only [one_smul, Finset.prod_const_one, mul_one] at h1
    rw [h1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  let Ω := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1)) (SmoothForm.wedge W₁ (τ.wedgePow m))
  have hlhs_b : formAt Ω x b = (m.factorial : ℝ) * ∑ j : Fin (m + 1), lam j := by
    rw [formAt_cast_apply, formAt_wedge, formAt_wedgePow, hW₁_diag, hτ_diag]
    exact altWedgeProd_diag_wedge_unit_pow c lam
  ext u
  let u' : Fin (2 * (m + 1)) → E := u
  have h1 := (formAt Ω x).toAlternatingMap.eq_smul_basis_det b
  have h2 := (formAt (τ.volumeForm (m + 1)) x).toAlternatingMap.eq_smul_basis_det b
  have hu1 := congrArg (fun A : E [⋀^Fin (2 * (m + 1))]→ₗ[ℝ] ℝ ↦ A u') h1
  have hu2 := congrArg (fun A : E [⋀^Fin (2 * (m + 1))]→ₗ[ℝ] ℝ ↦ A u') h2
  change formAt Ω x u' = formAt Ω x b * b.det u' at hu1
  change formAt (τ.volumeForm (m + 1)) x u' = formAt (τ.volumeForm (m + 1)) x b * b.det u' at hu2
  change formAt Ω x u' =
    ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
      ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric)
        (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)‖ ^ 2) *
      formAt (τ.volumeForm (m + 1)) x u'
  rw [hu1, hu2, hvol_b, hlhs_b, hsum_lam]
  ring

private theorem archimedeanAubinI_eq_sum_wedge [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials) :
    σ.archimedeanAubinI hm φ ψ =
      ((m + 1).factorial : ℝ)⁻¹ * ∑ k : Fin (m + 1),
        integralTopForm (complexOrientationFin E M hm)
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 + 2 * m = 2 * (m + 1))
            (SmoothForm.wedge
              (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (φ - ψ)))
                (realHalfDC E (φ - ψ)))
              (SmoothTwoForm.wedgeProd (fun i : Fin m ↦
                if i.val < k.val then σ.perturbedForm φ else σ.perturbedForm ψ)))).1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let τ₁ := σ.perturbedForm φ
  let τ₂ := σ.perturbedForm ψ
  let hτ₁ : τ₁.IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let hτ₂ : τ₂.IsKahlerForm E := (hσ.isKahler_perturbedForm_iff ψ).mpr hψ
  set v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ - ψ
  set o := complexOrientationFin E M hm
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  let Θ (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) :=
    SmoothTwoForm.wedgeProd (fun i : Fin m ↦ if i.val < k.val then τ₁ else τ₂)
  have hΘ_closed (k : Fin (m + 1)) : (Θ k).IsClosed :=
    SmoothTwoForm.wedgeProd_isClosed fun i ↦ by
      split_ifs
      · exact hτ₁.isClosed
      · exact hτ₂.isClosed
  have htelesc : τ₂.wedgePow (m + 1) - τ₁.wedgePow (m + 1) =
      -∑ k : Fin (m + 1), L (SmoothForm.wedge (realIDelDelBar E v) (Θ k)) := by
    have hdiff : τ₂ - τ₁ = -realIDelDelBar E v := by
      simp only [τ₁, τ₂, SmoothTwoForm.perturbedForm_def, v, map_sub]
      abel
    have hstep (k : Fin (m + 1)) :
        SmoothTwoForm.wedgeProd (fun i : Fin (m + 1) ↦ if i.val < k.val then τ₁ else τ₂) -
        SmoothTwoForm.wedgeProd (fun i : Fin (m + 1) ↦ if i.val < k.val + 1 then τ₁ else τ₂) =
        -L (SmoothForm.wedge (realIDelDelBar E v) (Θ k)) := by
      let base : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
        fun i ↦ if i.val < k.val then τ₁ else τ₂
      have hupd1 : (fun i : Fin (m + 1) ↦ if i.val < k.val then τ₁ else τ₂) =
          Function.update base k τ₂ := by
        funext i; by_cases hik : i = k
        · subst hik; simp [base]
        · simp [base, hik]
      have hupd2 : (fun i : Fin (m + 1) ↦ if i.val < k.val + 1 then τ₁ else τ₂) =
          Function.update base k τ₁ := by
        funext i; by_cases hik : i = k
        · subst hik; simp [base]
        · rw [Function.update_of_ne hik]; dsimp only [base]
          have hval : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
          by_cases hlt : i.val < k.val
          · have hlt' : i.val < k.val + 1 := by omega
            simp only [hlt, hlt', ↓reduceIte]
          · have hlt' : ¬ i.val < k.val + 1 := by omega
            simp only [hlt, hlt', ↓reduceIte]
      rw [hupd1, hupd2]
      have hsub := SmoothTwoForm.wedgeProd_update_add base k τ₁ (τ₂ - τ₁)
      rw [add_sub_cancel] at hsub
      rw [hsub, add_sub_cancel_left, hdiff]
      have hperm := SmoothTwoForm.wedgeProd_comp_perm
        (Function.update base k (-realIDelDelBar E v))
        (Equiv.swap (0 : Fin (m + 1)) k)
      rw [← hperm]
      have hcons : (Function.update base k (-realIDelDelBar E v)) ∘
          Equiv.swap (0 : Fin (m + 1)) k =
          Fin.cons (-realIDelDelBar E v) (fun i : Fin m ↦ if i.val < k.val then τ₁ else τ₂) := by
        funext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j
          have h0 : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
          by_cases hjk : j.succ = k
          · subst hjk
            simp only [Function.comp_apply, Equiv.swap_apply_right, Function.update_of_ne h0.symm,
              Fin.cons_succ, base]
            simp
          · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h0 hjk,
              Function.update_of_ne hjk, Fin.cons_succ, base]
            have hne : j.val + 1 ≠ k.val := fun h ↦ hjk (Fin.ext h)
            by_cases hlt : j.val < k.val
            · have hlt' : j.succ.val < k.val := by simp; omega
              simp only [hlt, hlt', ↓reduceIte]
            · have hlt' : ¬ j.succ.val < k.val := by simp; omega
              simp only [hlt, hlt', ↓reduceIte]
      rw [hcons, SmoothTwoForm.wedgeProd_cons]
      change L (SmoothForm.wedge (-realIDelDelBar E v) (Θ k)) =
        -L (SmoothForm.wedge (realIDelDelBar E v) (Θ k))
      rw [LinearMap.map_neg₂, map_neg]
    let W (j : ℕ) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
      SmoothTwoForm.wedgeProd (fun i : Fin (m + 1) ↦ if i.val < j then τ₁ else τ₂)
    have hW0 : W 0 = τ₂.wedgePow (m + 1) := by
      have h0 : (fun i : Fin (m + 1) ↦ if i.val < 0 then τ₁ else τ₂) = fun _ ↦ τ₂ :=
        funext fun i ↦ by simp
      dsimp only [W]
      rw [h0, SmoothTwoForm.wedgeProd_const]
    have hWlast : W (m + 1) = τ₁.wedgePow (m + 1) := by
      have hall : (fun i : Fin (m + 1) ↦ if i.val < m + 1 then τ₁ else τ₂) = fun _ ↦ τ₁ :=
        funext fun i ↦ by simp [i.isLt]
      dsimp only [W]
      rw [hall, SmoothTwoForm.wedgeProd_const]
    have hsum_neg : ∑ k : Fin (m + 1), (W k.val - W (k.val + 1)) =
        τ₂.wedgePow (m + 1) - τ₁.wedgePow (m + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ W j - W (j + 1)) (m + 1)]
      have htel := Finset.sum_range_sub W (m + 1)
      have hneg := congrArg Neg.neg htel
      rw [neg_sub, ← Finset.sum_neg_distrib] at hneg
      simpa only [neg_sub, hW0, hWlast] using hneg
    rw [← hsum_neg, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hstep k
  let W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v)
  have hstokes (k : Fin (m + 1)) :
      -integralTopForm o
          (L (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v)) (Θ k))).1 =
        integralTopForm o (L (SmoothForm.wedge W₁ (Θ k))).1 := by
    have hex : SmoothForm.wedge W₁ (Θ k) +
        SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v)) (Θ k) ∈
        exactForms 𝓘(ℝ, E) M (2 + 2 * m) := by
      rw [← LinearMap.map_add₂, ← funSMul_realHalfDC_mextDeriv v v]
      exact SmoothForm.wedge_mem_exactForms_of_left_mem
        (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
        ((mem_closedForms 𝓘(ℝ, E) (Θ k)).mpr ((Θ k).isClosed_def.mp (hΘ_closed k)))
    have hcast_ex : L (SmoothForm.wedge W₁ (Θ k)) +
        L (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v)) (Θ k)) ∈
        exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
      rw [← map_add]; exact cast_mem_exactForms _ hex
    have hint_ex := integralTopForm_eq_zero_of_mem_exactForms (by omega) o hcast_ex
    have hsum_int : integralTopForm o (L (SmoothForm.wedge W₁ (Θ k))).1 +
        integralTopForm o (L (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v))
          (Θ k))).1 = 0 := by
      rw [← integralTopForm_add_of_compactSpace o
        ((L (SmoothForm.wedge W₁ (Θ k))).isSmoothForm.of_le bot_le)
        ((L (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v))
          (Θ k))).isSmoothForm.of_le bot_le), ← Submodule.coe_add, hint_ex]
    linarith
  let term (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) :=
    L (SmoothForm.wedge (SmoothForm.funSMulₗ v (realIDelDelBar E v)) (Θ k))
  rw [SmoothTwoForm.archimedeanAubinI_def, htelesc, map_neg, map_sum]
  congr 1
  have hcoef : (∑ k : Fin (m + 1),
      SmoothForm.funSMulₗ v (L (SmoothForm.wedge (realIDelDelBar E v) (Θ k)))) =
      ∑ k : Fin (m + 1), term k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext x u
    let u' : Fin (2 * (m + 1)) → E := u
    change formAt (SmoothForm.funSMulₗ v (L (SmoothForm.wedge (realIDelDelBar E v) (Θ k)))) x u' =
      formAt (term k) x u'
    rw [formAt_funSMul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      formAt_cast_apply, formAt_wedge]
    dsimp only [term]
    rw [formAt_cast_apply, formAt_wedge, formAt_funSMul,
      ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rw [hcoef, Submodule.coe_neg]
  change integralTopForm o (-(∑ k : Fin (m + 1), term k).1) = _
  have hneg_int : integralTopForm o (-(∑ k : Fin (m + 1), term k).1) =
      -integralTopForm o (∑ k : Fin (m + 1), term k).1 := by
    rw [← neg_one_smul ℝ _, integralTopForm_smul, neg_one_mul]
  have hcoe_sum : (∑ k : Fin (m + 1), term k).1 = ∑ k : Fin (m + 1), (term k).1 :=
    map_sum (Submodule.subtype _) term Finset.univ
  rw [hneg_int, hcoe_sum]
  let b_ref : Module.Basis (Fin (2 * (m + 1))) ℝ E :=
    unitaryRealBasis (E := E) (Module.finBasisOfFinrankEq ℂ E hm)
  rw [integralTopForm_sum o (fun k ↦ (term k).1) Finset.univ (fun k _ ↦
      ((term k).isSmoothForm.of_le bot_le).integrableTopForm
        (isClosed_tsupport _).isCompact b_ref), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ hstokes k

/-- **Energy coercivity of Aubin's `I_σ` functional**: for `n = m + 1` and
`φ, ψ ∈ σ.kahlerPotentials`, `(1 / (2 n)) ∫ ‖∇_{σ_φ} (φ - ψ)‖² dV_{σ_φ} ≤ I_σ(φ, ψ)`. -/
theorem integral_norm_sq_kahlerGradient_le_archimedeanAubinI [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    (2 * ((m + 1 : ℕ) : ℝ))⁻¹ *
        ∫ x : KahlerSpace ((hσ.isKahler_perturbedForm_iff φ).mpr hφ),
          ‖Manifold.mgradient 𝓘(ℝ, E) ((φ - ψ) ∘ WithMetric.ofWithMetric) x‖ ^ 2
          ∂kahlerVolume ((hσ.isKahler_perturbedForm_iff φ).mpr hφ) ≤
      σ.archimedeanAubinI hm φ ψ := by
  intro _
  set τ₁ := σ.perturbedForm φ
  set τ₂ := σ.perturbedForm ψ
  set hτ₁ : τ₁.IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  set hτ₂ : τ₂.IsKahlerForm E := (hσ.isKahler_perturbedForm_iff ψ).mpr hψ
  set v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ - ψ
  set o := complexOrientationFin E M hm
  let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
    (by omega : 2 + 2 * m = 2 * (m + 1))
  let W₁ : SmoothForm 𝓘(ℝ, E) M ℝ 2 :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction v)) (realHalfDC E v)
  let Θ (k : Fin (m + 1)) : SmoothForm 𝓘(ℝ, E) M ℝ (2 * m) :=
    SmoothTwoForm.wedgeProd (fun i : Fin m ↦ if i.val < k.val then τ₁ else τ₂)
  have hterm_nn (k : Fin (m + 1)) : 0 ≤ integralTopForm o (L (SmoothForm.wedge W₁ (Θ k))).1 := by
    have : NeZero (2 * (m + 1)) := ⟨by omega⟩
    refine integralTopForm_nonneg o fun x b hb ↦ ?_
    exact wedge_du_realHalfDC_wedgeProd_nonneg hm v
      (fun i : Fin m ↦ if i.val < k.val then τ₁ else τ₂)
      (fun i ↦ by
        split_ifs
        · exact hτ₁
        · exact hτ₂) x b hb
  have hsingle : integralTopForm o (L (SmoothForm.wedge W₁ (Θ (Fin.last m)))).1 ≤
      ∑ k : Fin (m + 1), integralTopForm o (L (SmoothForm.wedge W₁ (Θ k))).1 :=
    Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ (Fin.last m))
  have hΘ_last : Θ (Fin.last m) = τ₁.wedgePow m := by
    have hall : (fun i : Fin m ↦ if i.val < (Fin.last m).val then τ₁ else τ₂) = fun _ ↦ τ₁ :=
      funext fun i ↦ by simp [i.isLt]
    dsimp only [Θ]
    rw [hall, SmoothTwoForm.wedgeProd_const]
  have hgrad_cont : Continuous (fun x : M ↦
      (m.factorial : ℝ) * (2⁻¹ : ℝ) *
        ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric hτ₁.toContMDiffRiemannianMetric x)‖ ^ 2) := by
    have hnorm : Continuous (fun y : KahlerSpace hτ₁ ↦
        ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric) y‖ ^ 2) :=
      Manifold.continuous_norm_sq_mgradient
        ((v.contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp))
    exact continuous_const.mul (hnorm.comp WithMetric.continuous_toWithMetric)
  have hlast_val : integralTopForm o (L (SmoothForm.wedge W₁ (Θ (Fin.last m)))).1 =
      (m.factorial : ℝ) * (2⁻¹ : ℝ) *
        ∫ x : KahlerSpace hτ₁,
          ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂kahlerVolume hτ₁ := by
    rw [hΘ_last]
    have hfun : (L (SmoothForm.wedge W₁ (τ₁.wedgePow m))).1 =
        fun x ↦ ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
          ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric)
            (WithMetric.toWithMetric hτ₁.toContMDiffRiemannianMetric x)‖ ^ 2) •
          (τ₁.volumeForm (m + 1)).1 x :=
      funext fun x ↦ wedge_du_realHalfDC_wedgePow_eq hm hτ₁ v x
    rw [hfun, integralTopForm_smul_volumeForm_eq_integral_withMetric hτ₁ hm hgrad_cont,
      integral_const_mul]
  rw [archimedeanAubinI_eq_sum_wedge hσ hm hφ hψ]
  calc (2 * ((m + 1 : ℕ) : ℝ))⁻¹ *
        ∫ x : KahlerSpace hτ₁,
          ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric) x‖ ^ 2 ∂kahlerVolume hτ₁
      = ((m + 1).factorial : ℝ)⁻¹ *
          ((m.factorial : ℝ) * (2⁻¹ : ℝ) *
            ∫ x : KahlerSpace hτ₁,
              ‖Manifold.mgradient 𝓘(ℝ, E) (v ∘ WithMetric.ofWithMetric) x‖ ^ 2
              ∂kahlerVolume hτ₁) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have h1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        have h2 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        field_simp [h1, h2]
    _ = ((m + 1).factorial : ℝ)⁻¹ *
          integralTopForm o (L (SmoothForm.wedge W₁ (Θ (Fin.last m)))).1 := by rw [hlast_val]
    _ ≤ ((m + 1).factorial : ℝ)⁻¹ *
          ∑ k : Fin (m + 1), integralTopForm o (L (SmoothForm.wedge W₁ (Θ k))).1 :=
        mul_le_mul_of_nonneg_left hsingle (by positivity)

/-- **Strict positivity / equality case of `archimedeanAubinI`**: on a compact connected Hausdorff
complex manifold, if `φ, ψ ∈ σ.kahlerPotentials` and `I_σ(φ, ψ) = 0`, then `φ - ψ` is constant. -/
theorem eq_const_of_archimedeanAubinI_eq_zero [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials)
    (hI : σ.archimedeanAubinI hn φ ψ = 0) :
    ∃ c : ℝ, ∀ x, φ x - ψ x = c := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  cases n with
  | zero =>
    obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
    refine ⟨φ x₀ - ψ x₀, fun x ↦ ?_⟩
    have hzero : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (φ - ψ) y = 0 := fun y ↦ by
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp
        ((_root_.finrank_real_of_complex E).trans (by simp [hn]))
      ext w
      have hw0 : w = 0 := @Subsingleton.elim E hsub w 0
      rw [hw0, map_zero, zero_apply]
    exact ((φ - ψ).contMDiff.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero hzero
      |>.apply_eq_of_preconnectedSpace x x₀
  | succ m =>
    let hτ₁ := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
    have hle := integral_norm_sq_kahlerGradient_le_archimedeanAubinI hσ hn hφ hψ
    rw [hI] at hle
    have hcoeff_pos : (0 : ℝ) < (2 * ((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    have hint_nn : 0 ≤ ∫ x : KahlerSpace hτ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) ((φ - ψ) ∘ WithMetric.ofWithMetric) x‖ ^ 2
        ∂kahlerVolume hτ₁ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hint_zero : ∫ x : KahlerSpace hτ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) ((φ - ψ) ∘ WithMetric.ofWithMetric) x‖ ^ 2
        ∂kahlerVolume hτ₁ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle hcoeff_pos) hint_nn
    have hmg_cont : Continuous (fun y : KahlerSpace hτ₁ ↦
        ‖Manifold.mgradient 𝓘(ℝ, E) ((φ - ψ) ∘ WithMetric.ofWithMetric) y‖ ^ 2) :=
      Manifold.continuous_norm_sq_mgradient
        (((φ - ψ).contMDiff.comp WithMetric.contMDiff_ofWithMetric).of_le (by simp))
    have hint_int : Integrable (fun y : KahlerSpace hτ₁ ↦
        ‖Manifold.mgradient 𝓘(ℝ, E) ((φ - ψ) ∘ WithMetric.ofWithMetric) y‖ ^ 2)
        (kahlerVolume hτ₁) :=
      hmg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hzero_all : ∀ y : KahlerSpace hτ₁,
        ‖Manifold.mgradient 𝓘(ℝ, E) ((φ - ψ) ∘ WithMetric.ofWithMetric) y‖ ^ 2 = 0 := by
      have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_int).mp hint_zero
      exact fun y ↦ congrFun (Measure.eq_of_ae_eq hae hmg_cont continuous_const) y
    have hmf_zero : ∀ x : M, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (φ - ψ) x = 0 := fun x ↦ by
      set x' : KahlerSpace hτ₁ := WithMetric.toWithMetric hτ₁.toContMDiffRiemannianMetric x
      have h0 := sq_eq_zero_iff.mp (hzero_all x')
      rw [norm_eq_zero, Manifold.mgradient_eq_zero_iff] at h0
      ext w
      let w' : TangentSpace 𝓘(ℝ, E) x' := w
      have hw := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x' →L[ℝ] ℝ ↦ L w') h0
      rw [WithMetric.mvfderiv_comp_ofWithMetric_apply, WithMetric.mfderiv_ofWithMetric_apply] at hw
      exact hw
    obtain ⟨x₀⟩ := ‹ConnectedSpace M›.toNonempty
    refine ⟨φ x₀ - ψ x₀, fun x ↦ ?_⟩
    exact (((φ - ψ).contMDiff.mdifferentiable (by simp)).isLocallyConstant_of_mfderiv_eq_zero
      hmf_zero).apply_eq_of_preconnectedSpace x x₀

/-- **Calabi `t = 0` Monge–Ampère uniqueness**: on a compact connected Hausdorff complex manifold,
if `φ ∈ σ.kahlerPotentials` satisfies `(σ_φ)^n = σ^n` (i.e. `volumeRatioFun = 1`), then `φ` is
constant and `σ.perturbedForm φ = σ`. -/
theorem eq_const_of_volumeRatioFun_eq_one [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hvol : ∀ x, volumeRatioFun σ (σ.perturbedForm φ) hn x = 1) :
    (∃ c : ℝ, ∀ x, φ x = c) ∧ σ.perturbedForm φ = σ := by
  have hwp : (σ.perturbedForm φ).wedgePow n = σ.wedgePow n := by
    have hτ := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
    rw [wedgePow_eq_funSMul_volumeRatio hσ hτ hn]
    ext x v
    simp [SmoothForm.coe_funSMulₗ, hvol x]
  have h0_mem : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ.kahlerPotentials := by
    rw [SmoothTwoForm.mem_kahlerPotentials_iff, SmoothTwoForm.perturbedForm_zero]
    exact hσ.tames
  have hI : σ.archimedeanAubinI hn φ 0 = 0 := by
    rw [SmoothTwoForm.archimedeanAubinI_def, SmoothTwoForm.perturbedForm_zero, hwp, sub_self,
      map_zero, ZeroMemClass.coe_zero, integralTopForm_zero, mul_zero]
  obtain ⟨c, hc⟩ := eq_const_of_archimedeanAubinI_eq_zero hσ hn hφ h0_mem hI
  have hφc : ∀ x, φ x = c := fun x ↦ by simpa using hc x
  refine ⟨⟨c, hφc⟩, ?_⟩
  have heq : φ = ContMDiffMap.const c := ContMDiffMap.ext hφc
  rw [heq, SmoothTwoForm.perturbedForm_const]

/-- **Base case `dim_ℂ M = 0` of Bando–Mabuchi uniqueness**: when `Module.finrank ℂ E = 0`, every
two-form on `M` vanishes, so `σ₁ = σ₂` and `Diffeomorph.refl` lies in `Aut₀(M)`. -/
theorem bandoMabuchi_of_finrank_eq_zero [CompactSpace M] [T2Space M]
    (h0 : Module.finrank ℂ E = 0) {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} :
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M,
      Φ ∈ PaperLib.Diffeomorph.identityComponent E M ∧
        SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₁ = σ₂ := by
  have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
  refine ⟨Diffeomorph.refl 𝓘(ℂ, E) M ∞, Subgroup.one_mem _, ?_⟩
  ext x v
  have hv0 : v 0 = 0 := @Subsingleton.elim E hsub (v 0) 0
  rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) hv0,
    ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) hv0]

end ManifoldPositivity

end BandoMabuchi
end TauCeti

end
