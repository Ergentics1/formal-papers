/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.ComplexGeometricAnalysis.CalabiYau

import PaperLib.Geometry.ComplexGeometricAnalysis.MongeProof
import PaperLib.Geometry.ComplexGeometricAnalysis.YauCalabiProof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Complex Monge–Ampère Equations: Yau's Prescribed Volume and Aubin–Yau Theorems

This module proves the two canonical complex Monge–Ampère PDE existence and uniqueness theorems
on compact connected Hausdorff complex manifolds — Yau's prescribed-volume Monge–Ampère theorem
(`yau_prescribedVolume_mongeAmpere`) and the Aubin–Yau positive-coefficient Monge–Ampère theorem
(`aubinYau_mongeAmpere_pos`) — together with smooth exponential and Stokes mass-necessity
foundations, standard geometric and analytic consequences (including uniqueness up to constants,
arbitrary target-mean existence, full mass-normalization `Iff`, zero-mean Ricci-flat potential
uniqueness, homothety rigidity for negative Kähler–Einstein metrics, and the canonical injective
homomorphism from biholomorphisms into the Riemannian isometry group), and base-case witnesses
and hypothesis-sharpness counterexamples.

## Main declarations

* Smooth exponential and Stokes foundations:
  `TauCeti.expContMDiffMap`, `TauCeti.expContMDiffMap_def`, `TauCeti.coe_expContMDiffMap`,
  `TauCeti.expContMDiffMap_apply`, `TauCeti.expContMDiffMap_zero`, `TauCeti.expContMDiffMap_const`,
  `TauCeti.expContMDiffMap_add`, `TauCeti.SmoothForm.funSMulₗ_const`,
  `TauCeti.SmoothForm.funSMulₗ_add_left`, `TauCeti.SmoothForm.funSMulₗ_zero_left`,
  `TauCeti.SmoothTwoForm.perturbedForm_perturbedForm`,
  `TauCeti.SmoothTwoForm.perturbedForm_add_const_wedgePow`,
  `TauCeti.SmoothTwoForm.IsKahler.isKahler_perturbedForm_of_mem`,
  `TauCeti.SmoothTwoForm.IsKahler.integralTopForm_exp_wedgePow_eq_of_mongeAmpere`.
* Complex Monge–Ampère existence and uniqueness theorems:
  `TauCeti.SmoothTwoForm.IsKahler.yau_prescribedVolume_mongeAmpere` (Yau 1978, Theorem 1(i)) and
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_mongeAmpere_pos` (Aubin 1976; Yau 1978, Theorem 4(i)).
* Standard consequences:
  `TauCeti.SmoothTwoForm.IsKahler.yau_prescribedVolume_mongeAmpere_unique_up_to_const`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_prescribedVolume_mongeAmpere_existsUnique_of_mean`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_prescribedVolume_mongeAmpere_iff_mass_eq`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_prescribedVolume_mongeAmpere_eq_const_of_F_eq_zero`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_prescribedVolume_mongeAmpere_eq_zero_of_F_eq_zero`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_mongeAmpere_pos_eq_const_of_const`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_ricciFlat_potential_unique_up_to_const`,
  `TauCeti.SmoothTwoForm.IsKahler.yau_calabi_existsUnique_zeroMean_ricciFlat_potential`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_homothety_rigidity_neg`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_homothety_rigidity_curve`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYau_withMetric_inner_mfderiv_eq`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYauAutToIsomHom`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYauAutToIsomHom_apply`,
  `TauCeti.SmoothTwoForm.IsKahler.aubinYauAutToIsomHom_injective`.
* Base-case witnesses and hypothesis-sharpness counterexamples:
  `TauCeti.gaussianComplexTorus_mongeAmpere_witness`,
  `TauCeti.onePoint_mongeAmpere_witness`,
  `TauCeti.onePoint_mongeAmpere_mass_sharpness`,
  `TauCeti.gaussianComplexTorus_aubinYau_lam_zero_sharpness`.
-/

public section
noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

open PaperLib.Geometry.Complex
  (IsKahlerEinstein IsRicciFlat isRicciFlat_iff isKahlerEinstein_smul_of_pos
   sign_eq_of_isKahlerEinstein_of_finrank_eq_one
   gaussianLattice GaussianComplexTorus gaussianTorusKahlerForm isKahler_gaussianTorusKahlerForm)

/-! ### Part 1: Under standard Lean axioms, smooth exponential and Monge–Ampère foundations -/

section SmoothExponential

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiffMap_const_apply (c : ℝ) (x : M) :
    (ContMDiffMap.const c : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) x = c :=
  rfl

/-- The smooth real-valued exponential `x ↦ Real.exp (F x)` of a smooth real function `F`. -/
def expContMDiffMap (F : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.exp (F x), Real.contDiff_exp.contMDiff.comp F.contMDiff⟩

/-- Definitional unfolding of `expContMDiffMap`. -/
theorem expContMDiffMap_def (F : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (expContMDiffMap F : M → ℝ) = fun x ↦ Real.exp (F x) := by
  rw [expContMDiffMap]; rfl

/-- Function coercion of `expContMDiffMap`. -/
@[simp, grind =]
theorem coe_expContMDiffMap (F : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ⇑(expContMDiffMap F) = fun x ↦ Real.exp (F x) :=
  expContMDiffMap_def F

/-- Pointwise evaluation of `expContMDiffMap`. -/
@[simp, grind =]
theorem expContMDiffMap_apply (F : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    expContMDiffMap F x = Real.exp (F x) :=
  congrFun (expContMDiffMap_def F) x

/-- The exponential of the zero smooth function is the constant function `1`. -/
@[simp]
theorem expContMDiffMap_zero :
    expContMDiffMap (0 : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) = ContMDiffMap.const 1 :=
  ContMDiffMap.ext fun _ ↦ by simp [contMDiffMap_const_apply]

/-- The exponential of a constant smooth function `c` is the constant function `Real.exp c`. -/
@[simp]
theorem expContMDiffMap_const (c : ℝ) :
    expContMDiffMap (ContMDiffMap.const c : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) =
      ContMDiffMap.const (Real.exp c) :=
  ContMDiffMap.ext fun _ ↦ by simp [contMDiffMap_const_apply]

/-- Exponential converts addition of smooth real functions to pointwise multiplication. -/
theorem expContMDiffMap_add (F G : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) :
    expContMDiffMap (F + G) = expContMDiffMap F * expContMDiffMap G :=
  ContMDiffMap.ext fun x ↦ Real.exp_add (F x) (G x)

end SmoothExponential

namespace SmoothForm

section FunSMulHelpers

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplying a smooth form by the constant smooth function `c` equals scalar multiplication
`c • α`. -/
@[simp]
theorem funSMulₗ_const {k : ℕ} (c : ℝ) (α : SmoothForm I M F k) :
    SmoothForm.funSMulₗ (ContMDiffMap.const c : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) α = c • α := by
  ext x v; simp [SmoothForm.coe_funSMulₗ, contMDiffMap_const_apply]

/-- Multiplying a smooth form by the zero smooth function gives `0`. -/
@[simp]
theorem funSMulₗ_zero_left {k : ℕ} (α : SmoothForm I M F k) :
    SmoothForm.funSMulₗ (0 : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) α = 0 := by
  ext x v; simp [SmoothForm.coe_funSMulₗ]

/-- Distributivity of `SmoothForm.funSMulₗ` in the smooth function argument. -/
theorem funSMulₗ_add_left {k : ℕ} (f g : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (α : SmoothForm I M F k) :
    SmoothForm.funSMulₗ (f + g) α = SmoothForm.funSMulₗ f α + SmoothForm.funSMulₗ g α := by
  ext x v; simp [SmoothForm.coe_funSMulₗ, add_smul]

end FunSMulHelpers

end SmoothForm

namespace SmoothTwoForm

section PerturbedFormHelpers

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Iterated `i∂∂̄`-perturbation composes by adding smooth potentials. -/
theorem perturbedForm_perturbedForm (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (σ.perturbedForm φ₁).perturbedForm φ₂ = σ.perturbedForm (φ₁ + φ₂) :=
  (σ.perturbedForm_add φ₁ φ₂).symm

/-- Shifting a smooth potential by a real constant leaves the Monge–Ampère wedge power
`(σ.perturbedForm φ)^n` unchanged. -/
theorem perturbedForm_add_const_wedgePow (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) (n : ℕ) :
    (σ.perturbedForm (φ + ContMDiffMap.const c)).wedgePow n =
      (σ.perturbedForm φ).wedgePow n := by
  rw [perturbedForm_add_const]

/-- If `σ` is Kähler and `φ ∈ σ.kahlerPotentials`, then `σ.perturbedForm φ` is Kähler. -/
theorem IsKahler.isKahler_perturbedForm_of_mem [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    (σ.perturbedForm φ).IsKahlerForm E :=
  (hσ.isKahler_perturbedForm_iff φ).mpr hφ

end PerturbedFormHelpers

section StokesNecessity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Integrating a top-degree form multiplied by a real constant pulls the constant out. -/
theorem integralTopForm_funSMul_const {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n))) (c : ℝ) :
    integralTopForm o
        (SmoothForm.funSMulₗ (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
          (σ.wedgePow n)).1 =
      c * integralTopForm o (σ.wedgePow n).1 := by
  rw [SmoothForm.funSMulₗ_const, SmoothForm.smul_toRoughForm, integralTopForm_smul]

/-- Shifting a smooth potential by a real constant shifts its Monge–Ampère integral against `σ^n`
by `c * ∫_M σ^n`. -/
theorem integralTopForm_funSMul_add_const [CompactSpace M] {n : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)))
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) :
    integralTopForm o (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) (σ.wedgePow n)).1 =
      integralTopForm o (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 +
        c * integralTopForm o (σ.wedgePow n).1 := by
  have hsplit : (SmoothForm.funSMulₗ (φ + ContMDiffMap.const c) (σ.wedgePow n)).1 =
      (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 + c • (σ.wedgePow n).1 := by
    rw [SmoothForm.funSMulₗ_add_left, SmoothForm.funSMulₗ_const]
    rfl
  rw [hsplit, integralTopForm_add_of_compactSpace o
    ((SmoothForm.funSMulₗ φ (σ.wedgePow n)).isSmoothForm.of_le bot_le)
    (((σ.wedgePow n).isSmoothForm.smul c).of_le bot_le), integralTopForm_smul]

/-- **standard Lean axioms Stokes mass-normalization necessity**: if a smooth potential `φ`
solves the
prescribed-volume Monge–Ampère equation `(σ_φ)^n = e^F σ^n` on a compact Hausdorff complex manifold
of complex dimension `n ≥ 1`, then `∫_M e^F σ^n = ∫_M σ^n`. -/
theorem IsKahler.integralTopForm_exp_wedgePow_eq_of_mongeAmpere [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {F φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)) :
    integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)).1 =
      integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 := by
  rw [← hMA]
  exact integralTopForm_perturbedForm_wedgePow_eq hn hn1 hσ φ

end StokesNecessity

/-! ### Part 2: Complex Monge–Ampère existence and uniqueness theorems -/

namespace IsKahler

section MongeAmpereTheorems

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Yau's Prescribed-Volume Complex Monge–Ampère Theorem** (S.-T. Yau 1978, *Comm. Pure Appl.
Math.* 31(3), 339–411, Theorem 1(i)): on a compact connected Hausdorff complex manifold `M` of
complex dimension `n ≥ 1` with a Kähler form `σ`, for every smooth real function `F` satisfying the
mass normalization `∫_M e^F σ^n = ∫_M σ^n`, there exists a unique smooth Kähler potential
`φ ∈ σ.kahlerPotentials` with zero Monge–Ampère mean `∫_M φ σ^n = 0` solving
`(σ + i∂∂̄ φ)^n = e^F σ^n`. -/
theorem yau_prescribedVolume_mongeAmpere [FiniteDimensional ℂ E]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hF : integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)).1 =
      integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1) :
    ∃! φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 = 0 ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n) := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  have hV_pos : 0 < integralTopForm o (σ.wedgePow n).1 := hσ.mongeAmpereVolume_pos hn hn1
  obtain ⟨φ_raw, c, hτ_raw, hvol_raw⟩ := TauCeti.exists_mongeAmpere_solution hn1 hn hσ F
  have hφ_raw : φ_raw ∈ σ.kahlerPotentials := (hσ.isKahler_perturbedForm_iff φ_raw).mp hτ_raw
  have hform_raw : (σ.perturbedForm φ_raw).wedgePow n =
      Real.exp c • SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n) := by
    ext x v
    rw [hvol_raw x, Real.exp_add (F x) c, mul_comm (Real.exp (F x)) (Real.exp c), mul_smul]
    simp [SmoothForm.coe_funSMulₗ, expContMDiffMap_apply]
  have hint_raw := congrArg (fun α ↦ integralTopForm o α.1) hform_raw
  rw [integralTopForm_perturbedForm_wedgePow_eq hn hn1 hσ φ_raw, SmoothForm.smul_toRoughForm,
    integralTopForm_smul, hF] at hint_raw
  have hexp_c : Real.exp c = 1 :=
    mul_right_cancel₀ hV_pos.ne' (hint_raw.symm.trans (one_mul _).symm)
  have hc : c = 0 := Real.exp_injective (by simpa using hexp_c)
  have hMA_raw : (σ.perturbedForm φ_raw).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n) := by
    rw [hform_raw, hc, Real.exp_zero, one_smul]
  obtain ⟨c₀, ⟨hφ₀_mem, hint₀⟩, _⟩ := hσ.existsUnique_add_const_integral_eq_zero hn hn1 hφ_raw
  let φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ_raw + ContMDiffMap.const c₀
  have hMA₀ : (σ.perturbedForm φ₀).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n) := by
    dsimp only [φ₀]
    rw [perturbedForm_add_const_wedgePow, hMA_raw]
  refine ⟨φ₀, ⟨hφ₀_mem, hint₀, hMA₀⟩, fun ψ ⟨hψ_mem, hintψ, hMAψ⟩ ↦ ?_⟩
  let τ₀ := σ.perturbedForm φ₀
  have hτ₀ : τ₀.IsKahlerForm E := hσ.isKahler_perturbedForm_of_mem hφ₀_mem
  have hshift : τ₀.perturbedForm (ψ - φ₀) = σ.perturbedForm ψ := by
    dsimp only [τ₀]
    rw [perturbedForm_perturbedForm, add_sub_cancel]
  have hτψ : (τ₀.perturbedForm (ψ - φ₀)).IsKahlerForm E := by
    rw [hshift]
    exact hσ.isKahler_perturbedForm_of_mem hψ_mem
  have hwp_eq : (τ₀.perturbedForm (ψ - φ₀)).wedgePow n = τ₀.wedgePow n := by
    rw [hshift, hMAψ, ← hMA₀]
  obtain ⟨d, hd⟩ := TauCeti.eq_const_of_perturbedForm_wedgePow_eq hτ₀ hn hτψ hwp_eq
  have hψ_eq : ψ = φ₀ + ContMDiffMap.const d := ContMDiffMap.ext fun x ↦ by
    have hx := hd x
    simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_add, Pi.add_apply,
      contMDiffMap_const_apply] at hx ⊢
    linarith
  rw [hψ_eq, integralTopForm_funSMul_add_const o φ₀ d, hint₀, zero_add] at hintψ
  have hd0 : d = 0 := (mul_eq_zero.mp hintψ).resolve_right hV_pos.ne'
  subst hd0
  exact hψ_eq.trans (ContMDiffMap.ext fun x ↦ by simp [contMDiffMap_const_apply])

/-- **Aubin–Yau Positive-Coefficient Complex Monge–Ampère Theorem** (T. Aubin 1976, *C. R. Acad.
Sci. Paris Sér. A-B* 283, A119–A121; S.-T. Yau 1978, *Comm. Pure Appl. Math.* 31(3), 339–411,
Theorem 4(i)): on a compact connected Hausdorff complex manifold `M` of complex dimension `n ≥ 1`
with a Kähler form `σ`, for every `lam > 0` and every smooth real function `F`, there exists a
unique smooth Kähler potential `φ ∈ σ.kahlerPotentials` solving
`(σ + i∂∂̄ φ)^n = e^{lam • φ + F} σ^n`. -/
theorem aubinYau_mongeAmpere_pos [FiniteDimensional ℂ E]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃! φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ (expContMDiffMap (lam • φ + F)) (σ.wedgePow n) := by
  obtain ⟨φ, ⟨hφ, hMA⟩, huniq⟩ :=
    TauCeti.MongeAmpere.aubinYau_mongeAmpere_pos_proof hσ hn hn1 hlam F
  have hexp (ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      (⟨fun x ↦ Real.exp (lam * ψ x + F x),
        Real.contDiff_exp.contMDiff.comp
          ((contMDiff_const.mul ψ.contMDiff).add F.contMDiff)⟩ :
        C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = expContMDiffMap (lam • ψ + F) :=
    ContMDiffMap.ext fun x ↦ by simp [expContMDiffMap_apply]
  rw [hexp φ] at hMA
  exact ⟨φ, ⟨hφ, hMA⟩, fun ψ ⟨hψ, hMAψ⟩ ↦ huniq ψ ⟨hψ, by rwa [hexp ψ]⟩⟩

/-! ### Part 3: Standard corollaries of the complex Monge–Ampère and Aubin–Yau theorems -/

/-- Conjugation group homomorphism transporting biholomorphisms of `M` to biholomorphisms of
`WithMetric g`. -/
private def withMetricBiholomorphConj
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) :
    (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) →*
      (WithMetric g ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ WithMetric g) where
  toFun Φ :=
    let e : WithMetric g ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M :=
      (WithMetric.homeomorph g).pullbackDiffeomorph 𝓘(ℂ, E) ∞
    (e.trans Φ).trans e.symm
  map_one' := Diffeomorph.ext fun x ↦ by
    simp [Homeomorph.coe_pullbackDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
      WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm]
  map_mul' Φ₁ Φ₂ := Diffeomorph.ext fun x ↦ by
    simp [Homeomorph.coe_pullbackDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
      WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm]

variable [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Uniqueness up to additive constants for Yau's Monge–Ampère equation**: any two smooth Kähler
potentials solving `(σ_φ)^n = e^F σ^n` on a compact connected complex manifold differ by a real
constant. -/
theorem yau_prescribedVolume_mongeAmpere_unique_up_to_const (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {F φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    (hMA₁ : (σ.perturbedForm φ₁).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n))
    (hMA₂ : (σ.perturbedForm φ₂).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)) :
    ∃ c : ℝ, φ₁ = φ₂ + ContMDiffMap.const c := by
  have hF := hσ.integralTopForm_exp_wedgePow_eq_of_mongeAmpere hn hn1 hMA₁
  obtain ⟨φ₀, _, huniq⟩ := hσ.yau_prescribedVolume_mongeAmpere hn hn1 F hF
  obtain ⟨c₁, ⟨hφ₁c, hint₁⟩, _⟩ := hσ.existsUnique_add_const_integral_eq_zero hn hn1 hφ₁
  obtain ⟨c₂, ⟨hφ₂c, hint₂⟩, _⟩ := hσ.existsUnique_add_const_integral_eq_zero hn hn1 hφ₂
  have heq₁ : φ₁ + ContMDiffMap.const c₁ = φ₀ :=
    huniq _ ⟨hφ₁c, hint₁, by rw [perturbedForm_add_const_wedgePow, hMA₁]⟩
  have heq₂ : φ₂ + ContMDiffMap.const c₂ = φ₀ :=
    huniq _ ⟨hφ₂c, hint₂, by rw [perturbedForm_add_const_wedgePow, hMA₂]⟩
  refine ⟨c₂ - c₁, ContMDiffMap.ext fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun (heq₁.trans heq₂.symm) x
  simp only [ContMDiffMap.coe_add, Pi.add_apply, contMDiffMap_const_apply] at hx ⊢
  linarith

/-- **Existence and uniqueness with prescribed Monge–Ampère mean `m`**: under the mass
normalization `∫_M e^F σ^n = ∫_M σ^n`, for every target mean `m : ℝ` there exists a unique
`φ ∈ σ.kahlerPotentials` solving `(σ_φ)^n = e^F σ^n` with `∫_M φ σ^n = m * ∫_M σ^n`. -/
theorem yau_prescribedVolume_mongeAmpere_existsUnique_of_mean (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hF : integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)).1 =
      integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1)
    (m : ℝ) :
    ∃! φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 =
          m * integralTopForm
            ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
            (σ.wedgePow n).1 ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n) := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  obtain ⟨φ₀, ⟨hφ₀, hint₀, hMA₀⟩, huniq⟩ := hσ.yau_prescribedVolume_mongeAmpere hn hn1 F hF
  refine ⟨φ₀ + ContMDiffMap.const m,
    ⟨(add_const_mem_kahlerPotentials_iff m).mpr hφ₀, ?_, ?_⟩, fun ψ ⟨hψ, hintψ, hMAψ⟩ ↦ ?_⟩
  · rw [integralTopForm_funSMul_add_const o φ₀ m, hint₀, zero_add]
  · rw [perturbedForm_add_const_wedgePow, hMA₀]
  · have hshift : ψ + ContMDiffMap.const (-m) = φ₀ := by
      refine huniq _ ⟨(add_const_mem_kahlerPotentials_iff (-m)).mpr hψ, ?_, ?_⟩
      · rw [integralTopForm_funSMul_add_const o ψ (-m), hintψ]; ring
      · rw [perturbedForm_add_const_wedgePow, hMAψ]
    refine ContMDiffMap.ext fun x ↦ ?_
    have hx := DFunLike.congr_fun hshift x
    simp only [ContMDiffMap.coe_add, Pi.add_apply, contMDiffMap_const_apply] at hx ⊢
    linarith

/-- **Necessary and sufficient mass condition for Yau's Monge–Ampère equation**: a smooth Kähler
potential `φ ∈ σ.kahlerPotentials` solving `(σ_φ)^n = e^F σ^n` exists if and only if
`∫_M e^F σ^n = ∫_M σ^n`. -/
theorem yau_prescribedVolume_mongeAmpere_iff_mass_eq (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    (∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        φ ∈ σ.kahlerPotentials ∧
          (σ.perturbedForm φ).wedgePow n =
            SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)) ↔
      integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)).1 =
        integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (σ.wedgePow n).1 := by
  refine ⟨fun ⟨_, _, hMA⟩ ↦ hσ.integralTopForm_exp_wedgePow_eq_of_mongeAmpere hn hn1 hMA,
    fun hF ↦ ?_⟩
  obtain ⟨φ, ⟨hφ, _, hMA⟩, _⟩ := hσ.yau_prescribedVolume_mongeAmpere hn hn1 F hF
  exact ⟨φ, hφ, hMA⟩

/-- **Rigidity for `F = 0`**: every smooth Kähler potential `φ ∈ σ.kahlerPotentials` preserving the
Monge–Ampère volume form `(σ_φ)^n = σ^n` is constant. -/
theorem yau_prescribedVolume_mongeAmpere_eq_const_of_F_eq_zero (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : (σ.perturbedForm φ).wedgePow n = σ.wedgePow n) :
    ∃ c : ℝ, φ = ContMDiffMap.const c := by
  have h0 : SmoothForm.funSMulₗ (expContMDiffMap (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯))
      (σ.wedgePow n) = σ.wedgePow n := by
    rw [expContMDiffMap_zero, SmoothForm.funSMulₗ_const, one_smul]
  obtain ⟨c, hc⟩ := hσ.yau_prescribedVolume_mongeAmpere_unique_up_to_const hn hn1 hφ
    hσ.zero_mem_kahlerPotentials (hMA.trans h0.symm)
    (by rw [perturbedForm_zero, h0])
  exact ⟨c, hc.trans (zero_add _)⟩

/-- **Zero-mean rigidity for `F = 0`**: a zero-mean smooth Kähler potential solving `(σ_φ)^n = σ^n`
vanishes identically. -/
theorem yau_prescribedVolume_mongeAmpere_eq_zero_of_F_eq_zero (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hint : integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 = 0)
    (hMA : (σ.perturbedForm φ).wedgePow n = σ.wedgePow n) :
    φ = 0 := by
  obtain ⟨c, rfl⟩ := hσ.yau_prescribedVolume_mongeAmpere_eq_const_of_F_eq_zero hn hn1 hφ hMA
  have hV := hσ.mongeAmpereVolume_pos hn hn1
  rw [integralTopForm_funSMul_const] at hint
  have hc : c = 0 := (mul_eq_zero.mp hint).resolve_right hV.ne'
  subst hc
  exact ContMDiffMap.ext fun _ ↦ rfl

/-- **Constant-right-hand-side solution for Aubin–Yau (`lam > 0`)**: for `F = ContMDiffMap.const c`
and `lam > 0`, the unique smooth Kähler potential solving `(σ_φ)^n = e^{lam • φ + c} σ^n` is the
constant function `-(lam⁻¹ * c)`. -/
theorem aubinYau_mongeAmpere_pos_eq_const_of_const (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (c : ℝ)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (lam • φ + ContMDiffMap.const c)) (σ.wedgePow n)) :
    φ = ContMDiffMap.const (-(lam⁻¹ * c)) := by
  obtain ⟨ψ, _, huniq⟩ := hσ.aubinYau_mongeAmpere_pos hn hn1 hlam (ContMDiffMap.const c)
  have hconst_exp : lam • (ContMDiffMap.const (-(lam⁻¹ * c)) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) +
      ContMDiffMap.const c = 0 := by
    refine ContMDiffMap.ext fun _ ↦ ?_
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
      contMDiffMap_const_apply, smul_eq_mul, ContMDiffMap.coe_zero, Pi.zero_apply]
    field_simp [hlam.ne']
    ring
  have hconst_sol : (σ.perturbedForm (ContMDiffMap.const (-(lam⁻¹ * c)))).wedgePow n =
      SmoothForm.funSMulₗ
        (expContMDiffMap (lam • ContMDiffMap.const (-(lam⁻¹ * c)) + ContMDiffMap.const c))
        (σ.wedgePow n) := by
    rw [perturbedForm_const, hconst_exp, expContMDiffMap_zero, SmoothForm.funSMulₗ_const, one_smul]
  exact (huniq φ ⟨hφ, hMA⟩).trans
    (huniq _ ⟨hσ.const_mem_kahlerPotentials _, hconst_sol⟩).symm

/-- **Uniqueness up to constants for Ricci-flat Kähler potentials**: on a compact connected
Hausdorff complex manifold of complex dimension `n ≥ 1`, any two smooth Kähler potentials for `σ`
whose perturbed Kähler forms are Ricci-flat differ by a real constant. -/
theorem yau_calabi_ricciFlat_potential_unique_up_to_const (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials)
    (hRF₁ : IsRicciFlat (hσ.isKahler_perturbedForm_of_mem hφ₁))
    (hRF₂ : IsRicciFlat (hσ.isKahler_perturbedForm_of_mem hφ₂)) :
    ∃ c : ℝ, φ₁ = φ₂ + ContMDiffMap.const c := by
  have hτ₁ : (σ.perturbedForm φ₁).IsKahlerForm E := hσ.isKahler_perturbedForm_of_mem hφ₁
  have hτ₂ : (σ.perturbedForm φ₂).IsKahlerForm E := hσ.isKahler_perturbedForm_of_mem hφ₂
  have hshift : (σ.perturbedForm φ₂).perturbedForm (φ₁ - φ₂) = σ.perturbedForm φ₁ := by
    rw [perturbedForm_perturbedForm, add_sub_cancel]
  have hτ_eq : (σ.perturbedForm φ₂).perturbedForm (φ₁ - φ₂) = σ.perturbedForm φ₂ := by
    have hτ₁' : ((σ.perturbedForm φ₂).perturbedForm (φ₁ - φ₂)).IsKahlerForm E := by
      rw [hshift]; exact hτ₁
    have hRF₁' : IsRicciFlat hτ₁' := by
      simpa only [isRicciFlat_iff, hshift] using hRF₁
    exact hτ₂.yau_calabi_eq_of_isRicciFlat hRF₂ hRF₁'
  have hmem : φ₁ - φ₂ ∈ (σ.perturbedForm φ₂).kahlerPotentials := by
    rw [mem_kahlerPotentials_iff, hτ_eq]; exact hτ₂.tames
  obtain ⟨c, hc⟩ := hτ₂.yau_prescribedVolume_mongeAmpere_eq_const_of_F_eq_zero hn hn1 hmem
    (congrArg (fun τ : SmoothTwoForm 𝓘(ℝ, E) M ↦ τ.wedgePow n) hτ_eq)
  refine ⟨c, ContMDiffMap.ext fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hc x
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_add, Pi.add_apply,
    contMDiffMap_const_apply] at hx ⊢
  linarith

/-- **Unique zero-mean Ricci-flat Kähler potential**: when `c₁(M) = 0` and `n ≥ 1`, there exists a
unique smooth Kähler potential `φ ∈ σ.kahlerPotentials` with zero Monge–Ampère mean `∫_M φ σ^n = 0`
such that `σ.perturbedForm φ` is a Ricci-flat Kähler form. -/
theorem yau_calabi_existsUnique_zeroMean_ricciFlat_potential (hσ : σ.IsKahlerForm E)
    (hc1 : hσ.firstChernClass = 0) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) :
    ∃! φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        integralTopForm
          ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
          (SmoothForm.funSMulₗ φ (σ.wedgePow n)).1 = 0 ∧
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E, IsRicciFlat hτ := by
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  obtain ⟨φ₀, hφ₀, hint₀, hτ₀, hRF₀⟩ :=
    hσ.yau_calabi_exists_zeroMean_ricciFlat_potential hc1 hn hn1
  refine ⟨φ₀, ⟨hφ₀, hint₀, hτ₀, hRF₀⟩, fun φ ⟨hφ, hint, hτ, hRF⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ :=
    hσ.yau_calabi_ricciFlat_potential_unique_up_to_const hn hn1 hφ hφ₀ hRF hRF₀
  rw [integralTopForm_funSMul_add_const o φ₀ c, hint₀, zero_add] at hint
  have hc : c = 0 := (mul_eq_zero.mp hint).resolve_right (hσ.mongeAmpereVolume_pos hn hn1).ne'
  subst hc
  exact ContMDiffMap.ext fun x ↦ by simp [contMDiffMap_const_apply]

/-- **Homothety rigidity for negative Kähler–Einstein metrics**: when `[ρ_σ] = -[σ]`, the unique
Aubin–Yau Kähler–Einstein form `τ` with constant `-1` satisfies `η = |lam|⁻¹ • τ` for every
Kähler–Einstein form `η` with negative Einstein constant `lam < 0`. -/
theorem aubinYau_homothety_rigidity_neg (hσ : σ.IsKahlerForm E)
    (hσ_class : hσ.ricciClass = -(deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩)) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ hτ : τ.IsKahlerForm E, IsKahlerEinstein hτ (-1)) ∧
        ∀ (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) (lam : ℝ),
          lam < 0 → IsKahlerEinstein hη lam → η = |lam|⁻¹ • τ := by
  obtain ⟨⟨τ, ⟨hτ, hτKE⟩, huniq⟩, _⟩ := hσ.aubinYau_existsUnique_kahlerEinstein_neg_one hσ_class
  refine ⟨τ, ⟨⟨hτ, hτKE⟩, fun η hη lam hlam hηKE ↦ ?_⟩, fun ξ ⟨hξ, _⟩ ↦ huniq ξ hξ⟩
  have habs_pos : 0 < |lam| := abs_pos.mpr hlam.ne
  have hscal : |lam|⁻¹ * lam = -1 := by
    rw [abs_of_neg hlam, inv_neg, neg_mul, inv_mul_cancel₀ hlam.ne]
  have hKE1 : IsKahlerEinstein (hη.smul_of_pos habs_pos) (-1) := by
    rw [← hscal]
    exact (isKahlerEinstein_smul_of_pos hη habs_pos lam).mpr hηKE
  have heq : |lam| • η = τ := huniq (|lam| • η) ⟨hη.smul_of_pos habs_pos, hKE1⟩
  calc η = |lam|⁻¹ • (|lam| • η) := (inv_smul_smul₀ habs_pos.ne' η).symm
    _ = |lam|⁻¹ • τ := congrArg (|lam|⁻¹ • ·) heq

/-- **Unconditional homothety rigidity on complex curves with `c₁ < 0`**: when
`Module.finrank ℂ E = 1` and `[ρ_σ] = -[σ]`, EVERY Kähler–Einstein form `η` on `M` (for any
Einstein constant `lam : ℝ`) automatically has `lam < 0` and satisfies `η = |lam|⁻¹ • τ`. -/
theorem aubinYau_homothety_rigidity_curve (hσ : σ.IsKahlerForm E)
    (hE : Module.finrank ℂ E = 1)
    (hσ_class : hσ.ricciClass = -(deRhamCohomology.mk 𝓘(ℝ, E) 2
      ⟨σ, (mem_closedForms 𝓘(ℝ, E) _).mpr ((SmoothForm.isClosed_def _).mp hσ.isClosed)⟩)) :
    ∃! τ : SmoothTwoForm 𝓘(ℝ, E) M,
      (∃ hτ : τ.IsKahlerForm E, IsKahlerEinstein hτ (-1)) ∧
        ∀ (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) (lam : ℝ),
          IsKahlerEinstein hη lam → lam < 0 ∧ η = |lam|⁻¹ • τ := by
  obtain ⟨⟨τ, ⟨hτ, hτKE⟩, huniq⟩, _⟩ := hσ.aubinYau_existsUnique_kahlerEinstein_neg_one hσ_class
  obtain ⟨τ', ⟨hτ', hrig⟩, _⟩ := hσ.aubinYau_homothety_rigidity_neg hσ_class
  have hτeq : τ' = τ := huniq τ' hτ'
  rw [hτeq] at hrig
  refine ⟨τ, ⟨⟨hτ, hτKE⟩, fun η hη lam hηKE ↦ ?_⟩, fun ξ ⟨hξ, _⟩ ↦ huniq ξ hξ⟩
  have hlam : lam < 0 :=
    (sign_eq_of_isKahlerEinstein_of_finrank_eq_one hE hτKE hηKE).2.2 (by norm_num)
  exact ⟨hlam, hrig η hη lam hlam hηKE⟩

/-- **WithMetric biholomorphic isometry invariance for negative Kähler–Einstein metrics**: every
biholomorphism of `WithMetric hτ.toContMDiffRiemannianMetric` preserves the Riemannian inner product
when `τ` is Kähler–Einstein with negative constant `lam < 0`. -/
theorem aubinYau_withMetric_inner_mfderiv_eq [FiniteDimensional ℝ E]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0) (hKE : IsKahlerEinstein hτ lam)
    (Ψ : WithMetric hτ.toContMDiffRiemannianMetric ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯
      WithMetric hτ.toContMDiffRiemannianMetric)
    (x : WithMetric hτ.toContMDiffRiemannianMetric) (u w : TangentSpace 𝓘(ℝ, E) x) :
    inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x w) = inner ℝ u w := by
  let g := hτ.toContMDiffRiemannianMetric
  let e : WithMetric g ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M :=
    (WithMetric.homeomorph g).pullbackDiffeomorph 𝓘(ℂ, E) ∞
  let Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M := (e.symm.trans Ψ).trans e
  have hcomp : (WithMetric.ofWithMetric : WithMetric g → M) ∘ Ψ =
      Φ ∘ WithMetric.ofWithMetric := funext fun y ↦ by
    simp [Φ, e, Homeomorph.coe_pullbackDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
      WithMetric.coe_homeomorph, WithMetric.coe_homeomorph_symm,
      WithMetric.toWithMetric_ofWithMetric]
  have hmf (v : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric (Ψ x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x.ofWithMetric
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric x v) := by
    have hΨR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ x := by
      rw [← PaperLib.Diffeomorph.coe_toRealDiffHom Ψ]
      exact (PaperLib.Diffeomorph.toRealDiffHom Ψ).mdifferentiable (by simp) x
    have hL := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      x (WithMetric.hasMFDerivAt_ofWithMetric (Ψ x)).mdifferentiableAt hΨR v
    have hR := DFunLike.congr_fun
      (WithMetric.mfderiv_comp_ofWithMetric (g := g) (I' := 𝓘(ℝ, E)) (u := Φ) x) v
    rw [← hL, hcomp]; exact hR
  have hpt : (Ψ x).ofWithMetric = Φ x.ofWithMetric := congrFun hcomp x
  rw [WithMetric.inner_def, WithMetric.inner_def, hmf u, hmf w, hpt]
  exact hτ.aubinYau_kahlerEinstein_inner_mfderiv_eq hlam hKE Φ x.ofWithMetric _ _

/-- **Biholomorphism-to-isometry embedding for negative Kähler–Einstein manifolds**: on a compact
connected Hausdorff complex manifold `M` with a Kähler–Einstein form `τ` of negative constant
`lam < 0`, every biholomorphism of `M` preserves the induced Kähler metric `g_τ`, giving a
canonical group homomorphism `Aut(M) →* Isom(M, g_τ)`. -/
def aubinYauAutToIsomHom [FiniteDimensional ℝ E]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0) (hKE : IsKahlerEinstein hτ lam) :
    (M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) →*
      TauCeti.Isom 𝓘(ℝ, E) (WithMetric hτ.toContMDiffRiemannianMetric) :=
  (PaperLib.Diffeomorph.autToIsomHom (E := E) (M := WithMetric hτ.toContMDiffRiemannianMetric)
    (hτ.aubinYau_withMetric_inner_mfderiv_eq hlam hKE)).comp
    (withMetricBiholomorphConj hτ.toContMDiffRiemannianMetric)

/-- Pointwise evaluation of `aubinYauAutToIsomHom`. -/
theorem aubinYauAutToIsomHom_apply [FiniteDimensional ℝ E]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0) (hKE : IsKahlerEinstein hτ lam)
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (x : WithMetric hτ.toContMDiffRiemannianMetric) :
    hτ.aubinYauAutToIsomHom hlam hKE Φ x =
      WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric (Φ x.ofWithMetric) := by
  dsimp only [aubinYauAutToIsomHom, MonoidHom.comp_apply]
  rw [PaperLib.Diffeomorph.autToIsomHom_apply]
  simp [withMetricBiholomorphConj, Homeomorph.coe_pullbackDiffeomorph,
    Homeomorph.coe_pullbackDiffeomorph_symm, WithMetric.coe_homeomorph,
    WithMetric.coe_homeomorph_symm]

/-- **Injectivity of `Aut(M) →* Isom(M, g_τ)`**: the canonical homomorphism from biholomorphisms
into the Riemannian isometry group of a negative Kähler–Einstein metric is injective. -/
theorem aubinYauAutToIsomHom_injective [FiniteDimensional ℝ E]
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {lam : ℝ} (hlam : lam < 0) (hKE : IsKahlerEinstein hτ lam) :
    Function.Injective (hτ.aubinYauAutToIsomHom hlam hKE) := by
  intro Φ₁ Φ₂ h
  refine Diffeomorph.ext fun x ↦ ?_
  have hx := DFunLike.congr_fun h (WithMetric.toWithMetric hτ.toContMDiffRiemannianMetric x)
  rw [hτ.aubinYauAutToIsomHom_apply hlam hKE, hτ.aubinYauAutToIsomHom_apply hlam hKE,
    WithMetric.ofWithMetric_toWithMetric] at hx
  exact WithMetric.toWithMetric_injective _ hx

end MongeAmpereTheorems

end IsKahler

end SmoothTwoForm

/-! ### Part 4: Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness
counterexamples -/

section StandardAxiomsWitnesses

private theorem zero_and_const_mongeAmpere_witness
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) :
    ((0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ σ.kahlerPotentials ∧
      integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (σ.wedgePow n)).1 = 0 ∧
      (σ.perturbedForm 0).wedgePow n =
        SmoothForm.funSMulₗ
          (expContMDiffMap (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) (σ.wedgePow n)) ∧
    ∀ {lam : ℝ}, 0 < lam → ∀ c : ℝ,
      (ContMDiffMap.const (-(lam⁻¹ * c)) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈
          σ.kahlerPotentials ∧
        (σ.perturbedForm (ContMDiffMap.const (-(lam⁻¹ * c)))).wedgePow n =
          SmoothForm.funSMulₗ
            (expContMDiffMap
              (lam • (ContMDiffMap.const (-(lam⁻¹ * c)) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) +
                ContMDiffMap.const c))
            (σ.wedgePow n) := by
  refine ⟨⟨hσ.zero_mem_kahlerPotentials, ?_, ?_⟩, fun {lam} hlam c ↦ ?_⟩
  · have hzero : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = ContMDiffMap.const 0 :=
      ContMDiffMap.ext fun _ ↦ rfl
    rw [hzero, SmoothTwoForm.integralTopForm_funSMul_const, zero_mul]
  · rw [SmoothTwoForm.perturbedForm_zero, expContMDiffMap_zero, SmoothForm.funSMulₗ_const,
      one_smul]
  · refine ⟨hσ.const_mem_kahlerPotentials _, ?_⟩
    have hexp : lam • (ContMDiffMap.const (-(lam⁻¹ * c)) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) +
        ContMDiffMap.const c = 0 := by
      refine ContMDiffMap.ext fun _ ↦ ?_
      simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        contMDiffMap_const_apply, smul_eq_mul, ContMDiffMap.coe_zero, Pi.zero_apply]
      field_simp [hlam.ne']
      ring
    rw [SmoothTwoForm.perturbedForm_const, hexp, expContMDiffMap_zero, SmoothForm.funSMulₗ_const,
      one_smul]

private theorem not_exists_mongeAmpere_const_one
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [CompactSpace M] [T2Space M] [Nonempty M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n) :
    integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ
          (expContMDiffMap (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯))
          (σ.wedgePow n)).1 ≠
      integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 ∧
    ¬ ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧
        (σ.perturbedForm φ).wedgePow n =
          SmoothForm.funSMulₗ
            (expContMDiffMap (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯))
            (σ.wedgePow n) := by
  have hV := hσ.mongeAmpereVolume_pos hn hn1
  have hne : integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ
          (expContMDiffMap (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯))
          (σ.wedgePow n)).1 ≠
      integralTopForm
        ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (σ.wedgePow n).1 := by
    rw [expContMDiffMap_const, SmoothTwoForm.integralTopForm_funSMul_const]
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    intro heq
    nlinarith
  exact ⟨hne, fun ⟨_, _, hMA⟩ ↦
    hne (hσ.integralTopForm_exp_wedgePow_eq_of_mongeAmpere hn hn1 hMA)⟩

/-- **Base case 1 (Flat complex torus Monge–Ampère witness)**: on `GaussianComplexTorus`, `φ = 0`
solves Yau's prescribed-volume equation for `F = 0` with zero mean, and `φ = const (-(lam⁻¹ * c))`
solves the Aubin–Yau equation for `F = const c` and every `lam > 0` (proved in Lean with standard
axioms). -/
theorem gaussianComplexTorus_mongeAmpere_witness :
    ((0 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) ∈
        gaussianTorusKahlerForm.kahlerPotentials ∧
      integralTopForm
        ((complexManifoldOrientation ℂ GaussianComplexTorus).reindex
          (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ))))
        (SmoothForm.funSMulₗ (0 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯)
          (gaussianTorusKahlerForm.wedgePow 1)).1 = 0 ∧
      (gaussianTorusKahlerForm.perturbedForm 0).wedgePow 1 =
        SmoothForm.funSMulₗ
          (expContMDiffMap (0 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯))
          (gaussianTorusKahlerForm.wedgePow 1)) ∧
    ∀ {lam : ℝ}, 0 < lam → ∀ c : ℝ,
      (ContMDiffMap.const (-(lam⁻¹ * c)) :
          C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) ∈
          gaussianTorusKahlerForm.kahlerPotentials ∧
        (gaussianTorusKahlerForm.perturbedForm (ContMDiffMap.const (-(lam⁻¹ * c)))).wedgePow 1 =
          SmoothForm.funSMulₗ
            (expContMDiffMap
              (lam • (ContMDiffMap.const (-(lam⁻¹ * c)) :
                  C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) +
                ContMDiffMap.const c))
            (gaussianTorusKahlerForm.wedgePow 1) :=
  zero_and_const_mongeAmpere_witness isKahler_gaussianTorusKahlerForm (Module.finrank_self ℂ)

/-- **Base case 2 (Fubini–Study sphere Monge–Ampère witness)**: on `OnePoint ℂ ≅ ℂℙ¹` with
`OnePoint.fubiniStudyForm`, `φ = 0` solves Yau's prescribed-volume equation for `F = 0` with zero
mean, and `φ = const (-(lam⁻¹ * c))` solves the Aubin–Yau equation for `F = const c` and every
`lam > 0` (proved under standard Lean axioms). -/
theorem onePoint_mongeAmpere_witness :
    ((0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) ∈
        OnePoint.fubiniStudyForm.kahlerPotentials ∧
      integralTopForm
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ))))
        (SmoothForm.funSMulₗ (0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯)
          (OnePoint.fubiniStudyForm.wedgePow 1)).1 = 0 ∧
      (OnePoint.fubiniStudyForm.perturbedForm 0).wedgePow 1 =
        SmoothForm.funSMulₗ
          (expContMDiffMap (0 : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯))
          (OnePoint.fubiniStudyForm.wedgePow 1)) ∧
    ∀ {lam : ℝ}, 0 < lam → ∀ c : ℝ,
      (ContMDiffMap.const (-(lam⁻¹ * c)) : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) ∈
          OnePoint.fubiniStudyForm.kahlerPotentials ∧
        (OnePoint.fubiniStudyForm.perturbedForm (ContMDiffMap.const (-(lam⁻¹ * c)))).wedgePow 1 =
          SmoothForm.funSMulₗ
            (expContMDiffMap
              (lam • (ContMDiffMap.const (-(lam⁻¹ * c)) :
                  C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯) +
                ContMDiffMap.const c))
            (OnePoint.fubiniStudyForm.wedgePow 1) :=
  zero_and_const_mongeAmpere_witness OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ)

/-- **Sharpness 1 (Mass normalization is sharp for Yau's Monge–Ampère theorem)**: on `OnePoint ℂ`,
the constant function `F = const 1` violates `∫ e^F ω_FS = ∫ ω_FS`, and no smooth Kähler potential
solves `(ω_FS + i∂∂̄ φ)^1 = e^1 ω_FS` (proved under standard Lean axioms via Stokes). -/
theorem onePoint_mongeAmpere_mass_sharpness :
    integralTopForm
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ))))
        (SmoothForm.funSMulₗ
          (expContMDiffMap (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯))
          (OnePoint.fubiniStudyForm.wedgePow 1)).1 ≠
      integralTopForm
        ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr (congrArg (2 * ·) (Module.finrank_self ℂ))))
        (OnePoint.fubiniStudyForm.wedgePow 1).1 ∧
    ¬ ∃ φ : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ OnePoint.fubiniStudyForm.kahlerPotentials ∧
        (OnePoint.fubiniStudyForm.perturbedForm φ).wedgePow 1 =
          SmoothForm.funSMulₗ
            (expContMDiffMap
              (ContMDiffMap.const (1 : ℝ) : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯))
            (OnePoint.fubiniStudyForm.wedgePow 1) :=
  not_exists_mongeAmpere_const_one OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) le_rfl

/-- **Sharpness 2 (`lam > 0` is sharp for Aubin–Yau Monge–Ampère)**: on `GaussianComplexTorus`,
at `lam = 0`, (a) for `F = 0` both `0` and `const 1` solve the equation with `0 ≠ const 1`
(non-uniqueness), and (b) for `F = const 1` no smooth Kähler potential solves the equation
(non-existence) (proved under standard Lean axioms). -/
theorem gaussianComplexTorus_aubinYau_lam_zero_sharpness :
    ((0 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) ≠ ContMDiffMap.const 1 ∧
      (0 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) ∈
        gaussianTorusKahlerForm.kahlerPotentials ∧
      (gaussianTorusKahlerForm.perturbedForm 0).wedgePow 1 =
        SmoothForm.funSMulₗ
          (expContMDiffMap
            ((0 : ℝ) • (0 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) + 0))
          (gaussianTorusKahlerForm.wedgePow 1) ∧
      (ContMDiffMap.const 1 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) ∈
        gaussianTorusKahlerForm.kahlerPotentials ∧
      (gaussianTorusKahlerForm.perturbedForm (ContMDiffMap.const 1)).wedgePow 1 =
        SmoothForm.funSMulₗ
          (expContMDiffMap
            ((0 : ℝ) • (ContMDiffMap.const 1 : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯) +
              0))
          (gaussianTorusKahlerForm.wedgePow 1)) ∧
    ¬ ∃ φ : C^∞⟮𝓘(ℝ, ℂ), GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ gaussianTorusKahlerForm.kahlerPotentials ∧
        (gaussianTorusKahlerForm.perturbedForm φ).wedgePow 1 =
          SmoothForm.funSMulₗ
            (expContMDiffMap ((0 : ℝ) • φ + ContMDiffMap.const (1 : ℝ)))
            (gaussianTorusKahlerForm.wedgePow 1) := by
  refine ⟨⟨fun h ↦ ?_, isKahler_gaussianTorusKahlerForm.zero_mem_kahlerPotentials, ?_,
      isKahler_gaussianTorusKahlerForm.const_mem_kahlerPotentials 1, ?_⟩, ?_⟩
  · have hx := DFunLike.congr_fun h (Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) (0 : ℂ))
    simp [contMDiffMap_const_apply] at hx
  · rw [zero_smul, add_zero, SmoothTwoForm.perturbedForm_zero, expContMDiffMap_zero,
      SmoothForm.funSMulₗ_const, one_smul]
  · rw [zero_smul, add_zero, SmoothTwoForm.perturbedForm_const, expContMDiffMap_zero,
      SmoothForm.funSMulₗ_const, one_smul]
  · rintro ⟨φ, hφ, hMA⟩
    rw [zero_smul, zero_add] at hMA
    exact (not_exists_mongeAmpere_const_one isKahler_gaussianTorusKahlerForm
      (Module.finrank_self ℂ) le_rfl).2 ⟨φ, hφ, hMA⟩

end StandardAxiomsWitnesses

end TauCeti

end
