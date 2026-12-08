/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KHessianCone
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPoisson
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing

import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejComparison
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejYau
import PaperLib.Geometry.Symplectic.Cohomology
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Space of $k$-Hessian Potentials, Mass & Stokes Identities, Kernel, and Solvability

Global analytical theory of the space $\mathcal{H}_k$ of smooth $k$-Hessian potentials on a
compact Kähler manifold $(M, \sigma)$ of complex dimension $n$:

1. **Space of $k$-Hessian potentials**: `TauCeti.kHessianPotentials`, basic inclusions and
   openness along lines, constant-difference equivalence relation `TauCeti.constDiffSetoid`,
   quotient spaces `TauCeti.KHessianPotentialQuot` ($\widetilde{\mathcal{H}}_k =
   \mathcal{H}_k / \mathbb{R}$) and `TauCeti.SmoothFunModConst`
   ($C^\infty(M, \mathbb{R}) / \mathbb{R}$ as a real vector space), and the Guo–Smith–Tong
   Hessian–Mabuchi $L^2$ metric `TauCeti.hessianMabuchiMetric`.
2. **Global integral identities**: cohomological mass conservation
   `TauCeti.integral_wedgePowerRatio_perturbedForm_eq`, zero mean of the linearized operator
   `TauCeti.integral_mixedWedgeRatio_realIDelDelBar_eq_zero`, and formal self-adjointness
   `TauCeti.integral_mul_mixedWedgeRatio_symm`.
3. **Quadratic energy identity & kernel characterization**: non-negativity of the Dirichlet-type
   energy `TauCeti.neg_integral_mul_mixedWedgeRatio_nonneg` and full `↔` kernel characterization
   `TauCeti.mixedWedgeRatio_realIDelDelBar_eq_zero_iff` showing $\ker L_\alpha = \mathbb{R}$
   on compact connected Hausdorff Kähler manifolds.
4. **Complex $k$-Hessian solvability & non-vacuity witnesses**: canonical solvability predicate
   `TauCeti.ComplexKHessianSolvable`, unconditional proofs under standard Lean axioms at the two
   endpoints `k = 1`
   (`TauCeti.complexKHessianSolvable_one`) and `k = n` (`TauCeti.complexKHessianSolvable_n`),
   general `k = 0` failure on nontrivial compact Kähler manifolds
   (`TauCeti.not_complexKHessianSolvable_zero`), and explicit positive/negative witnesses on
   `OnePoint ℂ` (`OnePoint.complexKHessianSolvable_fubiniStudy_witness`).

## Main declarations

* `TauCeti.kHessianPotentials`, `TauCeti.constDiffSetoid`, `TauCeti.constSmoothSubmodule`,
  `TauCeti.SmoothFunModConst`, `TauCeti.kHessianPotentialSetoid`, `TauCeti.KHessianPotentialQuot`,
  `TauCeti.hessianMabuchiMetric`.
* `TauCeti.integral_wedgePowerRatio_perturbedForm_eq`,
  `TauCeti.integral_mixedWedgeRatio_realIDelDelBar_eq_zero`,
  `TauCeti.integral_mul_mixedWedgeRatio_symm`,
  `TauCeti.neg_integral_mul_mixedWedgeRatio_nonneg`,
  `TauCeti.mixedWedgeRatio_realIDelDelBar_eq_zero_iff`.
* `TauCeti.ComplexKHessianSolvable`, `TauCeti.complexKHessianSolvable_one`,
  `TauCeti.complexKHessianSolvable_n`, `TauCeti.not_complexKHessianSolvable_zero`,
  `OnePoint.complexKHessianSolvable_fubiniStudy_witness`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter Finset MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Space of $k$-Hessian Potentials, Quotients, and Hessian–Mabuchi Metric -/

section PotentialsAndQuotients

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The space $\mathcal{H}_k$ of smooth $k$-Hessian potentials (`eq:Hk-definition`):
`{φ ∈ C^∞(M, ℝ) | IsKPositive hσ hn k (σ.perturbedForm φ)}`. -/
def kHessianPotentials (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) :
    Set C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  {φ | IsKPositive hσ hn k (σ.perturbedForm φ)}

/-- Definitional unfolding of `kHessianPotentials`. -/
theorem kHessianPotentials_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) :
    kHessianPotentials hσ hn k = {φ | IsKPositive hσ hn k (σ.perturbedForm φ)} := rfl

@[simp, grind =] theorem mem_kHessianPotentials_iff (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    φ ∈ kHessianPotentials hσ hn k ↔ IsKPositive hσ hn k (σ.perturbedForm φ) := Iff.rfl

/-- The zero potential lies in `kHessianPotentials hσ hn k` for every `k ≤ n`. -/
theorem zero_mem_kHessianPotentials (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (hkn : k ≤ n) : (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) ∈ kHessianPotentials hσ hn k := by
  rw [mem_kHessianPotentials_iff, σ.perturbedForm_zero]; exact isKPositive_kahler hσ hn hkn

/-- Every constant smooth function lies in `kHessianPotentials hσ hn k` for `k ≤ n`. -/
theorem const_mem_kHessianPotentials (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n)
    (hkn : k ≤ n) (c : ℝ) : ContMDiffMap.const c ∈ kHessianPotentials hσ hn k := by
  rw [mem_kHessianPotentials_iff, σ.perturbedForm_const]; exact isKPositive_kahler hσ hn hkn

/-- Adding a constant preserves membership in `kHessianPotentials`. -/
theorem add_const_mem_kHessianPotentials (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (c : ℝ) :
    φ + ContMDiffMap.const c ∈ kHessianPotentials hσ hn k ↔ φ ∈ kHessianPotentials hσ hn k := by
  rw [mem_kHessianPotentials_iff, mem_kHessianPotentials_iff, σ.perturbedForm_add_const]

/-- Monotonicity of `kHessianPotentials` in `k`: `k₁ ≤ k₂ → ℋ_{k₂} ⊆ ℋ_{k₁}`. -/
theorem kHessianPotentials_mono (hσ : σ.IsKahlerForm E) {n k₁ k₂ : ℕ}
    (hn : Module.finrank ℂ E = n) (hk : k₁ ≤ k₂) :
    kHessianPotentials hσ hn k₂ ⊆ kHessianPotentials hσ hn k₁ := fun _ hφ ↦
  isKPositive_mono hσ hn hk hφ

/-- At `k = n`, `kHessianPotentials hσ hn n` coincides with `σ.kahlerPotentials`. -/
theorem kHessianPotentials_n_eq_kahlerPotentials (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    kHessianPotentials hσ hn n = σ.kahlerPotentials := by
  ext φ
  rw [mem_kHessianPotentials_iff,
    isKPositive_n_iff_isKahler hσ hn (hσ.isClosed.perturbedForm φ),
    hσ.isKahler_perturbedForm_iff φ]

/-- Openness of `kHessianPotentials` along lines on a compact Kähler manifold. -/
theorem add_smul_mem_kHessianPotentials_eventually [CompactSpace M] (hσ : σ.IsKahlerForm E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hkn : k ≤ n) {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ kHessianPotentials hσ hn k) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ → φ + t • u ∈ kHessianPotentials hσ hn k := by
  obtain ⟨δ, hδ, hok⟩ := isKPositive_add_smul_eventually hσ hn hkn hφ (invariant_realIDelDelBar u)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have heq : σ.perturbedForm (φ + t • u) = σ.perturbedForm φ + t • realIDelDelBar E u := by
    rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def, map_add, map_smul,
      ← add_assoc]
  rw [mem_kHessianPotentials_iff, heq]
  exact hok t ht

end PotentialsAndQuotients

section ConstQuotients

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Equivalence relation on smooth real functions identifying functions that differ by a global
constant (`∃ c : ℝ, ∀ x, φ₁ x - φ₂ x = c`). -/
def constDiffSetoid : Setoid C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ where
  r φ₁ φ₂ := ∃ c : ℝ, ∀ x : M, φ₁ x - φ₂ x = c
  iseqv :=
    ⟨fun _ ↦ ⟨0, fun _ ↦ sub_self _⟩,
      fun ⟨c, hc⟩ ↦ ⟨-c, fun x ↦ by linarith [hc x]⟩,
      fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun x ↦ by linarith [h₁ x, h₂ x]⟩⟩

/-- Submodule of globally constant smooth real functions on `M`. -/
def constSmoothSubmodule : Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ where
  carrier := {φ | ∃ c : ℝ, ∀ x : M, φ x = c}
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun x ↦ by
    change _ + _ = c₁ + c₂; rw [h₁ x, h₂ x]⟩
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  smul_mem' := fun a _ ⟨c, h⟩ ↦ ⟨a * c, fun x ↦ by change a * _ = a * c; rw [h x]⟩

/-- The quotient tangent space $C^\infty(M, \mathbb{R}) / \mathbb{R}$ (`eq:tangent-Hkbar`),
automatically inheriting `AddCommGroup` and `Module ℝ` instances from `Submodule.Quotient`. -/
abbrev SmoothFunModConst : Type _ :=
  C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ ⧸ constSmoothSubmodule E M

end ConstQuotients

section ConstQuotientAPI

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp, grind =] theorem constDiffSetoid_rel_iff {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    (constDiffSetoid E M).r φ₁ φ₂ ↔ ∃ c : ℝ, ∀ x : M, φ₁ x - φ₂ x = c := Iff.rfl

/-- Two functions differing by a global constant have the same `realIDelDelBar`. -/
theorem realIDelDelBar_eq_of_constDiff {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (h : (constDiffSetoid E M).r φ₁ φ₂) : realIDelDelBar E φ₁ = realIDelDelBar E φ₂ := by
  rcases h with ⟨c, hc⟩
  have hsub : φ₁ = φ₂ + ContMDiffMap.const c := by
    ext x; change φ₁ x = φ₂ x + c; linarith [hc x]
  rw [hsub, map_add, realIDelDelBar_const, add_zero]

/-- Two functions differing by a global constant induce the same perturbed Kähler form. -/
theorem perturbedForm_eq_of_constDiff (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (h : (constDiffSetoid E M).r φ₁ φ₂) :
    σ.perturbedForm φ₁ = σ.perturbedForm φ₂ := by
  simp only [SmoothTwoForm.perturbedForm_def, realIDelDelBar_eq_of_constDiff h]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp, grind =] theorem mem_constSmoothSubmodule_iff {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    φ ∈ constSmoothSubmodule E M ↔ ∃ c : ℝ, ∀ x : M, φ x = c := Iff.rfl

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Two smooth functions represent the same class in `SmoothFunModConst E M` iff they satisfy
`constDiffSetoid E M`. -/
theorem smoothFunModConst_mk_eq_iff {u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    (Submodule.Quotient.mk u : SmoothFunModConst E M) = Submodule.Quotient.mk v ↔
      (constDiffSetoid E M).r u v := by
  rw [Submodule.Quotient.eq, mem_constSmoothSubmodule_iff, constDiffSetoid_rel_iff]; rfl

end ConstQuotientAPI

section PotentialQuotAndMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Induced equivalence relation on `kHessianPotentials hσ hn k`. -/
def kHessianPotentialSetoid (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) :
    Setoid (kHessianPotentials hσ hn k) where
  r φ₁ φ₂ := (constDiffSetoid E M).r φ₁.1 φ₂.1
  iseqv :=
    ⟨fun _ ↦ (constDiffSetoid E M).refl _,
      fun h ↦ (constDiffSetoid E M).symm h,
      fun h₁ h₂ ↦ (constDiffSetoid E M).trans h₁ h₂⟩

/-- The quotient space $\widetilde{\mathcal{H}}_k = \mathcal{H}_k / \mathbb{R}$ of $k$-Hessian
potentials modulo global additive constants (`eq:Hk-quotient`). -/
abbrev KHessianPotentialQuot (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) :
    Type _ :=
  Quotient (kHessianPotentialSetoid hσ hn k)

/-- The Guo–Smith–Tong Hessian–Mabuchi $L^2$ metric on $\mathcal{H}_k$ (`eq:GST-metric`):
$G^{\mathrm{HM}, k}_\varphi(u, v) = \int_M u v \, (\omega_\varphi^k \wedge \omega^{n - k}) /
\omega^n \, d\mathrm{Vol}_\omega$ (normalized with `hσ.kahlerVolMeasure`). -/
def hessianMabuchiMetric [MeasurableSpace M] [LindelofSpace M] (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ) (φ u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  ∫ x, u x * v x * wedgePowerRatio hσ hn (σ.perturbedForm φ) k x ∂hσ.kahlerVolMeasure

/-- Definitional unfolding of `hessianMabuchiMetric`. -/
theorem hessianMabuchiMetric_def [MeasurableSpace M] [LindelofSpace M] (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) (φ u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    hessianMabuchiMetric hσ hn k φ u v =
      ∫ x, u x * v x * wedgePowerRatio hσ hn (σ.perturbedForm φ) k x ∂hσ.kahlerVolMeasure := rfl

/-- Symmetry of the Guo–Smith–Tong Hessian–Mabuchi metric. -/
theorem hessianMabuchiMetric_symm [MeasurableSpace M] [LindelofSpace M] (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) (φ u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    hessianMabuchiMetric hσ hn k φ u v = hessianMabuchiMetric hσ hn k φ v u :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- At `k = n`, `hessianMabuchiMetric` reduces to the classical Mabuchi $L^2$ metric with weight
`hσ.maRatio (σ.perturbedForm φ) hn`. -/
theorem hessianMabuchiMetric_n_eq_mabuchi [MeasurableSpace M] [LindelofSpace M]
    (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    hessianMabuchiMetric hσ hn n φ u v =
      ∫ x, u x * v x * hσ.maRatio (σ.perturbedForm φ) hn x ∂hσ.kahlerVolMeasure :=
  integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [wedgePowerRatio_n_eq_maRatio hσ hn])

end PotentialQuotAndMetric

/-! ### Part 2: Global Mass Compatibility, Zero Mean, and Formal Self-Adjointness -/

section GlobalIntegrals

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [T2Space M] in
/-- Fundamental integral bridge: for any smooth top-degree form `η` on a compact Kähler manifold
`(M, σ)` of complex dimension `n > 0`,
`n! * ∫ x, kahlerFormRatio hσ hn η x ∂hσ.kahlerVolMeasure = ∫_M η`. -/
theorem factorial_mul_integral_kahlerFormRatio_eq (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    (n.factorial : ℝ) * ∫ x, kahlerFormRatio hσ hn η x ∂hσ.kahlerVolMeasure =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        η.1 := by
  rw [hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0
    (contMDiff_kahlerFormRatio hσ hn η).continuous, ← integralTopForm_smul]
  congr 1; funext x
  rw [Pi.smul_apply, SmoothTwoForm.volumeForm_apply, ← SmoothForm.wedgePow_apply, smul_smul,
    smul_smul, mul_comm (n.factorial : ℝ), mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_one,
    ← apply_eq_kahlerFormRatio_smul hσ hn η x]

omit [T2Space M] in
/-- Product-of-function integral bridge:
`n! * ∫ x, f x * kahlerFormRatio hσ hn η x ∂hσ.kahlerVolMeasure = ∫_M (f • η)`. -/
theorem factorial_mul_integral_mul_kahlerFormRatio_eq (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (η : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n)) :
    (n.factorial : ℝ) * ∫ x, f x * kahlerFormRatio hσ hn η x ∂hσ.kahlerVolMeasure =
      integralTopForm ((complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn)))
        (SmoothForm.funSMulₗ f η).1 := by
  have hfun : (fun x ↦ f x * kahlerFormRatio hσ hn η x) =
      kahlerFormRatio hσ hn (SmoothForm.funSMulₗ f η) := funext fun x ↦ by
    rw [kahlerFormRatio_eq_div_of_basis hσ hn _ x (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x),
      kahlerFormRatio_eq_div_of_basis hσ hn _ x (SmoothTwoForm.IsKahler.stdTangentBasisAt hn x),
      SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]
  rw [hfun]
  exact factorial_mul_integral_kahlerFormRatio_eq hσ hn hn0 (SmoothForm.funSMulₗ f η)

/-- **Mass compatibility condition** (`eq:mass-condition`): for any smooth potential `φ` and
`k ≤ n` (`0 < n`),
`∫ x, wedgePowerRatio hσ hn (σ.perturbedForm φ) k x ∂hσ.kahlerVolMeasure =
(hσ.kahlerVolMeasure Set.univ).toReal`. -/
theorem integral_wedgePowerRatio_perturbedForm_eq (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (hkn : k ≤ n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∫ x, wedgePowerRatio hσ hn (σ.perturbedForm φ) k x ∂hσ.kahlerVolMeasure =
      (hσ.kahlerVolMeasure Set.univ).toReal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [wedgePowerRatio_zero, Measure.real_def]
  · have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h1 : (∫ x, (1 : ℝ) ∂hσ.kahlerVolMeasure) = (hσ.kahlerVolMeasure Set.univ).toReal := by
      simp [Measure.real_def]
    rw [← h1]
    apply mul_left_cancel₀ hfac
    have hL : (fun x ↦ wedgePowerRatio hσ hn (σ.perturbedForm φ) k x) =
        kahlerFormRatio hσ hn (wedgePowerTopForm σ (σ.perturbedForm φ) hkn) :=
      funext fun x ↦ wedgePowerRatio_of_le hσ hn hkn _ x
    have hR : (fun _ : M ↦ (1 : ℝ)) = kahlerFormRatio hσ hn (σ.wedgePow n) :=
      funext fun x ↦ (kahlerFormRatio_self hσ hn x).symm
    rw [hL, hR, factorial_mul_integral_kahlerFormRatio_eq hσ hn hn0,
      factorial_mul_integral_kahlerFormRatio_eq hσ hn hn0]
    have hsig : wedgePowerTopForm σ σ hkn = σ.wedgePow n := by
      ext x v
      rw [apply_eq_kahlerFormRatio_smul hσ hn _ x,
        ← wedgePowerRatio_of_le hσ hn hkn σ x, wedgePowerRatio_self hσ hn hkn, one_smul]
    have hex : wedgePowerTopForm σ (σ.perturbedForm φ) hkn - σ.wedgePow n ∈
        exactForms 𝓘(ℝ, E) M (2 * n) := by
      rw [← hsig, wedgePowerTopForm_def, wedgePowerTopForm_def, ← map_sub, ← LinearMap.sub_apply,
        ← map_sub]
      refine cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem
        (SmoothForm.wedgePow_sub_mem_exactForms hσ.isClosed (hσ.isClosed.perturbedForm φ)
          (σ.perturbedForm_sub_mem_exactForms φ) hk1)
        (SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (n - k)))
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    have h0 := TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) o hex
    have hsplit : (wedgePowerTopForm σ (σ.perturbedForm φ) hkn).1 =
        (σ.wedgePow n).1 + (wedgePowerTopForm σ (σ.perturbedForm φ) hkn - σ.wedgePow n).1 := by
      rw [Submodule.coe_sub, add_sub_cancel]
    rw [hsplit, integralTopForm_add_of_compactSpace o ((σ.wedgePow n).isSmoothForm.of_le bot_le)
      ((wedgePowerTopForm σ (σ.perturbedForm φ) hkn - σ.wedgePow n).isSmoothForm.of_le bot_le),
      h0, add_zero]

/-- Auxiliary tuple of `n - 1` two-forms: `k - 1` copies of `α` followed by `n - k` copies
of `σ`. -/
private def mixedTuple (σ α : SmoothTwoForm 𝓘(ℝ, E) M) (k m : ℕ) :
    Fin m → SmoothTwoForm 𝓘(ℝ, E) M :=
  fun i ↦ if i.1 < k - 1 then α else σ

omit [FiniteDimensional ℂ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma wedgeProd_mixedTuple_eq (σ α : SmoothTwoForm 𝓘(ℝ, E) M) {k m : ℕ}
    (hkm : k - 1 ≤ m) :
    SmoothTwoForm.wedgeProd (mixedTuple σ α k m) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 * (k - 1) + 2 * (m - (k - 1)) = 2 * m)
        (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (m - (k - 1)))) := by
  induction m with
  | zero =>
    have hk0 : k - 1 = 0 := by omega
    ext x v
    rw [SmoothTwoForm.wedgeProd_zero, SmoothForm.wedgePow_apply,
      ContinuousAlternatingMap.wedgePow_zero_apply, SmoothForm.cast_apply, SmoothForm.coe_wedge,
      RoughForm.wedge_def, RoughForm.wedgeWith_apply']
    have haux : ∀ (a b : ℕ) (ha : 2 * a + 2 * b = 2 * 0), a = 0 → b = 0 →
        ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
          (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((α.wedgePow a).1 x) ((σ.wedgePow b).1 x)
          (v ∘ Fin.cast ha) = 1 := by
      rintro a b ha rfl rfl
      rw [SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply,
        ContinuousAlternatingMap.pairedWedge_apply_zero_left]
      simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
        one_mul]
      exact ContinuousAlternatingMap.wedgePow_zero_apply _ _
    exact (haux (k - 1) (0 - (k - 1)) _ hk0 (by omega)).symm
  | succ m ih =>
    by_cases hlt : k - 1 ≤ m
    · have hinit : Fin.init (mixedTuple σ α k (m + 1)) = mixedTuple σ α k m :=
        funext fun i ↦ by simp [Fin.init, mixedTuple]
      have hlast : mixedTuple σ α k (m + 1) (Fin.last m) = σ := by
        simp only [mixedTuple, Fin.val_last, show ¬(m < k - 1) by omega, ↓reduceIte]
      rw [SmoothTwoForm.wedgeProd_succ, hinit, hlast, ih hlt]
      have haux : ∀ (d : ℕ) (hd : 2 * (k - 1) + 2 * d = 2 * (m + 1)), d = (m - (k - 1)) + 1 →
          SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
            (by omega : 2 * (k - 1) + 2 * (m - (k - 1)) = 2 * m)
            (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (m - (k - 1))))) σ =
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd
            (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow d)) := by
        rintro d hd rfl; ext x v
        rw [σ.wedgePow_succ, SmoothForm.cast_apply]
        have hcast : ∀ (a a' b : ℕ) (h : a = a') (η₁ : SmoothForm 𝓘(ℝ, E) M ℝ a)
            (η₂ : SmoothForm 𝓘(ℝ, E) M ℝ b) (w : Fin (a' + b) → TangentSpace 𝓘(ℝ, E) x),
            (SmoothForm.wedge (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η₁)
              η₂).1 x w = (SmoothForm.wedge η₁ η₂).1 x (w ∘ Fin.cast (congrArg (· + b) h)) := by
          rintro _ _ _ rfl _ _ _; rfl
        rw [hcast, SmoothForm.wedge_assoc_apply]; congr 1
      exact haux (m + 1 - (k - 1)) _ (by omega)
    · have hkeq : k - 1 = m + 1 := by omega
      have hall : mixedTuple σ α k (m + 1) = fun _ ↦ α :=
        funext fun i ↦ by simp [mixedTuple, show i.1 < k - 1 by omega]
      rw [hall, SmoothTwoForm.wedgeProd_const]
      have haux : ∀ (a : ℕ) (ha : 2 * a + 2 * (m + 1 - a) = 2 * (m + 1)), a = m + 1 →
          α.wedgePow (m + 1) = LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) ha
            (SmoothForm.wedge (α.wedgePow a) (σ.wedgePow (m + 1 - a))) := by
        rintro a ha rfl; ext x v
        rw [SmoothForm.cast_apply, SmoothForm.coe_wedge, RoughForm.wedge_def,
          RoughForm.wedgeWith_apply', SmoothForm.wedgePow_apply, SmoothForm.wedgePow_apply]
        have hsub : ∀ (d : ℕ) (hd : 2 * (m + 1) + 2 * d = 2 * (m + 1)), d = 0 →
            ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
              (ContinuousLinearMap.mul ℝ ℝ).continuous₂ ((α.1 x).wedgePow (m + 1))
              ((σ.1 x).wedgePow d) (v ∘ Fin.cast hd) = (α.1 x).wedgePow (m + 1) v := by
          rintro d hd rfl
          rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
          simp only [ContinuousLinearMap.mul_apply', ContinuousAlternatingMap.wedgePow_zero_apply,
            mul_one]; congr 1
        exact (hsub (m + 1 - (m + 1)) _ (Nat.sub_self _)).symm
      exact haux (k - 1) _ hkeq

/-- **Zero mean of the linearized $k$-Hessian operator** (`eq:dTk-zero-mean`):
for any closed `2`-form `α`, any smooth `u`, and `1 ≤ k ≤ n`,
`∫ x, mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure = 0`. -/
theorem integral_mixedWedgeRatio_realIDelDelBar_eq_zero (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα_closed : α.IsClosed)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∫ x, mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure = 0 := by
  have hn0 : 0 < n := by omega
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfac
  rw [mul_zero]
  have hfun : (fun x ↦ mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x) =
      kahlerFormRatio hσ hn (mixedWedgeTopForm σ (realIDelDelBar E u) α hk1 hkn) :=
    funext fun x ↦ mixedWedgeRatio_of_mem hσ hn hk1 hkn _ _ x
  rw [hfun, factorial_mul_integral_kahlerFormRatio_eq hσ hn hn0]
  have hex : mixedWedgeTopForm σ (realIDelDelBar E u) α hk1 hkn ∈
      exactForms 𝓘(ℝ, E) M (2 * n) := by
    rw [mixedWedgeTopForm_def]
    refine cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem
      (realIDelDelBar_mem_exactForms u) (SmoothForm.wedge_mem_closedForms
        (SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) α).mpr (α.isClosed_def.mp hα_closed)) (k - 1))
        (SmoothForm.wedgePow_mem_closedForms
          ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (n - k))))
  exact TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) _ hex

/-- **Formal self-adjointness of the linearized $k$-Hessian operator** (`eq:self-adjoint`):
for any closed `J_M`-invariant `α`, smooth `u, v`, and `1 ≤ k ≤ n`,
`∫ v · mixedWedgeRatio (i∂∂̄ u) α k = ∫ u · mixedWedgeRatio (i∂∂̄ v) α k`. -/
theorem integral_mul_mixedWedgeRatio_symm (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα_closed : α.IsClosed)
    (hα_inv : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∫ x, v x * mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure =
      ∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E v) α k x ∂hσ.kahlerVolMeasure := by
  have hn0 : 0 < n := by omega
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfac
  simp_rw [mixedWedgeRatio_of_mem hσ hn hk1 hkn]
  rw [factorial_mul_integral_mul_kahlerFormRatio_eq hσ hn hn0 v,
    factorial_mul_integral_mul_kahlerFormRatio_eq hσ hn hn0 u]
  let Θ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n - 2) :=
    LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 * (n - 1) = 2 * n - 2)
      (SmoothTwoForm.wedgeProd (mixedTuple σ α k (n - 1)))
  have hΘ_closed : Θ.IsClosed := by
    have hcl : (SmoothTwoForm.wedgeProd (mixedTuple σ α k (n - 1))).IsClosed :=
      SmoothTwoForm.wedgeProd_isClosed fun i ↦ by
        dsimp [mixedTuple]; split_ifs
        · exact hα_closed
        · exact hσ.isClosed
    have haux : ∀ (a b : ℕ) (h : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℝ a),
        η.IsClosed → (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η).IsClosed := by
      rintro a _ rfl η hη; exact hη
    exact haux _ _ _ _ hcl
  have hΘ_type : (SmoothForm.mapCoeff Complex.ofRealCLM Θ).IsOfType
      (SmoothAlmostComplexStructure.ofComplexManifold E M) (n - 1) (n - 1) := by
    have hty := SmoothTwoForm.wedgeProd_isOfType (E := E) (M := M)
      (τ := mixedTuple σ α k (n - 1)) fun i ↦ by
        dsimp [mixedTuple]; split_ifs
        · exact hα_inv
        · exact hσ.invariant
    have haux : ∀ (a b : ℕ) (h : a = b) (η : SmoothForm 𝓘(ℝ, E) M ℝ a),
        (SmoothForm.mapCoeff Complex.ofRealCLM η).IsOfType
          (SmoothAlmostComplexStructure.ofComplexManifold E M) (n - 1) (n - 1) →
        (SmoothForm.mapCoeff Complex.ofRealCLM
          (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η)).IsOfType
          (SmoothAlmostComplexStructure.ofComplexManifold E M) (n - 1) (n - 1) := by
      rintro a _ rfl η hη; exact hη
    exact haux _ _ _ _ hty
  have hform_eq (w₁ w₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      SmoothForm.funSMulₗ w₁ (mixedWedgeTopForm σ (realIDelDelBar E w₂) α hk1 hkn) =
        LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + (2 * n - 2) = 2 * n)
          (SmoothForm.wedge (SmoothForm.funSMulₗ w₁ (realIDelDelBar E w₂)) Θ) := by
    have hΘ_eq : Θ = LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 * (k - 1) + 2 * (n - k) = 2 * n - 2)
        (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (n - k))) := by
      dsimp only [Θ]
      rw [wedgeProd_mixedTuple_eq σ α (by omega)]
      have haux : ∀ (d₁ d₂ : ℕ) (hd1 : 2 * (k - 1) + 2 * d₁ = 2 * (n - 1))
          (hd2 : 2 * (k - 1) + 2 * d₂ = 2 * n - 2), d₁ = d₂ →
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega)
            (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd1
              (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow d₁))) =
          LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) hd2
            (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow d₂)) := by
        rintro d _ hd1 hd2 rfl; ext x v
        rw [SmoothForm.cast_apply, SmoothForm.cast_apply, SmoothForm.cast_apply]; congr 1
      exact haux (n - 1 - (k - 1)) (n - k) _ _ (by omega)
    rw [hΘ_eq]; ext x p
    have hcr : ∀ (a b b' : ℕ) (h : b = b') (η₁ : SmoothForm 𝓘(ℝ, E) M ℝ a)
        (η₂ : SmoothForm 𝓘(ℝ, E) M ℝ b) (q : Fin (a + b') → TangentSpace 𝓘(ℝ, E) x),
        (SmoothForm.wedge η₁ (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h η₂)).1 x q =
          (SmoothForm.wedge η₁ η₂).1 x (q ∘ Fin.cast (congrArg (a + ·) h)) := by
      rintro _ _ _ rfl _ _ _; rfl
    rw [SmoothForm.cast_apply, hcr]
    simp only [SmoothForm.coe_funSMulₗ, mixedWedgeTopForm_def, SmoothForm.cast_apply,
      SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
      ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply]
    congr 2
  rw [hform_eq v u, hform_eq u v]
  exact integralTopForm_funSMul_realIDelDelBar_wedge_eq hn hn0 v u hΘ_closed hΘ_type

end GlobalIntegrals

/-! ### Part 3: Quadratic Energy Identity and Kernel Characterization (`eq:L-kernel`) -/

section EnergyAndKernel

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Quadratic energy identity**: for closed `α` and `1 ≤ k ≤ n`,
`-∫ u · mixedWedgeRatio (i∂∂̄ u) α k = ∫ mixedWedgeRatio (du ∧ d^c u) α k`. -/
theorem neg_integral_mul_mixedWedgeRatio_eq (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα_closed : α.IsClosed)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    -(∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure) =
      ∫ x, mixedWedgeRatio hσ hn
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u))
        α k x ∂hσ.kahlerVolMeasure := by
  have hn0 : 0 < n := by omega
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  let β : SmoothTwoForm 𝓘(ℝ, E) M :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  change -(∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure) =
    ∫ x, mixedWedgeRatio hσ hn β α k x ∂hσ.kahlerVolMeasure
  have hsum0 : (n.factorial : ℝ) *
      (∫ x, mixedWedgeRatio hσ hn β α k x ∂hσ.kahlerVolMeasure +
        ∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure) = 0 := by
    rw [mul_add]
    simp_rw [mixedWedgeRatio_of_mem hσ hn hk1 hkn]
    rw [factorial_mul_integral_kahlerFormRatio_eq hσ hn hn0,
      factorial_mul_integral_mul_kahlerFormRatio_eq hσ hn hn0 u]
    set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
    let A := mixedWedgeTopForm σ β α hk1 hkn
    let B := SmoothForm.funSMulₗ u (mixedWedgeTopForm σ (realIDelDelBar E u) α hk1 hkn)
    have hB : B = LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + (2 * (k - 1) + 2 * (n - k)) = 2 * n)
        (SmoothForm.wedge (SmoothForm.funSMulₗ u (realIDelDelBar E u))
          (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (n - k)))) := by
      ext x v
      simp only [B, mixedWedgeTopForm_def, SmoothForm.coe_funSMulₗ, SmoothForm.cast_apply,
        SmoothForm.coe_wedge, RoughForm.wedge_def, RoughForm.wedgeWith_apply',
        ContinuousAlternatingMap.pairedWedge_smul_left, ContinuousAlternatingMap.smul_apply]
    have hAB_exact : A + B ∈ exactForms 𝓘(ℝ, E) M (2 * n) := by
      rw [hB, show A = LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
          (by omega : 2 + (2 * (k - 1) + 2 * (n - k)) = 2 * n)
          (SmoothForm.wedge β
            (SmoothForm.wedge (α.wedgePow (k - 1)) (σ.wedgePow (n - k)))) from rfl,
        ← map_add, ← LinearMap.add_apply, ← map_add, ← funSMul_realHalfDC_mextDeriv u u]
      exact cast_mem_exactForms _ (SmoothForm.wedge_mem_exactForms_of_left_mem
        (by rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩)
        (SmoothForm.wedge_mem_closedForms
          (SmoothForm.wedgePow_mem_closedForms
            ((mem_closedForms 𝓘(ℝ, E) α).mpr (α.isClosed_def.mp hα_closed)) (k - 1))
          (SmoothForm.wedgePow_mem_closedForms
            ((mem_closedForms 𝓘(ℝ, E) σ).mpr (σ.isClosed_def.mp hσ.isClosed)) (n - k))))
    rw [← integralTopForm_add_of_compactSpace o (A.isSmoothForm.of_le bot_le)
      (B.isSmoothForm.of_le bot_le)]
    exact TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) o hAB_exact
  have h0 : ∫ x, mixedWedgeRatio hσ hn β α k x ∂hσ.kahlerVolMeasure +
      ∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hfac
  linarith

omit [FiniteDimensional ℂ E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Pointwise evaluation of `(du ∧ d^c u)(v, J_M v) = (1/2) * ((du(v))² + (du(J_M v))²)`. -/
private lemma du_wedge_realHalfDC_eval_J (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, E) x) :
    (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u) :
        SmoothTwoForm 𝓘(ℝ, E) M).eval₂ x
        v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) u x v ^ 2 +
        mvfderiv 𝓘(ℝ, E) u x (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ^ 2) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one,
    mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    realHalfDC_apply, realHalfDC_apply, J.apply_apply, map_neg]
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
  ring

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Pointwise non-negativity of the quadratic integrand `(du ∧ d^c u ∧ α^{k - 1} ∧ σ^{n - k}) / σ^n`
when `α` is $k$-positive (`1 ≤ k ≤ n`). -/
theorem mixedWedgeRatio_du_wedge_realHalfDC_nonneg (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα : IsKPositive hσ hn k α)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    0 ≤ mixedWedgeRatio hσ hn
      (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u))
      α k x := by
  let _ := kahlerRiemannianBundle hσ
  obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hα.1 x
  let β : SmoothTwoForm 𝓘(ℝ, E) M :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  rw [mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn β α x b.toBasis hσd hαd]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hα x b.toBasis hσd hαd i).le ?_)
  change 0 ≤ β.eval₂ x (b (i, 0)) (b (i, 1))
  rw [hbJ i, du_wedge_realHalfDC_eval_J]; positivity

/-- **Energy non-negativity**: for closed $k$-positive `α` (`1 ≤ k ≤ n`),
`0 ≤ -∫ u · mixedWedgeRatio (i∂∂̄ u) α k`. -/
theorem neg_integral_mul_mixedWedgeRatio_nonneg (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα_closed : α.IsClosed) (hα : IsKPositive hσ hn k α)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    0 ≤ -(∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u) α k x ∂hσ.kahlerVolMeasure) := by
  rw [neg_integral_mul_mixedWedgeRatio_eq hσ hn hk1 hkn hα_closed u]
  exact integral_nonneg (mixedWedgeRatio_du_wedge_realHalfDC_nonneg hσ hn hk1 hkn hα u)

/-- **Kernel characterization of the linearized $k$-Hessian operator** (`eq:L-kernel`):
on a compact connected Hausdorff Kähler manifold `(M, σ)`, if `α` is closed and $k$-positive
(`1 ≤ k ≤ n`) and `mixedWedgeRatio hσ hn (realIDelDelBar E u) α k = 0`, then `u` is constant. -/
theorem eq_const_of_mixedWedgeRatio_realIDelDelBar_eq_zero [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα_closed : α.IsClosed) (hα : IsKPositive hσ hn k α)
    {u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hu : mixedWedgeRatio hσ hn (realIDelDelBar E u) α k = 0) :
    ∃ c : ℝ, ∀ x : M, u x = c := by
  let _ := kahlerRiemannianBundle hσ
  let _ : Measure.IsOpenPosMeasure hσ.kahlerVolMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
  let β : SmoothTwoForm 𝓘(ℝ, E) M :=
    SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  let g : M → ℝ := mixedWedgeRatio hσ hn β α k
  have hg_cont : Continuous g := (contMDiff_mixedWedgeRatio hσ hn β α k).continuous
  have hg_nn : ∀ x : M, 0 ≤ g x := mixedWedgeRatio_du_wedge_realHalfDC_nonneg hσ hn hk1 hkn hα u
  have hg_int0 : ∫ x, g x ∂hσ.kahlerVolMeasure = 0 := by
    rw [← neg_integral_mul_mixedWedgeRatio_eq hσ hn hk1 hkn hα_closed u, hu]
    simp
  have hae := (integral_eq_zero_iff_of_nonneg hg_nn
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hg_int0
  have hopen_pos : ∀ x : M, g x = 0 := congrFun ((hg_cont.ae_eq_iff_eq _ continuous_zero).mp hae)
  suffices hclosed : SmoothForm.ofFunction u ∈ closedForms 𝓘(ℝ, E) M 0 by
    have hlc := (mem_closedForms_zero_iff 𝓘(ℝ, E) (SmoothForm.ofFunction u)).mp hclosed
    have hlc' : IsLocallyConstant (fun x ↦ u x) := by
      simpa only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hlc
    obtain ⟨c, hc⟩ := hlc'.exists_eq_const
    exact ⟨c, fun x ↦ congrFun hc x⟩
  rw [mem_closedForms]
  ext x v
  obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hα.1 x
  have hgx := hopen_pos x
  rw [show g x = _ from
    mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn β α x b.toBasis hσd hαd] at hgx
  have hcpos : (0 : ℝ) < 1 / ((k : ℝ) * (Nat.choose n k : ℝ)) := by
    have : 0 < Nat.choose n k := Nat.choose_pos hkn
    positivity
  have hsum0 : ∑ i : Fin n, esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) = 0 :=
    (mul_eq_zero.mp hgx).resolve_left hcpos.ne'
  have hterm_nn (i : Fin n) : 0 ≤ esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) := by
    refine mul_nonneg (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hα x b.toBasis hσd hαd i).le ?_
    rw [hbJ i, du_wedge_realHalfDC_eval_J]; positivity
  have hterm0 (i : Fin n) : esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nn r).mp hsum0 i (Finset.mem_univ i)
  have hderiv_b (p : Fin n × Fin 2) : mvfderiv 𝓘(ℝ, E) u x (b p) = 0 := by
    rcases p with ⟨i, a⟩
    have hβ0 : β.eval₂ x (b (i, 0)) (b (i, 1)) = 0 :=
      (mul_eq_zero.mp (hterm0 i)).resolve_left
        (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hα x b.toBasis hσd hαd i).ne'
    rw [hbJ i, du_wedge_realHalfDC_eval_J] at hβ0
    have hsq0 : mvfderiv 𝓘(ℝ, E) u x (b (i, 0)) ^ 2 +
        mvfderiv 𝓘(ℝ, E) u x (SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0))) ^ 2
        = 0 := (mul_eq_zero.mp hβ0).resolve_left (by norm_num)
    have h0a := sq_nonneg (mvfderiv 𝓘(ℝ, E) u x (b (i, 0)))
    have h0b := sq_nonneg
      (mvfderiv 𝓘(ℝ, E) u x (SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0))))
    fin_cases a
    · change mvfderiv 𝓘(ℝ, E) u x (b (i, 0)) = 0
      exact sq_eq_zero_iff.mp (by linarith)
    · change mvfderiv 𝓘(ℝ, E) u x (b (i, 1)) = 0
      rw [hbJ i]; exact sq_eq_zero_iff.mp (by linarith)
  rw [SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  change mvfderiv 𝓘(ℝ, E) u x (v 0) = 0
  have hv_eq : v 0 = ∑ p : Fin n × Fin 2, (b.toBasis.repr (v 0) p) • b p :=
    (b.toBasis.sum_repr (v 0)).symm
  rw [hv_eq, map_sum]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [map_smul, hderiv_b p, smul_zero]

/-- Full `↔` kernel characterization (`eq:L-kernel`):
`mixedWedgeRatio hσ hn (realIDelDelBar E u) α k = 0 ↔ ∃ c : ℝ, ∀ x, u x = c`. -/
theorem mixedWedgeRatio_realIDelDelBar_eq_zero_iff [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : SmoothTwoForm 𝓘(ℝ, E) M} (hα_closed : α.IsClosed) (hα : IsKPositive hσ hn k α)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    mixedWedgeRatio hσ hn (realIDelDelBar E u) α k = 0 ↔ ∃ c : ℝ, ∀ x : M, u x = c := by
  refine ⟨eq_const_of_mixedWedgeRatio_realIDelDelBar_eq_zero hσ hn hk1 hkn hα_closed hα, ?_⟩
  rintro ⟨c, hc⟩
  have hu : u = ContMDiffMap.const c := ContMDiffMap.ext hc
  subst hu; funext x
  rw [realIDelDelBar_const, mixedWedgeRatio_of_mem hσ hn hk1 hkn]
  have hz : mixedWedgeTopForm σ 0 α hk1 hkn = 0 := by
    rw [mixedWedgeTopForm_def, map_zero, LinearMap.zero_apply, map_zero]
  rw [hz, kahlerFormRatio_zero]; rfl

end EnergyAndKernel

/-! ### Part 4: Complex $k$-Hessian Solvability Interface & Unconditional $k = 1, n$ Proofs -/

section HessianSolvability

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Complex $k$-Hessian solvability** (`thm:hessian-solvability`): for every smooth strictly
positive density `F` with `∫ F ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal`,
there exists a smooth $k$-Hessian potential `φ ∈ kHessianPotentials hσ hn k` solving
`wedgePowerRatio hσ hn (σ.perturbedForm φ) k = F`, unique modulo global additive constants. -/
def ComplexKHessianSolvable (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) : Prop :=
  ∀ (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
    (∀ x : M, 0 < F x) →
    (∫ x, F x ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal) →
    (∃ φ ∈ kHessianPotentials hσ hn k,
      ∀ x : M, wedgePowerRatio hσ hn (σ.perturbedForm φ) k x = F x) ∧
    (∀ φ₁ ∈ kHessianPotentials hσ hn k, ∀ φ₂ ∈ kHessianPotentials hσ hn k,
      (∀ x : M, wedgePowerRatio hσ hn (σ.perturbedForm φ₁) k x = F x) →
      (∀ x : M, wedgePowerRatio hσ hn (σ.perturbedForm φ₂) k x = F x) →
      (constDiffSetoid E M).r φ₁ φ₂)

omit [BorelSpace M] [T2Space M] in
/-- Definitional unfolding of `ComplexKHessianSolvable`. -/
theorem complexKHessianSolvable_def (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (k : ℕ) :
    ComplexKHessianSolvable hσ hn k =
      ∀ (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        (∀ x : M, 0 < F x) →
        (∫ x, F x ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal) →
        (∃ φ ∈ kHessianPotentials hσ hn k,
          ∀ x : M, wedgePowerRatio hσ hn (σ.perturbedForm φ) k x = F x) ∧
        (∀ φ₁ ∈ kHessianPotentials hσ hn k, ∀ φ₂ ∈ kHessianPotentials hσ hn k,
          (∀ x : M, wedgePowerRatio hσ hn (σ.perturbedForm φ₁) k x = F x) →
          (∀ x : M, wedgePowerRatio hσ hn (σ.perturbedForm φ₂) k x = F x) →
          (constDiffSetoid E M).r φ₁ φ₂) := rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Explicit Poisson identity for `k = 1`:
`wedgePowerRatio hσ hn (σ.perturbedForm φ) 1 x = 1 + (2 * n)⁻¹ * kahlerLaplacian hσ φ x`. -/
theorem wedgePowerRatio_perturbedForm_one (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    wedgePowerRatio hσ hn (σ.perturbedForm φ) 1 x =
      1 + ((2 * (n : ℝ))⁻¹) * kahlerLaplacian hσ φ x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [wedgePowerRatio_one hσ hn hn0 (hσ.invariant.perturbedForm φ) x,
    SmoothTwoForm.perturbedForm_def, kahlerTrace_add]
  have htrσ : (n : ℝ)⁻¹ * kahlerTrace hσ σ x = 1 := by
    rw [← wedgePowerRatio_one hσ hn hn0 hσ.invariant x, wedgePowerRatio_self hσ hn hn0]
  have htrφ : kahlerTrace hσ (realIDelDelBar E φ) x = (2⁻¹ : ℝ) * kahlerLaplacian hσ φ x :=
    kahlerTrace_realIDelDelBar hσ φ x
  rw [mul_add, htrσ, htrφ]
  field_simp [hnR]

/-- **Unconditional complex $1$-Hessian (Poisson) solvability**: on any compact connected Hausdorff
Kähler manifold `(M, σ)` of positive complex dimension `n`, `ComplexKHessianSolvable hσ hn 1`
holds unconditionally under standard Lean axioms. -/
theorem complexKHessianSolvable_one [ConnectedSpace M] (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) :
    ComplexKHessianSolvable hσ hn 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  intro F hF_pos hF_int
  let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := (2 * (n : ℝ)) • (F - ContMDiffMap.const 1)
  have hg_int : ∫ x, g x ∂hσ.kahlerVolMeasure = 0 := by
    change ∫ x, (2 * (n : ℝ)) * (F x - 1) ∂hσ.kahlerVolMeasure = 0
    rw [integral_const_mul,
      integral_sub
        (F.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (integrable_const (1 : ℝ)),
      hF_int]
    simp [Measure.real_def]
  obtain ⟨φ, ⟨_, hφ_lap⟩, _⟩ := existsUnique_smooth_kahlerLaplacian_eq hσ g hg_int
  have hφ_eq (x : M) : wedgePowerRatio hσ hn (σ.perturbedForm φ) 1 x = F x := by
    rw [wedgePowerRatio_perturbedForm_one hσ hn hn0 φ x, hφ_lap x]
    change 1 + (2 * (n : ℝ))⁻¹ * ((2 * (n : ℝ)) * (F x - 1)) = F x
    field_simp [hnR]; ring
  have hφ_mem : φ ∈ kHessianPotentials hσ hn 1 := by
    refine ⟨hσ.invariant.perturbedForm φ, fun x j hj ↦ ?_⟩
    have hj1 : j = 1 := by rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega
    subst hj1; rw [hφ_eq x]; exact hF_pos x
  refine ⟨⟨φ, hφ_mem, hφ_eq⟩, fun φ₁ _ φ₂ _ h₁ h₂ ↦ ?_⟩
  have hdiff_lap (x : M) : kahlerLaplacian hσ (φ₁ - φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) x = 0 := by
    have h1 := h₁ x; have h2 := h₂ x
    rw [wedgePowerRatio_perturbedForm_one hσ hn hn0 φ₁ x] at h1
    rw [wedgePowerRatio_perturbedForm_one hσ hn hn0 φ₂ x] at h2
    have hlap_eq : kahlerLaplacian hσ φ₁ x = kahlerLaplacian hσ φ₂ x := by
      have hne : (2 * (n : ℝ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero hnR)
      exact mul_left_cancel₀ hne (by linarith)
    have hadd_fun : ((φ₁ - φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : M → ℝ) + (φ₂ : M → ℝ) =
        (φ₁ : M → ℝ) := funext fun y ↦ sub_add_cancel (φ₁ y) (φ₂ y)
    have hsum_lap := kahlerLaplacian_add hσ ((φ₁ - φ₂).contMDiff.of_le (by simp))
      (φ₂.contMDiff.of_le (by simp)) x
    rw [hadd_fun, hlap_eq] at hsum_lap
    linarith
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine ⟨φ₁ x₀ - φ₂ x₀, fun x ↦ ?_⟩
  exact apply_eq_of_kahlerLaplacian_eq_zero hσ ((φ₁ - φ₂).contMDiff.of_le (by simp)) hdiff_lap x x₀

/-- **Unconditional complex $n$-Hessian (Monge–Ampère / Yau) solvability**: on any compact
connected Hausdorff Kähler manifold `(M, σ)` of positive complex dimension `n`,
`ComplexKHessianSolvable hσ hn n` holds unconditionally under standard Lean axioms via Yau's
theorem
(`SmoothTwoForm.IsKahler.smoothYau_exists`) and Calabi uniqueness
(`eq_const_of_perturbedForm_wedgePow_eq`). -/
theorem complexKHessianSolvable_n [ConnectedSpace M] (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) :
    ComplexKHessianSolvable hσ hn n := by
  intro F hF_pos hF_int
  obtain ⟨φ, hφ_mem, _, hφ_ma⟩ := hσ.smoothYau_exists hn hn0 F hF_pos hF_int
  refine ⟨⟨φ, (kHessianPotentials_n_eq_kahlerPotentials hσ hn).symm ▸ hφ_mem, fun x ↦ ?_⟩,
    fun φ₁ h₁_mem φ₂ h₂_mem h₁ h₂ ↦ ?_⟩
  · rw [wedgePowerRatio_n_eq_maRatio hσ hn]; exact hφ_ma x
  · rw [kHessianPotentials_n_eq_kahlerPotentials hσ hn] at h₁_mem h₂_mem
    have hτ₁ : (σ.perturbedForm φ₁).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ₁).mpr h₁_mem
    have hτ₂ : (σ.perturbedForm φ₂).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ₂).mpr h₂_mem
    have hpert : (σ.perturbedForm φ₂).perturbedForm (φ₁ - φ₂) = σ.perturbedForm φ₁ := by
      simp only [SmoothTwoForm.perturbedForm_def, map_sub]; abel
    have hτ_eq : (σ.perturbedForm φ₁).wedgePow n = (σ.perturbedForm φ₂).wedgePow n := by
      ext x v
      rw [hσ.wedgePow_eq_maRatio_smul (σ.perturbedForm φ₁) hn x,
        hσ.wedgePow_eq_maRatio_smul (σ.perturbedForm φ₂) hn x,
        ← wedgePowerRatio_n_eq_maRatio hσ hn, ← wedgePowerRatio_n_eq_maRatio hσ hn, h₁ x, h₂ x]
    exact eq_const_of_perturbedForm_wedgePow_eq hτ₂ hn (hpert.symm ▸ hτ₁) (hpert.symm ▸ hτ_eq)

/-- **Sharpness of `1 ≤ k` (`k = 0` failure on nontrivial compact Kähler manifolds)**: on any
compact Hausdorff nontrivial complex manifold `M` with Kähler form `σ`,
`ComplexKHessianSolvable hσ hn 0` is false because `wedgePowerRatio hσ hn α 0 = 1` identically,
whereas `M` admits a non-constant positive smooth density of total mass `V`. -/
theorem not_complexKHessianSolvable_zero [Nontrivial M] (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    ¬ ComplexKHessianSolvable hσ hn 0 := by
  intro hsolv
  have : Nonempty M := inferInstance
  have hV_pos : 0 < (hσ.kahlerVolMeasure Set.univ).toReal :=
    ENNReal.toReal_pos (hσ.kahlerVolMeasure_univ_pos.ne') (measure_ne_top _ _)
  set V : ℝ := (hσ.kahlerVolMeasure Set.univ).toReal
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne M
  obtain ⟨U₀, U₁, hU₀, hU₁, hx₀, hx₁, hdisj⟩ := t2_separation hne
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  obtain ⟨ψ, hψ_zero, hψ_one, hψ_mem⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E) hU₀.isClosed_compl isClosed_singleton
      (Set.disjoint_singleton_right.mpr (by simpa using hx₀)) (n := (⊤ : ℕ∞))
  have hψ1 : ψ x₀ = 1 := hψ_one (Set.mem_singleton x₀)
  have hψ0 : ψ x₁ = 0 :=
    hψ_zero (show x₁ ∈ U₀ᶜ from fun hx₁U₀ ↦ Set.disjoint_left.mp hdisj hx₁U₀ hx₁)
  set m : ℝ := (∫ x, ψ x ∂hσ.kahlerVolMeasure) / V
  have hm_lt : m < 1 := by
    have hdiff_nn : ∀ x : M, 0 ≤ 1 - ψ x := fun x ↦ sub_nonneg.mpr (hψ_mem x).2
    have hdiff_cont : Continuous (fun x : M ↦ 1 - ψ x) :=
      continuous_const.sub ψ.contMDiff.continuous
    have : Measure.IsOpenPosMeasure hσ.kahlerVolMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
    have hpos_int : 0 < ∫ x, (1 - ψ x) ∂hσ.kahlerVolMeasure := by
      have hne0 : ∫ x, (1 - ψ x) ∂hσ.kahlerVolMeasure ≠ 0 := by
        intro h0
        have hae := (integral_eq_zero_iff_of_nonneg hdiff_nn
          (hdiff_cont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).mp h0
        have hall : ∀ x : M, 1 - ψ x = 0 :=
          congrFun ((hdiff_cont.ae_eq_iff_eq _ continuous_zero).mp hae)
        have := hall x₁
        linarith [hψ0]
      exact lt_of_le_of_ne (integral_nonneg hdiff_nn) hne0.symm
    have hsub : ∫ x, (1 - ψ x) ∂hσ.kahlerVolMeasure = V - ∫ x, ψ x ∂hσ.kahlerVolMeasure := by
      rw [integral_sub (integrable_const (1 : ℝ))
        (ψ.contMDiff.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      simp [V, Measure.real_def]
    dsimp only [m]
    exact (div_lt_one hV_pos).mpr (by linarith)
  let F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ContMDiffMap.const (1 : ℝ) + ((2⁻¹ : ℝ) : ℝ) • (ψ - ContMDiffMap.const m)
  have hF_pos (x : M) : 0 < F x := by
    change 0 < 1 + 2⁻¹ * (ψ x - m)
    have hψ_ge : 0 ≤ ψ x := (hψ_mem x).1
    linarith
  have hF_int : ∫ x, F x ∂hσ.kahlerVolMeasure = V := by
    have hψ_int : Integrable (fun x : M ↦ ψ x) hσ.kahlerVolMeasure :=
      ψ.contMDiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpert_int : Integrable (fun x : M ↦ (2⁻¹ : ℝ) * (ψ x - m)) hσ.kahlerVolMeasure :=
      (hψ_int.sub (integrable_const m)).const_mul _
    change ∫ x, (1 + (2⁻¹ : ℝ) * (ψ x - m)) ∂hσ.kahlerVolMeasure = V
    rw [integral_add (integrable_const (1 : ℝ)) hpert_int, integral_const_mul,
      integral_sub hψ_int (integrable_const m)]
    have h1 : ∫ _ : M, (1 : ℝ) ∂hσ.kahlerVolMeasure = V := by simp [V, Measure.real_def]
    have hmV : ∫ _ : M, m ∂hσ.kahlerVolMeasure = m * V := by simp [V, Measure.real_def, mul_comm]
    rw [h1, hmV]
    have hm_mul : m * V = ∫ x, ψ x ∂hσ.kahlerVolMeasure := div_mul_cancel₀ _ hV_pos.ne'
    linarith
  obtain ⟨⟨φ, _, hφ_eq⟩, _⟩ := hsolv F hF_pos hF_int
  have h0 := hφ_eq x₀
  have h1 := hφ_eq x₁
  rw [wedgePowerRatio_zero hσ hn] at h0 h1
  change 1 = 1 + 2⁻¹ * (ψ x₀ - m) at h0
  change 1 = 1 + 2⁻¹ * (ψ x₁ - m) at h1
  linarith [hψ1, hψ0]

end HessianSolvability

end TauCeti

section OnePointKHessianWitness

open TauCeti

/-- **Compact Kähler positive & negative witness on `OnePoint ℂ`**: with the Fubini–Study Kähler
form `OnePoint.isKahler_fubiniStudyForm` (complex dimension `1`), `ComplexKHessianSolvable` holds
unconditionally at `k = 1` and fails at `k = 0`. -/
theorem OnePoint.complexKHessianSolvable_fubiniStudy_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    ComplexKHessianSolvable OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) 1 ∧
      ¬ ComplexKHessianSolvable OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) 0 := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  exact ⟨complexKHessianSolvable_one OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ)
    Nat.one_pos,
    not_complexKHessianSolvable_zero OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ)⟩

end OnePointKHessianWitness

