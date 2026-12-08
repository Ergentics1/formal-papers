module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local `Lᵖ` Spaces, Parabolic Test Functions, and Capacity Functionals

Foundational definitions, algebraic and Fubini--Tonelli equivalences, and capacity functionals for
the nonlinear parabolic capacity method applied to the inhomogeneous semilinear heat equation
$$\partial_t u - \Delta_x u = |u|^p + w(x) \qquad \text{in } (0, \infty) \times E$$
on a finite-dimensional real inner product space `E`.

## Main declarations

* `MeasureTheory.MemLpLoc`: local `L^p(U, μ)` membership on an arbitrary topological measure space
  via `MemLp f p (μ.restrict K)` on every compact subset `K ⊆ U`, with `_def`, `_iff`, monotonicity,
  `ContinuousOn.memLpLoc_of_isFiniteMeasureOnCompacts`, and `MemLpLoc.locallyIntegrableOn`.
* `TauCeti.PDE.IsParabolicTestFun`,
  `PaperLib.Analysis.PDE.ParabolicCapacity.parabolicTimeDeriv`,
  `TauCeti.PDE.parabolicSpatialDeriv`, `TauCeti.PDE.parabolicSpatialFDeriv2`,
  `TauCeti.PDE.parabolicSpatialLaplacian`: compactly supported $C_c^{1,2}((0, \infty) \times E)$
  test functions and their partial time derivative, spatial derivatives, and spatial Laplacian.
* `TauCeti.PDE.separableTest`: tensor-product test functions $(\eta \otimes \phi)(t, x) =
  \eta(t)\,\phi(x)$ with regularity, support, derivative, and nonnegativity API.
* `TauCeti.PDE.IsGlobalWeakSemilinearHeat`: global weak solutions in $L^p_{\mathrm{loc}}((0, \infty)
  \times E)$ of $\partial_t u - \Delta_x u = |u|^p + w(x)$ for $p > 1$ and
  $w \in L^1_{\mathrm{loc}}(E)$, together with product-space integrability and Fubini--Tonelli
  identities.
* `TauCeti.PDE.youngCapacityConst`, `TauCeti.PDE.parabolicTimeCapDensity`,
  `TauCeti.PDE.parabolicSpaceCapDensity`, `TauCeti.PDE.parabolicTimeCapJ1`,
  `TauCeti.PDE.parabolicSpaceCapJ2`, `TauCeti.PDE.timeProfileCapI0`,
  `TauCeti.PDE.timeProfileCapI1`, `TauCeti.PDE.spaceProfileCapK0`,
  `TauCeti.PDE.spaceProfileCapK2`: the Young capacity constant $c_p$ and the extended nonnegative
  parabolic capacity functionals $J_1, J_2$ and $1\mathrm{D}$/spatial factors $I_0, I_1, K_0, K_2$.
* `TauCeti.PDE.exists_contDiff_hasCompactSupport_integral_mul_pos_of_not_ae_zero`: existence of a
  smooth compactly supported test function pairing positively with any nonzero locally integrable
  forcing.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian NNReal

/-! ### 1. General Local `Lᵖ` Spaces -/

namespace MeasureTheory

section MemLpLocBasic

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  {p q : ℝ≥0∞} {U V : Set X} {f g : X → F} {μ : Measure X}

/-- A map `f : X → F` belongs to the local Lebesgue space `L^p_loc(U, μ)` if it belongs to
`L^p(μ.restrict K)` for every compact subset `K ⊆ U`. -/
def MemLpLoc (f : X → F) (p : ℝ≥0∞) (U : Set X) (μ : Measure X) : Prop :=
  ∀ K : Set X, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K)

/-- Unfolding identity for `MeasureTheory.MemLpLoc`. -/
theorem memLpLoc_def (f : X → F) (p : ℝ≥0∞) (U : Set X) (μ : Measure X) :
    MemLpLoc f p U μ = (∀ K : Set X, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K)) :=
  rfl

/-- Characterization of local `Lᵖ` membership in terms of compact subsets. -/
theorem memLpLoc_iff :
    MemLpLoc f p U μ ↔ ∀ K : Set X, K ⊆ U → IsCompact K → MemLp f p (μ.restrict K) :=
  Iff.rfl

/-- Local `Lᵖ` membership restricts to subsets. -/
theorem MemLpLoc.mono_set (hf : MemLpLoc f p U μ) (hVU : V ⊆ U) : MemLpLoc f p V μ :=
  fun K hK hc ↦ hf K (hK.trans hVU) hc

/-- Local `Lᵖ` membership transfers to `Lᵖ` on any compact subset of `U`. -/
theorem MemLpLoc.memLp_of_isCompact_subset (hf : MemLpLoc f p U μ) {K : Set X} (hKU : K ⊆ U)
    (hKc : IsCompact K) : MemLp f p (μ.restrict K) :=
  hf K hKU hKc

/-- Local `Lᵖ` membership gives `Lᵖ` on any set whose closure is compact and contained in `U`. -/
theorem MemLpLoc.memLp_of_closure_subset (hf : MemLpLoc f p U μ) {W : Set X}
    (hWc : IsCompact (closure W)) (hWU : closure W ⊆ U) : MemLp f p (μ.restrict W) :=
  (hf _ hWU hWc).mono_measure (Measure.restrict_mono subset_closure le_rfl)

/-- Global `Lᵖ` membership implies local `Lᵖ` membership on any set. -/
theorem MemLp.to_memLpLoc (hf : MemLp f p μ) (U : Set X) : MemLpLoc f p U μ :=
  fun _ _ _ ↦ hf.restrict _

/-- Almost-everywhere equality on `U` preserves local `Lᵖ` membership. -/
theorem MemLpLoc.congr_ae (hf : MemLpLoc f p U μ) (hfg : f =ᵐ[μ.restrict U] g) :
    MemLpLoc g p U μ :=
  fun K hK hc ↦ (hf K hK hc).ae_eq (ae_mono (Measure.restrict_mono_set μ hK) hfg)

/-- The zero function belongs to every local `Lᵖ` class. -/
@[simp]
theorem memLpLoc_zero : MemLpLoc (0 : X → F) p U μ :=
  fun _ _ _ ↦ MemLp.zero

/-- Local `Lᵖ` membership is closed under addition. -/
theorem MemLpLoc.add (hf : MemLpLoc f p U μ) (hg : MemLpLoc g p U μ) :
    MemLpLoc (f + g) p U μ :=
  fun K hK hc ↦ (hf K hK hc).add (hg K hK hc)

/-- Local `Lᵖ` membership is closed under negation. -/
theorem MemLpLoc.neg (hf : MemLpLoc f p U μ) : MemLpLoc (-f) p U μ :=
  fun K hK hc ↦ (hf K hK hc).neg

/-- Local `Lᵖ` membership is closed under subtraction. -/
theorem MemLpLoc.sub (hf : MemLpLoc f p U μ) (hg : MemLpLoc g p U μ) :
    MemLpLoc (f - g) p U μ :=
  fun K hK hc ↦ (hf K hK hc).sub (hg K hK hc)

/-- Decreasing the exponent preserves local `Lᵖ` membership whenever compact sets have finite
measure. -/
theorem MemLpLoc.mono_exponent [IsFiniteMeasureOnCompacts μ] (hf : MemLpLoc f p U μ)
    (hqp : q ≤ p) : MemLpLoc f q U μ := by
  intro K hK hc
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact (hf K hK hc).mono_exponent hqp

/-- A locally `Lᵖ` function with `1 ≤ p` is integrable on every compact subset of `U` when compact
sets have finite measure. -/
theorem MemLpLoc.integrableOn_isCompact [IsFiniteMeasureOnCompacts μ] (hf : MemLpLoc f p U μ)
    (hp : 1 ≤ p) {K : Set X} (hKU : K ⊆ U) (hKc : IsCompact K) : IntegrableOn f K μ := by
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hKc.measure_lt_top⟩
  exact (hf K hKU hKc).integrable hp

/-- A locally `Lᵖ` function (`1 ≤ p`) on a locally closed set of a locally compact space is
locally integrable there whenever compact sets have finite measure. -/
theorem MemLpLoc.locallyIntegrableOn [LocallyCompactSpace X]
    [IsFiniteMeasureOnCompacts μ] (hf : MemLpLoc f p U μ) (hp : 1 ≤ p) (hU : IsLocallyClosed U) :
    LocallyIntegrableOn f U μ :=
  (locallyIntegrableOn_iff hU).2 fun _ hKU hKc ↦ hf.integrableOn_isCompact hp hKU hKc

end MemLpLocBasic

section MemLpLocContinuous

variable {X F : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup F] {p : ℝ≥0∞} {U : Set X} {f : X → F} {μ : Measure X}
  [IsFiniteMeasureOnCompacts μ]

/-- A function continuous on `U` is locally `Lᵖ` there for every `p` whenever compact sets are
measurable and have finite measure. -/
theorem _root_.ContinuousOn.memLpLoc_of_isFiniteMeasureOnCompacts (hf : ContinuousOn f U) : MemLpLoc
    f p U μ := by
  intro K hK hc
  obtain ⟨C, hC⟩ := (hc.image_of_continuousOn (hf.mono hK)).isBounded.exists_norm_le
  have hmeas : AEStronglyMeasurable f (μ.restrict K) :=
    (hf.mono hK).aestronglyMeasurable_of_subset_isCompact hc hc.measurableSet subset_rfl
  have htop : MemLp f ∞ (μ.restrict K) :=
    memLp_top_of_bound hmeas C
      (ae_restrict_of_forall_mem hc.measurableSet fun x hx ↦ hC (f x) (mem_image_of_mem f hx))
  have hfin : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hc.measure_lt_top⟩
  exact htop.mono_exponent le_top

/-- Constant functions belong to every local `Lᵖ` class whenever compact sets are measurable and
have finite measure. -/
@[simp]
theorem memLpLoc_const (c : F) : MemLpLoc (fun _ : X ↦ c) p U μ :=
  continuousOn_const.memLpLoc_of_isFiniteMeasureOnCompacts

end MemLpLocContinuous

section MemLpLocSMul

variable {X F : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p : ℝ≥0∞} {U : Set X} {f : X → F} {μ : Measure X}

/-- Scalar multiplication by a constant preserves local `Lᵖ` membership. -/
theorem MemLpLoc.const_smul (hf : MemLpLoc f p U μ) (c : ℝ) : MemLpLoc (c • f) p U μ :=
  fun K hK hc ↦ (hf K hK hc).const_smul c

end MemLpLocSMul

end MeasureTheory

/-! ### 2. Parabolic Test Functions and Weak Semilinear Heat Formulation -/

namespace PaperLib.Analysis.PDE.ParabolicCapacity

/-- The partial time derivative $\partial_t \varphi(t, x)$ of a test function on
$\mathbb{R} \times E$. -/
def parabolicTimeDeriv {E : Type*} (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  deriv (fun s ↦ φ (s, p.2)) p.1

/-- Definitional unfolding of `parabolicTimeDeriv`. -/
lemma parabolicTimeDeriv_def {E : Type*} (φ : ℝ × E → ℝ) (p : ℝ × E) :
    parabolicTimeDeriv φ p = deriv (fun s ↦ φ (s, p.2)) p.1 :=
  rfl

end PaperLib.Analysis.PDE.ParabolicCapacity

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.ParabolicCapacity

section TestSpaceTime

variable {E : Type*}

@[simp]
lemma parabolicTimeDeriv_zero : parabolicTimeDeriv (0 : ℝ × E → ℝ) = 0 := by
  ext p
  simp [parabolicTimeDeriv]

/-- Tensor product `(η ⊗ φ)(t, x) = η(t) * φ(x)` of a temporal profile `η : ℝ → ℝ` and a spatial
profile `φ : E → ℝ`. -/
def separableTest (η : ℝ → ℝ) (φ : E → ℝ) (p : ℝ × E) : ℝ :=
  η p.1 * φ p.2

@[simp, grind =]
theorem separableTest_apply (η : ℝ → ℝ) (φ : E → ℝ) (p : ℝ × E) :
    separableTest η φ p = η p.1 * φ p.2 :=
  rfl

/-- `separableTest` preserves nonnegativity when both factors are nonnegative. -/
theorem separableTest_nonneg {η : ℝ → ℝ} {φ : E → ℝ} (hη : ∀ t, 0 ≤ η t) (hφ : ∀ x, 0 ≤ φ x)
    (p : ℝ × E) : 0 ≤ separableTest η φ p :=
  mul_nonneg (hη p.1) (hφ p.2)

/-- Partial time derivative of a separable test function `(η ⊗ φ)(t, x) = η(t) φ(x)`. -/
@[simp]
theorem parabolicTimeDeriv_separableTest {η : ℝ → ℝ} (hη : Differentiable ℝ η) (φ : E → ℝ)
    (p : ℝ × E) : parabolicTimeDeriv (separableTest η φ) p = deriv η p.1 * φ p.2 := by
  simp only [parabolicTimeDeriv_def, separableTest_apply]
  exact ((hη p.1).hasDerivAt.mul_const (φ p.2)).deriv

end TestSpaceTime

section TestSpaceSupport

variable {E : Type*} [TopologicalSpace E]

private lemma eq_zero_nhds_of_notMem_tsupport_left {φ : ℝ × E → ℝ} {t : ℝ} {x : E}
    (hp : (t, x) ∉ tsupport φ) : (fun s ↦ φ (s, x)) =ᶠ[𝓝 t] 0 := by
  have hnhds : (tsupport φ)ᶜ ∈ 𝓝 (t, x) := (isClosed_tsupport φ).isOpen_compl.mem_nhds hp
  have hmap : ContinuousAt (fun s : ℝ ↦ (s, x)) t :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hmap.preimage_mem_nhds hnhds] with s hs
  exact image_eq_zero_of_notMem_tsupport hs

private lemma eq_zero_nhds_of_notMem_tsupport_right {φ : ℝ × E → ℝ} {t : ℝ} {x : E}
    (hp : (t, x) ∉ tsupport φ) : (fun y ↦ φ (t, y)) =ᶠ[𝓝 x] 0 := by
  have hnhds : (tsupport φ)ᶜ ∈ 𝓝 (t, x) := (isClosed_tsupport φ).isOpen_compl.mem_nhds hp
  have hmap : ContinuousAt (fun y : E ↦ (t, y)) x :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [hmap.preimage_mem_nhds hnhds] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

/-- Outside `tsupport φ`, the partial time derivative `parabolicTimeDeriv φ` vanishes. -/
theorem parabolicTimeDeriv_eq_zero_of_notMem_tsupport {φ : ℝ × E → ℝ} {p : ℝ × E}
    (hp : p ∉ tsupport φ) : parabolicTimeDeriv φ p = 0 := by
  have h := eq_zero_nhds_of_notMem_tsupport_left (t := p.1) (x := p.2) (by simpa using hp)
  simp [parabolicTimeDeriv_def, h.deriv_eq]

/-- `tsupport (parabolicTimeDeriv φ)` is contained in `tsupport φ`. -/
theorem tsupport_parabolicTimeDeriv_subset (φ : ℝ × E → ℝ) :
    tsupport (parabolicTimeDeriv φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hp ↦ by
    by_contra hnot
    exact hp (parabolicTimeDeriv_eq_zero_of_notMem_tsupport hnot)) (isClosed_tsupport φ)

/-- Support enclosure for `separableTest η φ`. -/
theorem tsupport_separableTest_subset (η : ℝ → ℝ) (φ : E → ℝ) :
    tsupport (separableTest η φ) ⊆ tsupport η ×ˢ tsupport φ := by
  refine closure_minimal (fun p hp ↦ ?_) ((isClosed_tsupport η).prod (isClosed_tsupport φ))
  rw [Function.mem_support, separableTest_apply, mul_ne_zero_iff] at hp
  exact ⟨subset_tsupport η hp.1, subset_tsupport φ hp.2⟩

end TestSpaceSupport

section TestSpaceNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The spatial Fréchet derivative $D_x \varphi(t, x)$ of a test function on
$\mathbb{R} \times E$. -/
def parabolicSpatialDeriv (φ : ℝ × E → ℝ) (p : ℝ × E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun x ↦ φ (p.1, x)) p.2

/-- The second spatial Fréchet derivative $D_x^2 \varphi(t, x)$ of a test function on
$\mathbb{R} \times E$. -/
def parabolicSpatialFDeriv2 (φ : ℝ × E → ℝ) (p : ℝ × E) : E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) y) p.2

lemma parabolicSpatialDeriv_def (φ : ℝ × E → ℝ) (p : ℝ × E) :
    parabolicSpatialDeriv φ p = fderiv ℝ (fun x ↦ φ (p.1, x)) p.2 :=
  rfl

lemma parabolicSpatialFDeriv2_def (φ : ℝ × E → ℝ) (p : ℝ × E) :
    parabolicSpatialFDeriv2 φ p = fderiv ℝ (fun y ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) y) p.2 :=
  rfl

/-- Parabolic $C_c^{1,2}((0, \infty) \times E)$ test-function predicate: $\varphi$ is globally
continuous with compact support inside $(0, \infty) \times E$, has a jointly continuous partial
time derivative on $(0, \infty) \times E$, and is spatially $C^2$ at each positive time with
jointly continuous first and second spatial Fréchet derivatives. -/
def IsParabolicTestFun (φ : ℝ × E → ℝ) : Prop :=
  Continuous φ ∧
    HasCompactSupport φ ∧
    tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) ∧
    (∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      DifferentiableAt ℝ (fun s ↦ φ (s, p.2)) p.1) ∧
    ContinuousOn (parabolicTimeDeriv φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Ioi (0 : ℝ), ContDiff ℝ 2 (fun x ↦ φ (t, x))) ∧
    ContinuousOn (parabolicSpatialDeriv φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
    ContinuousOn (parabolicSpatialFDeriv2 φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)

lemma isParabolicTestFun_def (φ : ℝ × E → ℝ) :
    IsParabolicTestFun φ =
      (Continuous φ ∧
        HasCompactSupport φ ∧
        tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) ∧
        (∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
          DifferentiableAt ℝ (fun s ↦ φ (s, p.2)) p.1) ∧
        ContinuousOn (parabolicTimeDeriv φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ioi (0 : ℝ), ContDiff ℝ 2 (fun x ↦ φ (t, x))) ∧
        ContinuousOn (parabolicSpatialDeriv φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        ContinuousOn (parabolicSpatialFDeriv2 φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
  rfl

theorem isParabolicTestFun_iff (φ : ℝ × E → ℝ) :
    IsParabolicTestFun φ ↔
      Continuous φ ∧
        HasCompactSupport φ ∧
        tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) ∧
        (∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
          DifferentiableAt ℝ (fun s ↦ φ (s, p.2)) p.1) ∧
        ContinuousOn (parabolicTimeDeriv φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Ioi (0 : ℝ), ContDiff ℝ 2 (fun x ↦ φ (t, x))) ∧
        ContinuousOn (parabolicSpatialDeriv φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
        ContinuousOn (parabolicSpatialFDeriv2 φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  Iff.rfl

@[simp]
theorem isParabolicTestFun_zero : IsParabolicTestFun (0 : ℝ × E → ℝ) := by
  have h1 : parabolicSpatialDeriv (0 : ℝ × E → ℝ) = 0 := by
    ext p v
    simp [parabolicSpatialDeriv_def]
  have h2 : parabolicSpatialFDeriv2 (0 : ℝ × E → ℝ) = 0 := by
    ext p v w
    have h0 : (fun y : E ↦ fderiv ℝ (fun _ : E ↦ (0 : ℝ)) y) = 0 := by
      ext y z
      simp
    simp [parabolicSpatialFDeriv2_def, h0]
  refine ⟨continuous_zero, HasCompactSupport.zero, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    exact differentiableAt_const (0 : ℝ)
  · rw [parabolicTimeDeriv_zero]
    exact continuousOn_const
  · intro _ _
    exact contDiff_const
  · rw [h1]
    exact continuousOn_const
  · rw [h2]
    exact continuousOn_const

/-- For any `φ` satisfying `IsParabolicTestFun`, the partial time derivative is globally
continuous and compactly supported inside `(0, ∞) × E`. -/
theorem IsParabolicTestFun.continuous_timeDeriv {φ : ℝ × E → ℝ} (hφ : IsParabolicTestFun φ) :
    Continuous (parabolicTimeDeriv φ) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p.1 ∈ Set.Ioi (0 : ℝ)
  · have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
    exact hφ.2.2.2.2.1.continuousAt (hopen.mem_nhds ⟨hp, trivial⟩)
  · have hnot : p ∉ tsupport φ := fun hmem ↦ hp (hφ.2.2.1 hmem).1
    have hzero : parabolicTimeDeriv φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact parabolicTimeDeriv_eq_zero_of_notMem_tsupport hq
    exact continuousAt_const.congr hzero.symm

/-- For any `φ` satisfying `IsParabolicTestFun`, `parabolicTimeDeriv φ` has compact support inside
`tsupport φ`. -/
theorem IsParabolicTestFun.hasCompactSupport_timeDeriv {φ : ℝ × E → ℝ} (hφ : IsParabolicTestFun φ) :
    HasCompactSupport (parabolicTimeDeriv φ) :=
  hφ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_parabolicTimeDeriv_subset φ)

/-- Every `φ ∈ C_c^2(ℝ × E)` supported inside `(0, ∞) × E` satisfies `IsParabolicTestFun`. -/
theorem isParabolicTestFun_of_contDiff {φ : ℝ × E → ℝ} (hcd : ContDiff ℝ 2 φ)
    (hcs : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) :
    IsParabolicTestFun φ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hcd.fderiv_right (by norm_num)
  have hcont1 : Continuous (fderiv ℝ φ) := hcd.continuous_fderiv (by norm_num)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ φ)) := h1.continuous_fderiv (by norm_num)
  let ι₁ : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let ι₂ : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip ι₁
  let ι₃ : (ℝ × E →L[ℝ] ℝ × E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) (E →L[ℝ] ℝ)).flip ι₁).comp
      (ContinuousLinearMap.compL ℝ (ℝ × E) (ℝ × E →L[ℝ] ℝ) (E →L[ℝ] ℝ) ι₂)
  have hprod : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E) = ι₁ := by
    ext <;> simp [ι₁]
  have htimeEq : parabolicTimeDeriv φ = fun p ↦ fderiv ℝ φ p (1, 0) := by
    ext p
    have hmap : HasFDerivAt (fun s : ℝ ↦ (s, p.2))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) p.1 :=
      (hasFDerivAt_id (p.1 : ℝ)).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)
    have hp1 : HasFDerivAt (fun s : ℝ ↦ φ (s, p.2))
        ((fderiv ℝ φ p).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E))) p.1 :=
      ((hcd.differentiable (by norm_num) p).hasFDerivAt).comp p.1 hmap
    simpa [parabolicTimeDeriv_def] using hp1.hasDerivAt.deriv
  have hsp1Eq : parabolicSpatialDeriv φ = fun p ↦ ι₂ (fderiv ℝ φ p) := by
    ext p v
    have hcomp : HasFDerivAt (fun x ↦ φ (p.1, x)) ((fderiv ℝ φ p).comp ι₁) p.2 := by
      simpa [Function.comp_def, hprod] using ((hcd.differentiable (by norm_num) p).hasFDerivAt).comp
        p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (p.2 : E)))
    simp [parabolicSpatialDeriv_def, hcomp.fderiv, ι₂, ContinuousLinearMap.compL_apply]
  have hsp2Eq : parabolicSpatialFDeriv2 φ = fun p ↦ ι₃ (fderiv ℝ (fderiv ℝ φ) p) := by
    ext p v w
    have h1x : (fun y ↦ fderiv ℝ (fun x ↦ φ (p.1, x)) y) = fun y ↦ ι₂ (fderiv ℝ φ (p.1, y)) := by
      ext y u
      have hc : HasFDerivAt (fun x ↦ φ (p.1, x)) ((fderiv ℝ φ (p.1, y)).comp ι₁) y := by
        simpa [Function.comp_def, hprod] using
          ((hcd.differentiable (by norm_num) (p.1, y)).hasFDerivAt).comp y
            ((hasFDerivAt_const (𝕜 := ℝ) p.1 y).prodMk (hasFDerivAt_id (y : E)))
      simp [hc.fderiv, ι₂, ContinuousLinearMap.compL_apply]
    have h2x : HasFDerivAt (fun y ↦ ι₂ (fderiv ℝ φ (p.1, y)))
        (ι₂.comp ((fderiv ℝ (fderiv ℝ φ) p).comp ι₁)) p.2 := by
      simpa [Function.comp_def, hprod] using ι₂.hasFDerivAt.comp p.2
        (((h1.differentiable (by norm_num) p).hasFDerivAt).comp p.2
          ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (p.2 : E))))
    rw [parabolicSpatialFDeriv2_def, h1x, h2x.fderiv]
    simp [ι₃, ι₂, ContinuousLinearMap.compL_apply]
  refine ⟨hcd.continuous, hcs, hsupp, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    exact (hcd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) p.1
  · rw [htimeEq]
    exact (hcont1.clm_apply continuous_const).continuousOn
  · intro t _
    exact hcd.comp (contDiff_const.prodMk contDiff_id)
  · rw [hsp1Eq]
    exact (ι₂.continuous.comp hcont1).continuousOn
  · rw [hsp2Eq]
    exact (ι₃.continuous.comp hcont2).continuousOn

/-- Every parabolic test function vanishes outside a compact box `[a, b] × closedBall 0 R` with
`0 < a ≤ b` and `0 < R`. -/
theorem IsParabolicTestFun.exists_box_tsupport {φ : ℝ × E → ℝ} (hφ : IsParabolicTestFun φ) :
    ∃ a b R : ℝ, 0 < a ∧ a ≤ b ∧ 0 < R ∧
      tsupport φ ⊆ Set.Icc a b ×ˢ Metric.closedBall (0 : E) R := by
  have hK : IsCompact (tsupport φ) := hφ.2.1
  by_cases hne : (tsupport φ).Nonempty
  · have hK1 : IsCompact (Prod.fst '' tsupport φ) := hK.image continuous_fst
    have hK2 : IsCompact (Prod.snd '' tsupport φ) := hK.image continuous_snd
    obtain ⟨t₀, ht₀, hmin⟩ := hK1.exists_isMinOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨t₁, _, hmax⟩ := hK1.exists_isMaxOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨q₀, hq₀, rfl⟩ := ht₀
    have ha : 0 < q₀.1 := (hφ.2.2.1 hq₀).1
    obtain ⟨R, hR⟩ := hK2.isBounded.subset_closedBall (0 : E)
    refine ⟨q₀.1, max q₀.1 t₁, max R 1, ha, le_max_left _ _, by positivity, fun q hq ↦ ?_⟩
    have hq1 : q.1 ∈ Prod.fst '' tsupport φ := ⟨q, hq, rfl⟩
    have hq2 : q.2 ∈ Prod.snd '' tsupport φ := ⟨q, hq, rfl⟩
    refine ⟨⟨hmin hq1, le_trans (hmax hq1) (le_max_right _ _)⟩, ?_⟩
    exact Metric.closedBall_subset_closedBall (le_max_left _ _) (hR hq2)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    simp [hne]

/-- A `C_c^1((0, ∞))` temporal factor and a `C_c^2(E)` spatial factor yield a parabolic test
function `η ⊗ φ ∈ C_c^{1,2}((0, ∞) × E)`. -/
theorem isParabolicTestFun_separableTest {η : ℝ → ℝ} {φ : E → ℝ}
    (hη_cd : ContDiff ℝ 1 η) (hη_cs : HasCompactSupport η) (hη_supp : tsupport η ⊆ Set.Ioi 0)
    (hφ_cd : ContDiff ℝ 2 φ) (hφ_cs : HasCompactSupport φ) :
    IsParabolicTestFun (separableTest η φ) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ_cd.fderiv_right (by norm_num)
  refine ⟨(hη_cd.continuous.comp continuous_fst).mul (hφ_cd.continuous.comp continuous_snd),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hη_cs.isCompact.prod hφ_cs.isCompact).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_separableTest_subset η φ)
  · exact (tsupport_separableTest_subset η φ).trans
      (Set.prod_mono hη_supp (Set.subset_univ _))
  · intro p _
    exact ((hη_cd.differentiable one_ne_zero p.1).mul_const (φ p.2))
  · have htd : parabolicTimeDeriv (separableTest η φ) =
        fun p : ℝ × E ↦ deriv η p.1 * φ p.2 :=
      funext (parabolicTimeDeriv_separableTest (hη_cd.differentiable one_ne_zero) φ)
    rw [htd]
    exact (((hη_cd.continuous_deriv le_rfl).comp continuous_fst).mul
      (hφ_cd.continuous.comp continuous_snd)).continuousOn
  · intro t _
    simp only [separableTest_apply]
    exact contDiff_const.mul hφ_cd
  · have hsd : parabolicSpatialDeriv (separableTest η φ) =
        fun p : ℝ × E ↦ η p.1 • fderiv ℝ φ p.2 := by
      ext p v
      have hhd := ((hφ_cd.differentiable (by norm_num) p.2).hasFDerivAt.const_mul (η p.1)).fderiv
      simpa [parabolicSpatialDeriv_def, separableTest_apply, smul_eq_mul] using
        DFunLike.congr_fun hhd v
    rw [hsd]
    exact ((hη_cd.continuous.comp continuous_fst).smul
      ((hφ_cd.continuous_fderiv (by norm_num)).comp continuous_snd)).continuousOn
  · have hsd2 : parabolicSpatialFDeriv2 (separableTest η φ) =
        fun p : ℝ × E ↦ η p.1 • fderiv ℝ (fderiv ℝ φ) p.2 := by
      ext p v w
      have hfn : (fun y ↦ fderiv ℝ (fun x ↦ η p.1 * φ x) y) =
          fun y ↦ η p.1 • fderiv ℝ φ y := by
        ext y u
        have hhd := ((hφ_cd.differentiable (by norm_num) y).hasFDerivAt.const_mul (η p.1)).fderiv
        simpa [smul_eq_mul] using DFunLike.congr_fun hhd u
      have h2 := fderiv_fun_const_smul (h1.differentiable one_ne_zero p.2) (η p.1)
      simp only [parabolicSpatialFDeriv2_def, separableTest_apply, hfn]
      rw [h2]
    rw [hsd2]
    exact ((hη_cd.continuous.comp continuous_fst).smul
      ((h1.continuous_fderiv one_ne_zero).comp continuous_snd)).continuousOn

end TestSpaceNormed

section TestSpaceGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The spatial Laplacian $\Delta_x \varphi(t, x)$ of a test function on $\mathbb{R} \times E$. -/
def parabolicSpatialLaplacian (φ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  Δ (fun x ↦ φ (p.1, x)) p.2

lemma parabolicSpatialLaplacian_def (φ : ℝ × E → ℝ) (p : ℝ × E) :
    parabolicSpatialLaplacian φ p = Δ (fun x ↦ φ (p.1, x)) p.2 :=
  rfl

@[simp]
lemma parabolicSpatialLaplacian_zero : parabolicSpatialLaplacian (0 : ℝ × E → ℝ) = 0 := by
  ext p
  simp [parabolicSpatialLaplacian]

/-- Outside `tsupport φ`, the spatial Laplacian `parabolicSpatialLaplacian φ` vanishes. -/
theorem parabolicSpatialLaplacian_eq_zero_of_notMem_tsupport {φ : ℝ × E → ℝ} {p : ℝ × E}
    (hp : p ∉ tsupport φ) : parabolicSpatialLaplacian φ p = 0 := by
  have h := eq_zero_nhds_of_notMem_tsupport_right (t := p.1) (x := p.2) (by simpa using hp)
  have hΔ : Δ (fun y ↦ φ (p.1, y)) =ᶠ[𝓝 p.2] Δ (fun _ : E ↦ (0 : ℝ)) :=
    InnerProductSpace.laplacian_congr_nhds h
  simpa [parabolicSpatialLaplacian_def] using hΔ.eq_of_nhds

/-- The spatial Laplacian of a parabolic test function equals `traceL` of its second spatial
Fréchet derivative everywhere. -/
theorem parabolicSpatialLaplacian_eq_traceL (φ : ℝ × E → ℝ) (p : ℝ × E) :
    parabolicSpatialLaplacian φ p = TauCeti.traceL (parabolicSpatialFDeriv2 φ p) :=
  TauCeti.laplacian_eq_traceL (fun x ↦ φ (p.1, x)) p.2

/-- For any `φ` satisfying `IsParabolicTestFun`, `parabolicSpatialLaplacian φ` is globally
continuous on `ℝ × E`. -/
theorem IsParabolicTestFun.continuous_spatialLaplacian {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) : Continuous (parabolicSpatialLaplacian φ) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p.1 ∈ Set.Ioi (0 : ℝ)
  · have hopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) := isOpen_Ioi.prod isOpen_univ
    have hcont : ContinuousOn (parabolicSpatialLaplacian φ) (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      refine (TauCeti.traceL.continuous.comp_continuousOn hφ.2.2.2.2.2.2.2).congr fun q _ ↦ ?_
      rw [Function.comp_apply, parabolicSpatialLaplacian_eq_traceL]
    exact hcont.continuousAt (hopen.mem_nhds ⟨hp, trivial⟩)
  · have hnot : p ∉ tsupport φ := fun hmem ↦ hp (hφ.2.2.1 hmem).1
    have hzero : parabolicSpatialLaplacian φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact parabolicSpatialLaplacian_eq_zero_of_notMem_tsupport hq
    exact continuousAt_const.congr hzero.symm

/-- `tsupport (parabolicSpatialLaplacian φ)` is contained in `tsupport φ`. -/
theorem tsupport_parabolicSpatialLaplacian_subset (φ : ℝ × E → ℝ) :
    tsupport (parabolicSpatialLaplacian φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hp ↦ by
    by_contra hnot
    exact hp (parabolicSpatialLaplacian_eq_zero_of_notMem_tsupport hnot)) (isClosed_tsupport φ)

/-- For any `φ` satisfying `IsParabolicTestFun`, `parabolicSpatialLaplacian φ` has compact
support. -/
theorem IsParabolicTestFun.hasCompactSupport_spatialLaplacian {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) : HasCompactSupport (parabolicSpatialLaplacian φ) :=
  hφ.2.1.of_isClosed_subset (isClosed_tsupport _) (tsupport_parabolicSpatialLaplacian_subset φ)

/-- Spatial Laplacian of a separable test function `(η ⊗ φ)(t, x) = η(t) φ(x)`. -/
theorem parabolicSpatialLaplacian_separableTest (η : ℝ → ℝ) {φ : E → ℝ} (p : ℝ × E)
    (hφ : ContDiffAt ℝ 2 φ p.2) :
    parabolicSpatialLaplacian (separableTest η φ) p = η p.1 * Δ φ p.2 := by
  simp only [parabolicSpatialLaplacian_def, separableTest_apply]
  exact InnerProductSpace.laplacian_smul (η p.1) hφ

end TestSpaceGeom

/-! ### 3. Global Weak Solutions and Fubini--Tonelli Equivalences -/

section WeakSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Global weak solution predicate for $\partial_t u - \Delta_x u = |u|^p + w(x)$ in
$(0, \infty) \times E$: `1 < p`, `w ∈ L^1_loc(E)`, `u ∈ L^p_loc((0, ∞) × E)`, and for every
nonnegative test function $\varphi \in C_c^{1,2}((0, \infty) \times E)$ the distributional identity
$$\iint |u|^p \varphi + \iint w \varphi = -\iint u\,\partial_t \varphi - \iint u\,\Delta_x \varphi$$
holds. Requiring `w ∈ L^1_loc(E)` prevents non-integrable forcings from collapsing via totalized
Bochner integrals. -/
def IsGlobalWeakSemilinearHeat (p : ℝ) (w : E → ℝ) (u : ℝ × E → ℝ) : Prop :=
  1 < p ∧
    LocallyIntegrable w (volume : Measure E) ∧
    MeasureTheory.MemLpLoc u (ENNReal.ofReal p) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
      ((volume : Measure ℝ).prod (volume : Measure E)) ∧
    ∀ φ : ℝ × E → ℝ, IsParabolicTestFun φ → (∀ q : ℝ × E, 0 ≤ φ q) →
      ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), |u q| ^ p * φ q
          ∂((volume : Measure ℝ).prod (volume : Measure E)) +
        ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * φ q
          ∂((volume : Measure ℝ).prod (volume : Measure E)) =
        -(∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), u q * parabolicTimeDeriv φ q
            ∂((volume : Measure ℝ).prod (volume : Measure E))) -
          ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), u q * parabolicSpatialLaplacian φ q
            ∂((volume : Measure ℝ).prod (volume : Measure E))

lemma isGlobalWeakSemilinearHeat_def (p : ℝ) (w : E → ℝ) (u : ℝ × E → ℝ) :
    IsGlobalWeakSemilinearHeat p w u =
      (1 < p ∧
        LocallyIntegrable w (volume : Measure E) ∧
        MeasureTheory.MemLpLoc u (ENNReal.ofReal p) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
          ((volume : Measure ℝ).prod (volume : Measure E)) ∧
        ∀ φ : ℝ × E → ℝ, IsParabolicTestFun φ → (∀ q : ℝ × E, 0 ≤ φ q) →
          ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), |u q| ^ p * φ q
              ∂((volume : Measure ℝ).prod (volume : Measure E)) +
            ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * φ q
              ∂((volume : Measure ℝ).prod (volume : Measure E)) =
            -(∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), u q * parabolicTimeDeriv φ q
                ∂((volume : Measure ℝ).prod (volume : Measure E))) -
              ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), u q * parabolicSpatialLaplacian φ q
                ∂((volume : Measure ℝ).prod (volume : Measure E))) :=
  rfl

@[simp, grind =]
theorem isGlobalWeakSemilinearHeat_iff {p : ℝ} {w : E → ℝ} {u : ℝ × E → ℝ} :
    IsGlobalWeakSemilinearHeat p w u ↔
      1 < p ∧
        LocallyIntegrable w (volume : Measure E) ∧
        MeasureTheory.MemLpLoc u (ENNReal.ofReal p) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
          ((volume : Measure ℝ).prod (volume : Measure E)) ∧
        ∀ φ : ℝ × E → ℝ, IsParabolicTestFun φ → (∀ q : ℝ × E, 0 ≤ φ q) →
          ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), |u q| ^ p * φ q
              ∂((volume : Measure ℝ).prod (volume : Measure E)) +
            ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * φ q
              ∂((volume : Measure ℝ).prod (volume : Measure E)) =
            -(∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), u q * parabolicTimeDeriv φ q
                ∂((volume : Measure ℝ).prod (volume : Measure E))) -
              ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), u q * parabolicSpatialLaplacian φ q
                ∂((volume : Measure ℝ).prod (volume : Measure E)) :=
  Iff.rfl

private lemma integrable_u_rpow_on_compact_box {p : ℝ} (hp : 1 < p) {u : ℝ × E → ℝ}
    (hu : MeasureTheory.MemLpLoc u (ENNReal.ofReal p) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
      ((volume : Measure ℝ).prod (volume : Measure E)))
    {K : Set (ℝ × E)} (hKU : K ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) (hKc : IsCompact K) :
    IntegrableOn (fun q ↦ |u q| ^ p) K ((volume : Measure ℝ).prod (volume : Measure E)) := by
  have hmem : MemLp u (ENNReal.ofReal p)
      (((volume : Measure ℝ).prod (volume : Measure E)).restrict K) :=
    hu K hKU hKc
  have hp0_le : 0 ≤ p := (zero_lt_one.trans hp).le
  have hp0 : (ENNReal.ofReal p) ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
  have hptop : (ENNReal.ofReal p) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas : AEStronglyMeasurable (fun q ↦ |u q| ^ p)
      (((volume : Measure ℝ).prod (volume : Measure E)).restrict K) := by
    simpa [Real.norm_eq_abs] using
      (hmem.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hnorm := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hptop hmem.eLpNorm_lt_top
  simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs]
  convert hnorm using 2
  ext q
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u q)) _), ENNReal.toReal_ofReal hp0_le,
    Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0_le]

private lemma integrable_mul_compactlySupported_continuous {μ : Measure (ℝ × E)}
    {f g : ℝ × E → ℝ} {K : Set (ℝ × E)} (hf : IntegrableOn f K μ) (hg : Continuous g)
    (hK : IsCompact K) (hsupp : tsupport g ⊆ K) : Integrable (fun q ↦ f q * g q) μ := by
  have h1 : IntegrableOn (fun q ↦ f q * g q) K μ := hf.mul_continuousOn hg.continuousOn hK
  rw [← integrable_indicator_iff hK.measurableSet] at h1
  refine h1.congr (ae_of_all _ fun q ↦ ?_)
  by_cases hq : q ∈ K
  · simp [Set.indicator_of_mem hq]
  · have hq0 : g q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hq (hsupp h)
    simp [Set.indicator_of_notMem hq, hq0]

/-- Product-space integrability of $|u|^p \varphi$, $w(x)\varphi(t,x)$, $u\,\partial_t\varphi$,
and $u\,\Delta_x\varphi$ for any $u \in L^p_{\mathrm{loc}}((0,\infty)\times E)$,
$w \in L^1_{\mathrm{loc}}(E)$, and $\varphi \in C_c^{1,2}((0,\infty)\times E)$. -/
theorem integrable_weak_terms_of_isParabolicTestFun {p : ℝ} (hp : 1 < p)
    {w : E → ℝ} (hw : LocallyIntegrable w (volume : Measure E))
    {u : ℝ × E → ℝ}
    (hu : MeasureTheory.MemLpLoc u (ENNReal.ofReal p) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
      ((volume : Measure ℝ).prod (volume : Measure E)))
    {φ : ℝ × E → ℝ} (hφ : IsParabolicTestFun φ) :
    Integrable (fun q ↦ |u q| ^ p * φ q) ((volume : Measure ℝ).prod (volume : Measure E)) ∧
      Integrable (fun q ↦ w q.2 * φ q) ((volume : Measure ℝ).prod (volume : Measure E)) ∧
      Integrable (fun q ↦ u q * parabolicTimeDeriv φ q)
        ((volume : Measure ℝ).prod (volume : Measure E)) ∧
      Integrable (fun q ↦ u q * parabolicSpatialLaplacian φ q)
        ((volume : Measure ℝ).prod (volume : Measure E)) := by
  obtain ⟨a, b, R, ha, _, _, hbox⟩ := hφ.exists_box_tsupport
  let K := Set.Icc a b ×ˢ Metric.closedBall (0 : E) R
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hKU : K ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E) := fun q hq ↦
    ⟨lt_of_lt_of_le ha hq.1.1, trivial⟩
  have hu1 : IntegrableOn u K ((volume : Measure ℝ).prod (volume : Measure E)) :=
    hu.integrableOn_isCompact (ENNReal.one_le_ofReal.mpr hp.le) hKU hKc
  have hup : IntegrableOn (fun q ↦ |u q| ^ p) K ((volume : Measure ℝ).prod (volume : Measure E)) :=
    integrable_u_rpow_on_compact_box hp hu hKU hKc
  have hwK : IntegrableOn (fun q : ℝ × E ↦ w q.2) K
      ((volume : Measure ℝ).prod (volume : Measure E)) := by
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ((volume : Measure ℝ).restrict (Set.Icc a b)) :=
      integrableOn_const isCompact_Icc.measure_lt_top.ne
    have h2 : Integrable w ((volume : Measure E).restrict (Metric.closedBall (0 : E) R)) :=
      hw.integrableOn_isCompact (isCompact_closedBall 0 R)
    simpa [K, IntegrableOn, ← Measure.prod_restrict] using h1.mul_prod h2
  refine ⟨
    integrable_mul_compactlySupported_continuous hup hφ.1 hKc hbox,
    integrable_mul_compactlySupported_continuous hwK hφ.1 hKc hbox,
    integrable_mul_compactlySupported_continuous hu1 hφ.continuous_timeDeriv hKc
      ((tsupport_parabolicTimeDeriv_subset φ).trans hbox),
    integrable_mul_compactlySupported_continuous hu1 hφ.continuous_spatialLaplacian hKc
      ((tsupport_parabolicSpatialLaplacian_subset φ).trans hbox)⟩

/-- Fubini equivalence on `(0, ∞) × E` for any product-integrable function supported inside
`(0, ∞) × E`: the set integral equals the iterated integrals in either order. -/
theorem setIntegral_Ioi_prod_eq_iterated {F : ℝ × E → ℝ}
    (hF : Integrable F ((volume : Measure ℝ).prod (volume : Measure E)))
    (hsupp : ∀ t x, t ≤ 0 → F (t, x) = 0) :
    (∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), F q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : E, F (t, x)) ∧
      (∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), F q
          ∂((volume : Measure ℝ).prod (volume : Measure E)) =
        ∫ x : E, ∫ t in Set.Ioi (0 : ℝ), F (t, x)) := by
  have hfull : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), F q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      ∫ q : ℝ × E, F q ∂((volume : Measure ℝ).prod (volume : Measure E)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_
    have hqt : q.1 ≤ 0 := by
      by_contra hlt
      exact hq ⟨not_le.mp hlt, trivial⟩
    exact hsupp q.1 q.2 hqt
  have h1 : ∫ t in Set.Ioi (0 : ℝ), (∫ x : E, F (t, x)) =
      ∫ t : ℝ, (∫ x : E, F (t, x)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hzero : (fun x ↦ F (t, x)) = 0 := funext fun x ↦ hsupp t x (not_lt.mp ht)
    simp [hzero]
  have h2 (x : E) : (∫ t in Set.Ioi (0 : ℝ), F (t, x)) = ∫ t : ℝ, F (t, x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hsupp t x (not_lt.mp ht)
  refine ⟨?_, ?_⟩
  · rw [hfull, h1, integral_prod _ hF]
  · rw [hfull, integral_prod_symm _ hF]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (h2 x).symm)

/-- Specialization of the separable forcing integral `∫ w(x) (η ⊗ φ)(t, x)` on `(0, ∞) × E` to
the product `(∫ t, η t) * (∫ x, w x * φ x)`. -/
theorem setIntegral_forcing_separableTest {w : E → ℝ}
    (hw : LocallyIntegrable w (volume : Measure E))
    {η : ℝ → ℝ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ Set.Ioi 0)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * separableTest η φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      (∫ t : ℝ, η t) * (∫ x : E, w x * φ x) := by
  have hη_int : Integrable η (volume : Measure ℝ) := hη_cont.integrable_of_hasCompactSupport hη_cs
  have hwφ_int : Integrable (fun x ↦ w x * φ x) (volume : Measure E) := by
    simpa [mul_comm] using hw.integrable_smul_left_of_hasCompactSupport hφ_cont hφ_cs
  have hprod : Integrable (fun q : ℝ × E ↦ η q.1 * (w q.2 * φ q.2))
      ((volume : Measure ℝ).prod (volume : Measure E)) := hη_int.mul_prod hwφ_int
  have hsupp : ∀ t x, t ≤ 0 → η t * (w x * φ x) = 0 := by
    intro t x ht
    have hnt : t ∉ tsupport η := fun hmem ↦ ht.not_gt (hη_supp hmem)
    simp [image_eq_zero_of_notMem_tsupport hnt]
  have heq : (fun q : ℝ × E ↦ w q.2 * separableTest η φ q) =
      fun q : ℝ × E ↦ η q.1 * (w q.2 * φ q.2) := by
    ext q
    rw [separableTest_apply]
    ring
  rw [heq, (setIntegral_Ioi_prod_eq_iterated hprod hsupp).1]
  have hset : (∫ t in Set.Ioi (0 : ℝ), ∫ x : E, η t * (w x * φ x)) =
      ∫ t : ℝ, ∫ x : E, η t * (w x * φ x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
    have hzero : ∀ x, η t * (w x * φ x) = 0 := fun x ↦ hsupp t x (not_lt.mp ht)
    simp [hzero]
  rw [hset]
  simp_rw [integral_const_mul]
  exact integral_mul_const _ _

/-- Congruent almost-everywhere transfer of `IsGlobalWeakSemilinearHeat`. -/
theorem IsGlobalWeakSemilinearHeat.congr_ae {p : ℝ} {w w' : E → ℝ} {u u' : ℝ × E → ℝ}
    (hu : IsGlobalWeakSemilinearHeat p w u)
    (hww' : w =ᵐ[volume] w')
    (huu' : u =ᵐ[((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))] u') :
    IsGlobalWeakSemilinearHeat p w' u' := by
  have hw_loc' : LocallyIntegrable w' (volume : Measure E) := hu.2.1.congr hww'
  have hu'_mem : MeasureTheory.MemLpLoc u' (ENNReal.ofReal p)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    hu.2.2.1.congr_ae huu'
  refine ⟨hu.1, hw_loc', hu'_mem, fun φ hφ hnonneg ↦ ?_⟩
  have hspec := hu.2.2.2 φ hφ hnonneg
  have hu1 : (fun q ↦ |u q| ^ p * φ q) =ᵐ[((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))] (fun q ↦ |u' q| ^ p * φ q) :=
    huu'.mono fun q hq ↦ by dsimp at hq ⊢; rw [hq]
  have hw2 : (fun q : ℝ × E ↦ w q.2 * φ q) =ᵐ[((volume : Measure ℝ).prod
      (volume : Measure E)).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))]
      (fun q : ℝ × E ↦ w' q.2 * φ q) := by
    have hprod : (fun q : ℝ × E ↦ w q.2) =ᵐ[(volume : Measure ℝ).prod (volume : Measure E)]
        fun q : ℝ × E ↦ w' q.2 := Measure.quasiMeasurePreserving_snd.ae hww'
    exact (ae_restrict_of_ae hprod).mono fun q hq ↦ by dsimp at hq ⊢; rw [hq]
  have hu3 : (fun q ↦ u q * parabolicTimeDeriv φ q) =ᵐ[((volume : Measure ℝ).prod
      (volume : Measure E)).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))]
      (fun q ↦ u' q * parabolicTimeDeriv φ q) :=
    huu'.mono fun q hq ↦ by dsimp at hq ⊢; rw [hq]
  have hu4 : (fun q ↦ u q * parabolicSpatialLaplacian φ q) =ᵐ[((volume : Measure ℝ).prod
      (volume : Measure E)).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))]
      (fun q ↦ u' q * parabolicSpatialLaplacian φ q) :=
    huu'.mono fun q hq ↦ by dsimp at hq ⊢; rw [hq]
  rw [← integral_congr_ae hu1, ← integral_congr_ae hw2, ← integral_congr_ae hu3,
    ← integral_congr_ae hu4]
  exact hspec

/-- If $w \in L^1_{\mathrm{loc}}(E)$ is not almost everywhere zero, there exists
$\psi \in C_c^\infty(E)$ such that $0 < \int_E w(x)\,\psi(x)\,dx$. -/
theorem exists_contDiff_hasCompactSupport_integral_mul_pos_of_not_ae_zero {w : E → ℝ}
    (hw : LocallyIntegrable w (volume : Measure E)) (hne : ¬ w =ᵐ[(volume : Measure E)] 0) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ 0 < ∫ x : E, w x * ψ x := by
  have hnot : ¬ ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∫ x : E, g x • w x = 0 := by
    intro hall
    exact hne (ae_eq_zero_of_integral_contDiff_smul_eq_zero hw hall)
  push Not at hnot
  obtain ⟨g, hg_cd, hg_cs, hg_ne⟩ := hnot
  rcases lt_or_gt_of_ne hg_ne with hlt | hgt
  · refine ⟨-g, hg_cd.neg, hg_cs.neg, ?_⟩
    have heq : (fun x : E ↦ w x * (-g) x) = fun x : E ↦ -(g x • w x) := by
      ext x
      simp [smul_eq_mul, mul_comm]
    rw [heq, integral_neg]
    linarith
  · refine ⟨g, hg_cd, hg_cs, ?_⟩
    simpa [smul_eq_mul, mul_comm] using hgt

end WeakSolution

/-! ### 4. Parabolic Capacity Functionals -/

section CapacityConstants

/-- The Young capacity constant $c_p = \frac{(2/p)^{p' - 1}}{p'} = \frac{p - 1}{p}
\left(\frac{2}{p}\right)^{1/(p-1)} > 0$. -/
def youngCapacityConst (p : ℝ) : ℝ :=
  (Real.conjExponent p)⁻¹ * (2 / p) ^ (Real.conjExponent p - 1)

theorem youngCapacityConst_def (p : ℝ) :
    youngCapacityConst p = (Real.conjExponent p)⁻¹ * (2 / p) ^ (Real.conjExponent p - 1) :=
  rfl

/-- Positivity of `youngCapacityConst p` for `1 < p`. -/
theorem youngCapacityConst_pos {p : ℝ} (hp : 1 < p) : 0 < youngCapacityConst p := by
  have hq := (Real.HolderConjugate.conjExponent hp).symm
  rw [youngCapacityConst_def]
  exact mul_pos hq.inv_pos (Real.rpow_pos_of_pos (div_pos two_pos (zero_lt_one.trans hp)) _)

/-- Explicit formula for `youngCapacityConst p` matching `(p - 1) / p * (2 / p) ^ (1 / (p - 1))`. -/
theorem youngCapacityConst_eq {p : ℝ} (hp : 1 < p) :
    youngCapacityConst p = ((p - 1) / p) * (2 / p) ^ (1 / (p - 1)) := by
  have hp0 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have h1 : (Real.conjExponent p)⁻¹ = (p - 1) / p := by
    rw [Real.conjExponent, inv_div]
  have h2 : Real.conjExponent p - 1 = 1 / (p - 1) := by
    rw [Real.conjExponent]
    field_simp [hp0]
    ring
  rw [youngCapacityConst_def, h1, h2]

/-- Extended nonnegative pointwise capacity density
$|d|^{p'} \varphi^{-(p' - 1)} \in [0, \infty]$ with the `ℝ≥0∞` conventions `0^{-(p'-1)} = \infty`
and `0 \cdot \infty = 0`. -/
def capDensity (p d φval : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |d| ^ Real.conjExponent p * ENNReal.ofReal φval ^ (-(Real.conjExponent p - 1))

lemma capDensity_def (p d φval : ℝ) :
    capDensity p d φval =
      ENNReal.ofReal |d| ^ Real.conjExponent p *
        ENNReal.ofReal φval ^ (-(Real.conjExponent p - 1)) :=
  rfl

@[simp]
lemma capDensity_zero_deriv (p φval : ℝ) {hp : 1 < p} :
    capDensity p 0 φval = 0 := by
  have hq : 0 < Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.pos
  simp [capDensity_def, hq]

/-- On `φval ≤ 0` and `d ≠ 0`, `capDensity p d φval = ⊤` for `1 < p`. -/
theorem capDensity_eq_top_of_nonpos {p d φval : ℝ} (hp : 1 < p) (hd : d ≠ 0) (hφ : φval ≤ 0) :
    capDensity p d φval = ⊤ := by
  have hconj := Real.HolderConjugate.conjExponent hp
  have hq1 : 1 < Real.conjExponent p := hconj.symm.lt
  have hqpos : 0 < Real.conjExponent p := zero_lt_one.trans hq1
  have hneg : -(Real.conjExponent p - 1) < 0 := neg_lt_zero.mpr (sub_pos.mpr hq1)
  have hd_pos : 0 < ENNReal.ofReal |d| ^ Real.conjExponent p :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (abs_pos.mpr hd)) ENNReal.ofReal_ne_top
  rw [capDensity_def, ENNReal.ofReal_of_nonpos hφ, ENNReal.zero_rpow_of_neg hneg]
  exact ENNReal.mul_top hd_pos.ne'

/-- When `1 < p` and `0 < φval`, `capDensity p d φval` equals
`ENNReal.ofReal (|d| ^ p' / φval ^ (p' - 1))`. -/
theorem capDensity_of_pos {p d φval : ℝ} (hp : 1 < p) (hφ : 0 < φval) :
    capDensity p d φval =
      ENNReal.ofReal (|d| ^ Real.conjExponent p / φval ^ (Real.conjExponent p - 1)) := by
  have hq : 0 ≤ Real.conjExponent p := (Real.HolderConjugate.conjExponent hp).symm.nonneg
  rw [capDensity_def, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg d) hq,
    ENNReal.ofReal_rpow_of_pos hφ, ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg d) _),
    Real.rpow_neg hφ.le, div_eq_mul_inv]

/-- Temporal mass $I_0(\eta) = \int_0^\infty \eta(t)\,dt$. -/
def timeProfileCapI0 (η : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), η t

/-- Temporal capacity factor $I_1(\eta) = \int_0^\infty |\eta'(t)|^{p'} \eta(t)^{-(p' - 1)}\,dt$. -/
def timeProfileCapI1 (p : ℝ) (η : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi (0 : ℝ), capDensity p (deriv η t) (η t)

@[simp]
lemma timeProfileCapI0_zero : timeProfileCapI0 (0 : ℝ → ℝ) = 0 := by
  simp [timeProfileCapI0]

@[simp]
lemma timeProfileCapI1_zero (p : ℝ) {hp : 1 < p} : timeProfileCapI1 p (0 : ℝ → ℝ) = 0 := by
  simp [timeProfileCapI1, hp]

lemma timeProfileCapI0_def (η : ℝ → ℝ) : timeProfileCapI0 η = ∫ t in Set.Ioi (0 : ℝ), η t :=
  rfl

lemma timeProfileCapI1_def (p : ℝ) (η : ℝ → ℝ) :
    timeProfileCapI1 p η = ∫⁻ t in Set.Ioi (0 : ℝ), capDensity p (deriv η t) (η t) :=
  rfl

/-- Measurability of `capDensity p (d ·) (φ ·)` for continuous real functions `d` and `φ`. -/
theorem measurable_capDensity {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [BorelSpace α] {p : ℝ} {d φ : α → ℝ} (hd : Continuous d) (hφ : Continuous φ) :
    Measurable fun x ↦ capDensity p (d x) (φ x) := by
  unfold capDensity
  refine Measurable.mul ?_ ?_
  · exact ((ENNReal.continuous_ofReal.comp hd.abs).measurable).pow_const _
  · exact ((ENNReal.continuous_ofReal.comp hφ).measurable).pow_const _

end CapacityConstants

section TimeCapacityDensity

variable {E : Type*}

/-- Pointwise time capacity integrand $q_1(\varphi)(t, x) \in [0, \infty]$. -/
def parabolicTimeCapDensity (p : ℝ) (φ : ℝ × E → ℝ) (q : ℝ × E) : ℝ≥0∞ :=
  capDensity p (parabolicTimeDeriv φ q) (φ q)

lemma parabolicTimeCapDensity_def (p : ℝ) (φ : ℝ × E → ℝ) (q : ℝ × E) :
    parabolicTimeCapDensity p φ q = capDensity p (parabolicTimeDeriv φ q) (φ q) :=
  rfl

end TimeCapacityDensity

section TimeCapacityJ1

variable {E : Type*} [MeasureSpace E]

/-- Parabolic time capacity
$J_1(\varphi) = \iint_{(0,\infty)\times E} q_1(\varphi) \in [0, \infty]$. -/
def parabolicTimeCapJ1 (p : ℝ) (φ : ℝ × E → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), parabolicTimeCapDensity p φ q
    ∂((volume : Measure ℝ).prod (volume : Measure E))

lemma parabolicTimeCapJ1_def (p : ℝ) (φ : ℝ × E → ℝ) :
    parabolicTimeCapJ1 p φ =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), parabolicTimeCapDensity p φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) :=
  rfl

@[simp]
lemma parabolicTimeCapJ1_zero (p : ℝ) {hp : 1 < p} :
    parabolicTimeCapJ1 p (0 : ℝ × E → ℝ) = 0 := by
  simp [parabolicTimeCapJ1, parabolicTimeCapDensity_def, hp]

/-- Spatial mass $K_0(\phi) = \int_E \phi(x)\,dx$. -/
def spaceProfileCapK0 (φ : E → ℝ) : ℝ :=
  ∫ x : E, φ x

lemma spaceProfileCapK0_def (φ : E → ℝ) : spaceProfileCapK0 φ = ∫ x : E, φ x :=
  rfl

@[simp]
lemma spaceProfileCapK0_zero : spaceProfileCapK0 (0 : E → ℝ) = 0 := by
  simp [spaceProfileCapK0]

end TimeCapacityJ1

section SpaceCapacityFunctionals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise spatial capacity integrand $q_2(\varphi)(t, x) \in [0, \infty]$. -/
def parabolicSpaceCapDensity (p : ℝ) (φ : ℝ × E → ℝ) (q : ℝ × E) : ℝ≥0∞ :=
  capDensity p (parabolicSpatialLaplacian φ q) (φ q)

lemma parabolicSpaceCapDensity_def (p : ℝ) (φ : ℝ × E → ℝ) (q : ℝ × E) :
    parabolicSpaceCapDensity p φ q = capDensity p (parabolicSpatialLaplacian φ q) (φ q) :=
  rfl

end SpaceCapacityFunctionals

section SpaceCapacityIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Parabolic spatial capacity
$J_2(\varphi) = \iint_{(0,\infty)\times E} q_2(\varphi) \in [0, \infty]$. -/
def parabolicSpaceCapJ2 (p : ℝ) (φ : ℝ × E → ℝ) : ℝ≥0∞ :=
  ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), parabolicSpaceCapDensity p φ q
    ∂((volume : Measure ℝ).prod (volume : Measure E))

/-- Spatial capacity factor
$K_2(\phi) = \int_E |\Delta \phi(x)|^{p'} \phi(x)^{-(p' - 1)}\,dx$. -/
def spaceProfileCapK2 (p : ℝ) (φ : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ x : E, capDensity p (Δ φ x) (φ x)

lemma parabolicSpaceCapJ2_def (p : ℝ) (φ : ℝ × E → ℝ) :
    parabolicSpaceCapJ2 p φ =
      ∫⁻ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), parabolicSpaceCapDensity p φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) :=
  rfl

lemma spaceProfileCapK2_def (p : ℝ) (φ : E → ℝ) :
    spaceProfileCapK2 p φ = ∫⁻ x : E, capDensity p (Δ φ x) (φ x) :=
  rfl

@[simp]
lemma parabolicSpaceCapJ2_zero (p : ℝ) {hp : 1 < p} :
    parabolicSpaceCapJ2 p (0 : ℝ × E → ℝ) = 0 := by
  simp [parabolicSpaceCapJ2, parabolicSpaceCapDensity_def, hp]

@[simp]
lemma spaceProfileCapK2_zero (p : ℝ) {hp : 1 < p} : spaceProfileCapK2 p (0 : E → ℝ) = 0 := by
  simp [spaceProfileCapK2, Pi.zero_def, InnerProductSpace.laplacian_const, hp]

/-- For `φ` satisfying `IsParabolicTestFun φ`, the densities `parabolicTimeCapDensity p φ` and
`parabolicSpaceCapDensity p φ` are measurable on `ℝ × E`. -/
theorem IsParabolicTestFun.measurable_capDensity {p : ℝ} {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) :
    Measurable (parabolicTimeCapDensity p φ) ∧ Measurable (parabolicSpaceCapDensity p φ) :=
  ⟨TauCeti.PDE.measurable_capDensity hφ.continuous_timeDeriv hφ.1,
    TauCeti.PDE.measurable_capDensity hφ.continuous_spatialLaplacian hφ.1⟩

end SpaceCapacityIntegrals

end TauCeti.PDE
