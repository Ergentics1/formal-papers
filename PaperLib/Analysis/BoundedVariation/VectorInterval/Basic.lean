module

public import PaperLib.MeasureTheory.Measure.VectorRieszMarkov
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Distribution.TestFunction.Integral

import PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Prod
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Vector-Valued Distributional BV Space on Open Intervals

Constructs the Banach space `MeasureTheory.VectorIntervalBV a b E` of integrable functions
$u \in L^1((a, b); E)$ whose distributional derivative on $(a, b)$ is represented by a
bounded-variation Borel vector measure $Du \in \mathcal{M}_{\mathrm{bv}}((a, b), E)$, equipped with
$\lVert u \rVert = \lVert u \rVert_{L^1} + \lVert Du \rVert_{\mathrm{TV}}$.

## Main declarations

- `MeasureTheory.VectorIntervalBV.instLocallyCompactSpaceIoo`, `MeasureTheory.testToC0Ioo`,
  `MeasureTheory.denseRange_testToC0Ioo`: dense embedding $\mathcal{D}((a, b), E) \to
  C_0((a, b), E)$.
- `MeasureTheory.HasVectorDistributionalDeriv`, `MeasureTheory.HasVectorDistributionalDeriv.unique`:
  distributional derivative predicate and uniqueness of the representing vector measure.
- `MeasureTheory.bvIntervalSubmodule`, `MeasureTheory.VectorIntervalBV`,
  `MeasureTheory.VectorIntervalBV.toL1`, `MeasureTheory.VectorIntervalBV.ofFunction`,
  `MeasureTheory.VectorIntervalBV.derivMeasure`, `MeasureTheory.VectorIntervalBV.toL1CLM`,
  `MeasureTheory.VectorIntervalBV.derivMeasureCLM`: normed space structure on $BV((a, b); E)$.
- `MeasureTheory.VectorIntervalBV.meanValue`, `MeasureTheory.VectorIntervalBV.meanValueCLM`,
  `MeasureTheory.cumulativeMeasure`, `MeasureTheory.VectorIntervalBV.cumulativeBV`,
  `MeasureTheory.VectorIntervalBV.constBV`, `MeasureTheory.VectorIntervalBV.operatorB`,
  `MeasureTheory.VectorIntervalBV.bvEquivMeasureProd`,
  `MeasureTheory.VectorIntervalBV.instCompleteSpace`: cumulative primitives, du Bois–Reymond
  reconstruction equivalence, and Banach completeness.
- `MeasureTheory.VectorIntervalBV.ae_norm_operatorB_le`,
  `MeasureTheory.VectorIntervalBV.ae_norm_le_poincare`,
  `MeasureTheory.VectorIntervalBV.poincare_lower`,
  `MeasureTheory.VectorIntervalBV.poincare_upper`,
  `MeasureTheory.VectorIntervalBV.toLp2`: $L^\infty$ and Poincaré bounds and $L^2$ embedding.
- `MeasureTheory.VectorIntervalBV.jumpIndicator`,
  `MeasureTheory.VectorIntervalBV.derivMeasure_jumpIndicator`,
  `MeasureTheory.VectorIntervalBV.meanValue_jumpIndicator`,
  `MeasureTheory.VectorIntervalBV.operatorB_bvDirac_zero`,
  `MeasureTheory.VectorIntervalBV.toL1_norm_jumpIndicator_sub`: step indicators and quantitative
  $L^1$ Lipschitz estimate.
-/

public section

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology BoundedContinuousFunction CompactlySupported ZeroAtInfty
  Distributions InnerProductSpace ContDiff

namespace MeasureTheory

/-! ### 1. Embedding of test functions on `(a, b)` into `C₀(Ioo a b, E)` -/

namespace VectorIntervalBV

/-- Every open interval `Set.Ioo a b` is locally compact. -/
scoped instance instLocallyCompactSpaceIoo (a b : ℝ) :
    LocallyCompactSpace (Set.Ioo a b) :=
  isOpen_Ioo.locallyCompactSpace

end VectorIntervalBV

open scoped MeasureTheory.VectorIntervalBV

section TestToC0

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Embedding of `𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)` into `C₀(Set.Ioo a b, E)`. -/
def testToC0Ioo (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) : C₀(Ioo a b, E) :=
  φ.toCompactlySupportedContinuousMap.toC0

theorem testToC0Ioo_def (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    testToC0Ioo φ = φ.toCompactlySupportedContinuousMap.toC0 := by rfl

@[simp, grind =]
theorem testToC0Ioo_apply (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) (x : Ioo a b) :
    testToC0Ioo φ x = φ x := by
  rw [testToC0Ioo_def, CompactlySupportedContinuousMap.toC0_apply,
    TestFunction.toCompactlySupportedContinuousMap_apply]

@[simp] theorem testToC0Ioo_zero : testToC0Ioo (0 : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) = 0 := by
  ext x; simp

@[simp] theorem testToC0Ioo_add (φ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    testToC0Ioo (φ + ψ) = testToC0Ioo φ + testToC0Ioo ψ := by ext x; simp

@[simp] theorem testToC0Ioo_neg (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    testToC0Ioo (-φ) = -testToC0Ioo φ := by ext x; simp

@[simp] theorem testToC0Ioo_sub (φ ψ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    testToC0Ioo (φ - ψ) = testToC0Ioo φ - testToC0Ioo ψ := by ext x; simp

@[simp] theorem testToC0Ioo_smul (c : ℝ) (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    testToC0Ioo (c • φ) = c • testToC0Ioo φ := by ext x; simp

/-- Smooth compactly supported test functions on `(a, b)` have uniformly dense range in
`C₀(Set.Ioo a b, E)`. -/
theorem denseRange_testToC0Ioo [CompleteSpace E] :
    DenseRange (testToC0Ioo : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E) → C₀(Ioo a b, E)) := by
  rw [Metric.denseRange_iff]
  intro ψ ε hε
  obtain ⟨f, hf_dist⟩ := Metric.denseRange_iff.mp
    (CompactlySupportedContinuousMap.denseRange_toC0 (X := Ioo a b) (E := E))
    ψ (ε / 2) (half_pos hε)
  let F : C₀(ℝ, E) := PaperLib.ZeroAtInftyContinuousMap.extendZero isOpen_Ioo f.toC0
  let K : Set ℝ := Subtype.val '' tsupport (f : Ioo a b → E)
  have hK_comp : IsCompact K := f.hasCompactSupport.isCompact.image continuous_subtype_val
  have hF_supp : tsupport (F : ℝ → E) ⊆ K := by
    refine closure_minimal (fun x hx ↦ ?_) hK_comp.isClosed
    by_cases hxI : x ∈ Ioo a b
    · have hfx : f ⟨x, hxI⟩ ≠ 0 := by
        simpa only [F,
          PaperLib.ZeroAtInftyContinuousMap.extendZero_apply_of_mem isOpen_Ioo f.toC0 hxI,
          CompactlySupportedContinuousMap.toC0_apply] using Function.mem_support.mp hx
      exact ⟨⟨x, hxI⟩, subset_tsupport _ hfx, rfl⟩
    · exact absurd
        (PaperLib.ZeroAtInftyContinuousMap.extendZero_apply_of_notMem isOpen_Ioo f.toC0 hxI)
        (Function.mem_support.mp hx)
  obtain ⟨δ, hδ, hδ_sub⟩ :=
    hK_comp.exists_cthickening_subset_open isOpen_Ioo (Subtype.coe_image_subset (Ioo a b) _)
  obtain ⟨φ, -, hφ_dist⟩ := (map_continuous F).exists_testFunction_dist_le
    (Ω := ⟨Ioo a b, isOpen_Ioo⟩) hK_comp hF_supp hδ hδ_sub (ε := ε / 4) (by positivity)
  refine ⟨φ, ?_⟩
  have hφ_f : dist (testToC0Ioo φ) f.toC0 ≤ ε / 4 := by
    rw [dist_eq_norm]
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun x ↦ ?_
    change ‖testToC0Ioo φ x - f.toC0 x‖ ≤ ε / 4
    rw [testToC0Ioo_apply, CompactlySupportedContinuousMap.toC0_apply, ← dist_eq_norm]
    simpa only [F, PaperLib.ZeroAtInftyContinuousMap.extendZero_apply_of_mem isOpen_Ioo f.toC0 x.2,
      CompactlySupportedContinuousMap.toC0_apply] using hφ_dist (x : ℝ)
  calc dist ψ (testToC0Ioo φ)
      ≤ dist ψ f.toC0 + dist (testToC0Ioo φ) f.toC0 := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 4 := add_lt_add_of_lt_of_le hf_dist hφ_f
    _ < ε := by linarith

end TestToC0

/-! ### 2. Distributional derivative with values in `boundedVariationSubmodule` -/

section DistributionalDeriv

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `HasVectorDistributionalDeriv a b u q` holds when `u : ℝ → E` is integrable on `(a, b)` and
its distributional derivative against every `φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)` is represented by
`q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E`. -/
def HasVectorDistributionalDeriv (a b : ℝ) (u : ℝ → E)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) : Prop :=
  IntegrableOn u (Ioo a b) volume ∧
    ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E),
      ∫ t in Ioo a b, ⟪u t, deriv φ t⟫_ℝ = -VectorMeasure.toC0Dual q (testToC0Ioo φ)

theorem hasVectorDistributionalDeriv_def (a b : ℝ) (u : ℝ → E)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    HasVectorDistributionalDeriv a b u q =
      (IntegrableOn u (Ioo a b) volume ∧
        ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E),
          ∫ t in Ioo a b, ⟪u t, deriv φ t⟫_ℝ = -VectorMeasure.toC0Dual q (testToC0Ioo φ)) := by
  rfl

@[simp, grind =]
theorem hasVectorDistributionalDeriv_iff {a b : ℝ} {u : ℝ → E}
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E} :
    HasVectorDistributionalDeriv a b u q ↔
      IntegrableOn u (Ioo a b) volume ∧
        ∀ φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E),
          ∫ t in Ioo a b, ⟪u t, deriv φ t⟫_ℝ = -VectorMeasure.toC0Dual q (testToC0Ioo φ) := by
  rfl

theorem HasVectorDistributionalDeriv.integrableOn {u : ℝ → E}
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h : HasVectorDistributionalDeriv a b u q) : IntegrableOn u (Ioo a b) volume := h.1

theorem HasVectorDistributionalDeriv.integral_eq {u : ℝ → E}
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h : HasVectorDistributionalDeriv a b u q) (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    ∫ t in Ioo a b, ⟪u t, deriv φ t⟫_ℝ = -VectorMeasure.toC0Dual q (testToC0Ioo φ) := h.2 φ

private lemma integrableOn_inner_deriv {u : ℝ → E} (hu : IntegrableOn u (Ioo a b) volume)
    (φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E)) :
    IntegrableOn (fun t ↦ ⟪u t, deriv φ t⟫_ℝ) (Ioo a b) volume := by
  have hd_cont : Continuous (deriv (φ : ℝ → E)) := φ.contDiff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hd_cont.bounded_above_of_compact_support φ.hasCompactSupport.deriv
  refine Integrable.mono' (hu.norm.const_mul C)
    (hu.aestronglyMeasurable.inner hd_cont.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, mul_comm]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _))

/-- Almost-everywhere equality on `(a, b)` preserves `HasVectorDistributionalDeriv`. -/
theorem HasVectorDistributionalDeriv.congr_ae {u v : ℝ → E}
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h : HasVectorDistributionalDeriv a b u q)
    (huv : u =ᵐ[volume.restrict (Ioo a b)] v) : HasVectorDistributionalDeriv a b v q :=
  ⟨h.1.congr_fun_ae huv, fun φ ↦
    (integral_congr_ae (huv.mono fun _ ht ↦ by simp [ht])).symm.trans (h.2 φ)⟩

/-- The zero function has distributional derivative `0`. -/
theorem hasVectorDistributionalDeriv_zero (a b : ℝ) :
    HasVectorDistributionalDeriv a b (0 : ℝ → E) 0 :=
  ⟨integrableOn_zero, fun φ ↦ by simp [VectorMeasure.toC0Dual_zero]⟩

/-- Distributional derivatives add under function addition. -/
theorem HasVectorDistributionalDeriv.add {u₁ u₂ : ℝ → E}
    {q₁ q₂ : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h₁ : HasVectorDistributionalDeriv a b u₁ q₁)
    (h₂ : HasVectorDistributionalDeriv a b u₂ q₂) :
    HasVectorDistributionalDeriv a b (u₁ + u₂) (q₁ + q₂) := by
  refine ⟨h₁.1.add h₂.1, fun φ ↦ ?_⟩
  have h_eq : (fun t ↦ ⟪(u₁ + u₂) t, deriv φ t⟫_ℝ) =
      fun t ↦ ⟪u₁ t, deriv φ t⟫_ℝ + ⟪u₂ t, deriv φ t⟫_ℝ := by ext t; simp [inner_add_left]
  rw [h_eq, integral_add (integrableOn_inner_deriv h₁.1 φ) (integrableOn_inner_deriv h₂.1 φ),
    h₁.2 φ, h₂.2 φ, VectorMeasure.toC0Dual_add, add_apply, neg_add]

/-- Distributional derivatives negate under function negation. -/
theorem HasVectorDistributionalDeriv.neg {u : ℝ → E}
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h : HasVectorDistributionalDeriv a b u q) : HasVectorDistributionalDeriv a b (-u) (-q) := by
  refine ⟨h.1.neg, fun φ ↦ ?_⟩
  have h_eq : (fun t ↦ ⟪(-u) t, deriv φ t⟫_ℝ) = fun t ↦ -⟪u t, deriv φ t⟫_ℝ := by
    ext t; simp [inner_neg_left]
  rw [h_eq, integral_neg, h.2 φ, VectorMeasure.toC0Dual_neg, neg_apply]

/-- Distributional derivatives subtract under function subtraction. -/
theorem HasVectorDistributionalDeriv.sub {u₁ u₂ : ℝ → E}
    {q₁ q₂ : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h₁ : HasVectorDistributionalDeriv a b u₁ q₁)
    (h₂ : HasVectorDistributionalDeriv a b u₂ q₂) :
    HasVectorDistributionalDeriv a b (u₁ - u₂) (q₁ - q₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Distributional derivatives scale under real scalar multiplication. -/
theorem HasVectorDistributionalDeriv.smul {u : ℝ → E}
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h : HasVectorDistributionalDeriv a b u q) (c : ℝ) :
    HasVectorDistributionalDeriv a b (c • u) (c • q) := by
  refine ⟨h.1.smul c, fun φ ↦ ?_⟩
  have h_eq : (fun t ↦ ⟪(c • u) t, deriv φ t⟫_ℝ) = fun t ↦ c * ⟪u t, deriv φ t⟫_ℝ := by
    ext t; simp [real_inner_smul_left]
  rw [h_eq, integral_const_mul, h.2 φ, VectorMeasure.toC0Dual_smul, smul_apply, smul_eq_mul,
    mul_neg]

/-- Uniqueness of the bounded-variation distributional derivative measure on `(a, b)`. -/
theorem HasVectorDistributionalDeriv.unique [CompleteSpace E] {u : ℝ → E}
    {q₁ q₂ : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (h₁ : HasVectorDistributionalDeriv a b u q₁)
    (h₂ : HasVectorDistributionalDeriv a b u q₂) : q₁ = q₂ := by
  refine VectorMeasure.toC0Dual.injective (ContinuousLinearMap.ext fun ψ ↦ congrFun
    (denseRange_testToC0Ioo.equalizer (VectorMeasure.toC0Dual q₁).continuous
      (VectorMeasure.toC0Dual q₂).continuous (funext fun φ ↦ ?_)) ψ)
  dsimp only [Function.comp_apply]
  exact neg_inj.mp (by rw [← h₁.2 φ, ← h₂.2 φ])

end DistributionalDeriv

/-! ### 3. The BV Banach space `VectorIntervalBV a b E` -/

section SubmoduleDef

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (a b E) in
/-- Submodule of `Lp E 1 (volume.restrict (Ioo a b))` with bounded-variation derivative. -/
def bvIntervalSubmodule : Submodule ℝ (Lp E 1 (volume.restrict (Ioo a b))) where
  carrier := {u : Lp E 1 (volume.restrict (Ioo a b)) |
    ∃ q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E,
      HasVectorDistributionalDeriv a b u q}
  zero_mem' := ⟨0, (hasVectorDistributionalDeriv_zero a b).congr_ae
    (Lp.coeFn_zero E 1 (volume.restrict (Ioo a b))).symm⟩
  add_mem' := fun ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦
    ⟨q₁ + q₂, (hq₁.add hq₂).congr_ae (Lp.coeFn_add _ _).symm⟩
  smul_mem' := fun c _ ⟨q, hq⟩ ↦ ⟨c • q, (hq.smul c).congr_ae (Lp.coeFn_smul c _).symm⟩

theorem bvIntervalSubmodule_def :
    (bvIntervalSubmodule a b E : Set (Lp E 1 (volume.restrict (Ioo a b)))) =
      {u : Lp E 1 (volume.restrict (Ioo a b)) |
        ∃ q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E,
          HasVectorDistributionalDeriv a b u q} := by rfl

@[simp, grind =]
theorem mem_bvIntervalSubmodule {u : Lp E 1 (volume.restrict (Ioo a b))} :
    u ∈ bvIntervalSubmodule a b E ↔
      ∃ q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E,
        HasVectorDistributionalDeriv a b u q := by rfl

end SubmoduleDef

/-- Almost-everywhere classes of integrable functions `u ∈ L¹((a, b); E)` whose distributional
derivative on `(a, b)` is a bounded-variation Borel vector measure, equipped with
`‖u‖ = ‖u.toL1‖ + ‖u.derivMeasure‖`. -/
structure VectorIntervalBV (a b : ℝ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The underlying `L¹((a, b); E)` class with a bounded-variation distributional derivative. -/
  toSubmodule : bvIntervalSubmodule a b E

namespace VectorIntervalBV

section BasicAPI

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Underlying `L¹((a, b); E)` class of `u : VectorIntervalBV a b E`. -/
def toL1 (u : VectorIntervalBV a b E) : Lp E 1 (volume.restrict (Ioo a b)) := u.toSubmodule.1

theorem toL1_def (u : VectorIntervalBV a b E) : u.toL1 = u.toSubmodule.1 := by rfl

instance : CoeFun (VectorIntervalBV a b E) (fun _ ↦ ℝ → E) := ⟨fun u ↦ u.toL1⟩

/-- `VectorIntervalBV` classes are determined by their underlying `L¹` classes. -/
theorem toL1_injective :
    Function.Injective (toL1 : VectorIntervalBV a b E → Lp E 1 (volume.restrict (Ioo a b))) := by
  rintro ⟨u⟩ ⟨v⟩ h; congr 1; exact Subtype.ext h

/-- Equality in `VectorIntervalBV a b E` is almost-everywhere equality on `(a, b)`. -/
@[ext]
theorem ext {u v : VectorIntervalBV a b E}
    (h : (u : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] v) : u = v :=
  toL1_injective (Lp.ext h)

/-- Every representative of `u : VectorIntervalBV a b E` is integrable on `(a, b)`. -/
theorem integrableOn (u : VectorIntervalBV a b E) : IntegrableOn (u : ℝ → E) (Ioo a b) volume :=
  L1.integrable_coeFn u.toL1

/-- Construct a `VectorIntervalBV a b E` class from `u : ℝ → E` with derivative `q`. -/
def ofFunction (u : ℝ → E) {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (hu : HasVectorDistributionalDeriv a b u q) : VectorIntervalBV a b E :=
  ⟨⟨hu.integrableOn.integrable.toL1 u,
    mem_bvIntervalSubmodule.mpr ⟨q, hu.congr_ae hu.integrableOn.integrable.coeFn_toL1.symm⟩⟩⟩

theorem toL1_ofFunction (u : ℝ → E) {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (hu : HasVectorDistributionalDeriv a b u q) :
    (ofFunction u hu).toL1 = hu.integrableOn.integrable.toL1 u := by rfl

theorem coeFn_ofFunction (u : ℝ → E) {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (hu : HasVectorDistributionalDeriv a b u q) :
    (ofFunction u hu : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] u :=
  hu.integrableOn.integrable.coeFn_toL1

/-- Canonical bounded-variation distributional derivative measure `Du` of `u`. -/
def derivMeasure (u : VectorIntervalBV a b E) :
    VectorMeasure.boundedVariationSubmodule (Ioo a b) E :=
  u.toSubmodule.2.choose

/-- `u.derivMeasure` is a distributional derivative of `u` on `(a, b)`. -/
theorem hasVectorDistributionalDeriv_derivMeasure (u : VectorIntervalBV a b E) :
    HasVectorDistributionalDeriv a b u u.derivMeasure :=
  u.toSubmodule.2.choose_spec

@[simp]
theorem ofFunction_coeFn (u : VectorIntervalBV a b E) :
    ofFunction u u.hasVectorDistributionalDeriv_derivMeasure = u :=
  ext (coeFn_ofFunction u u.hasVectorDistributionalDeriv_derivMeasure)

/-- Uniqueness identification of `u.derivMeasure`. -/
theorem derivMeasure_eq_of_hasVectorDistributionalDeriv [CompleteSpace E]
    (u : VectorIntervalBV a b E) {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (hq : HasVectorDistributionalDeriv a b u q) : u.derivMeasure = q :=
  u.hasVectorDistributionalDeriv_derivMeasure.unique hq

@[simp]
theorem derivMeasure_ofFunction [CompleteSpace E] (u : ℝ → E)
    {q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E}
    (hu : HasVectorDistributionalDeriv a b u q) : (ofFunction u hu).derivMeasure = q :=
  (ofFunction u hu).derivMeasure_eq_of_hasVectorDistributionalDeriv
    (hu.congr_ae (coeFn_ofFunction u hu).symm)

instance : Zero (VectorIntervalBV a b E) := ⟨⟨0⟩⟩

instance : Add (VectorIntervalBV a b E) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩

instance : Neg (VectorIntervalBV a b E) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩

instance : Sub (VectorIntervalBV a b E) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩

instance : SMul ℝ (VectorIntervalBV a b E) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℕ (VectorIntervalBV a b E) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

instance : SMul ℤ (VectorIntervalBV a b E) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩

@[simp] theorem toL1_zero : (0 : VectorIntervalBV a b E).toL1 = 0 := by rfl

@[simp] theorem toL1_add (u v : VectorIntervalBV a b E) : (u + v).toL1 = u.toL1 + v.toL1 := by rfl

@[simp] theorem toL1_neg (u : VectorIntervalBV a b E) : (-u).toL1 = -u.toL1 := by rfl

@[simp] theorem toL1_sub (u v : VectorIntervalBV a b E) : (u - v).toL1 = u.toL1 - v.toL1 := by rfl

@[simp] theorem toL1_smul (c : ℝ) (u : VectorIntervalBV a b E) :
    (c • u).toL1 = c • u.toL1 := by rfl

@[simp] theorem toL1_nsmul (c : ℕ) (u : VectorIntervalBV a b E) :
    (c • u).toL1 = c • u.toL1 := by rfl

@[simp] theorem toL1_zsmul (c : ℤ) (u : VectorIntervalBV a b E) :
    (c • u).toL1 = c • u.toL1 := by rfl

instance : AddCommGroup (VectorIntervalBV a b E) :=
  Function.Injective.addCommGroup toL1 toL1_injective toL1_zero toL1_add toL1_neg toL1_sub
    (fun u n ↦ toL1_nsmul n u) (fun u n ↦ toL1_zsmul n u)

instance : Module ℝ (VectorIntervalBV a b E) :=
  Function.Injective.module ℝ
    ({ toFun := toL1, map_zero' := toL1_zero, map_add' := toL1_add } :
      VectorIntervalBV a b E →+ Lp E 1 (volume.restrict (Ioo a b))) toL1_injective toL1_smul

theorem coeFn_zero : ((0 : VectorIntervalBV a b E) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] 0 :=
  Lp.coeFn_zero E 1 (volume.restrict (Ioo a b))

theorem coeFn_add (u v : VectorIntervalBV a b E) :
    ((u + v : VectorIntervalBV a b E) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → E) + v :=
  Lp.coeFn_add u.toL1 v.toL1

theorem coeFn_neg (u : VectorIntervalBV a b E) :
    ((-u : VectorIntervalBV a b E) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] -(u : ℝ → E) :=
  Lp.coeFn_neg u.toL1

theorem coeFn_sub (u v : VectorIntervalBV a b E) :
    ((u - v : VectorIntervalBV a b E) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] (u : ℝ → E) - v :=
  Lp.coeFn_sub u.toL1 v.toL1

theorem coeFn_smul (c : ℝ) (u : VectorIntervalBV a b E) :
    ((c • u : VectorIntervalBV a b E) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] c • (u : ℝ → E) :=
  Lp.coeFn_smul c u.toL1

section LinearityComplete

variable [CompleteSpace E]

@[simp] theorem derivMeasure_zero : (0 : VectorIntervalBV a b E).derivMeasure = 0 :=
  derivMeasure_eq_of_hasVectorDistributionalDeriv 0
    ((hasVectorDistributionalDeriv_zero a b).congr_ae coeFn_zero.symm)

@[simp] theorem derivMeasure_add (u v : VectorIntervalBV a b E) :
    (u + v).derivMeasure = u.derivMeasure + v.derivMeasure :=
  derivMeasure_eq_of_hasVectorDistributionalDeriv (u + v)
    ((u.hasVectorDistributionalDeriv_derivMeasure.add
      v.hasVectorDistributionalDeriv_derivMeasure).congr_ae (coeFn_add u v).symm)

@[simp] theorem derivMeasure_neg (u : VectorIntervalBV a b E) :
    (-u).derivMeasure = -u.derivMeasure :=
  derivMeasure_eq_of_hasVectorDistributionalDeriv (-u)
    (u.hasVectorDistributionalDeriv_derivMeasure.neg.congr_ae (coeFn_neg u).symm)

@[simp] theorem derivMeasure_sub (u v : VectorIntervalBV a b E) :
    (u - v).derivMeasure = u.derivMeasure - v.derivMeasure :=
  derivMeasure_eq_of_hasVectorDistributionalDeriv (u - v)
    ((u.hasVectorDistributionalDeriv_derivMeasure.sub
      v.hasVectorDistributionalDeriv_derivMeasure).congr_ae (coeFn_sub u v).symm)

@[simp] theorem derivMeasure_smul (c : ℝ) (u : VectorIntervalBV a b E) :
    (c • u).derivMeasure = c • u.derivMeasure :=
  derivMeasure_eq_of_hasVectorDistributionalDeriv (c • u)
    ((u.hasVectorDistributionalDeriv_derivMeasure.smul c).congr_ae (coeFn_smul c u).symm)

end LinearityComplete

/-- The BV norm on `VectorIntervalBV a b E`: `‖u‖ = ‖u.toL1‖ + ‖u.derivMeasure‖`. -/
instance instNorm : Norm (VectorIntervalBV a b E) where
  norm u := ‖u.toL1‖ + ‖u.derivMeasure‖

theorem norm_def (u : VectorIntervalBV a b E) : ‖u‖ = ‖u.toL1‖ + ‖u.derivMeasure‖ := by rfl

/-- The `L¹` norm of `u` is bounded by its BV norm. -/
theorem norm_toL1_le (u : VectorIntervalBV a b E) : ‖u.toL1‖ ≤ ‖u‖ :=
  le_add_of_nonneg_right (norm_nonneg _)

/-- The total-variation norm of `u.derivMeasure` is bounded by the BV norm of `u`. -/
theorem norm_derivMeasure_le (u : VectorIntervalBV a b E) : ‖u.derivMeasure‖ ≤ ‖u‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

section NormedSpace

variable [CompleteSpace E]

/-- `VectorIntervalBV a b E` is a normed additive commutative group. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VectorIntervalBV a b E) :=
  let core : NormedSpace.Core ℝ (VectorIntervalBV a b E) := {
    norm_nonneg := fun u ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    norm_smul := fun c u ↦ by
      rw [norm_def, norm_def, toL1_smul, derivMeasure_smul, norm_smul, norm_smul, mul_add]
    norm_triangle := fun u v ↦ by
      rw [norm_def, norm_def, norm_def, toL1_add, derivMeasure_add]
      linarith [norm_add_le u.toL1 v.toL1, norm_add_le u.derivMeasure v.derivMeasure]
    norm_eq_zero_iff := fun u ↦ ⟨fun h ↦ toL1_injective <| by
      rw [toL1_zero]
      exact norm_eq_zero.mp (by
        have h_nn := norm_nonneg u.derivMeasure
        rw [norm_def] at h
        linarith [norm_nonneg u.toL1]),
      by rintro rfl; rw [norm_def, toL1_zero, derivMeasure_zero, norm_zero, norm_zero, add_zero]⟩ }
  NormedAddCommGroup.ofCore core

/-- `VectorIntervalBV a b E` is a real normed space. -/
instance instNormedSpace : NormedSpace ℝ (VectorIntervalBV a b E) where
  norm_smul_le c u := by
    rw [norm_def, norm_def, toL1_smul, derivMeasure_smul, norm_smul, norm_smul, mul_add]

/-- Continuous linear inclusion `VectorIntervalBV a b E →L[ℝ] L¹((a, b); E)`. -/
def toL1CLM : VectorIntervalBV a b E →L[ℝ] Lp E 1 (volume.restrict (Ioo a b)) :=
  ({ toFun := toL1, map_add' := toL1_add, map_smul' := toL1_smul } :
    VectorIntervalBV a b E →ₗ[ℝ] Lp E 1 (volume.restrict (Ioo a b))).mkContinuous 1 fun u ↦ by
      change ‖u.toL1‖ ≤ 1 * ‖u‖; rw [one_mul]; exact norm_toL1_le u

@[simp] theorem toL1CLM_apply (u : VectorIntervalBV a b E) : toL1CLM u = u.toL1 := by rfl

/-- The continuous linear inclusion `toL1CLM` is injective. -/
theorem toL1CLM_injective : Function.Injective (toL1CLM : VectorIntervalBV a b E →L[ℝ] _) :=
  toL1_injective

/-- Continuous linear distributional-derivative map
`VectorIntervalBV a b E →L[ℝ] VectorMeasure.boundedVariationSubmodule (Ioo a b) E`. -/
def derivMeasureCLM :
    VectorIntervalBV a b E →L[ℝ] VectorMeasure.boundedVariationSubmodule (Ioo a b) E :=
  ({ toFun := derivMeasure, map_add' := derivMeasure_add, map_smul' := derivMeasure_smul } :
    VectorIntervalBV a b E →ₗ[ℝ] VectorMeasure.boundedVariationSubmodule (Ioo a b) E).mkContinuous
    1 fun u ↦ by change ‖u.derivMeasure‖ ≤ 1 * ‖u‖; rw [one_mul]; exact norm_derivMeasure_le u

@[simp] theorem derivMeasureCLM_apply (u : VectorIntervalBV a b E) :
    derivMeasureCLM u = u.derivMeasure := by rfl

end NormedSpace

end BasicAPI

/-! ### 4. Mean value and cumulative measure primitives -/

section MeanValue

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integral mean value `(b - a)⁻¹ • ∫ t in Ioo a b, u t` of `u : VectorIntervalBV a b E`. -/
def meanValue (u : VectorIntervalBV a b E) : E := (b - a)⁻¹ • ∫ t in Ioo a b, u t

theorem meanValue_def (u : VectorIntervalBV a b E) :
    u.meanValue = (b - a)⁻¹ • ∫ t in Ioo a b, u t := by rfl

@[simp] theorem meanValue_zero : (0 : VectorIntervalBV a b E).meanValue = 0 := by
  rw [meanValue_def, integral_congr_ae coeFn_zero]; simp

@[simp] theorem meanValue_add (u v : VectorIntervalBV a b E) :
    (u + v).meanValue = u.meanValue + v.meanValue := by
  rw [meanValue_def, meanValue_def, meanValue_def, ← smul_add,
    integral_congr_ae (coeFn_add u v), ← integral_add u.integrableOn v.integrableOn]; rfl

@[simp] theorem meanValue_neg (u : VectorIntervalBV a b E) : (-u).meanValue = -u.meanValue := by
  rw [meanValue_def, meanValue_def, integral_congr_ae (coeFn_neg u), Pi.neg_def, integral_neg,
    smul_neg]

@[simp] theorem meanValue_sub (u v : VectorIntervalBV a b E) :
    (u - v).meanValue = u.meanValue - v.meanValue := by
  simpa only [sub_eq_add_neg] using (meanValue_add u (-v)).trans (by rw [meanValue_neg])

@[simp] theorem meanValue_smul (c : ℝ) (u : VectorIntervalBV a b E) :
    (c • u).meanValue = c • u.meanValue := by
  rw [meanValue_def, meanValue_def, integral_congr_ae (coeFn_smul c u)]
  simp only [Pi.smul_apply]; rw [integral_smul, smul_comm]

/-- `‖u.meanValue‖ ≤ |(b - a)⁻¹| * ‖u.toL1‖`. -/
theorem norm_meanValue_le_toL1 (u : VectorIntervalBV a b E) :
    ‖u.meanValue‖ ≤ |(b - a)⁻¹| * ‖u.toL1‖ := by
  rw [meanValue_def, norm_smul, Real.norm_eq_abs, L1.norm_eq_integral_norm]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (abs_nonneg _)

/-- `meanValue` as a continuous linear map `VectorIntervalBV a b E →L[ℝ] E`. -/
def meanValueCLM [CompleteSpace E] : VectorIntervalBV a b E →L[ℝ] E :=
  ({ toFun := meanValue, map_add' := meanValue_add, map_smul' := meanValue_smul } :
    VectorIntervalBV a b E →ₗ[ℝ] E).mkContinuous |(b - a)⁻¹| fun u ↦ by
      change ‖u.meanValue‖ ≤ |(b - a)⁻¹| * ‖u‖
      exact (norm_meanValue_le_toL1 u).trans (mul_le_mul_of_nonneg_left (norm_toL1_le u)
        (abs_nonneg _))

@[simp] theorem meanValueCLM_apply [CompleteSpace E] (u : VectorIntervalBV a b E) :
    meanValueCLM u = u.meanValue := by rfl

end MeanValue

end VectorIntervalBV

section CumulativeMeasure

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma measurableSet_Iio_Ioo (a b t : ℝ) : MeasurableSet {s : Ioo a b | (s : ℝ) < t} :=
  measurableSet_Iio.preimage measurable_subtype_coe

/-- Cumulative primitive `t ↦ q {s ∈ (a, b) | s < t}` of a bounded-variation measure `q`. -/
def cumulativeMeasure (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) : E :=
  (q : VectorMeasure (Ioo a b) E) {s : Ioo a b | (s : ℝ) < t}

theorem cumulativeMeasure_def (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    cumulativeMeasure a b q t = (q : VectorMeasure (Ioo a b) E) {s : Ioo a b | (s : ℝ) < t} := by
  rfl

@[simp] theorem cumulativeMeasure_zero (a b t : ℝ) :
    cumulativeMeasure a b (0 : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) t = 0 := by
  rw [cumulativeMeasure_def]; simp

@[simp] theorem cumulativeMeasure_add (a b : ℝ)
    (q₁ q₂ : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    cumulativeMeasure a b (q₁ + q₂) t =
      cumulativeMeasure a b q₁ t + cumulativeMeasure a b q₂ t := by
  rw [cumulativeMeasure_def, cumulativeMeasure_def, cumulativeMeasure_def]; simp

@[simp] theorem cumulativeMeasure_neg (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    cumulativeMeasure a b (-q) t = -cumulativeMeasure a b q t := by
  rw [cumulativeMeasure_def, cumulativeMeasure_def]; simp

@[simp] theorem cumulativeMeasure_sub (a b : ℝ)
    (q₁ q₂ : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    cumulativeMeasure a b (q₁ - q₂) t =
      cumulativeMeasure a b q₁ t - cumulativeMeasure a b q₂ t := by
  rw [cumulativeMeasure_def, cumulativeMeasure_def, cumulativeMeasure_def]; simp

@[simp] theorem cumulativeMeasure_smul (a b : ℝ) (c : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    cumulativeMeasure a b (c • q) t = c • cumulativeMeasure a b q t := by
  rw [cumulativeMeasure_def, cumulativeMeasure_def]; simp

/-- Pointwise norm bound `‖cumulativeMeasure a b q t‖ ≤ ‖q‖`. -/
theorem norm_cumulativeMeasure_le (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    ‖cumulativeMeasure a b q t‖ ≤ ‖q‖ :=
  VectorMeasure.boundedVariationSubmodule.norm_apply_le q _

private lemma cumulativeMeasure_sub_of_le (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) {s t : ℝ} (hst : s ≤ t) :
    cumulativeMeasure a b q t - cumulativeMeasure a b q s =
      (q : VectorMeasure (Ioo a b) E) {r : Ioo a b | s ≤ (r : ℝ) ∧ (r : ℝ) < t} := by
  let A : Set (Ioo a b) := {r : Ioo a b | (r : ℝ) < s}
  let B : Set (Ioo a b) := {r : Ioo a b | s ≤ (r : ℝ) ∧ (r : ℝ) < t}
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun r hrA hrB ↦ not_le.mpr hrA hrB.1
  have hAB_eq : {r : Ioo a b | (r : ℝ) < t} = A ∪ B := by
    ext r; simp only [A, B, mem_union, mem_ofPred_eq]
    exact ⟨fun hr ↦ (lt_or_ge (r : ℝ) s).imp_right fun hs ↦ ⟨hs, hr⟩,
      fun h ↦ h.elim (fun hr ↦ hr.trans_le hst) And.right⟩
  have hBm : MeasurableSet B :=
    (measurableSet_Ici.preimage measurable_subtype_coe).inter (measurableSet_Iio_Ioo a b t)
  rw [cumulativeMeasure_def, cumulativeMeasure_def, hAB_eq,
    (q : VectorMeasure (Ioo a b) E).of_union hAB_disj (measurableSet_Iio_Ioo a b s) hBm,
    add_sub_cancel_left]

/-- Increment norm bound `‖cumulativeMeasure a b q t - cumulativeMeasure a b q s‖ ≤ ‖q‖`. -/
theorem norm_cumulativeMeasure_sub_le (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (s t : ℝ) :
    ‖cumulativeMeasure a b q t - cumulativeMeasure a b q s‖ ≤ ‖q‖ := by
  rcases le_total s t with hst | hts
  · rw [cumulativeMeasure_sub_of_le a b q hst]
    exact VectorMeasure.boundedVariationSubmodule.norm_apply_le q _
  · rw [← norm_neg, neg_sub, cumulativeMeasure_sub_of_le a b q hts]
    exact VectorMeasure.boundedVariationSubmodule.norm_apply_le q _

/-- Global Jordan variation bound: `eVariationOn (cumulativeMeasure a b q) Set.univ ≤ ‖q‖ₑ`. -/
theorem eVariationOn_cumulativeMeasure_univ_le (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    eVariationOn (cumulativeMeasure a b q) univ ≤ ‖q‖ₑ := by
  classical
  refine iSup_le fun ⟨n, u, hu_mono, _⟩ ↦ ?_
  let A : ℕ → Set (Ioo a b) := fun i ↦ {r : Ioo a b | u i ≤ (r : ℝ) ∧ (r : ℝ) < u (i + 1)}
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with h_lt | h_gt
    · exact Set.disjoint_left.mpr fun r (hr1 : r ∈ A i) (hr2 : r ∈ A j) ↦
        not_le.mpr hr1.2 ((hu_mono (Nat.succ_le_of_lt h_lt)).trans hr2.1)
    · exact (Set.disjoint_left.mpr fun r (hr1 : r ∈ A j) (hr2 : r ∈ A i) ↦
        not_le.mpr hr1.2 ((hu_mono (Nat.succ_le_of_lt h_gt)).trans hr2.1)).symm
  let I : Finset ℕ := (Finset.range n).filter (fun i ↦ A i ≠ ∅)
  have hI_inj : Set.InjOn A (I : Set ℕ) := fun i hi j hj hAij ↦ by
    simp only [I, Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
    by_contra hij
    have hd : Disjoint (A i) (A j) := hA_disj hij
    rw [hAij, disjoint_self, bot_eq_empty] at hd
    exact hj.2 hd
  have h_term : ∀ i : ℕ, edist (cumulativeMeasure a b q (u (i + 1)))
      (cumulativeMeasure a b q (u i)) = ‖(q : VectorMeasure (Ioo a b) E) (A i)‖ₑ := fun i ↦ by
    rw [eDist_eq_eNorm_sub, cumulativeMeasure_sub_of_le a b q (hu_mono (Nat.le_succ i))]
  have h_sum_eq :
      ∑ i ∈ Finset.range n, edist (cumulativeMeasure a b q (u (i + 1)))
        (cumulativeMeasure a b q (u i)) =
      ∑ p ∈ I.image A, ‖(q : VectorMeasure (Ioo a b) E) p‖ₑ := by
    simp_rw [h_term]
    rw [Finset.sum_image (fun i hi j hj h ↦ hI_inj hi hj h)]
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi hiI ↦ by
      simp [show A i = ∅ by simpa [I, hi] using hiI]).symm
  rw [h_sum_eq, VectorMeasure.boundedVariationSubmodule.enorm_eq]
  refine VectorMeasure.le_variation (q : VectorMeasure (Ioo a b) E) MeasurableSet.univ
    (fun _ _ ↦ subset_univ _) fun p hp q' hq' hpq ↦ ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq'
  exact hA_disj (fun hij ↦ hpq (congrArg A hij))

/-- Compact-interval Jordan variation bound:
`eVariationOn (cumulativeMeasure a b q) (Set.Icc a b) ≤ ‖q‖ₑ`. -/
theorem eVariationOn_cumulativeMeasure_le (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    eVariationOn (cumulativeMeasure a b q) (Icc a b) ≤ ‖q‖ₑ :=
  (eVariationOn.mono _ (subset_univ _)).trans (eVariationOn_cumulativeMeasure_univ_le a b q)

/-- `cumulativeMeasure` of a Dirac measure `bvDirac ⟨t₀, ht₀⟩ v` is `if t₀ < t then v else 0`. -/
theorem cumulativeMeasure_bvDirac {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E)
    (t : ℝ) :
    cumulativeMeasure a b (VectorMeasure.bvDirac ⟨t₀, ht₀⟩ v) t = if t₀ < t then v else 0 := by
  rw [cumulativeMeasure_def, VectorMeasure.coe_bvDirac]
  by_cases hlt : t₀ < t
  · simp only [hlt, ite_true]
    exact VectorMeasure.dirac_apply_of_mem (measurableSet_Iio_Ioo a b t) hlt
  · simp only [hlt, ite_false]
    exact VectorMeasure.dirac_apply_of_notMem hlt

/-- `cumulativeMeasure a b q` has distributional derivative `q` on `(a, b)`. -/
theorem hasVectorDistributionalDeriv_cumulativeMeasure [CompleteSpace E]
    (a b : ℝ) (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    HasVectorDistributionalDeriv a b (cumulativeMeasure a b q) q := by
  have hbv : BoundedVariationOn (cumulativeMeasure a b q) univ :=
    ne_top_of_le_ne_top eNorm_lt_top.ne (eVariationOn_cumulativeMeasure_univ_le a b q)
  have hμ_fin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine ⟨hbv.integrable, fun φ ↦ ?_⟩
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hμ_signed_fin : IsFiniteMeasure μ.toSignedMeasure.variation := by
    rw [Measure.variation_toSignedMeasure]; exact hμ_fin
  let qm : VectorMeasure (Ioo a b) E := (q : VectorMeasure (Ioo a b) E)
  let f : ℝ → Ioo a b → E := fun t s ↦ if (s : ℝ) < t then deriv φ t else 0
  have hd_cont : Continuous (deriv (φ : ℝ → E)) := φ.contDiff.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hd_cont.bounded_above_of_compact_support φ.hasCompactSupport.deriv
  have hf_meas : MeasurableSet {p : ℝ × Ioo a b | (p.2 : ℝ) < p.1} :=
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_fst).measurableSet
  have hf_int :
      Integrable (Function.uncurry f) (μ.toSignedMeasure.variation.prod qm.variation) := by
    refine Integrable.of_bound ?_ C (ae_of_all _ fun ⟨t, s⟩ ↦ ?_)
    · exact ((hd_cont.comp continuous_fst).aestronglyMeasurable.indicator hf_meas).congr
        (ae_of_all _ fun ⟨t, s⟩ ↦ by simp [Function.uncurry, f, indicator])
    · dsimp only [Function.uncurry, f]; split_ifs
      · exact hC t
      · rw [norm_zero]; exact (norm_nonneg _).trans (hC t)
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let C_bil : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let A_bil : E →L[ℝ] ℝ →L[ℝ] E := (ContinuousLinearMap.lsmul ℝ ℝ).flip
  have h_compat : ∀ (x y : E) (z : ℝ), C_bil (B x y) z = B (A_bil x z) y := fun x y z ↦ by
    dsimp only [C_bil, B, A_bil]
    rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.lsmul_apply, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_smul_left, mul_comm]
  have hswap := VectorMeasure.integral_integral_swap (μ := μ.toSignedMeasure) (ν := qm)
    (B := B) (C := C_bil) (A := A_bil) (D := B) hf_int h_compat
  have h_lhs : ∫ᵛ t, ∫ᵛ s, f t s ∂[B; qm] ∂[C_bil; μ.toSignedMeasure] =
      ∫ t in Ioo a b, ⟪cumulativeMeasure a b q t, deriv φ t⟫_ℝ := by
    rw [VectorMeasure.integral_mul_toSignedMeasure]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have h_ind : f t = ({s : Ioo a b | (s : ℝ) < t}).indicator (fun _ ↦ deriv φ t) := by
      ext s; simp [f, indicator]
    rw [h_ind, VectorMeasure.integral_indicator_const _ (measurableSet_Iio_Ioo a b t)]
    dsimp only [B]; rw [innerSL_apply_apply, real_inner_comm]; rfl
  have h_rhs : ∫ᵛ s, ∫ᵛ t, f t s ∂[A_bil; μ.toSignedMeasure] ∂[B; qm] =
      -VectorMeasure.toC0Dual q (testToC0Ioo φ) := by
    have h_inner : ∀ s : Ioo a b, ∫ᵛ t, f t s ∂[A_bil; μ.toSignedMeasure] = -(φ s) := fun s ↦ by
      rw [show A_bil = (ContinuousLinearMap.lsmul ℝ ℝ).flip from rfl,
        VectorMeasure.integral_toSignedMeasure]
      have h_ind : (fun t ↦ f t s) = (Ioi (s : ℝ)).indicator (deriv (φ : ℝ → E)) := by
        ext t; simp [f, indicator]
      have h_inter : Ioo a b ∩ Ioi (s : ℝ) = Ioo (s : ℝ) b := by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
        exact ⟨fun ⟨⟨_, htb⟩, hst⟩ ↦ ⟨hst, htb⟩, fun ⟨hst, htb⟩ ↦ ⟨⟨s.2.1.trans hst, htb⟩, hst⟩⟩
      have hφb : φ b = 0 := φ.zero_on_compl (by simp)
      rw [h_ind, setIntegral_indicator measurableSet_Ioi, h_inter,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le s.2.2.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (φ.contDiff.differentiable (by simp) t).hasDerivAt)
          (hd_cont.intervalIntegrable _ _),
        hφb, zero_sub]
    simp_rw [h_inner, VectorMeasure.integral_fun_neg]
    rw [VectorMeasure.toC0Dual_apply]; congr 1
    exact VectorMeasure.integral_congr_ae (ae_of_all _ fun s ↦ (testToC0Ioo_apply φ s).symm)
  rw [← h_lhs, hswap, h_rhs]

end CumulativeMeasure

namespace VectorIntervalBV

section CumulativeBV

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cumulative primitive `cumulativeMeasure a b q` packaged inside `VectorIntervalBV a b E`. -/
def cumulativeBV [CompleteSpace E] (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) : VectorIntervalBV a b E :=
  ofFunction (cumulativeMeasure a b q) (hasVectorDistributionalDeriv_cumulativeMeasure a b q)

theorem coeFn_cumulativeBV [CompleteSpace E] (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    (cumulativeBV a b q : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] cumulativeMeasure a b q :=
  coeFn_ofFunction _ _

@[simp] theorem derivMeasure_cumulativeBV [CompleteSpace E] (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    (cumulativeBV a b q).derivMeasure = q :=
  derivMeasure_ofFunction _ _

theorem cumulativeBV_add [CompleteSpace E] (a b : ℝ)
    (q₁ q₂ : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    cumulativeBV a b (q₁ + q₂) = cumulativeBV a b q₁ + cumulativeBV a b q₂ := by
  refine ext ?_
  filter_upwards [coeFn_cumulativeBV a b (q₁ + q₂), coeFn_add (cumulativeBV a b q₁)
    (cumulativeBV a b q₂), coeFn_cumulativeBV a b q₁, coeFn_cumulativeBV a b q₂]
    with t h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2, cumulativeMeasure_add]

theorem cumulativeBV_smul [CompleteSpace E] (a b : ℝ) (r : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    cumulativeBV a b (r • q) = r • cumulativeBV a b q := by
  refine ext ?_
  filter_upwards [coeFn_cumulativeBV a b (r • q), coeFn_smul r (cumulativeBV a b q),
    coeFn_cumulativeBV a b q] with t hr hs h1
  simp only [Pi.smul_apply] at hs; rw [hr, hs, h1, cumulativeMeasure_smul]

/-- `‖(cumulativeBV a b q).toL1‖ ≤ max (b - a) 0 * ‖q‖`. -/
theorem norm_toL1_cumulativeBV_le [CompleteSpace E] (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    ‖(cumulativeBV a b q).toL1‖ ≤ max (b - a) 0 * ‖q‖ := by
  rw [L1.norm_eq_integral_norm, integral_congr_ae
    ((coeFn_cumulativeBV a b q).mono fun t ht ↦ by rw [ht])]
  have h_le : ∫ t in Ioo a b, ‖cumulativeMeasure a b q t‖ ≤ ∫ _t in Ioo a b, ‖q‖ :=
    integral_mono (hasVectorDistributionalDeriv_cumulativeMeasure a b q).integrableOn.norm
      (integrableOn_const measure_Ioo_lt_top.ne) (norm_cumulativeMeasure_le a b q)
  exact h_le.trans_eq (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo])

/-- `‖cumulativeBV a b q‖ ≤ (max (b - a) 0 + 1) * ‖q‖`. -/
theorem norm_cumulativeBV_le [CompleteSpace E] (a b : ℝ)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) :
    ‖cumulativeBV a b q‖ ≤ (max (b - a) 0 + 1) * ‖q‖ := by
  rw [norm_def, derivMeasure_cumulativeBV]; linarith [norm_toL1_cumulativeBV_le a b q]

end CumulativeBV

/-! ### 5. Constant elements, `operatorB`, isomorphism, and completeness -/

section ConstAndOperatorB

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A constant function `fun _ ↦ c` has distributional derivative `0` on `(a, b)`. -/
theorem hasVectorDistributionalDeriv_const (a b : ℝ) (c : E) :
    HasVectorDistributionalDeriv a b (fun _ : ℝ ↦ c) 0 := by
  refine ⟨integrableOn_const measure_Ioo_lt_top.ne, fun φ ↦ ?_⟩
  rw [VectorMeasure.toC0Dual_zero, zero_apply, neg_zero]
  have hd_cont : Continuous (deriv (φ : ℝ → E)) := φ.contDiff.continuous_deriv (by simp)
  have hd_int : IntegrableOn (deriv (φ : ℝ → E)) (Ioo a b) volume :=
    (hd_cont.integrable_of_hasCompactSupport φ.hasCompactSupport.deriv).integrableOn
  rw [integral_inner hd_int c]
  have h_int_zero : ∫ t in Ioo a b, deriv (φ : ℝ → E) t = 0 := by
    rcases le_or_gt b a with hba | hab
    · simp [Ioo_eq_empty_of_le hba]
    · have hφa : φ a = 0 := φ.zero_on_compl (by simp)
      have hφb : φ b = 0 := φ.zero_on_compl (by simp)
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (φ.contDiff.differentiable (by simp) t).hasDerivAt)
          (hd_cont.intervalIntegrable a b),
        hφa, hφb, sub_self]
  rw [h_int_zero, inner_zero_right]

/-- Constant function `fun _ ↦ c` packaged in `VectorIntervalBV a b E`. -/
def constBV (a b : ℝ) (c : E) : VectorIntervalBV a b E :=
  ofFunction (fun _ ↦ c) (hasVectorDistributionalDeriv_const a b c)

theorem coeFn_constBV (a b : ℝ) (c : E) :
    (constBV a b c : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] fun _ ↦ c := coeFn_ofFunction _ _

@[simp] theorem derivMeasure_constBV (a b : ℝ) (c : E) : (constBV a b c).derivMeasure = 0 :=
  derivMeasure_ofFunction _ _

@[simp] theorem meanValue_constBV (hab : a < b) (c : E) : (constBV a b c).meanValue = c := by
  rw [meanValue_def, integral_congr_ae (coeFn_constBV a b c), setIntegral_const,
    Real.volume_real_Ioo_of_le hab.le, smul_smul, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_smul]

@[simp] theorem constBV_zero (a b : ℝ) : constBV a b (0 : E) = 0 :=
  ext ((coeFn_constBV a b 0).trans coeFn_zero.symm)

@[simp] theorem constBV_add (a b : ℝ) (c₁ c₂ : E) :
    constBV a b (c₁ + c₂) = constBV a b c₁ + constBV a b c₂ := by
  refine ext ?_
  filter_upwards [coeFn_constBV a b (c₁ + c₂), coeFn_add (constBV a b c₁) (constBV a b c₂),
    coeFn_constBV a b c₁, coeFn_constBV a b c₂] with t h12 ha h1 h2
  rw [h12, ha, Pi.add_apply, h1, h2]

@[simp] theorem constBV_sub (a b : ℝ) (c₁ c₂ : E) :
    constBV a b (c₁ - c₂) = constBV a b c₁ - constBV a b c₂ := by
  refine ext ?_
  filter_upwards [coeFn_constBV a b (c₁ - c₂), coeFn_sub (constBV a b c₁) (constBV a b c₂),
    coeFn_constBV a b c₁, coeFn_constBV a b c₂] with t h12 hs h1 h2
  rw [h12, hs, Pi.sub_apply, h1, h2]

@[simp] theorem constBV_neg (a b : ℝ) (c : E) : constBV a b (-c) = -constBV a b c := by
  refine ext ?_
  filter_upwards [coeFn_constBV a b (-c), coeFn_neg (constBV a b c),
    coeFn_constBV a b c] with t hn hneg h1
  rw [hn, hneg, Pi.neg_apply, h1]

@[simp] theorem constBV_smul (a b : ℝ) (r : ℝ) (c : E) :
    constBV a b (r • c) = r • constBV a b c := by
  refine ext ?_
  filter_upwards [coeFn_constBV a b (r • c), coeFn_smul r (constBV a b c),
    coeFn_constBV a b c] with t hs hsm h1
  rw [hs, hsm, Pi.smul_apply, h1]

/-- `L¹` norm of `constBV a b c`: `‖(constBV a b c).toL1‖ = max (b - a) 0 * ‖c‖`. -/
theorem toL1_norm_constBV (a b : ℝ) (c : E) :
    ‖(constBV a b c).toL1‖ = max (b - a) 0 * ‖c‖ := by
  rw [L1.norm_eq_integral_norm, integral_congr_ae ((coeFn_constBV a b c).mono fun _ h ↦ by rw [h]),
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioo]

/-- BV norm of `constBV a b c`: `‖constBV a b c‖ = max (b - a) 0 * ‖c‖`. -/
theorem norm_constBV (a b : ℝ) (c : E) : ‖constBV a b c‖ = max (b - a) 0 * ‖c‖ := by
  rw [norm_def, toL1_norm_constBV, derivMeasure_constBV, norm_zero, add_zero]

/-- Reconstruction operator
`(q, c) ↦ cumulativeBV a b q - constBV a b (cumulativeBV a b q).meanValue + constBV a b c`. -/
def operatorB (hab : a < b) :
    VectorMeasure.boundedVariationSubmodule (Ioo a b) E × E →L[ℝ] VectorIntervalBV a b E :=
  ({ toFun := fun p ↦
        cumulativeBV a b p.1 - constBV a b (cumulativeBV a b p.1).meanValue + constBV a b p.2
     map_add' := fun p₁ p₂ ↦ by
       simp only [Prod.fst_add, Prod.snd_add, cumulativeBV_add, meanValue_add, constBV_add]; abel
     map_smul' := fun r p ↦ by
       simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, cumulativeBV_smul,
         meanValue_smul, constBV_smul, smul_add, smul_sub] } :
    VectorMeasure.boundedVariationSubmodule (Ioo a b) E × E →ₗ[ℝ]
      VectorIntervalBV a b E).mkContinuous (3 * (b - a) + 1) fun p ↦ by
    change ‖cumulativeBV a b p.1 - constBV a b (cumulativeBV a b p.1).meanValue +
      constBV a b p.2‖ ≤ (3 * (b - a) + 1) * ‖p‖
    have h_cum : ‖cumulativeBV a b p.1‖ ≤ (b - a + 1) * ‖p.1‖ := by
      simpa only [max_eq_left (sub_nonneg.mpr hab.le)] using norm_cumulativeBV_le a b p.1
    have h_mean : ‖(cumulativeBV a b p.1).meanValue‖ ≤ ‖p.1‖ := by
      calc ‖(cumulativeBV a b p.1).meanValue‖
          ≤ |(b - a)⁻¹| * ‖(cumulativeBV a b p.1).toL1‖ := norm_meanValue_le_toL1 _
        _ ≤ |(b - a)⁻¹| * ((b - a) * ‖p.1‖) := by
            gcongr; simpa only [max_eq_left (sub_nonneg.mpr hab.le)] using
              norm_toL1_cumulativeBV_le a b p.1
        _ = ‖p.1‖ := by
            rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hab)), ← mul_assoc,
              inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]
    have h_c1 : ‖constBV a b (cumulativeBV a b p.1).meanValue‖ ≤ (b - a) * ‖p.1‖ := by
      rw [norm_constBV, max_eq_left (sub_nonneg.mpr hab.le)]
      exact mul_le_mul_of_nonneg_left h_mean (sub_nonneg.mpr hab.le)
    have h_c2 : ‖constBV a b p.2‖ ≤ (b - a) * ‖p.2‖ := by
      rw [norm_constBV, max_eq_left (sub_nonneg.mpr hab.le)]
    calc ‖cumulativeBV a b p.1 - constBV a b (cumulativeBV a b p.1).meanValue + constBV a b p.2‖
        ≤ ‖cumulativeBV a b p.1‖ + ‖constBV a b (cumulativeBV a b p.1).meanValue‖ +
            ‖constBV a b p.2‖ := (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ (b - a + 1) * ‖p.1‖ + (b - a) * ‖p.1‖ + (b - a) * ‖p.2‖ := by gcongr
      _ ≤ (3 * (b - a) + 1) * ‖p‖ := by
          have h1 : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
          have h2 : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _
          nlinarith [hab]

theorem operatorB_apply (hab : a < b)
    (p : VectorMeasure.boundedVariationSubmodule (Ioo a b) E × E) :
    operatorB hab p =
      cumulativeBV a b p.1 - constBV a b (cumulativeBV a b p.1).meanValue + constBV a b p.2 := by
  rfl

/-- Representative of `operatorB hab (q, c)` agrees a.e. on `(a, b)` with
`t ↦ cumulativeMeasure a b q t - (cumulativeBV a b q).meanValue + c`. -/
theorem coeFn_operatorB (hab : a < b)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (c : E) :
    (operatorB hab (q, c) : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ cumulativeMeasure a b q t - (cumulativeBV a b q).meanValue + c := by
  rw [operatorB_apply]
  filter_upwards [coeFn_add (cumulativeBV a b q - constBV a b (cumulativeBV a b q).meanValue)
    (constBV a b c), coeFn_sub (cumulativeBV a b q) (constBV a b (cumulativeBV a b q).meanValue),
    coeFn_cumulativeBV a b q, coeFn_constBV a b (cumulativeBV a b q).meanValue,
    coeFn_constBV a b c] with t h1 h2 h3 h4 h5
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2; rw [h1, h2, h3, h4, h5]

@[simp] theorem derivMeasure_operatorB (hab : a < b)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (c : E) :
    (operatorB hab (q, c)).derivMeasure = q := by
  rw [operatorB_apply, derivMeasure_add, derivMeasure_sub, derivMeasure_cumulativeBV,
    derivMeasure_constBV, derivMeasure_constBV, sub_zero, add_zero]

@[simp] theorem meanValue_operatorB (hab : a < b)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (c : E) :
    (operatorB hab (q, c)).meanValue = c := by
  rw [operatorB_apply, meanValue_add, meanValue_sub, meanValue_constBV hab,
    meanValue_constBV hab, sub_self, zero_add]

/-- **du Bois–Reymond reconstruction identity**: every `u : VectorIntervalBV a b E` is uniquely
recovered from `(u.derivMeasure, u.meanValue)` via `operatorB hab`. -/
@[simp]
theorem operatorB_derivMeasure_meanValue (hab : a < b) (u : VectorIntervalBV a b E) :
    operatorB hab (u.derivMeasure, u.meanValue) = u := by
  let w : ℝ → E := (u : ℝ → E) - cumulativeMeasure a b u.derivMeasure
  have hw_deriv : HasVectorDistributionalDeriv a b w 0 := by
    simpa only [sub_self] using
      u.hasVectorDistributionalDeriv_derivMeasure.sub
        (hasVectorDistributionalDeriv_cumulativeMeasure a b u.derivMeasure)
  have hw_test : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      ∫ t, deriv ψ t • w t = 0 := by
    intro ψ hψ hψs
    have hψ_comp : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Ioo_subset_Icc_self)
    let v : E := ∫ t, deriv ψ t • w t
    let φ : 𝓓(⟨Ioo a b, isOpen_Ioo⟩, E) := TestFunction.postcompCLM
      (ContinuousLinearMap.toSpanSingleton ℝ v) ⟨ψ, hψ, hψ_comp, hψs⟩
    have hdφ : ∀ t : ℝ, deriv (φ : ℝ → E) t = deriv ψ t • v := fun t ↦
      ((hψ.differentiable (by simp) t).hasDerivAt.smul_const v).deriv
    have h_pair : ∫ t in Ioo a b, ⟪w t, deriv φ t⟫_ℝ = 0 := by
      rw [hw_deriv.2 φ, VectorMeasure.toC0Dual_zero, zero_apply, neg_zero]
    have h_d_cont : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    obtain ⟨C, hC⟩ := h_d_cont.bounded_above_of_compact_support hψ_comp.deriv
    have h_supp_sub : Function.support (fun t ↦ deriv ψ t • w t) ⊆ Ioo a b := fun t ht ↦ by
      by_contra ht_not
      have hdt : deriv ψ t = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ ht_not (hψs (tsupport_deriv_subset hmem))
      exact ht (by simp [hdt])
    have h_int_w : Integrable (fun t ↦ deriv ψ t • w t) volume := by
      refine (integrableOn_iff_integrable_of_support_subset h_supp_sub).mp ?_
      refine Integrable.mono' (hw_deriv.1.norm.const_mul C)
        (h_d_cont.aestronglyMeasurable.smul hw_deriv.1.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
    have h_v_sq : ‖v‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, show v = ∫ t, deriv ψ t • w t from rfl,
        ← integral_inner h_int_w v]
      have h_eq_Ioo : ∫ t, ⟪v, deriv ψ t • w t⟫_ℝ = ∫ t in Ioo a b, ⟪w t, deriv φ t⟫_ℝ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) fun t ht ↦ by
          have hdt : deriv ψ t = 0 :=
            image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hψs (tsupport_deriv_subset hmem))
          simp [hdt]]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [hdφ t, real_inner_comm, real_inner_smul_left, real_inner_smul_right]
      exact h_eq_Ioo.trans h_pair
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_v_sq)
  obtain ⟨c₀, hc₀⟩ :=
    hw_deriv.1.locallyIntegrableOn.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hw_test
  have h_u_eq : (u : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ cumulativeMeasure a b u.derivMeasure t + c₀ :=
    hc₀.mono fun t ht ↦ eq_add_of_sub_eq' ht
  have h_mean : u.meanValue = (cumulativeBV a b u.derivMeasure).meanValue + c₀ := by
    rw [meanValue_def, integral_congr_ae h_u_eq,
      integral_add (hasVectorDistributionalDeriv_cumulativeMeasure a b u.derivMeasure).1
        (integrableOn_const measure_Ioo_lt_top.ne),
      smul_add, setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_smul,
      inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_smul]
    congr 1; rw [meanValue_def]
    exact congrArg ((b - a)⁻¹ • ·) (integral_congr_ae (coeFn_cumulativeBV a b u.derivMeasure).symm)
  refine ext ?_
  filter_upwards [coeFn_operatorB hab u.derivMeasure u.meanValue, h_u_eq] with t ht1 ht2
  rw [ht1, ht2, h_mean]; abel

/-- Continuous linear isomorphism
`VectorIntervalBV a b E ≃L[ℝ] VectorMeasure.boundedVariationSubmodule (Ioo a b) E × E`. -/
def bvEquivMeasureProd (hab : a < b) :
    VectorIntervalBV a b E ≃L[ℝ] VectorMeasure.boundedVariationSubmodule (Ioo a b) E × E where
  toLinearEquiv :=
    { toFun := fun u ↦ (u.derivMeasure, u.meanValue)
      invFun := operatorB hab
      left_inv := operatorB_derivMeasure_meanValue hab
      right_inv := fun ⟨q, c⟩ ↦
        Prod.ext (derivMeasure_operatorB hab q c) (meanValue_operatorB hab q c)
      map_add' := fun u v ↦ Prod.ext (derivMeasure_add u v) (meanValue_add u v)
      map_smul' := fun r u ↦ Prod.ext (derivMeasure_smul r u) (meanValue_smul r u) }
  continuous_toFun := derivMeasureCLM.continuous.prodMk meanValueCLM.continuous
  continuous_invFun := (operatorB hab).continuous

@[simp] theorem bvEquivMeasureProd_apply (hab : a < b) (u : VectorIntervalBV a b E) :
    bvEquivMeasureProd hab u = (u.derivMeasure, u.meanValue) := by rfl

@[simp] theorem bvEquivMeasureProd_symm_apply (hab : a < b)
    (p : VectorMeasure.boundedVariationSubmodule (Ioo a b) E × E) :
    (bvEquivMeasureProd hab).symm p = operatorB hab p := by rfl

/-- **Banach-space completeness of `VectorIntervalBV a b E`**. -/
instance instCompleteSpace : CompleteSpace (VectorIntervalBV a b E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rcases lt_or_ge a b with hab | hba
  · let e := bvEquivMeasureProd (E := E) hab
    obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete
      (e.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e.symm p, ?_⟩
    have heq : (fun k ↦ e.symm (e (u k))) = u := funext fun k ↦ e.symm_apply_apply (u k)
    exact heq ▸ (e.symm.continuous.tendsto p).comp hp
  · have h_ae_zero : volume.restrict (Ioo a b) = 0 := by
      rw [Ioo_eq_empty_of_le hba, Measure.restrict_empty]
    have h_zero : ∀ w : VectorIntervalBV a b E, w = 0 := fun w ↦ ext <|
      mem_ae_iff.mpr (congrFun (congrArg DFunLike.coe h_ae_zero) _)
    refine ⟨0, tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (h_zero (u k)).symm)⟩

end ConstAndOperatorB

/-! ### 6. `L^∞` bounds, Poincaré norm equivalence, and `L²` embedding -/

section PoincareAndL2

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma norm_cumulativeMeasure_sub_meanValue_le (hab : a < b)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (t : ℝ) :
    ‖cumulativeMeasure a b q t - (cumulativeBV a b q).meanValue‖ ≤ ‖q‖ := by
  have h_const : cumulativeMeasure a b q t =
      (b - a)⁻¹ • ∫ _s in Ioo a b, cumulativeMeasure a b q t := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_smul,
      inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_smul]
  have h_mean : (cumulativeBV a b q).meanValue =
      (b - a)⁻¹ • ∫ s in Ioo a b, cumulativeMeasure a b q s := by
    rw [meanValue_def]
    exact congrArg ((b - a)⁻¹ • ·) (integral_congr_ae (coeFn_cumulativeBV a b q))
  have h_diff : cumulativeMeasure a b q t - (cumulativeBV a b q).meanValue =
      (b - a)⁻¹ • ∫ s in Ioo a b, (cumulativeMeasure a b q t - cumulativeMeasure a b q s) := by
    conv_lhs => rw [h_const, h_mean]
    rw [← smul_sub, ← integral_sub (integrableOn_const measure_Ioo_lt_top.ne)
      (hasVectorDistributionalDeriv_cumulativeMeasure a b q).1]
  rw [h_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hab).le)]
  have h_int_le : ‖∫ s in Ioo a b, (cumulativeMeasure a b q t - cumulativeMeasure a b q s)‖ ≤
      (b - a) * ‖q‖ := by
    calc ‖∫ s in Ioo a b, (cumulativeMeasure a b q t - cumulativeMeasure a b q s)‖
        ≤ ∫ s in Ioo a b, ‖cumulativeMeasure a b q t - cumulativeMeasure a b q s‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Ioo a b, ‖q‖ :=
          integral_mono ((integrableOn_const measure_Ioo_lt_top.ne).sub
            (hasVectorDistributionalDeriv_cumulativeMeasure a b q).1).norm
            (integrableOn_const measure_Ioo_lt_top.ne)
            (fun s ↦ norm_cumulativeMeasure_sub_le a b q s t)
      _ = (b - a) * ‖q‖ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
  calc (b - a)⁻¹ * ‖∫ s in Ioo a b, (cumulativeMeasure a b q t - cumulativeMeasure a b q s)‖
      ≤ (b - a)⁻¹ * ((b - a) * ‖q‖) :=
        mul_le_mul_of_nonneg_left h_int_le (inv_nonneg.mpr (sub_pos.mpr hab).le)
    _ = ‖q‖ := by rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hab).ne', one_mul]

/-- Sharp `L^∞` oscillation bound: `‖u t - u.meanValue‖ ≤ ‖u.derivMeasure‖` a.e. on `(a, b)`. -/
theorem ae_norm_sub_meanValue_le (hab : a < b) (u : VectorIntervalBV a b E) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t - u.meanValue‖ ≤ ‖u.derivMeasure‖ := by
  have h_rec := coeFn_operatorB hab u.derivMeasure u.meanValue
  rw [operatorB_derivMeasure_meanValue hab u] at h_rec
  filter_upwards [h_rec] with t ht
  rw [ht, add_sub_cancel_right]; exact norm_cumulativeMeasure_sub_meanValue_le hab u.derivMeasure t

/-- Pointwise a.e. `L^∞` bound on `operatorB hab (q, c)`. -/
theorem ae_norm_operatorB_le (hab : a < b)
    (q : VectorMeasure.boundedVariationSubmodule (Ioo a b) E) (c : E) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖operatorB hab (q, c) t‖ ≤ ‖q‖ + ‖c‖ := by
  filter_upwards [coeFn_operatorB hab q c] with t ht
  rw [ht]; exact (norm_add_le _ _).trans
    (add_le_add (norm_cumulativeMeasure_sub_meanValue_le hab q t) le_rfl)

/-- Pointwise a.e. `L^∞` Poincaré bound: `‖u t‖ ≤ ‖u.derivMeasure‖ + ‖u.meanValue‖`. -/
theorem ae_norm_le_poincare (hab : a < b) (u : VectorIntervalBV a b E) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ ‖u.derivMeasure‖ + ‖u.meanValue‖ := by
  filter_upwards [ae_norm_sub_meanValue_le hab u] with t ht
  calc ‖u t‖ = ‖(u t - u.meanValue) + u.meanValue‖ := by rw [sub_add_cancel]
    _ ≤ ‖u t - u.meanValue‖ + ‖u.meanValue‖ := norm_add_le _ _
    _ ≤ ‖u.derivMeasure‖ + ‖u.meanValue‖ := by gcongr

/-- `L¹` Poincaré–Wirtinger inequality:
`‖u.toL1 - (constBV a b u.meanValue).toL1‖ ≤ (b - a) * ‖u.derivMeasure‖`. -/
theorem toL1_sub_constBV_meanValue_norm_le (hab : a < b) (u : VectorIntervalBV a b E) :
    ‖u.toL1 - (constBV a b u.meanValue).toL1‖ ≤ (b - a) * ‖u.derivMeasure‖ := by
  rw [← toL1_sub, L1.norm_eq_integral_norm]
  have h_ae : (fun t ↦ ‖(u - constBV a b u.meanValue) t‖) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ ‖u t - u.meanValue‖ := by
    filter_upwards [coeFn_sub u (constBV a b u.meanValue),
      coeFn_constBV a b u.meanValue] with t ht1 ht2
    rw [ht1, Pi.sub_apply, ht2]
  rw [integral_congr_ae h_ae]
  calc ∫ t in Ioo a b, ‖u t - u.meanValue‖
      ≤ ∫ _t in Ioo a b, ‖u.derivMeasure‖ :=
        integral_mono_ae (u.integrableOn.sub (integrableOn_const measure_Ioo_lt_top.ne)).norm
          (integrableOn_const measure_Ioo_lt_top.ne) (ae_norm_sub_meanValue_le hab u)
    _ = (b - a) * ‖u.derivMeasure‖ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]

/-- Upper Poincaré norm equivalence bound:
`‖u‖ ≤ (b - a + 1) * (‖u.derivMeasure‖ + ‖u.meanValue‖)`. -/
theorem poincare_upper (hab : a < b) (u : VectorIntervalBV a b E) :
    ‖u‖ ≤ (b - a + 1) * (‖u.derivMeasure‖ + ‖u.meanValue‖) := by
  have h_l1 : ‖u.toL1‖ ≤ (b - a) * (‖u.derivMeasure‖ + ‖u.meanValue‖) := by
    rw [L1.norm_eq_integral_norm]
    calc ∫ t in Ioo a b, ‖u t‖
        ≤ ∫ _t in Ioo a b, (‖u.derivMeasure‖ + ‖u.meanValue‖) :=
          integral_mono_ae u.integrableOn.norm (integrableOn_const measure_Ioo_lt_top.ne)
            (ae_norm_le_poincare hab u)
      _ = (b - a) * (‖u.derivMeasure‖ + ‖u.meanValue‖) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
  rw [norm_def]; linarith [norm_nonneg u.meanValue]

omit [CompleteSpace E] in
/-- `‖u.derivMeasure‖ + ‖u.meanValue‖ ≤ max 1 (b - a)⁻¹ * ‖u‖`. -/
theorem norm_derivMeasure_add_norm_meanValue_le (hab : a < b) (u : VectorIntervalBV a b E) :
    ‖u.derivMeasure‖ + ‖u.meanValue‖ ≤ max 1 (b - a)⁻¹ * ‖u‖ := by
  have h1 : ‖u.derivMeasure‖ ≤ max 1 (b - a)⁻¹ * ‖u.derivMeasure‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
  have h2 : ‖u.meanValue‖ ≤ max 1 (b - a)⁻¹ * ‖u.toL1‖ := by
    calc ‖u.meanValue‖ ≤ |(b - a)⁻¹| * ‖u.toL1‖ := norm_meanValue_le_toL1 u
      _ = (b - a)⁻¹ * ‖u.toL1‖ := by rw [abs_of_pos (inv_pos.mpr (sub_pos.mpr hab))]
      _ ≤ max 1 (b - a)⁻¹ * ‖u.toL1‖ := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (norm_nonneg _)
  rw [norm_def]; linarith

omit [CompleteSpace E] in
/-- Lower Poincaré norm equivalence bound:
`min 1 (b - a) * (‖u.derivMeasure‖ + ‖u.meanValue‖) ≤ ‖u‖`. -/
theorem poincare_lower (hab : a < b) (u : VectorIntervalBV a b E) :
    min 1 (b - a) * (‖u.derivMeasure‖ + ‖u.meanValue‖) ≤ ‖u‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h_inv : min 1 (b - a) * max 1 (b - a)⁻¹ = 1 := by
    rcases le_or_gt (1 : ℝ) (b - a) with h | h
    · rw [min_eq_left h, max_eq_left (inv_le_one_of_one_le₀ h), one_mul]
    · rw [min_eq_right h.le, max_eq_right ((one_le_inv₀ hba).mpr h.le), mul_inv_cancel₀ hba.ne']
  calc min 1 (b - a) * (‖u.derivMeasure‖ + ‖u.meanValue‖)
      ≤ min 1 (b - a) * (max 1 (b - a)⁻¹ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_derivMeasure_add_norm_meanValue_le hab u)
          (le_min zero_le_one hba.le)
    _ = ‖u‖ := by rw [← mul_assoc, h_inv, one_mul]

private lemma memLp_two_of_bv (hab : a < b) (u : VectorIntervalBV a b E) :
    MemLp (u : ℝ → E) 2 (volume.restrict (Ioo a b)) := by
  have h_fin : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact (MemLp.of_bound u.integrableOn.aestronglyMeasurable
    (‖u.derivMeasure‖ + ‖u.meanValue‖) (ae_norm_le_poincare hab u)).mono_exponent le_top

private lemma norm_toLp_two_sq (hab : a < b) (u : VectorIntervalBV a b E) :
    ‖(memLp_two_of_bv hab u).toLp u‖ ^ 2 = ∫ t in Ioo a b, ‖u t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (((memLp_two_of_bv hab u).coeFn_toLp).mono fun t ht ↦ by
    dsimp only; rw [ht, real_inner_self_eq_norm_sq])

/-- Continuous linear embedding `toLp2 (hab : a < b) : VectorIntervalBV a b E →L[ℝ] L²((a, b); E)`.
-/
def toLp2 (hab : a < b) : VectorIntervalBV a b E →L[ℝ] Lp E 2 (volume.restrict (Ioo a b)) :=
  let L : VectorIntervalBV a b E →ₗ[ℝ] Lp E 2 (volume.restrict (Ioo a b)) :=
    { toFun := fun u ↦ (memLp_two_of_bv hab u).toLp u
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [coeFn_add u v, (memLp_two_of_bv hab (u + v)).coeFn_toLp,
          (memLp_two_of_bv hab u).coeFn_toLp, (memLp_two_of_bv hab v).coeFn_toLp,
          Lp.coeFn_add ((memLp_two_of_bv hab u).toLp u) ((memLp_two_of_bv hab v).toLp v)]
          with t h1 h2 h3 h4 h5
        rw [h2, h1, Pi.add_apply, h5, Pi.add_apply, h3, h4]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [coeFn_smul c u, (memLp_two_of_bv hab (c • u)).coeFn_toLp,
          (memLp_two_of_bv hab u).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_two_of_bv hab u).toLp u)] with t h1 h2 h3 h4
        rw [h2, h1, Pi.smul_apply, RingHom.id_apply, h4, Pi.smul_apply, h3] }
  let C : ℝ := Real.sqrt (b - a) * max 1 (b - a)⁻¹
  L.mkContinuous C fun u ↦ by
    let M : ℝ := ‖u.derivMeasure‖ + ‖u.meanValue‖
    have hM_nn : 0 ≤ M := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h_int_le : ∫ t in Ioo a b, ‖u t‖ ^ 2 ≤ (b - a) * M ^ 2 := by
      have h_pt : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ^ 2 ≤ M ^ 2 :=
        (ae_norm_le_poincare hab u).mono fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) ht 2
      calc ∫ t in Ioo a b, ‖u t‖ ^ 2
          ≤ ∫ _t in Ioo a b, M ^ 2 :=
            integral_mono_ae (memLp_two_of_bv hab u).norm.integrable_sq
              (integrableOn_const measure_Ioo_lt_top.ne) h_pt
        _ = (b - a) * M ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
    have h_sq_M : (b - a) * M ^ 2 ≤ (C * ‖u‖) ^ 2 := by
      rw [mul_pow, show C ^ 2 = (b - a) * (max 1 (b - a)⁻¹) ^ 2 by
        dsimp [C]; rw [mul_pow, Real.sq_sqrt (sub_pos.mpr hab).le], mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hM_nn (norm_derivMeasure_add_norm_meanValue_le hab u) 2)
        (sub_pos.mpr hab).le
    have h_sq : ‖L u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 :=
      (norm_toLp_two_sq hab u).trans_le (h_int_le.trans h_sq_M)
    have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (le_max_of_le_left zero_le_one)
    exact (abs_of_nonneg (norm_nonneg (L u))).symm.trans_le
      ((sq_le_sq.mp h_sq).trans_eq (abs_of_nonneg (mul_nonneg hC (norm_nonneg u))))

/-- Representative of `toLp2 hab u` agrees almost everywhere on `(a, b)` with `u`. -/
theorem coeFn_toLp2 (hab : a < b) (u : VectorIntervalBV a b E) :
    (toLp2 hab u : ℝ → E) =ᵐ[volume.restrict (Ioo a b)] u :=
  (memLp_two_of_bv hab u).coeFn_toLp

/-- `L¹`–`L^∞` interpolation bound in `L²((a, b); E)`. -/
theorem norm_toLp2_sq_le_of_ae_bound (hab : a < b) (u : VectorIntervalBV a b E) {M : ℝ}
    (hM : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ M) :
    ‖toLp2 hab u‖ ^ 2 ≤ M * ‖u.toL1‖ := by
  change ‖(memLp_two_of_bv hab u).toLp u‖ ^ 2 ≤ M * ‖u.toL1‖
  rw [norm_toLp_two_sq hab u, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine integral_mono_ae (memLp_two_of_bv hab u).norm.integrable_sq
    (u.integrableOn.norm.const_mul M) (hM.mono fun t ht ↦ ?_)
  dsimp only; rw [sq]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

end PoincareAndL2

/-! ### 7. Step indicators `jumpIndicator` and quantitative `L¹` continuity -/

section StepIndicators

variable {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Step indicator `(Ioo t₀ b).indicator (fun _ ↦ v)` has distributional derivative
`bvDirac ⟨t₀, ht₀⟩ v` on `(a, b)`. -/
theorem hasVectorDistributionalDeriv_jumpIndicator {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E) :
    HasVectorDistributionalDeriv a b ((Ioo t₀ b).indicator (fun _ ↦ v))
      (VectorMeasure.bvDirac ⟨t₀, ht₀⟩ v) := by
  refine ⟨(integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo, fun φ ↦ ?_⟩
  have h_ind_eq : (fun t ↦ ⟪(Ioo t₀ b).indicator (fun _ ↦ v) t, deriv φ t⟫_ℝ) =
      (Ioo t₀ b).indicator (fun t ↦ ⟪v, deriv φ t⟫_ℝ) := by
    ext t; by_cases ht : t ∈ Ioo t₀ b <;> simp [ht]
  have hd_cont : Continuous (deriv (φ : ℝ → E)) := φ.contDiff.continuous_deriv (by simp)
  have hd_int : IntegrableOn (deriv (φ : ℝ → E)) (Ioo t₀ b) volume :=
    (hd_cont.integrable_of_hasCompactSupport φ.hasCompactSupport.deriv).integrableOn
  have h_inter : Ioo a b ∩ Ioo t₀ b = Ioo t₀ b :=
    inter_eq_right.mpr (Ioo_subset_Ioo ht₀.1.le le_rfl)
  have hφb : φ b = 0 := φ.zero_on_compl (by simp)
  rw [h_ind_eq, setIntegral_indicator measurableSet_Ioo, h_inter, integral_inner hd_int v,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht₀.2.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (φ.contDiff.differentiable (by simp) t).hasDerivAt)
      (hd_cont.intervalIntegrable t₀ b),
    hφb, zero_sub, inner_neg_right, real_inner_comm]
  simp [VectorMeasure.toC0Dual_bvDirac_apply]

/-- Step indicator `t ↦ (Ioo t₀ b).indicator (fun _ ↦ v) t` in `VectorIntervalBV a b E`. -/
def jumpIndicator (_hab : a < b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E) :
    VectorIntervalBV a b E :=
  ofFunction ((Ioo t₀ b).indicator (fun _ ↦ v))
    (hasVectorDistributionalDeriv_jumpIndicator ht₀ v)

theorem coeFn_jumpIndicator (hab : a < b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E) :
    (jumpIndicator hab ht₀ v : ℝ → E) =ᵐ[volume.restrict (Ioo a b)]
      (Ioo t₀ b).indicator (fun _ ↦ v) :=
  coeFn_ofFunction _ _

@[simp] theorem derivMeasure_jumpIndicator (hab : a < b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E) :
    (jumpIndicator hab ht₀ v).derivMeasure = VectorMeasure.bvDirac ⟨t₀, ht₀⟩ v :=
  derivMeasure_ofFunction _ _

@[simp] theorem meanValue_jumpIndicator (hab : a < b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E) :
    (jumpIndicator hab ht₀ v).meanValue = ((b - t₀) / (b - a)) • v := by
  have h_inter : Ioo a b ∩ Ioo t₀ b = Ioo t₀ b :=
    inter_eq_right.mpr (Ioo_subset_Ioo ht₀.1.le le_rfl)
  rw [meanValue_def, integral_congr_ae (coeFn_jumpIndicator hab ht₀ v),
    setIntegral_indicator measurableSet_Ioo, h_inter, setIntegral_const,
    Real.volume_real_Ioo_of_le ht₀.2.le, smul_smul, div_eq_inv_mul]

/-- `operatorB hab (bvDirac ⟨t₀, ht₀⟩ v, 0) =`
`jumpIndicator hab ht₀ v - constBV a b (((b - t₀) / (b - a)) • v)`. -/
theorem operatorB_bvDirac_zero (hab : a < b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (v : E) :
    operatorB hab (VectorMeasure.bvDirac ⟨t₀, ht₀⟩ v, 0) =
      jumpIndicator hab ht₀ v - constBV a b (((b - t₀) / (b - a)) • v) := by
  apply (bvEquivMeasureProd hab).injective
  refine Prod.ext ?_ ?_
  · rw [bvEquivMeasureProd_apply, bvEquivMeasureProd_apply, derivMeasure_operatorB,
      derivMeasure_sub, derivMeasure_jumpIndicator, derivMeasure_constBV, sub_zero]
  · rw [bvEquivMeasureProd_apply, bvEquivMeasureProd_apply, meanValue_operatorB,
      meanValue_sub, meanValue_jumpIndicator, meanValue_constBV hab, sub_self]

@[simp] theorem jumpIndicator_zero (hab : a < b) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) :
    jumpIndicator hab ht₀ (0 : E) = 0 := by
  refine ext ?_
  filter_upwards [coeFn_jumpIndicator hab ht₀ (0 : E), coeFn_zero (a := a) (b := b) (E := E)]
    with t h1 h2
  rw [h1, h2]; simp

/-- Quantitative `L¹` Lipschitz bound for step indicators in jump location and jump amplitude:
`‖(jumpIndicator hab ht₁ v₁).toL1 - (jumpIndicator hab ht₂ v₂).toL1‖ ≤`
`|t₁ - t₂| * ‖v₁‖ + (b - a) * ‖v₁ - v₂‖`. -/
theorem toL1_norm_jumpIndicator_sub (hab : a < b) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo a b)
    (ht₂ : t₂ ∈ Ioo a b) (v₁ v₂ : E) :
    ‖(jumpIndicator hab ht₁ v₁).toL1 - (jumpIndicator hab ht₂ v₂).toL1‖ ≤
      |t₁ - t₂| * ‖v₁‖ + (b - a) * ‖v₁ - v₂‖ := by
  rw [← toL1_sub, L1.norm_eq_integral_norm]
  have h_ae : (fun t ↦ ‖(jumpIndicator hab ht₁ v₁ - jumpIndicator hab ht₂ v₂) t‖)
      =ᵐ[volume.restrict (Ioo a b)] fun t ↦
        ‖(Ioo t₁ b).indicator (fun _ ↦ v₁) t - (Ioo t₂ b).indicator (fun _ ↦ v₂) t‖ := by
    filter_upwards [coeFn_sub (jumpIndicator hab ht₁ v₁) (jumpIndicator hab ht₂ v₂),
      coeFn_jumpIndicator hab ht₁ v₁, coeFn_jumpIndicator hab ht₂ v₂] with t hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]
  rw [integral_congr_ae h_ae]
  let f₁ : ℝ → E :=
    fun t ↦ (Ioo t₁ b).indicator (fun _ ↦ v₁) t - (Ioo t₂ b).indicator (fun _ ↦ v₁) t
  let f₂ : ℝ → E := (Ioo t₂ b).indicator (fun _ ↦ v₁ - v₂)
  have hf₁_int : IntegrableOn (fun t ↦ ‖f₁ t‖) (Ioo a b) volume :=
    (((integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo).sub
      ((integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo)).norm
  have hf₂_int : IntegrableOn (fun t ↦ ‖f₂ t‖) (Ioo a b) volume :=
    ((integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo).norm
  have h_tri : ∀ t : ℝ,
      ‖(Ioo t₁ b).indicator (fun _ ↦ v₁) t - (Ioo t₂ b).indicator (fun _ ↦ v₂) t‖ ≤
        ‖f₁ t‖ + ‖f₂ t‖ := fun t ↦ by
    have h_eq : (Ioo t₁ b).indicator (fun _ ↦ v₁) t - (Ioo t₂ b).indicator (fun _ ↦ v₂) t =
        f₁ t + f₂ t := by
      dsimp only [f₁, f₂]; by_cases h2 : t ∈ Ioo t₂ b <;> simp [h2, sub_add_sub_cancel]
    rw [h_eq]; exact norm_add_le _ _
  have h_step1 : ∫ t in Ioo a b, ‖f₁ t‖ ≤ |t₁ - t₂| * ‖v₁‖ := by
    have h_supp : ∀ t : ℝ, ‖f₁ t‖ ≤ (Ioc (min t₁ t₂) (max t₁ t₂)).indicator (fun _ ↦ ‖v₁‖) t :=
        fun t ↦ by
      dsimp only [f₁]
      by_cases h1 : t ∈ Ioo t₁ b <;> by_cases h2 : t ∈ Ioo t₂ b
      · simp [h1, h2, indicator_nonneg]
      · have hm : t ∈ Ioc (min t₁ t₂) (max t₁ t₂) :=
          ⟨lt_of_le_of_lt (min_le_left _ _) h1.1,
            (not_lt.mp fun hlt ↦ h2 ⟨hlt, h1.2⟩).trans (le_max_right _ _)⟩
        simp [h1, h2, hm]
      · have hm : t ∈ Ioc (min t₁ t₂) (max t₁ t₂) :=
          ⟨lt_of_le_of_lt (min_le_right _ _) h2.1,
            (not_lt.mp fun hlt ↦ h1 ⟨hlt, h2.2⟩).trans (le_max_left _ _)⟩
        simp [h1, h2, hm]
      · simp [h1, h2, indicator_nonneg]
    have h_ioc_lt : volume (Ioc (min t₁ t₂) (max t₁ t₂)) ≠ ⊤ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    calc ∫ t in Ioo a b, ‖f₁ t‖
        ≤ ∫ t in Ioo a b, (Ioc (min t₁ t₂) (max t₁ t₂)).indicator (fun _ ↦ ‖v₁‖) t :=
          integral_mono hf₁_int ((integrableOn_const measure_Ioo_lt_top.ne).indicator
            measurableSet_Ioc) h_supp
      _ ≤ ∫ t, (Ioc (min t₁ t₂) (max t₁ t₂)).indicator (fun _ ↦ ‖v₁‖) t :=
          setIntegral_le_integral ((integrableOn_const h_ioc_lt).integrable_indicator
            measurableSet_Ioc) (ae_of_all _ fun t ↦ indicator_nonneg (fun _ _ ↦ norm_nonneg v₁) t)
      _ = |t₁ - t₂| * ‖v₁‖ := by
          rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioc_of_le min_le_max, max_sub_min_eq_abs, abs_sub_comm]
  have h_step2 : ∫ t in Ioo a b, ‖f₂ t‖ ≤ (b - a) * ‖v₁ - v₂‖ := by
    calc ∫ t in Ioo a b, ‖f₂ t‖
        ≤ ∫ _t in Ioo a b, ‖v₁ - v₂‖ :=
          integral_mono hf₂_int (integrableOn_const measure_Ioo_lt_top.ne) fun t ↦ by
            dsimp only [f₂]; by_cases ht : t ∈ Ioo t₂ b <;> simp [ht, norm_nonneg]
      _ = (b - a) * ‖v₁ - v₂‖ := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
  calc ∫ t in Ioo a b, ‖(Ioo t₁ b).indicator (fun _ ↦ v₁) t -
        (Ioo t₂ b).indicator (fun _ ↦ v₂) t‖
      ≤ ∫ t in Ioo a b, (‖f₁ t‖ + ‖f₂ t‖) :=
        integral_mono (((integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo).sub
          ((integrableOn_const measure_Ioo_lt_top.ne).indicator measurableSet_Ioo)).norm
          (hf₁_int.add hf₂_int) h_tri
    _ = (∫ t in Ioo a b, ‖f₁ t‖) + ∫ t in Ioo a b, ‖f₂ t‖ := integral_add hf₁_int hf₂_int
    _ ≤ |t₁ - t₂| * ‖v₁‖ + (b - a) * ‖v₁ - v₂‖ := add_le_add h_step1 h_step2

end StepIndicators

end VectorIntervalBV

end MeasureTheory
