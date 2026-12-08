module

public import PaperLib.Analysis.OperatorIdeal.GelfandBernstein.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.LpEquiv
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# $L_2$-Embedded Function Spaces and Worst-Case Approximation Widths

`MeasureTheory.FunctionSpaceL2` models normed spaces `F` of `𝕜`-valued functions (`RCLike 𝕜`) on
`(D, μ)` with continuous point evaluations and a continuous canonical `𝕜`-linear map into
`Lp 𝕜 2 μ`, together with the four worst-case unit-ball widths in `Lp 𝕜 2 μ`: linear sampling width
$e_n$ (`linearSamplingWidth`), sampling width $g_n$ (`samplingWidth`), linear width $a_n$
(`linearWidth`), and Gelfand width $c_n$ (`gelfandWidth`), defined via `ℝ≥0∞` widths so unbounded
nonlinear recovery maps evaluate to `⊤` rather than junk-clamping to `0`.

## Main declarations

* `MeasureTheory.FunctionSpaceL2`, `MeasureTheory.FunctionSpaceL2.pointEvalCLM`,
  `MeasureTheory.FunctionSpaceL2.coeFn_toLpCLM_ae`, `MeasureTheory.FunctionSpaceL2.ext`:
  $L_2(\mu)$-embedded function spaces with continuous point evaluations.
* `MeasureTheory.instFunctionSpaceL2ContinuousMap`,
  `MeasureTheory.instFunctionSpaceL2EuclideanSpace`, `MeasureTheory.instFunctionSpaceL2LpTwoNat`,
  `MeasureTheory.lpTwoCountLI`, `MeasureTheory.euclideanSpaceLpTwoCountLI`: concrete instances and
  counting-measure isometries.
* `MeasureTheory.eLinearSamplingWidth`, `MeasureTheory.linearSamplingWidth`,
  `MeasureTheory.eSamplingWidth`, `MeasureTheory.samplingWidth`, `MeasureTheory.eLinearWidth`,
  `MeasureTheory.linearWidth`, `MeasureTheory.eGelfandWidth`, `MeasureTheory.gelfandWidth`:
  extended and real widths, finiteness, bounds, characterizations, and antitonicity.
* `MeasureTheory.linearWidth_eq_singularValue`, `MeasureTheory.eLinearWidth_eq_iInf_linearMap`,
  `MeasureTheory.gelfandNumber_le_gelfandWidth`,
  `MeasureTheory.samplingWidth_le_linearSamplingWidth`,
  `MeasureTheory.gelfandWidth_le_samplingWidth`, `MeasureTheory.gelfandWidth_le_linearWidth`,
  `MeasureTheory.linearWidth_le_linearSamplingWidth`: operator-number bridges and width hierarchy.
* `MeasureTheory.linearWidth_euclideanSpace`, `MeasureTheory.gelfandWidth_euclideanSpace`,
  `MeasureTheory.samplingWidth_euclideanSpace`, `MeasureTheory.linearSamplingWidth_euclideanSpace`,
  `MeasureTheory.linearWidth_lpTwoNat`, `MeasureTheory.gelfandWidth_lpTwoNat`,
  `MeasureTheory.samplingWidth_lpTwoNat`, `MeasureTheory.linearSamplingWidth_lpTwoNat`: exact width
  evaluations on `EuclideanSpace 𝕜 (Fin d)` and `lp (fun _ : ℕ ↦ 𝕜) 2`.
-/

public section

open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

/-! ### 1. $L_2$-Embedded Function Spaces and Concrete Instances -/

/-- Typeclass modeling a `𝕜`-normed space `F` of `𝕜`-valued functions on `(D, μ)` with continuous
point evaluations (`coeCLM : F →L[𝕜] (D → 𝕜)`) and a continuous canonical `𝕜`-linear map
`toLpCLM : F →L[𝕜] Lp 𝕜 2 μ`. -/
class FunctionSpaceL2 (𝕜 : Type*) (F : Type*) (D : Type*) [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] (μ : Measure D) where
  /-- Continuous `𝕜`-linear injection sending each element of `F` to its underlying function
  `D → 𝕜` (continuity for the product topology on `D → 𝕜` is equivalent to continuity of every
  point evaluation). -/
  coeCLM : F →L[𝕜] (D → 𝕜)
  /-- Distinct elements of `F` define distinct functions on `D`. -/
  coeCLM_injective : Function.Injective coeCLM
  /-- Every function in `F` is square-integrable with respect to `μ`. -/
  memLp : ∀ f : F, MemLp (coeCLM f) 2 μ
  /-- Continuous `𝕜`-linear canonical map `F →L[𝕜] Lp 𝕜 2 μ` sending `f` to its `L_2(μ)` class. -/
  toLpCLM : F →L[𝕜] Lp 𝕜 2 μ
  /-- Compatibility: `toLpCLM f` is the `Lp 𝕜 2 μ` equivalence class of `coeCLM f`. -/
  toLpCLM_eq : ∀ f : F, toLpCLM f = (memLp f).toLp (coeCLM f)

namespace FunctionSpaceL2

/-- Continuous `𝕜`-linear point evaluation functional `f ↦ coeCLM f x` at `x : D`. -/
noncomputable def pointEvalCLM (𝕜 : Type*) (F : Type*) {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] (μ : Measure D)
    [FunctionSpaceL2 𝕜 F D μ] (x : D) : F →L[𝕜] 𝕜 :=
  ContinuousLinearMap.proj x ∘L FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)

section Helpers
variable {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D]

theorem pointEvalCLM_def (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] (x : D) :
    pointEvalCLM 𝕜 F μ x =
      ContinuousLinearMap.proj x ∘L FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) :=
  (rfl)

@[simp, grind =] theorem pointEvalCLM_apply (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] (x : D)
    (f : F) :
    pointEvalCLM 𝕜 F μ x f = FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x := (rfl)

/-- The `Lp 𝕜 2 μ` representative of `toLpCLM f` agrees `μ`-almost everywhere with `coeCLM f`. -/
theorem coeFn_toLpCLM_ae (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] (f : F) :
    (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f : D → 𝕜) =ᵐ[μ]
      FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f := by
  rw [FunctionSpaceL2.toLpCLM_eq]; exact (FunctionSpaceL2.memLp (μ := μ) f).coeFn_toLp

/-- Function extensionality in `F`: two elements agreeing pointwise on `D` are equal. -/
theorem ext (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] {f g : F}
    (h : ∀ x : D, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f x =
      FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) g x) : f = g :=
  FunctionSpaceL2.coeCLM_injective (μ := μ) (funext h)

/-- When `D` is empty, any `FunctionSpaceL2 𝕜 F D μ` is a subsingleton. -/
theorem subsingleton_of_isEmpty (μ : Measure D) [FunctionSpaceL2 𝕜 F D μ] [IsEmpty D] :
    Subsingleton F :=
  (FunctionSpaceL2.coeCLM_injective (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)).subsingleton
end Helpers
end FunctionSpaceL2

section ConcreteInstances

private lemma continuousMap_norm_toLp_le {𝕜 : Type*} {D : Type*} [RCLike 𝕜]
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] [CompactSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] (f : C(D, 𝕜)) (hf : MemLp (f : D → 𝕜) 2 μ) :
    ‖hf.toLp (f : D → 𝕜)‖ ≤ (μ Set.univ).toReal ^ (2 : ℝ≥0∞).toReal⁻¹ * ‖f‖ := by
  rw [Lp.norm_toLp]
  have hle := eLpNorm_le_of_ae_bound (μ := μ) (p := 2) f.continuous.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)
  have htop : μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal ‖f‖ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ _))
      ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono htop hle).trans_eq <| by
    rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg f)]

/-- Continuous functions `C(D, 𝕜)` on a compact space `D` with open sets measurable and a finite
measure `μ` form an $L_2(\mu)$-embedded function space with continuous point evaluations. -/
@[no_expose] noncomputable instance instFunctionSpaceL2ContinuousMap {𝕜 : Type*} {D : Type*}
    [RCLike 𝕜] [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] [CompactSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] : FunctionSpaceL2 𝕜 C(D, 𝕜) D μ :=
  let hmem : ∀ f : C(D, 𝕜), MemLp (f : D → 𝕜) 2 μ := fun f ↦
    MemLp.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
      (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm f x)
  { coeCLM := ContinuousLinearMap.pi fun x : D ↦ ContinuousMap.evalCLM 𝕜 x
    coeCLM_injective := DFunLike.coe_injective
    memLp := hmem
    toLpCLM := LinearMap.mkContinuous
      { toFun := fun f ↦ (hmem f).toLp f
        map_add' := fun f g ↦ MemLp.toLp_add (hmem f) (hmem g)
        map_smul' := fun c f ↦ MemLp.toLp_const_smul c (hmem f) }
      ((μ Set.univ).toReal ^ (2 : ℝ≥0∞).toReal⁻¹) fun f ↦ continuousMap_norm_toLp_le μ f (hmem f)
    toLpCLM_eq := fun _ ↦ rfl }

@[simp, grind =] theorem coeCLM_continuousMap_apply {𝕜 : Type*} {D : Type*} [RCLike 𝕜]
    [TopologicalSpace D] [MeasurableSpace D] [OpensMeasurableSpace D] [CompactSpace D]
    (μ : Measure D) [IsFiniteMeasure μ] (f : C(D, 𝕜)) (x : D) :
    FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := C(D, 𝕜)) (D := D) (μ := μ) f x = f x := (rfl)

section CountingMeasureAux
variable {𝕜 : Type*} {α : Type*} [RCLike 𝕜] [Countable α]
  [MeasurableSpace α] [MeasurableSingletonClass α]
private lemma eLpNorm_two_count_eq (f : α → 𝕜) :
    eLpNorm f 2 (Measure.count : Measure α) = (∑' i : α, ‖f i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (measurable_of_countable f).aestronglyMeasurable, ENNReal.toReal_ofNat, lintegral_count]

private lemma eLpNorm_two_count_of_summable {f : α → 𝕜}
    (hsum : Summable fun i : α ↦ ‖f i‖ ^ (2 : ℝ)) :
    eLpNorm f 2 (Measure.count : Measure α) =
      ENNReal.ofReal ((∑' i : α, ‖f i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
  rw [eLpNorm_two_count_eq]
  have h1 : (∑' i : α, ‖f i‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∑' i : α, ‖f i‖ ^ (2 : ℝ)) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    congr 1 with i; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
  rw [h1, ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]

private lemma memLp_two_count_of_memlp {f : α → 𝕜} (hf : Memℓp f 2) :
    MemLp f 2 (Measure.count : Measure α) := by
  have hsum : Summable fun i : α ↦ ‖f i‖ ^ (2 : ℝ) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp hf
  rw [memLp_iff, eLpNorm_two_count_of_summable hsum]; exact ENNReal.ofReal_lt_top

private lemma norm_toLp_two_count (f : lp (fun _ ↦ 𝕜 : α → Type _) 2) :
    ‖(memLp_two_count_of_memlp f.2).toLp (f : α → 𝕜)‖ = ‖f‖ := by
  have hsum : Summable fun i : α ↦ ‖(f : α → 𝕜) i‖ ^ (2 : ℝ) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp f.2
  have h1 : ‖(memLp_two_count_of_memlp f.2).toLp (f : α → 𝕜)‖ =
      (∑' i : α, ‖(f : α → 𝕜) i‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Lp.norm_toLp, eLpNorm_two_count_of_summable hsum,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)]
  have h2 := lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  rw [ENNReal.toReal_ofNat] at h2; exact h1.trans h2.symm

private lemma memlp_two_of_lp_count (g : Lp 𝕜 2 (Measure.count : Measure α)) :
    Memℓp (g : α → 𝕜) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
  have hlt : eLpNorm (g : α → 𝕜) 2 (Measure.count : Measure α) < ⊤ := Lp.eLpNorm_lt_top g
  rw [eLpNorm_two_count_eq] at hlt
  have htsum_lt : (∑' i : α, ‖(g : α → 𝕜) i‖ₑ ^ (2 : ℝ)) < ⊤ := by
    by_contra! htop
    exact lt_irrefl ⊤ (by rwa [top_unique htop, ENNReal.top_rpow_of_pos (by positivity)] at hlt)
  have hnn : Summable fun i : α ↦ (‖(g : α → 𝕜) i‖₊ ^ (2 : ℝ) : ℝ≥0) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]; convert htsum_lt.ne with i
    rw [ENNReal.coe_rpow_of_nonneg _ zero_le_two, eNorm_eq_nnNorm]
  simpa [NNReal.coe_rpow] using NNReal.summable_coe.mpr hnn
end CountingMeasureAux

/-- Canonical linear isometric equivalence between `lp (fun _ : α ↦ 𝕜) 2` and
`Lp 𝕜 2 (Measure.count : Measure α)` on any countable measurable space with measurable
singletons. -/
noncomputable def lpTwoCountLI (𝕜 : Type*) (α : Type*) [RCLike 𝕜] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    lp (fun _ ↦ 𝕜 : α → Type _) 2 ≃ₗᵢ[𝕜] Lp 𝕜 2 (Measure.count : Measure α) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun f ↦ (memLp_two_count_of_memlp f.2).toLp (f : α → 𝕜)
      map_add' := fun f g ↦ MemLp.toLp_add (memLp_two_count_of_memlp f.2)
        (memLp_two_count_of_memlp g.2)
      map_smul' := fun c f ↦ MemLp.toLp_const_smul c (memLp_two_count_of_memlp f.2)
      norm_map' := norm_toLp_two_count }
    fun g ↦ ⟨⟨(g : α → 𝕜), memlp_two_of_lp_count g⟩, by
      rw [Lp.ext_iff]; exact (memLp_two_count_of_memlp (memlp_two_of_lp_count g)).coeFn_toLp⟩

@[simp, grind =] theorem coeFn_lpTwoCountLI {𝕜 : Type*} {α : Type*} [RCLike 𝕜] [Countable α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : lp (fun _ ↦ 𝕜 : α → Type _) 2) :
    (lpTwoCountLI 𝕜 α f : α → 𝕜) = (f : α → 𝕜) :=
  funext fun i ↦ Measure.ae_count_iff.mp (memLp_two_count_of_memlp f.2).coeFn_toLp i

/-- Canonical linear isometric equivalence between `EuclideanSpace 𝕜 (Fin d)` and
`Lp 𝕜 2 (Measure.count : Measure (Fin d))`. -/
noncomputable def euclideanSpaceLpTwoCountLI (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    EuclideanSpace 𝕜 (Fin d) ≃ₗᵢ[𝕜] Lp 𝕜 2 (Measure.count : Measure (Fin d)) :=
  (lpPiLpₗᵢ (fun _ ↦ 𝕜 : Fin d → Type _) 𝕜 (p := 2)).symm.trans (lpTwoCountLI 𝕜 (Fin d))

theorem euclideanSpaceLpTwoCountLI_def (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    euclideanSpaceLpTwoCountLI 𝕜 d =
      (lpPiLpₗᵢ (fun _ ↦ 𝕜 : Fin d → Type _) 𝕜 (p := 2)).symm.trans (lpTwoCountLI 𝕜 (Fin d)) :=
  (rfl)

@[simp, grind =] theorem coeFn_euclideanSpaceLpTwoCountLI {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (f : EuclideanSpace 𝕜 (Fin d)) :
    (euclideanSpaceLpTwoCountLI 𝕜 d f : Fin d → 𝕜) = f.ofLp := by
  simp [euclideanSpaceLpTwoCountLI_def, coe_lpPiLpₗᵢ_symm]

/-- Finite-dimensional Euclidean space `EuclideanSpace 𝕜 (Fin d)` is an $L_2$-embedded function
space on `(Fin d, Measure.count)`. -/
@[no_expose] noncomputable instance instFunctionSpaceL2EuclideanSpace {𝕜 : Type*} [RCLike 𝕜]
    (d : ℕ) :
    FunctionSpaceL2 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) (Measure.count : Measure (Fin d)) where
  coeCLM := ContinuousLinearMap.pi fun i : Fin d ↦ PiLp.proj (p := 2) (β := fun _ ↦ 𝕜) i
  coeCLM_injective _ _ h := PiLp.ext fun i ↦ congr_fun h i
  memLp f := memLp_two_count_of_memlp ((lpPiLpₗᵢ (fun _ ↦ 𝕜 : Fin d → Type _) 𝕜 (p := 2)).symm f).2
  toLpCLM := (euclideanSpaceLpTwoCountLI 𝕜 d).toLinearIsometry.toContinuousLinearMap
  toLpCLM_eq _ := rfl

@[simp, grind =] theorem coeCLM_euclideanSpace_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (f : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) :
    FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := EuclideanSpace 𝕜 (Fin d)) (D := Fin d)
      (μ := Measure.count) f i = f.ofLp i := (rfl)

theorem toLpCLM_euclideanSpace {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) :
    FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := EuclideanSpace 𝕜 (Fin d)) (D := Fin d)
      (μ := Measure.count) =
      (euclideanSpaceLpTwoCountLI 𝕜 d).toLinearIsometry.toContinuousLinearMap := (rfl)

/-- Sequence space `lp (fun _ : ℕ ↦ 𝕜) 2` is an $L_2$-embedded function space on
`(ℕ, Measure.count)`. -/
@[no_expose] noncomputable instance instFunctionSpaceL2LpTwoNat {𝕜 : Type*} [RCLike 𝕜] :
    FunctionSpaceL2 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ (Measure.count : Measure ℕ) where
  coeCLM := ContinuousLinearMap.pi fun i : ℕ ↦ LinearMap.mkContinuous
    { toFun := fun f ↦ f i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun f ↦ by
      change ‖(f : ℕ → 𝕜) i‖ ≤ 1 * ‖f‖; rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero f i
  coeCLM_injective _ _ h := lp.ext (funext fun i ↦ congr_fun h i)
  memLp f := memLp_two_count_of_memlp f.2
  toLpCLM := (lpTwoCountLI 𝕜 ℕ).toLinearIsometry.toContinuousLinearMap
  toLpCLM_eq _ := rfl

@[simp, grind =] theorem coeCLM_lpTwoNat_apply {𝕜 : Type*} [RCLike 𝕜]
    (f : lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) (i : ℕ) :
    FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) (D := ℕ)
      (μ := Measure.count) f i = f i := (rfl)

theorem toLpCLM_lpTwoNat {𝕜 : Type*} [RCLike 𝕜] :
    FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) (D := ℕ)
      (μ := Measure.count) =
      (lpTwoCountLI 𝕜 ℕ).toLinearIsometry.toContinuousLinearMap := (rfl)
end ConcreteInstances

/-! ### 2. Extended and Real Worst-Case Approximation Widths -/

section WidthDefinitions
variable (𝕜 : Type*) (F : Type*) (D : Type*) [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] (μ : Measure D)
  [FunctionSpaceL2 𝕜 F D μ]

/-- Extended $n$-th linear sampling width $e_n(B_F)_{L_2(\mu)} \in [0, \infty]$ of $B_F$. -/
noncomputable def eLinearSamplingWidth (n : ℕ) : ℝ≥0∞ :=
  ⨅ (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ), sSup ((fun f : F ↦
    ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
      ∑ i, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i) • φ i‖ₑ) ''
    Metric.closedBall (0 : F) 1)

theorem eLinearSamplingWidth_def (n : ℕ) :
    eLinearSamplingWidth 𝕜 F D μ n = ⨅ (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ), sSup ((fun f : F ↦
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
        ∑ i, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i) • φ i‖ₑ) ''
      Metric.closedBall (0 : F) 1) := (rfl)

/-- Real-valued $n$-th linear sampling width $e_n(B_F)_{L_2(\mu)}$ of the unit ball of `F`. -/
noncomputable def linearSamplingWidth (n : ℕ) : ℝ := (eLinearSamplingWidth 𝕜 F D μ n).toReal

theorem linearSamplingWidth_def (n : ℕ) :
    linearSamplingWidth 𝕜 F D μ n = (eLinearSamplingWidth 𝕜 F D μ n).toReal := (rfl)

/-- Extended $n$-th (nonlinear) sampling width $g_n(B_F)_{L_2(\mu)} \in [0, \infty]$ of $B_F$. -/
noncomputable def eSamplingWidth (n : ℕ) : ℝ≥0∞ :=
  ⨅ (x : Fin n → D) (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ), sSup ((fun f : F ↦
    ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
      φ (fun i ↦ FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i))‖ₑ) ''
    Metric.closedBall (0 : F) 1)

theorem eSamplingWidth_def (n : ℕ) :
    eSamplingWidth 𝕜 F D μ n =
      ⨅ (x : Fin n → D) (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ), sSup ((fun f : F ↦
        ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          φ (fun i ↦ FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i))‖ₑ) ''
        Metric.closedBall (0 : F) 1) := (rfl)

/-- Real-valued $n$-th (nonlinear) sampling width $g_n(B_F)_{L_2(\mu)}$ of the unit ball of `F`. -/
noncomputable def samplingWidth (n : ℕ) : ℝ := (eSamplingWidth 𝕜 F D μ n).toReal

theorem samplingWidth_def (n : ℕ) :
    samplingWidth 𝕜 F D μ n = (eSamplingWidth 𝕜 F D μ n).toReal := (rfl)

/-- Extended $n$-th linear width $a_n(B_F)_{L_2(\mu)} \in [0, \infty]$ of $B_F$. -/
noncomputable def eLinearWidth (n : ℕ) : ℝ≥0∞ :=
  ⨅ T : {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ // T.rank ≤ n}, sSup ((fun f : F ↦
    ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
      T.1 (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f)‖ₑ) ''
    Metric.closedBall (0 : F) 1)

theorem eLinearWidth_def (n : ℕ) :
    eLinearWidth 𝕜 F D μ n =
      ⨅ T : {T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ // T.rank ≤ n}, sSup ((fun f : F ↦
        ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
          T.1 (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f)‖ₑ) ''
        Metric.closedBall (0 : F) 1) := (rfl)

/-- Real-valued $n$-th linear width $a_n(B_F)_{L_2(\mu)}$ of the unit ball of `F`. -/
noncomputable def linearWidth (n : ℕ) : ℝ := (eLinearWidth 𝕜 F D μ n).toReal

theorem linearWidth_def (n : ℕ) :
    linearWidth 𝕜 F D μ n = (eLinearWidth 𝕜 F D μ n).toReal := (rfl)

/-- Extended $n$-th Gelfand width $c_n(B_F)_{L_2(\mu)} \in [0, \infty]$ of $B_F$. -/
noncomputable def eGelfandWidth (n : ℕ) : ℝ≥0∞ :=
  ⨅ (N : Fin n → StrongDual 𝕜 F) (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ), sSup ((fun f : F ↦
    ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f - φ (fun i ↦ N i f)‖ₑ) ''
    Metric.closedBall (0 : F) 1)

theorem eGelfandWidth_def (n : ℕ) :
    eGelfandWidth 𝕜 F D μ n =
      ⨅ (N : Fin n → StrongDual 𝕜 F) (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ), sSup ((fun f : F ↦
        ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f - φ (fun i ↦ N i f)‖ₑ) ''
        Metric.closedBall (0 : F) 1) := (rfl)

/-- Real-valued $n$-th Gelfand width $c_n(B_F)_{L_2(\mu)}$ of the unit ball of `F`. -/
noncomputable def gelfandWidth (n : ℕ) : ℝ := (eGelfandWidth 𝕜 F D μ n).toReal

theorem gelfandWidth_def (n : ℕ) :
    gelfandWidth 𝕜 F D μ n = (eGelfandWidth 𝕜 F D μ n).toReal := (rfl)
end WidthDefinitions

/-! ### 3. Finiteness, Characterizations, and Antitonicity -/

section WidthCalculus
variable {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
  [FunctionSpaceL2 𝕜 F D μ]

private lemma inv_norm_smul_norm_le_one {f : F} (hpos : 0 < ‖f‖) :
    ‖((‖f‖⁻¹ : ℝ) : 𝕜) • f‖ ≤ 1 ∧ ((‖f‖ : ℝ) : 𝕜) • (((‖f‖⁻¹ : ℝ) : 𝕜) • f) = f := by
  refine ⟨?_, by rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne',
    RCLike.ofReal_one, one_smul]⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma sSup_enorm_closedBall_eq_enorm {G : Type*} [SeminormedAddCommGroup G]
    [NormedSpace 𝕜 G] (A : F →L[𝕜] G) :
    sSup ((fun f : F ↦ ‖A f‖ₑ) '' Metric.closedBall (0 : F) 1) = ‖A‖ₑ := by
  refine le_antisymm (sSup_le (Set.forall_mem_image.mpr fun f hf ↦ ?_)) ?_
  · have hf1 : ‖f‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (mem_closedBall_zero_iff.mp hf)
    exact (A.le_opENorm f).trans (mul_le_of_le_one_right' hf1)
  · rcases eq_or_ne (sSup ((fun f : F ↦ ‖A f‖ₑ) '' Metric.closedBall (0 : F) 1)) ⊤ with htop | hfin
    · simp [htop]
    · set c : ℝ≥0 := (sSup ((fun f : F ↦ ‖A f‖ₑ) '' Metric.closedBall (0 : F) 1)).toNNReal
      have hc : (c : ℝ≥0∞) = sSup ((fun f : F ↦ ‖A f‖ₑ) '' Metric.closedBall (0 : F) 1) :=
        ENNReal.coe_toNNReal hfin
      rw [← hc, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
      refine A.opNorm_le_bound c.2 fun f ↦ ?_
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
        obtain ⟨hg_norm, hfg⟩ := inv_norm_smul_norm_le_one (𝕜 := 𝕜) hpos
        set g : F := ((‖f‖⁻¹ : ℝ) : 𝕜) • f
        have hg_le : ‖A g‖ₑ ≤ (c : ℝ≥0∞) :=
          hc ▸ le_sSup (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hg_norm))
        have hg_real : ‖A g‖ ≤ c := by
          rwa [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at hg_le
        have hAf : A f = ((‖f‖ : ℝ) : 𝕜) • A g := by rw [← map_smul, hfg]
        rw [hAf, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm]
        exact mul_le_mul_of_nonneg_right hg_real hpos.le

private lemma sSup_toLpCLM_closedBall_le :
    sSup ((fun f : F ↦ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f‖ₑ) ''
      Metric.closedBall (0 : F) 1) ≤
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ :=
  (sSup_enorm_closedBall_eq_enorm
    (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ))).le

private lemma sSup_closedBall_le_ofReal {R : F → Lp 𝕜 2 μ} {c : ℝ}
    (h : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f - R f‖ ≤ c) :
    sSup ((fun f : F ↦ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f - R f‖ₑ) ''
      Metric.closedBall (0 : F) 1) ≤ ENNReal.ofReal c :=
  sSup_le <| Set.forall_mem_image.mpr fun f hf ↦ by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h f (mem_closedBall_zero_iff.mp hf))

theorem eLinearWidth_le_enorm (n : ℕ) :
    eLinearWidth 𝕜 F D μ n ≤ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ := by
  rw [eLinearWidth_def]; exact iInf_le_of_le ⟨0, by simp⟩
    (by simp only [zero_apply, sub_zero]; exact sSup_toLpCLM_closedBall_le)

/-- Every extended linear width is finite (`≠ ⊤`). -/
theorem eLinearWidth_ne_top (n : ℕ) : eLinearWidth 𝕜 F D μ n ≠ ⊤ :=
  ((eLinearWidth_le_enorm n).trans_lt eNorm_lt_top).ne

@[simp, grind =] theorem ofReal_linearWidth (n : ℕ) :
    ENNReal.ofReal (linearWidth 𝕜 F D μ n) = eLinearWidth 𝕜 F D μ n :=
  ENNReal.ofReal_toReal (eLinearWidth_ne_top n)

theorem eGelfandWidth_le_enorm (n : ℕ) :
    eGelfandWidth 𝕜 F D μ n ≤ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ := by
  rw [eGelfandWidth_def]; exact iInf_le_of_le 0 <| iInf_le_of_le 0 <| by
    simp only [Pi.zero_apply, sub_zero]; exact sSup_toLpCLM_closedBall_le

/-- Every extended Gelfand width is finite (`≠ ⊤`). -/
theorem eGelfandWidth_ne_top (n : ℕ) : eGelfandWidth 𝕜 F D μ n ≠ ⊤ :=
  ((eGelfandWidth_le_enorm n).trans_lt eNorm_lt_top).ne

@[simp, grind =] theorem ofReal_gelfandWidth (n : ℕ) :
    ENNReal.ofReal (gelfandWidth 𝕜 F D μ n) = eGelfandWidth 𝕜 F D μ n :=
  ENNReal.ofReal_toReal (eGelfandWidth_ne_top n)

theorem eSamplingWidth_le_enorm [Nonempty D] (n : ℕ) :
    eSamplingWidth 𝕜 F D μ n ≤ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ := by
  rw [eSamplingWidth_def]; exact iInf_le_of_le (fun _ ↦ Classical.arbitrary D) <|
    iInf_le_of_le 0 <| by simp only [Pi.zero_apply, sub_zero]; exact sSup_toLpCLM_closedBall_le

/-- On a nonempty domain `D`, every extended sampling width is finite (`≠ ⊤`). -/
theorem eSamplingWidth_ne_top [Nonempty D] (n : ℕ) : eSamplingWidth 𝕜 F D μ n ≠ ⊤ :=
  ((eSamplingWidth_le_enorm n).trans_lt eNorm_lt_top).ne

@[simp, grind =] theorem ofReal_samplingWidth [Nonempty D] (n : ℕ) :
    ENNReal.ofReal (samplingWidth 𝕜 F D μ n) = eSamplingWidth 𝕜 F D μ n :=
  ENNReal.ofReal_toReal (eSamplingWidth_ne_top n)

theorem eLinearSamplingWidth_le_enorm [Nonempty D] (n : ℕ) :
    eLinearSamplingWidth 𝕜 F D μ n ≤
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ := by
  rw [eLinearSamplingWidth_def]; exact iInf_le_of_le (fun _ ↦ Classical.arbitrary D) <|
    iInf_le_of_le 0 <| by
      simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero]
      exact sSup_toLpCLM_closedBall_le

/-- On a nonempty domain `D`, every extended linear sampling width is finite (`≠ ⊤`). -/
theorem eLinearSamplingWidth_ne_top [Nonempty D] (n : ℕ) : eLinearSamplingWidth 𝕜 F D μ n ≠ ⊤ :=
  ((eLinearSamplingWidth_le_enorm n).trans_lt eNorm_lt_top).ne

@[simp, grind =] theorem ofReal_linearSamplingWidth [Nonempty D] (n : ℕ) :
    ENNReal.ofReal (linearSamplingWidth 𝕜 F D μ n) = eLinearSamplingWidth 𝕜 F D μ n :=
  ENNReal.ofReal_toReal (eLinearSamplingWidth_ne_top n)

/-- Linear sampling widths are nonnegative. -/
theorem linearSamplingWidth_nonneg (n : ℕ) : 0 ≤ linearSamplingWidth 𝕜 F D μ n :=
  ENNReal.toReal_nonneg

/-- Nonlinear sampling widths are nonnegative. -/
theorem samplingWidth_nonneg (n : ℕ) : 0 ≤ samplingWidth 𝕜 F D μ n := ENNReal.toReal_nonneg

/-- Linear widths are nonnegative. -/
theorem linearWidth_nonneg (n : ℕ) : 0 ≤ linearWidth 𝕜 F D μ n := ENNReal.toReal_nonneg

/-- Gelfand widths are nonnegative. -/
theorem gelfandWidth_nonneg (n : ℕ) : 0 ≤ gelfandWidth 𝕜 F D μ n := ENNReal.toReal_nonneg

/-- Every linear width is bounded above by `‖toLpCLM‖`. -/
theorem linearWidth_le_norm (n : ℕ) :
    linearWidth 𝕜 F D μ n ≤ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ := by
  rw [linearWidth_def, ← toReal_eNorm]
  exact ENNReal.toReal_mono eNorm_ne_top (eLinearWidth_le_enorm n)

/-- Every Gelfand width is bounded above by `‖toLpCLM‖`. -/
theorem gelfandWidth_le_norm (n : ℕ) :
    gelfandWidth 𝕜 F D μ n ≤ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ := by
  rw [gelfandWidth_def, ← toReal_eNorm]
  exact ENNReal.toReal_mono eNorm_ne_top (eGelfandWidth_le_enorm n)

private lemma eLinearSamplingWidth_zero_le_enorm :
    eLinearSamplingWidth 𝕜 F D μ 0 ≤
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ := by
  rw [eLinearSamplingWidth_def]; exact iInf_le_of_le Fin.elim0 <| iInf_le_of_le 0 <| by
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero]
    exact sSup_toLpCLM_closedBall_le

/-- Every sampling width is bounded above by `‖toLpCLM‖`. -/
theorem samplingWidth_le_norm (n : ℕ) :
    samplingWidth 𝕜 F D μ n ≤ ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ := by
  rcases isEmpty_or_nonempty D with hD | hD
  · rcases n with _ | n
    · have hle : eSamplingWidth 𝕜 F D μ 0 ≤
          ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ₑ := by
        rw [eSamplingWidth_def]; exact iInf_le_of_le Fin.elim0 <| iInf_le_of_le 0 <| by
          simp only [Pi.zero_apply, sub_zero]; exact sSup_toLpCLM_closedBall_le
      rw [samplingWidth_def, ← toReal_eNorm]; exact ENNReal.toReal_mono eNorm_ne_top hle
    · have : IsEmpty (Fin (n + 1) → D) := inferInstance
      rw [samplingWidth_def, eSamplingWidth_def, iInf_of_empty, ENNReal.toReal_top]
      exact norm_nonneg _
  · rw [samplingWidth_def, ← toReal_eNorm]
    exact ENNReal.toReal_mono eNorm_ne_top (eSamplingWidth_le_enorm n)

/-- Every linear sampling width is bounded above by `‖toLpCLM‖`. -/
theorem linearSamplingWidth_le_norm (n : ℕ) :
    linearSamplingWidth 𝕜 F D μ n ≤
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ := by
  rcases isEmpty_or_nonempty D with hD | hD
  · rcases n with _ | n
    · rw [linearSamplingWidth_def, ← toReal_eNorm]
      exact ENNReal.toReal_mono eNorm_ne_top eLinearSamplingWidth_zero_le_enorm
    · have : IsEmpty (Fin (n + 1) → D) := inferInstance
      rw [linearSamplingWidth_def, eLinearSamplingWidth_def, iInf_of_empty, ENNReal.toReal_top]
      exact norm_nonneg _
  · rw [linearSamplingWidth_def, ← toReal_eNorm]
    exact ENNReal.toReal_mono eNorm_ne_top (eLinearSamplingWidth_le_enorm n)

/-- Any linear sampling algorithm `(x, φ)` achieving unit-ball error `≤ c` (`0 ≤ c`) bounds
`linearSamplingWidth 𝕜 F D μ n` by `c`. -/
theorem linearSamplingWidth_le_of_forall {n : ℕ} (x : Fin n → D) (φ : Fin n → Lp 𝕜 2 μ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
        ∑ i, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i) • φ i‖ ≤ c) :
    linearSamplingWidth 𝕜 F D μ n ≤ c :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
    rw [eLinearSamplingWidth_def]
    exact iInf_le_of_le x (iInf_le_of_le φ (sSup_closedBall_le_ofReal h))).trans_eq
    (ENNReal.toReal_ofReal hc)

/-- Any nonlinear sampling algorithm `(x, φ)` achieving unit-ball error `≤ c` (`0 ≤ c`) bounds
`samplingWidth 𝕜 F D μ n` by `c`. -/
theorem samplingWidth_le_of_forall {n : ℕ} (x : Fin n → D) (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
        φ (fun i ↦ FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i))‖ ≤ c) :
    samplingWidth 𝕜 F D μ n ≤ c :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
    rw [eSamplingWidth_def]
    exact iInf_le_of_le x (iInf_le_of_le φ (sSup_closedBall_le_ofReal h))).trans_eq
    (ENNReal.toReal_ofReal hc)

/-- Any continuous linear endomorphism `T` of rank at most `n` achieving unit-ball error `≤ c`
(`0 ≤ c`) bounds `linearWidth 𝕜 F D μ n` by `c`. -/
theorem linearWidth_le_of_forall {n : ℕ} (T : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) (hT : T.rank ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
        T (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f)‖ ≤ c) :
    linearWidth 𝕜 F D μ n ≤ c :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
    rw [eLinearWidth_def]; exact iInf_le_of_le ⟨T, hT⟩ (sSup_closedBall_le_ofReal h)).trans_eq
    (ENNReal.toReal_ofReal hc)

/-- Any $n$-functional Gelfand algorithm `(N, φ)` achieving unit-ball error `≤ c` (`0 ≤ c`) bounds
`gelfandWidth 𝕜 F D μ n` by `c`. -/
theorem gelfandWidth_le_of_forall {n : ℕ} (N : Fin n → StrongDual 𝕜 F)
    (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ f : F, ‖f‖ ≤ 1 →
      ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f - φ (fun i ↦ N i f)‖ ≤ c) :
    gelfandWidth 𝕜 F D μ n ≤ c :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top <| by
    rw [eGelfandWidth_def]
    exact iInf_le_of_le N (iInf_le_of_le φ (sSup_closedBall_le_ofReal h))).trans_eq
    (ENNReal.toReal_ofReal hc)

theorem le_gelfandWidth_iff {n : ℕ} {c : ℝ} :
    c ≤ gelfandWidth 𝕜 F D μ n ↔ ∀ (N : Fin n → StrongDual 𝕜 F) (φ : (Fin n → 𝕜) → Lp 𝕜 2 μ),
      ENNReal.ofReal c ≤ sSup ((fun f : F ↦
        ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f - φ (fun i ↦ N i f)‖ₑ) ''
        Metric.closedBall (0 : F) 1) := by
  rw [gelfandWidth_def, ← ENNReal.ofReal_le_iff_le_toReal (eGelfandWidth_ne_top n),
    eGelfandWidth_def, le_iInf₂_iff]

private lemma fin_sum_extend_zero {M : Type*} [AddCommMonoid M] {m n : ℕ} (hmn : m ≤ n)
    (g : Fin m → M) :
    (∑ i : Fin n, if h : i.1 < m then g ⟨i.1, h⟩ else 0) = ∑ j : Fin m, g j := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hmn)))]
  · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  · intro i _ hi
    have hge : ¬ i.1 < m := fun hlt ↦ hi (Finset.mem_map.mpr
      ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

theorem antitone_eLinearWidth : Antitone (eLinearWidth 𝕜 F D μ) := fun m n hmn ↦ by
  rw [eLinearWidth_def, eLinearWidth_def]
  exact le_iInf fun T ↦ iInf_le_of_le ⟨T.1, T.2.trans (by exact_mod_cast hmn)⟩ le_rfl

/-- Real linear widths decrease with the rank budget `n`. -/
theorem antitone_linearWidth : Antitone (linearWidth 𝕜 F D μ) := fun m _ hmn ↦
  ENNReal.toReal_mono (eLinearWidth_ne_top m) (antitone_eLinearWidth hmn)

theorem antitone_eGelfandWidth : Antitone (eGelfandWidth 𝕜 F D μ) := fun m n hmn ↦ by
  rw [eGelfandWidth_def, eGelfandWidth_def]; refine le_iInf₂ fun N φ ↦ ?_
  let N' : Fin n → StrongDual 𝕜 F := fun i ↦ if h : i.1 < m then N ⟨i.1, h⟩ else 0
  let φ' : (Fin n → 𝕜) → Lp 𝕜 2 μ := fun y ↦ φ (fun j : Fin m ↦ y ⟨j.1, j.2.trans_le hmn⟩)
  refine iInf_le_of_le N' (iInf_le_of_le φ' ?_)
  simp_rw [show ∀ f : F, φ' (fun i ↦ N' i f) = φ (fun j ↦ N j f) from
    fun f ↦ congr_arg φ (funext fun j ↦ by simp [N', j.2])]; exact le_rfl

/-- Real Gelfand widths decrease with the information budget `n`. -/
theorem antitone_gelfandWidth : Antitone (gelfandWidth 𝕜 F D μ) := fun m _ hmn ↦
  ENNReal.toReal_mono (eGelfandWidth_ne_top m) (antitone_eGelfandWidth hmn)

theorem antitone_eSamplingWidth [Nonempty D] : Antitone (eSamplingWidth 𝕜 F D μ) := fun m n hmn ↦ by
  rw [eSamplingWidth_def, eSamplingWidth_def]; refine le_iInf₂ fun x φ ↦ ?_
  let d₀ : D := Classical.arbitrary D
  let x' : Fin n → D := fun i ↦ if h : i.1 < m then x ⟨i.1, h⟩ else d₀
  let φ' : (Fin n → 𝕜) → Lp 𝕜 2 μ := fun y ↦ φ (fun j : Fin m ↦ y ⟨j.1, j.2.trans_le hmn⟩)
  refine iInf_le_of_le x' (iInf_le_of_le φ' ?_)
  simp_rw [show ∀ f : F,
      φ' (fun i ↦ FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x' i)) =
        φ (fun j ↦ FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x j)) from
    fun f ↦ congr_arg φ (funext fun j ↦ by simp [x', j.2])]; exact le_rfl

/-- On a nonempty domain `D`, real sampling widths decrease with the sample budget `n`. -/
theorem antitone_samplingWidth [Nonempty D] : Antitone (samplingWidth 𝕜 F D μ) := fun m _ hmn ↦
  ENNReal.toReal_mono (eSamplingWidth_ne_top m) (antitone_eSamplingWidth hmn)

theorem antitone_eLinearSamplingWidth [Nonempty D] :
    Antitone (eLinearSamplingWidth 𝕜 F D μ) := fun m n hmn ↦ by
  rw [eLinearSamplingWidth_def, eLinearSamplingWidth_def]; refine le_iInf₂ fun x φ ↦ ?_
  let d₀ : D := Classical.arbitrary D
  let x' : Fin n → D := fun i ↦ if h : i.1 < m then x ⟨i.1, h⟩ else d₀
  let φ' : Fin n → Lp 𝕜 2 μ := fun i ↦ if h : i.1 < m then φ ⟨i.1, h⟩ else 0
  refine iInf_le_of_le x' (iInf_le_of_le φ' ?_)
  have hsum : ∀ f : F,
      (∑ i : Fin n, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x' i) • φ' i) =
        ∑ j : Fin m, FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x j) • φ j :=
    fun f ↦ (Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : i.1 < m <;> simp [x', φ', h]).trans
        (fin_sum_extend_zero hmn fun j ↦
          FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x j) • φ j)
  simp_rw [hsum]; exact le_rfl

/-- On a nonempty domain `D`, real linear sampling widths decrease with the sample budget `n`. -/
theorem antitone_linearSamplingWidth [Nonempty D] :
    Antitone (linearSamplingWidth 𝕜 F D μ) := fun m _ hmn ↦
  ENNReal.toReal_mono (eLinearSamplingWidth_ne_top m) (antitone_eLinearSamplingWidth hmn)
end WidthCalculus

/-! ### 4. Operator-Number Bridges and Width Hierarchy -/

section BridgesAndHierarchy
variable {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
  [FunctionSpaceL2 𝕜 F D μ]

private lemma exists_clm_rank_le_of_subspace {n : ℕ} (V : Submodule 𝕜 (Lp 𝕜 2 μ))
    (hV : Module.rank 𝕜 V ≤ n) :
    ∃ P : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ, P.rank ≤ n ∧
      ∀ (g v : Lp 𝕜 2 μ), v ∈ V → ‖g - P g‖ₑ ≤ ‖g - v‖ₑ := by
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  refine ⟨V.starProjection, ?_, fun g v hv ↦ ?_⟩
  · have hr : LinearMap.range (V.starProjection : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ) = V :=
      V.range_starProjection
    change Module.rank 𝕜 (LinearMap.range (V.starProjection : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ)) ≤ n
    rwa [hr]
  · rw [← ofReal_norm, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    rw [← dist_eq_norm, ← dist_eq_norm, V.dist_starProjection_eq_infDist g]
    exact Metric.infDist_le_dist_of_mem hv

theorem eLinearWidth_eq_singularValue (n : ℕ) :
    eLinearWidth 𝕜 F D μ n =
      ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)).singularValue n : ℝ≥0∞) := by
  set ι : F →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)
  rw [eLinearWidth_def]; refine le_antisymm ?_ ?_
  · rw [ContinuousLinearMap.singularValue_def]
    have hne : Nonempty {R : F →L[𝕜] Lp 𝕜 2 μ // R.rank ≤ n} := ⟨⟨0, by simp⟩⟩
    rw [ENNReal.coe_iInf]; refine le_iInf fun R ↦ ?_
    obtain ⟨P, hP_rank, hP⟩ := exists_clm_rank_le_of_subspace
      (LinearMap.range (R.1 : F →ₗ[𝕜] Lp 𝕜 2 μ)) R.2
    refine iInf_le_of_le ⟨P, hP_rank⟩ (sSup_le <| Set.forall_mem_image.mpr fun f hf ↦ ?_)
    refine (hP (ι f) (R.1 f) ⟨f, rfl⟩).trans ?_
    have h1 : ‖(ι - R.1) f‖ₑ ≤ ‖ι - R.1‖ₑ := by
      rw [← sSup_enorm_closedBall_eq_enorm (ι - R.1)]; exact le_sSup (Set.mem_image_of_mem _ hf)
    simpa [eNorm_eq_nnNorm] using h1
  · refine le_iInf fun T ↦ ?_
    let R : F →L[𝕜] Lp 𝕜 2 μ := T.1 ∘L ι
    have hsub : LinearMap.range (R : F →ₗ[𝕜] Lp 𝕜 2 μ) ≤
        LinearMap.range (T.1 : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ) := by rintro _ ⟨f, rfl⟩; exact ⟨ι f, rfl⟩
    have hle : (ι.singularValue n : ℝ≥0∞) ≤ ‖ι - R‖ₑ := by
      rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe]
      exact ι.singularValue_le_nnnorm_sub ((Submodule.rank_mono hsub).trans T.2)
    exact hle.trans_eq (sSup_enorm_closedBall_eq_enorm (ι - R)).symm

/-- The $n$-th linear width `linearWidth 𝕜 F D μ n` equals `(toLpCLM.singularValue n : ℝ)`. -/
theorem linearWidth_eq_singularValue (n : ℕ) :
    linearWidth 𝕜 F D μ n =
      ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)).singularValue n : ℝ) := by
  rw [linearWidth_def, eLinearWidth_eq_singularValue, ENNReal.coe_toReal]

/-- Because orthogonal projections onto finite-dimensional subspaces of `Lp 𝕜 2 μ` are continuous,
`eLinearWidth 𝕜 F D μ n` equals the infimum over all linear maps `T : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ` of
rank at most `n`. -/
theorem eLinearWidth_eq_iInf_linearMap (n : ℕ) :
    eLinearWidth 𝕜 F D μ n =
      ⨅ T : {T : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ // Module.rank 𝕜 (LinearMap.range T) ≤ n},
        sSup ((fun f : F ↦
          ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f -
            T.1 (FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (D := D) (μ := μ) f)‖ₑ) ''
          Metric.closedBall (0 : F) 1) := by
  rw [eLinearWidth_def]; refine le_antisymm (le_iInf fun T ↦ ?_) (le_iInf fun T ↦ ?_)
  · obtain ⟨P, hP_rank, hP⟩ := exists_clm_rank_le_of_subspace (LinearMap.range T.1) T.2
    refine iInf_le_of_le ⟨P, hP_rank⟩ (sSup_le <| Set.forall_mem_image.mpr fun f hf ↦ ?_)
    exact (hP _ _ ⟨_, rfl⟩).trans (le_sSup (Set.mem_image_of_mem _ hf))
  · exact iInf_le_of_le ⟨(T.1 : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ), T.2⟩ le_rfl

theorem gelfandNumber_le_eGelfandWidth (n : ℕ) :
    ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)).gelfandNumber n : ℝ≥0∞) ≤
      eGelfandWidth 𝕜 F D μ n := by
  set ι : F →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)
  rw [eGelfandWidth_def]; refine le_iInf₂ fun N φ ↦ ?_
  set S : ℝ≥0∞ := sSup ((fun f : F ↦ ‖ι f - φ (fun i ↦ N i f)‖ₑ) '' Metric.closedBall (0 : F) 1)
  rcases eq_or_ne S ⊤ with htop | hfin
  · simp [htop]
  set c : ℝ≥0 := S.toNNReal
  have hc : (c : ℝ≥0∞) = S := ENNReal.coe_toNNReal hfin
  let Φ : F →ₗ[𝕜] (Fin n → 𝕜) := LinearMap.pi fun i : Fin n ↦ (N i : F →ₗ[𝕜] 𝕜)
  set M : Submodule 𝕜 F := LinearMap.ker Φ
  have hM_codim : Module.rank 𝕜 (F ⧸ M) ≤ n := by
    have hfn : Module.rank 𝕜 (Fin n → 𝕜) = n := by simp
    have hle := Φ.quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans_eq hfn))
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
  rw [← hc, ENNReal.coe_le_coe]
  refine (ι.gelfandNumber_le hM_codim).trans ((ι ∘L M.subtypeL).opNNNorm_le_bound c fun m ↦ ?_)
  rcases eq_or_ne (m : F) 0 with hm0 | hm0
  · simp [hm0]
  have hpos : 0 < ‖(m : F)‖ := norm_pos_iff.mpr hm0
  obtain ⟨hg_norm, hmg⟩ := inv_norm_smul_norm_le_one (𝕜 := 𝕜) hpos
  set g : F := ((‖(m : F)‖⁻¹ : ℝ) : 𝕜) • (m : F)
  have hgM : g ∈ M := M.smul_mem _ m.2
  have hb (x : F) (hx : x ∈ M) (hxn : ‖x‖ ≤ 1) : ‖ι x - φ 0‖ ≤ c := by
    have hNx : (fun i ↦ N i x) = 0 := LinearMap.mem_ker.mp hx
    have h1 : ‖ι x - φ (fun i ↦ N i x)‖ₑ ≤ (c : ℝ≥0∞) :=
      hc ▸ le_sSup (Set.mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hxn))
    rwa [hNx, eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h1
  have htwo : 2 * ‖ι g‖ ≤ 2 * (c : ℝ) := by
    have heq : (2 : ℝ) • ι g = (ι g - φ 0) - (ι (-g) - φ 0) := by
      rw [map_neg, sub_sub_sub_cancel_right, sub_neg_eq_add, two_smul]
    calc 2 * ‖ι g‖ = ‖(2 : ℝ) • ι g‖ := by rw [norm_smul, Real.norm_ofNat]
      _ = ‖(ι g - φ 0) - (ι (-g) - φ 0)‖ := by rw [heq]
      _ ≤ ‖ι g - φ 0‖ + ‖ι (-g) - φ 0‖ := norm_sub_le _ _
      _ ≤ c + c := add_le_add (hb g hgM hg_norm) (hb (-g) (M.neg_mem hgM) (by simpa using hg_norm))
      _ = 2 * (c : ℝ) := (two_mul _).symm
  have hIm : ι (m : F) = ((‖(m : F)‖ : ℝ) : 𝕜) • ι g := by rw [← map_smul, hmg]
  change ‖ι (m : F)‖ ≤ c * ‖(m : F)‖
  rw [hIm, norm_smul, RCLike.norm_ofReal, abs_of_pos hpos, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) hpos.le

/-- The $n$-th operator Gelfand number of `toLpCLM` bounds `gelfandWidth 𝕜 F D μ n` from below. -/
theorem gelfandNumber_le_gelfandWidth (n : ℕ) :
    ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)).gelfandNumber n : ℝ) ≤
      gelfandWidth 𝕜 F D μ n := by
  rw [gelfandWidth_def, ← ENNReal.coe_toReal]
  exact ENNReal.toReal_mono (eGelfandWidth_ne_top n) (gelfandNumber_le_eGelfandWidth n)

theorem eSamplingWidth_le_eLinearSamplingWidth (n : ℕ) :
    eSamplingWidth 𝕜 F D μ n ≤ eLinearSamplingWidth 𝕜 F D μ n := by
  rw [eSamplingWidth_def, eLinearSamplingWidth_def]; exact le_iInf₂ fun x φ ↦
    iInf_le_of_le x (iInf_le_of_le (fun y : Fin n → 𝕜 ↦ ∑ i, y i • φ i) le_rfl)

/-- Nonlinear sampling widths are bounded above by linear sampling widths: $g_n \le e_n$. -/
theorem samplingWidth_le_linearSamplingWidth (n : ℕ) :
    samplingWidth 𝕜 F D μ n ≤ linearSamplingWidth 𝕜 F D μ n := by
  rcases isEmpty_or_nonempty D with hD | hD
  · rcases n with _ | n
    · exact ENNReal.toReal_mono (eLinearSamplingWidth_zero_le_enorm.trans_lt eNorm_lt_top).ne
        (eSamplingWidth_le_eLinearSamplingWidth 0)
    · have : IsEmpty (Fin (n + 1) → D) := inferInstance
      rw [samplingWidth_def, linearSamplingWidth_def, eSamplingWidth_def, eLinearSamplingWidth_def,
        iInf_of_empty, iInf_of_empty]
  · exact ENNReal.toReal_mono (eLinearSamplingWidth_ne_top n)
      (eSamplingWidth_le_eLinearSamplingWidth n)

theorem eGelfandWidth_le_eSamplingWidth (n : ℕ) :
    eGelfandWidth 𝕜 F D μ n ≤ eSamplingWidth 𝕜 F D μ n := by
  rw [eGelfandWidth_def, eSamplingWidth_def]; exact le_iInf₂ fun x φ ↦
    iInf_le_of_le (fun i : Fin n ↦ FunctionSpaceL2.pointEvalCLM 𝕜 F μ (x i))
      (iInf_le_of_le φ le_rfl)

private lemma norm_toLpCLM_eq_zero_of_subsingleton [Subsingleton F] :
    ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ = 0 :=
  le_antisymm (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun f ↦ by
    simp [Subsingleton.elim f 0]) (norm_nonneg _)

/-- Gelfand widths are bounded above by sampling widths: $c_n \le g_n$. -/
theorem gelfandWidth_le_samplingWidth (n : ℕ) :
    gelfandWidth 𝕜 F D μ n ≤ samplingWidth 𝕜 F D μ n := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have : Subsingleton F := FunctionSpaceL2.subsingleton_of_isEmpty (𝕜 := 𝕜) (F := F) μ
    exact (gelfandWidth_le_norm n).trans
      (norm_toLpCLM_eq_zero_of_subsingleton.le.trans (samplingWidth_nonneg n))
  · exact ENNReal.toReal_mono (eSamplingWidth_ne_top n) (eGelfandWidth_le_eSamplingWidth n)

theorem eGelfandWidth_le_eLinearWidth (n : ℕ) :
    eGelfandWidth 𝕜 F D μ n ≤ eLinearWidth 𝕜 F D μ n := by
  set ι : F →L[𝕜] Lp 𝕜 2 μ := FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)
  rw [eGelfandWidth_def, eLinearWidth_def]; refine le_iInf fun T ↦ ?_
  set V : Submodule 𝕜 (Lp 𝕜 2 μ) := LinearMap.range (T.1 : Lp 𝕜 2 μ →ₗ[𝕜] Lp 𝕜 2 μ)
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (T.2.trans_lt Cardinal.natCast_lt_aleph0)
  set m : ℕ := Module.finrank 𝕜 V
  have hmn : m ≤ n := by
    have h1 : (m : Cardinal) = Module.rank 𝕜 V := Module.finrank_eq_rank 𝕜 V
    exact_mod_cast h1.trans_le T.2
  let b : OrthonormalBasis (Fin m) 𝕜 V := stdOrthonormalBasis 𝕜 V
  let N : Fin n → StrongDual 𝕜 F := fun i ↦
    if h : i.1 < m then (innerSL 𝕜 (b ⟨i.1, h⟩ : Lp 𝕜 2 μ)) ∘L (T.1 ∘L ι) else 0
  let φ : (Fin n → 𝕜) → Lp 𝕜 2 μ := fun y ↦
    ∑ j : Fin m, y ⟨j.1, j.2.trans_le hmn⟩ • (b j : Lp 𝕜 2 μ)
  refine iInf_le_of_le N (iInf_le_of_le φ ?_)
  have hrec : ∀ f : F, φ (fun i ↦ N i f) = T.1 (ι f) := fun f ↦ by
    set w : V := ⟨T.1 (ι f), ⟨ι f, rfl⟩⟩
    have hval := congr_arg (Subtype.val : V → Lp 𝕜 2 μ) (b.sum_repr' w)
    rw [Submodule.coe_sum] at hval
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hval
    simp only [N, j.2, ↓reduceDIte, ContinuousLinearMap.coe_comp, Function.comp_apply,
      innerSL_apply_apply, Submodule.coe_smul_of_tower, Submodule.coe_inner]; rfl
  simp_rw [hrec]; exact le_rfl

/-- Gelfand widths are bounded above by linear widths: $c_n \le a_n$. -/
theorem gelfandWidth_le_linearWidth (n : ℕ) :
    gelfandWidth 𝕜 F D μ n ≤ linearWidth 𝕜 F D μ n :=
  ENNReal.toReal_mono (eLinearWidth_ne_top n) (eGelfandWidth_le_eLinearWidth n)

theorem eLinearWidth_le_eLinearSamplingWidth (n : ℕ) :
    eLinearWidth 𝕜 F D μ n ≤ eLinearSamplingWidth 𝕜 F D μ n := by
  rw [eLinearWidth_def, eLinearSamplingWidth_def]; refine le_iInf₂ fun x φ ↦ ?_
  set V : Submodule 𝕜 (Lp 𝕜 2 μ) := Submodule.span 𝕜 (Set.range φ)
  have hcard : Cardinal.mk (Set.range φ) ≤ (n : Cardinal) := by
    simpa using Cardinal.mk_range_le_lift (f := φ)
  obtain ⟨P, hP_rank, hP⟩ := exists_clm_rank_le_of_subspace V
    ((rank_span_le (s := Set.range φ)).trans hcard)
  refine iInf_le_of_le ⟨P, hP_rank⟩ (sSup_le <| Set.forall_mem_image.mpr fun f hf ↦ ?_)
  have hmem : (∑ i : Fin n,
      FunctionSpaceL2.coeCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) f (x i) • φ i) ∈ V :=
    Submodule.sum_mem V fun i _ ↦ V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (hP _ _ hmem).trans (le_sSup (Set.mem_image_of_mem _ hf))

/-- Linear widths are bounded above by linear sampling widths: $a_n \le e_n$. -/
theorem linearWidth_le_linearSamplingWidth (n : ℕ) :
    linearWidth 𝕜 F D μ n ≤ linearSamplingWidth 𝕜 F D μ n := by
  rcases isEmpty_or_nonempty D with hD | hD
  · have : Subsingleton F := FunctionSpaceL2.subsingleton_of_isEmpty (𝕜 := 𝕜) (F := F) μ
    exact (linearWidth_le_norm n).trans
      (norm_toLpCLM_eq_zero_of_subsingleton.le.trans (linearSamplingWidth_nonneg n))
  · exact ENNReal.toReal_mono (eLinearSamplingWidth_ne_top n)
      (eLinearWidth_le_eLinearSamplingWidth n)
end BridgesAndHierarchy

/-! ### 5. Exact Evaluations on `EuclideanSpace 𝕜 (Fin d)` and `lp (fun _ : ℕ ↦ 𝕜) 2` -/

section ConcreteEvaluations
private lemma widths_eq_one_of_linearIsometry {𝕜 : Type*} {F : Type*} {D : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [MeasurableSpace D] {μ : Measure D}
    [FunctionSpaceL2 𝕜 F D μ] (J : F →ₗᵢ[𝕜] Lp 𝕜 2 μ)
    (hJ : FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) = J.toContinuousLinearMap)
    {n : ℕ} (hn : (n : Cardinal) < Module.rank 𝕜 F) :
    gelfandWidth 𝕜 F D μ n = 1 ∧ samplingWidth 𝕜 F D μ n = 1 ∧
      linearSamplingWidth 𝕜 F D μ n = 1 ∧ linearWidth 𝕜 F D μ n = 1 := by
  have hnorm_le : ‖FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)‖ ≤ 1 :=
    hJ ▸ J.norm_toContinuousLinearMap_le
  have hgelf_one :
      ((FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ)).gelfandNumber n : ℝ) = 1 := by
    have heq : FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) =
        J.toContinuousLinearMap ∘L ContinuousLinearMap.id 𝕜 F := by ext f; simp [hJ]
    rw [heq, ContinuousLinearMap.gelfandNumber_linearIsometry_comp,
      ContinuousLinearMap.gelfandNumber_id hn]; simp
  have h1 : 1 ≤ gelfandWidth 𝕜 F D μ n := hgelf_one ▸ gelfandNumber_le_gelfandWidth n
  have h2 := gelfandWidth_le_samplingWidth (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) n
  have h3 := samplingWidth_le_linearSamplingWidth (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) n
  have h4 := (linearSamplingWidth_le_norm (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) n).trans hnorm_le
  have h5 := gelfandWidth_le_linearWidth (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) n
  have h6 := (linearWidth_le_norm (𝕜 := 𝕜) (F := F) (D := D) (μ := μ) n).trans hnorm_le
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma linearSamplingWidth_euclideanSpace_eq_zero_of_le {𝕜 : Type*} [RCLike 𝕜]
    {d n : ℕ} (hdn : d ≤ n) :
    linearSamplingWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rcases n with _ | n
    · exact le_antisymm
        ((linearSamplingWidth_le_norm 0).trans norm_toLpCLM_eq_zero_of_subsingleton.le)
        (linearSamplingWidth_nonneg 0)
    · have : IsEmpty (Fin (n + 1) → Fin 0) := inferInstance
      rw [linearSamplingWidth_def, eLinearSamplingWidth_def, iInf_of_empty, ENNReal.toReal_top]
  · let x : Fin n → Fin d := fun i ↦ if h : i.1 < d then ⟨i.1, h⟩ else ⟨0, hd⟩
    let φ : Fin n → Lp 𝕜 2 (Measure.count : Measure (Fin d)) := fun i ↦
      if h : i.1 < d then euclideanSpaceLpTwoCountLI 𝕜 d (EuclideanSpace.single ⟨i.1, h⟩ 1) else 0
    refine le_antisymm (linearSamplingWidth_le_of_forall x φ le_rfl fun f _ ↦ ?_)
      (linearSamplingWidth_nonneg n)
    have hsum : (∑ i : Fin n, f.ofLp (x i) • φ i) =
        FunctionSpaceL2.toLpCLM (𝕜 := 𝕜) (F := EuclideanSpace 𝕜 (Fin d)) (D := Fin d)
          (μ := Measure.count) f := by
      have hbasis : f = ∑ j : Fin d, f.ofLp j • EuclideanSpace.single j (1 : 𝕜) := by
        ext k; simp [Pi.single_apply]
      refine ((Finset.sum_congr rfl fun i _ ↦ by
        by_cases h : i.1 < d <;> simp [x, φ, h]).trans
          (fin_sum_extend_zero hdn fun j : Fin d ↦
            f.ofLp j • euclideanSpaceLpTwoCountLI 𝕜 d (EuclideanSpace.single j 1))).trans ?_
      conv_rhs => rw [toLpCLM_euclideanSpace, hbasis]
      simp [map_sum, map_smul]
    simp [coeCLM_euclideanSpace_apply, hsum]

private lemma widths_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    gelfandWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = (if n < d then 1 else 0) ∧
      samplingWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n =
        (if n < d then 1 else 0) ∧
      linearSamplingWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n =
        (if n < d then 1 else 0) ∧
      linearWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n =
        (if n < d then 1 else 0) := by
  split_ifs with hnd
  · exact widths_eq_one_of_linearIsometry (euclideanSpaceLpTwoCountLI 𝕜 d).toLinearIsometry
      (toLpCLM_euclideanSpace d)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hnd)
  · have h0 := linearSamplingWidth_euclideanSpace_eq_zero_of_le (𝕜 := 𝕜) (le_of_not_gt hnd)
    have ha : linearWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = 0 :=
      le_antisymm ((linearWidth_le_linearSamplingWidth n).trans_eq h0) (linearWidth_nonneg n)
    have hg : samplingWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = 0 :=
      le_antisymm ((samplingWidth_le_linearSamplingWidth n).trans_eq h0) (samplingWidth_nonneg n)
    have hc : gelfandWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = 0 :=
      le_antisymm ((gelfandWidth_le_linearWidth n).trans_eq ha) (gelfandWidth_nonneg n)
    exact ⟨hc, hg, h0, ha⟩

/-- Exact $n$-th linear width of `EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)`. -/
@[simp, grind =] theorem linearWidth_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    linearWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = if n < d then 1 else 0 :=
  (widths_euclideanSpace 𝕜 d n).2.2.2

/-- Exact $n$-th Gelfand width of `EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)`. -/
@[simp, grind =] theorem gelfandWidth_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    gelfandWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = if n < d then 1 else 0 :=
  (widths_euclideanSpace 𝕜 d n).1

/-- Exact $n$-th sampling width of `EuclideanSpace 𝕜 (Fin d)` over `(Fin d, Measure.count)`. -/
@[simp, grind =] theorem samplingWidth_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    samplingWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n = if n < d then 1 else 0 :=
  (widths_euclideanSpace 𝕜 d n).2.1

/-- Exact $n$-th linear sampling width of `EuclideanSpace 𝕜 (Fin d)` via `Measure.count`. -/
@[simp, grind =] theorem linearSamplingWidth_euclideanSpace (𝕜 : Type*) [RCLike 𝕜] (d n : ℕ) :
    linearSamplingWidth 𝕜 (EuclideanSpace 𝕜 (Fin d)) (Fin d) Measure.count n =
      if n < d then 1 else 0 :=
  (widths_euclideanSpace 𝕜 d n).2.2.1

private lemma nat_lt_rank_lpTwoNat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (n : Cardinal) < Module.rank 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) := by
  let e : Fin (n + 1) → lp (fun _ ↦ 𝕜 : ℕ → Type _) 2 := fun i ↦ lp.single 2 i.1 (1 : 𝕜)
  have hli : LinearIndependent 𝕜 e := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hi := congr_arg (fun f : lp (fun _ ↦ 𝕜 : ℕ → Type _) 2 ↦ f i.1) hc
    simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      lp.coeFn_zero, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [e] using hi
    · intro j _ hji; simp [e, lp.single_apply, Pi.single_eq_of_ne' (Fin.val_ne_of_ne hji)]
    · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
  have hcard : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) := by
    have hlift := hli.cardinal_lift_le_rank
    rwa [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] at hlift
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self n)).trans_le hcard

/-- Exact $n$-th linear width of `lp (fun _ : ℕ ↦ 𝕜) 2` over `(ℕ, Measure.count)`. -/
@[simp, grind =] theorem linearWidth_lpTwoNat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    linearWidth 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count n = 1 :=
  (widths_eq_one_of_linearIsometry (lpTwoCountLI 𝕜 ℕ).toLinearIsometry toLpCLM_lpTwoNat
    (nat_lt_rank_lpTwoNat 𝕜 n)).2.2.2

/-- Exact $n$-th Gelfand width of `lp (fun _ : ℕ ↦ 𝕜) 2` over `(ℕ, Measure.count)`. -/
@[simp, grind =] theorem gelfandWidth_lpTwoNat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    gelfandWidth 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count n = 1 :=
  (widths_eq_one_of_linearIsometry (lpTwoCountLI 𝕜 ℕ).toLinearIsometry toLpCLM_lpTwoNat
    (nat_lt_rank_lpTwoNat 𝕜 n)).1

/-- Exact $n$-th sampling width of `lp (fun _ : ℕ ↦ 𝕜) 2` over `(ℕ, Measure.count)`. -/
@[simp, grind =] theorem samplingWidth_lpTwoNat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    samplingWidth 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count n = 1 :=
  (widths_eq_one_of_linearIsometry (lpTwoCountLI 𝕜 ℕ).toLinearIsometry toLpCLM_lpTwoNat
    (nat_lt_rank_lpTwoNat 𝕜 n)).2.1

/-- Exact $n$-th linear sampling width of `lp (fun _ : ℕ ↦ 𝕜) 2` over `(ℕ, Measure.count)`. -/
@[simp, grind =] theorem linearSamplingWidth_lpTwoNat (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    linearSamplingWidth 𝕜 (lp (fun _ ↦ 𝕜 : ℕ → Type _) 2) ℕ Measure.count n = 1 :=
  (widths_eq_one_of_linearIsometry (lpTwoCountLI 𝕜 ℕ).toLinearIsometry toLpCLM_lpTwoNat
    (nat_lt_rank_lpTwoNat 𝕜 n)).2.2.1
end ConcreteEvaluations
end MeasureTheory
