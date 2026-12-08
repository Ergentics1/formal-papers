module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Quantile

/-!
# Extended-Real Value-at-Risk

This module develops extended-real Value-at-Risk (upper quantile in `EReal`), the risk-level
budget set $\mathcal{Z}_\alpha(\nu)$, the Value-at-Risk Decomposition Theorem under regular
conditional distributions and Markov kernels, the Conditional VaR Inequality, right-continuity of
upper semicontinuous monotone maps, and the Quantile Transform Lemma for
$\mathcal{U}(E \times [0, 1])$.

## Main declarations

* `ProbabilityTheory.rvERealVaR`, `ProbabilityTheory.erealVaR`, `coe_le_rvERealVaR_iff`,
  `rvERealVaR_zero`, `erealVaR_eq_upperQuantile`, `abs_toReal_rvERealVaR_sub_le`: extended-real
  Value-at-Risk, Galois characterization, essential-infimum identity, `Measure.upperQuantile`
  bridge, and 1-Lipschitz continuity.
* `ProbabilityTheory.riskLevelBudget`, `ProbabilityTheory.rvERealVaR_bind_eq_iSup_iInf`,
  `ProbabilityTheory.rvERealVaR_bind_eq_iSup_essInf`,
  `ProbabilityTheory.rvERealVaR_bind_eq_iInf_iSup`,
  `ProbabilityTheory.rvERealVaR_comp_eq_iSup_iInf_condDistrib`,
  `ProbabilityTheory.rvERealVaR_bind_le_essSup_of_le_integral`,
  `ProbabilityTheory.rvERealVaR_bind_mul_le_rvERealVaR_rvERealVaR`: risk-level budget set
  $\mathcal{Z}_\alpha(\nu)$, Value-at-Risk Decomposition Theorem (maximin and minimax forms, for
  Markov kernels and regular conditional distributions), and Conditional VaR Inequalities.
* `ProbabilityTheory.continuousWithinAt_Ici_of_upperSemicontinuous_monotone`: upper semicontinuity
  and monotonicity imply right-continuity.
* `ProbabilityTheory.uniformUnitInterval`, `ProbabilityTheory.IsQuantileFamily`,
  `ProbabilityTheory.rvERealVaR_comp_uniform`,
  `ProbabilityTheory.rvERealVaR_prod_uniformUnitInterval_eq_iSup_iInf`,
  `ProbabilityTheory.rvERealVaR_quantileTransform_eq_iSup_iInf`: uniform law on `[0, 1]`,
  quantile family class $\mathcal{U}(E \times [0, 1])$, and the Quantile Transform Lemma.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal unitInterval ProbabilityTheory

namespace ProbabilityTheory

/-! ### Internal `EReal` and measure-real helpers -/

private lemma ereal_le_of_forall_coe_le {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a → (z : EReal) ≤ b) : a ≤ b := by
  induction a using EReal.rec with
  | bot => exact bot_le
  | coe r => exact h r le_rfl
  | top =>
    induction b using EReal.rec with
    | bot => exact absurd (h 0 le_top) (by simp)
    | coe s => have hlt := EReal.coe_le_coe_iff.mp (h (s + 1) le_top); linarith
    | top => exact le_rfl

private lemma ereal_eq_of_coe_le_iff {a b : EReal}
    (h : ∀ z : ℝ, (z : EReal) ≤ a ↔ (z : EReal) ≤ b) : a = b :=
  le_antisymm (ereal_le_of_forall_coe_le fun z hz ↦ (h z).mp hz)
    (ereal_le_of_forall_coe_le fun z hz ↦ (h z).mpr hz)

private lemma iUnion_lt_natCast {Ω : Type*} (Z : Ω → EReal) :
    (⋃ n : ℕ, {ω : Ω | Z ω < ((n : ℝ) : EReal)}) = {ω : Ω | Z ω < ⊤} := by
  ext ω; simp only [mem_iUnion, mem_ofPred_eq]
  refine ⟨fun ⟨_, hn⟩ ↦ hn.trans (EReal.coe_lt_top _), fun hω ↦ ?_⟩
  cases h : Z ω using EReal.rec with
  | bot => exact ⟨0, by simp⟩
  | top => simp [h] at hω
  | coe r => obtain ⟨n, hn⟩ := exists_nat_gt r; exact ⟨n, EReal.coe_lt_coe_iff.mpr hn⟩

private lemma tendsto_measureReal_lt_sub_inv_nat {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal) (z : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | Z ω < ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal)})
      atTop (𝓝 (P.real {ω | Z ω < (z : EReal)})) := by
  have hmono : Monotone fun n : ℕ ↦ {ω : Ω | Z ω < ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal)} :=
    fun m n hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith))
  have hunion : (⋃ n : ℕ, {ω : Ω | Z ω < ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal)}) =
      {ω : Ω | Z ω < (z : EReal)} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ hn.trans (EReal.coe_lt_coe_iff.mpr (by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)), fun hω ↦ ?_⟩
    obtain ⟨q, hZq, hqz⟩ := EReal.exists_between_coe_real hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqz))
    exact ⟨n, hZq.trans (EReal.coe_lt_coe_iff.mpr (by linarith))⟩
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [hunion] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

private lemma tendsto_measureReal_lt_natCast {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal) :
    Tendsto (fun n : ℕ ↦ P.real {ω | Z ω < ((n : ℝ) : EReal)})
      atTop (𝓝 (P.real {ω | Z ω < ⊤})) := by
  have hmono : Monotone fun n : ℕ ↦ {ω : Ω | Z ω < ((n : ℝ) : EReal)} :=
    fun _ _ hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (Nat.cast_le.mpr hmn))
  have ht := tendsto_measure_iUnion_atTop (μ := P) hmono
  rw [iUnion_lt_natCast] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top P _)).comp ht

private lemma measureReal_bind_eq_integral {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (κ : Kernel E Ω) [IsMarkovKernel κ]
    {s : Set Ω} (hs : MeasurableSet s) :
    (κ ∘ₘ ν).real s = ∫ y, (κ y).real s ∂ν := by
  rw [measureReal_def, Measure.bind_apply hs κ.aemeasurable,
    ← integral_toReal (Kernel.measurable_coe κ hs).aemeasurable
      (ae_of_all ν fun y ↦ measure_lt_top (κ y) s)]
  rfl

private lemma integrable_kernel_measureReal {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsFiniteMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (fun y ↦ (κ y).real s) ν :=
  Integrable.of_bound ((Kernel.measurable_coe κ hs).ennreal_toReal).aestronglyMeasurable 1 <|
    ae_of_all ν fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

private lemma ereal_le_of_forall_lt_coe {a b : EReal}
    (h : ∀ z : ℝ, b < (z : EReal) → a ≤ (z : EReal)) : a ≤ b := by
  induction b using EReal.rec with
  | top => exact le_top
  | coe r =>
    by_contra! hlt
    obtain ⟨z, hrz, hza⟩ := EReal.exists_between_coe_real hlt
    exact (h z hrz).not_gt hza
  | bot =>
    induction a using EReal.rec with
    | bot => exact le_rfl
    | coe r =>
      have hle := EReal.coe_le_coe_iff.mp (h (r - 1) (EReal.bot_lt_coe _))
      linarith
    | top => exact absurd (h 0 (EReal.bot_lt_coe _)) (by simp)

private lemma integrable_unitInterval_coe {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {ζ : E → I} (hζ : Measurable ζ) :
    Integrable (fun y ↦ (ζ y : ℝ)) ν :=
  Integrable.of_bound (measurable_subtype_coe.comp hζ).aestronglyMeasurable 1 <|
    ae_of_all ν fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (unitInterval.nonneg (ζ y))]
      exact unitInterval.le_one (ζ y)

private lemma integral_lt_integral_of_ae_lt {E : Type*} [MeasurableSpace E]
    {ν : Measure E} [NeZero ν] {f g : E → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hfg : ∀ᵐ y ∂ν, f y < g y) :
    ∫ y, f y ∂ν < ∫ y, g y ∂ν := by
  have hpos : 0 < ∫ y, (g y - f y) ∂ν := by
    rw [integral_pos_iff_support_of_nonneg_ae (hfg.mono fun _ h ↦ sub_nonneg.mpr h.le) (hg.sub hf)]
    have hfull : ν (Function.support (fun y ↦ g y - f y)) = ν univ := by
      refine measure_eq_measure_of_null_sdiff (subset_univ _) ?_
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hfg)
      have h0 : g y - f y = 0 := by simpa [Function.mem_support] using hy.2
      exact not_lt.mpr (by linarith)
    rw [hfull]
    exact NeZero.pos (ν univ)
  rw [integral_sub hg hf] at hpos
  linarith

/-! ### Extended-real Value-at-Risk -/

section ERealVaRDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real Value-at-Risk (upper quantile) of an `EReal`-valued random variable `Z` under a
measure `P` at level `α`:
$$\mathrm{VaR}_\alpha[Z] := \sup \{ z \in \mathbb{R} : P(Z < z) \le \alpha \}$$
for `α < 1`, and `⊤` for `1 ≤ α`. -/
noncomputable def rvERealVaR (P : Measure Ω) (α : ℝ) (Z : Ω → EReal) : EReal :=
  if α < 1 then
    sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α})
  else ⊤

/-- Definitional equality for `ProbabilityTheory.rvERealVaR`. -/
lemma rvERealVaR_def (P : Measure Ω) (α : ℝ) (Z : Ω → EReal) :
    rvERealVaR P α Z = if α < 1 then
      sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α})
    else ⊤ := rfl

@[simp, grind =] lemma rvERealVaR_of_one_le (P : Measure Ω) {α : ℝ} (hα : 1 ≤ α)
    (Z : Ω → EReal) : rvERealVaR P α Z = ⊤ := by rw [rvERealVaR_def, ite_eq_right (not_lt.mpr hα)]

lemma rvERealVaR_one (P : Measure Ω) (Z : Ω → EReal) :
    rvERealVaR P 1 Z = ⊤ := rvERealVaR_of_one_le P le_rfl Z

@[simp, grind =] lemma rvERealVaR_of_neg (P : Measure Ω) {α : ℝ} (hα : α < 0) (Z : Ω → EReal) :
    rvERealVaR P α Z = ⊥ := by
  rw [rvERealVaR_def, ite_eq_left (hα.trans zero_lt_one)]
  have hempty : {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α} = ∅ := by
    ext z; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hα.trans_le measureReal_nonneg
  rw [hempty, image_empty, sSup_empty]

lemma rvERealVaR_of_lt_one (P : Measure Ω) {α : ℝ} (hα : α < 1) (Z : Ω → EReal) :
    rvERealVaR P α Z =
      sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | P.real {ω | Z ω < (z : EReal)} ≤ α}) := by
  rw [rvERealVaR_def, ite_eq_left hα]

/-- Extended-real Value-at-Risk (upper quantile) of a real measure `μ` at level `α`:
$$\mathrm{VaR}_\alpha(\mu) := \sup \{ z \in \mathbb{R} : \mu((-\infty, z)) \le \alpha \}$$
for `α < 1`, and `⊤` for `1 ≤ α`. -/
noncomputable def erealVaR (μ : Measure ℝ) (α : ℝ) : EReal :=
  if α < 1 then sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | μ.real (Iio z) ≤ α}) else ⊤

/-- Definitional equality for `ProbabilityTheory.erealVaR`. -/
lemma erealVaR_def (μ : Measure ℝ) (α : ℝ) :
    erealVaR μ α = if α < 1 then
      sSup ((fun z : ℝ ↦ (z : EReal)) '' {z : ℝ | μ.real (Iio z) ≤ α}) else ⊤ := rfl

/-- `erealVaR μ α` coincides with `rvERealVaR μ α` applied to the coercion `ℝ → EReal`. -/
lemma erealVaR_eq_rvERealVaR (μ : Measure ℝ) (α : ℝ) :
    erealVaR μ α = rvERealVaR μ α (fun x : ℝ ↦ (x : EReal)) := by
  simp only [erealVaR_def, rvERealVaR_def, EReal.coe_lt_coe_iff]; rfl

@[simp, grind =] lemma erealVaR_of_one_le (μ : Measure ℝ) {α : ℝ} (hα : 1 ≤ α) :
    erealVaR μ α = ⊤ := by rw [erealVaR_eq_rvERealVaR, rvERealVaR_of_one_le _ hα]

lemma erealVaR_one (μ : Measure ℝ) :
    erealVaR μ 1 = ⊤ := erealVaR_of_one_le μ le_rfl

@[simp, grind =] lemma erealVaR_of_neg (μ : Measure ℝ) {α : ℝ} (hα : α < 0) :
    erealVaR μ α = ⊥ := by rw [erealVaR_eq_rvERealVaR, rvERealVaR_of_neg _ hα]

/-- For an `AEMeasurable` real-valued random variable `Z`, its extended-real Value-at-Risk equals
the law-level `erealVaR` of its pushforward distribution. -/
theorem rvERealVaR_coe_eq_erealVaR (P : Measure Ω) (α : ℝ) {Z : Ω → ℝ} (hZ : AEMeasurable Z P) :
    rvERealVaR P α (fun ω ↦ (Z ω : EReal)) = erealVaR (P.map Z) α := by
  rw [rvERealVaR_def, erealVaR_def]
  split_ifs with hα
  · congr 1; congr 1; ext z; simp only [mem_ofPred_eq, EReal.coe_lt_coe_iff]
    rw [map_measureReal_apply_of_aemeasurable hZ measurableSet_Iio]; rfl
  · rfl

end ERealVaRDefs

section ERealVaRProperties

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Galois characterization of extended-real Value-at-Risk.** For a finite measure `P` and level
`α < 1`, a real threshold `z` lies below `rvERealVaR P α Z` iff `P.real {ω | Z ω < z} ≤ α`. -/
theorem coe_le_rvERealVaR_iff (P : Measure Ω) [IsFiniteMeasure P] {α : ℝ} (hα : α < 1)
    (Z : Ω → EReal) {z : ℝ} :
    (z : EReal) ≤ rvERealVaR P α Z ↔ P.real {ω | Z ω < (z : EReal)} ≤ α := by
  rw [rvERealVaR_of_lt_one P hα]
  refine ⟨fun hz ↦ le_of_tendsto (tendsto_measureReal_lt_sub_inv_nat P Z z)
      (Eventually.of_forall fun n ↦ ?_), fun hz ↦ le_sSup ⟨z, hz, rfl⟩⟩
  have hlt : ((z - 1 / ((n : ℝ) + 1) : ℝ) : EReal) <
      sSup ((fun w : ℝ ↦ (w : EReal)) '' {w : ℝ | P.real {ω | Z ω < (w : EReal)} ≤ α}) :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)) hz
  obtain ⟨_, ⟨w, hw, rfl⟩, hnw⟩ := lt_sSup_iff.mp hlt
  exact le_trans (measureReal_mono fun _ hω ↦ hω.trans hnw) hw

/-- Dual strict inequality characterization of `rvERealVaR` for `α < 1`. -/
theorem rvERealVaR_lt_coe_iff (P : Measure Ω) [IsFiniteMeasure P] {α : ℝ} (hα : α < 1)
    (Z : Ω → EReal) {z : ℝ} :
    rvERealVaR P α Z < (z : EReal) ↔ α < P.real {ω | Z ω < (z : EReal)} := by
  simpa only [not_le] using (coe_le_rvERealVaR_iff P hα Z (z := z)).not

/-- Galois characterization of law-level `erealVaR` for `α < 1`. -/
theorem coe_le_erealVaR_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {α : ℝ} (hα : α < 1) {z : ℝ} :
    (z : EReal) ≤ erealVaR μ α ↔ μ.real (Iio z) ≤ α := by
  rw [erealVaR_eq_rvERealVaR, coe_le_rvERealVaR_iff μ hα]; simp only [EReal.coe_lt_coe_iff]; rfl

/-- Dual strict inequality characterization of law-level `erealVaR` for `α < 1`. -/
theorem erealVaR_lt_coe_iff (μ : Measure ℝ) [IsFiniteMeasure μ] {α : ℝ} (hα : α < 1) {z : ℝ} :
    erealVaR μ α < (z : EReal) ↔ α < μ.real (Iio z) := by
  simpa only [not_le] using (coe_le_erealVaR_iff μ hα (z := z)).not

/-- For `α ∈ [0, 1)`, the strict lower tail probability at `rvERealVaR P α Z` is at most `α`. -/
theorem measureReal_lt_rvERealVaR_le (P : Measure Ω) [IsFiniteMeasure P] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (Z : Ω → EReal) :
    P.real {ω | Z ω < rvERealVaR P α Z} ≤ α := by
  cases hv : rvERealVaR P α Z using EReal.rec with
  | bot => simp [measureReal_empty, hα0]
  | coe z => exact (coe_le_rvERealVaR_iff P hα1 Z).mp hv.ge
  | top =>
    exact le_of_tendsto (tendsto_measureReal_lt_natCast P Z) <| Eventually.of_forall fun _ ↦
      (coe_le_rvERealVaR_iff P hα1 Z).mp (hv ▸ le_top)

/-- At level `0`, `rvERealVaR` coincides with the essential infimum `MeasureTheory.essInf`. -/
theorem rvERealVaR_zero (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal) :
    rvERealVaR P 0 Z = essInf Z P := by
  refine ereal_eq_of_coe_le_iff fun z ↦ ?_
  rw [coe_le_rvERealVaR_iff P zero_lt_one Z]
  have hiff : P.real {ω | Z ω < (z : EReal)} ≤ 0 ↔ ∀ᵐ ω ∂P, (z : EReal) ≤ Z ω := by
    rw [le_iff_eq_or_lt, or_iff_left (not_lt.mpr measureReal_nonneg), measureReal_eq_zero_iff,
      ae_iff]
    simp only [not_le]
  rw [hiff]
  exact ⟨fun h ↦ le_essInf_of_ae_le (z : EReal) h,
    fun h ↦ (ae_essInf_le (f := Z) (μ := P)).mono fun _ hω ↦ h.trans hω⟩

/-- At level `0`, `erealVaR μ 0` coincides with the essential infimum of the identity coercion. -/
theorem erealVaR_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    erealVaR μ 0 = essInf (fun x : ℝ ↦ (x : EReal)) μ := by
  rw [erealVaR_eq_rvERealVaR, rvERealVaR_zero]

/-- On `(0, 1)`, `erealVaR` of a real probability measure agrees with `Measure.upperQuantile`. -/
theorem erealVaR_eq_upperQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (h0 : 0 < α) (h1 : α < 1) : erealVaR μ α = (μ.upperQuantile α : EReal) :=
  ereal_eq_of_coe_le_iff fun _ ↦ by
    rw [coe_le_erealVaR_iff μ h1, EReal.coe_le_coe_iff, Measure.le_upperQuantile_iff μ h0 h1]

/-- For a probability measure `P` and `α < 1`, if `Z ≠ ⊤` a.s. then `rvERealVaR P α Z ≠ ⊤`. -/
theorem rvERealVaR_ne_top_of_lt_one (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : α < 1) {Z : Ω → EReal} (hZ : ∀ᵐ ω ∂P, Z ω ≠ ⊤) : rvERealVaR P α Z ≠ ⊤ := by
  have htop_one : P.real {ω | Z ω < ⊤} = 1 := by
    rw [measureReal_def, measure_eq_measure_of_null_sdiff (subset_univ _)
      (by convert ae_iff.mp hZ using 2; ext; simp [lt_top_iff_ne_top]),
      measure_univ, ENNReal.toReal_one]
  have ht := htop_one ▸ tendsto_measureReal_lt_natCast P Z
  obtain ⟨_, hn⟩ := (ht.eventually (eventually_gt_nhds hα)).exists
  exact (((rvERealVaR_lt_coe_iff P hα Z).mpr hn).trans (EReal.coe_lt_top _)).ne

/-- For a probability measure `P` and `0 < α`, if `Z` is `AEMeasurable` and `Z ≠ ⊥` a.s. then
`rvERealVaR P α Z ≠ ⊥`. -/
theorem rvERealVaR_ne_bot_of_pos (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (hα : 0 < α) {Z : Ω → EReal} (hZ : AEMeasurable Z P) (hbot : ∀ᵐ ω ∂P, Z ω ≠ ⊥) :
    rvERealVaR P α Z ≠ ⊥ := by
  rcases le_or_gt 1 α with h1 | h1
  · rw [rvERealVaR_of_one_le P h1]; exact top_ne_bot
  · have hanti : Antitone fun n : ℕ ↦ {ω : Ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)} :=
      fun _ _ hmn _ hω ↦ hω.trans_le (EReal.coe_le_coe_iff.mpr (neg_le_neg (Nat.cast_le.mpr hmn)))
    have hinter : (⋂ n : ℕ, {ω : Ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)}) = {ω : Ω | Z ω = ⊥} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun hω ↦ ?_, fun hω _ ↦ by rw [hω]; exact EReal.bot_lt_coe _⟩
      cases h : Z ω using EReal.rec with
      | bot => rfl
      | top => exact absurd (hω 0) (by simp [h])
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_gt (-r)
        have hlt : (r : EReal) < ((-(n : ℝ) : ℝ) : EReal) := by simpa [h] using hω n
        rw [EReal.coe_lt_coe_iff] at hlt; linarith
    have ht := tendsto_measure_iInter_atTop (μ := P)
      (s := fun n : ℕ ↦ {ω : Ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)})
      (fun _ ↦ hZ.nullMeasurable measurableSet_Iio) hanti ⟨0, measure_ne_top P _⟩
    rw [hinter, show P {ω | Z ω = ⊥} = 0 by simpa only [ne_eq, not_not] using ae_iff.mp hbot] at ht
    have ht_real : Tendsto (fun n : ℕ ↦ P.real {ω | Z ω < ((-(n : ℝ) : ℝ) : EReal)}) atTop (𝓝 0) :=
      by simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    obtain ⟨_, hn⟩ := (ht_real.eventually (eventually_lt_nhds hα)).exists
    exact ne_of_gt ((EReal.bot_lt_coe _).trans_le ((coe_le_rvERealVaR_iff P h1 Z).mpr hn.le))

/-- For a real probability measure `μ` and level `α < 1`, `erealVaR μ α ≠ ⊤`. -/
theorem erealVaR_ne_top_of_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : α < 1) :
    erealVaR μ α ≠ ⊤ :=
  erealVaR_eq_rvERealVaR μ α ▸
    rvERealVaR_ne_top_of_lt_one μ hα (ae_of_all μ fun _ ↦ EReal.coe_ne_top _)

/-- For a real probability measure `μ` and level `0 < α`, `erealVaR μ α ≠ ⊥`. -/
theorem erealVaR_ne_bot_of_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) :
    erealVaR μ α ≠ ⊥ :=
  erealVaR_eq_rvERealVaR μ α ▸ rvERealVaR_ne_bot_of_pos μ hα
    measurable_coe_real_ereal.aemeasurable (ae_of_all μ fun _ ↦ EReal.coe_ne_bot _)

/-- `rvERealVaR` is monotone in the risk level `α`. -/
theorem monotone_rvERealVaR (P : Measure Ω) (Z : Ω → EReal) :
    Monotone (fun α ↦ rvERealVaR P α Z) := by
  intro α₁ α₂ hα; dsimp only
  by_cases h2 : α₂ < 1
  · rw [rvERealVaR_of_lt_one P (hα.trans_lt h2), rvERealVaR_of_lt_one P h2]
    exact sSup_le_sSup (image_mono fun _ hz ↦ le_trans hz hα)
  · rw [rvERealVaR_of_one_le P (not_lt.mp h2)]; exact le_top

/-- `erealVaR` is monotone in the risk level `α`. -/
theorem monotone_erealVaR (μ : Measure ℝ) : Monotone (erealVaR μ) := fun _ _ hα ↦ by
  rw [erealVaR_eq_rvERealVaR, erealVaR_eq_rvERealVaR]; exact monotone_rvERealVaR μ _ hα

/-- `rvERealVaR` is monotone under almost-everywhere pointwise inequality. -/
theorem rvERealVaR_mono_ae (P : Measure Ω) [IsFiniteMeasure P] (α : ℝ) {Z₁ Z₂ : Ω → EReal}
    (h : Z₁ ≤ᵐ[P] Z₂) : rvERealVaR P α Z₁ ≤ rvERealVaR P α Z₂ := by
  by_cases hα : α < 1
  · refine ereal_le_of_forall_coe_le fun z hz ↦ ?_
    rw [coe_le_rvERealVaR_iff P hα] at hz ⊢
    refine le_trans ?_ hz
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top P _)
      (measure_mono_ae (h.mono fun _ hω h2 ↦ hω.trans_lt h2))
  · rw [rvERealVaR_of_one_le P (not_lt.mp hα), rvERealVaR_of_one_le P (not_lt.mp hα)]

/-- Almost-everywhere equal random variables have the same `rvERealVaR`. -/
theorem rvERealVaR_congr_ae (P : Measure Ω) [IsFiniteMeasure P] (α : ℝ) {Z₁ Z₂ : Ω → EReal}
    (h : Z₁ =ᵐ[P] Z₂) : rvERealVaR P α Z₁ = rvERealVaR P α Z₂ :=
  le_antisymm (rvERealVaR_mono_ae P α h.le) (rvERealVaR_mono_ae P α h.symm.le)

/-- `rvERealVaR` of a constant random variable at level `α ∈ [0, 1)` equals the constant. -/
theorem rvERealVaR_const (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ}
    (h0 : 0 ≤ α) (h1 : α < 1) (c : EReal) : rvERealVaR P α (fun _ ↦ c) = c :=
  ereal_eq_of_coe_le_iff fun z ↦ by
    rw [coe_le_rvERealVaR_iff P h1]
    by_cases hcz : c < (z : EReal)
    · simp [hcz, not_le.mpr h1, not_le.mpr hcz]
    · simp [hcz, h0, le_of_not_gt hcz]

/-- Translation equivariance of `rvERealVaR` by a real constant `c`. -/
theorem rvERealVaR_add_const (P : Measure Ω) [IsFiniteMeasure P] (α c : ℝ) (Z : Ω → EReal) :
    rvERealVaR P α (fun ω ↦ (c : EReal) + Z ω) = (c : EReal) + rvERealVaR P α Z := by
  by_cases hα : α < 1
  · refine ereal_eq_of_coe_le_iff fun z ↦ ?_
    rw [coe_le_rvERealVaR_iff P hα]
    have hset : {ω | (c : EReal) + Z ω < (z : EReal)} = {ω | Z ω < ((z - c : ℝ) : EReal)} := by
      ext ω; simp only [mem_ofPred_eq]
      cases h : Z ω using EReal.rec with
      | bot => rw [EReal.add_bot]; exact iff_of_true (EReal.bot_lt_coe _) (EReal.bot_lt_coe _)
      | top => simp
      | coe r => norm_cast; constructor <;> intro <;> linarith
    have hle : (z : EReal) ≤ (c : EReal) + rvERealVaR P α Z ↔
        ((z - c : ℝ) : EReal) ≤ rvERealVaR P α Z := by
      cases hv : rvERealVaR P α Z using EReal.rec with
      | bot => simp [EReal.add_bot, -EReal.coe_sub]
      | top => simp
      | coe r => norm_cast; constructor <;> intro <;> linarith
    rw [hset, hle, coe_le_rvERealVaR_iff P hα]
  · rw [rvERealVaR_of_one_le P (not_lt.mp hα), rvERealVaR_of_one_le P (not_lt.mp hα),
      EReal.coe_add_top]

/-- Positive homogeneity of `rvERealVaR` for strictly positive real scalars `γ`. -/
theorem rvERealVaR_const_mul (P : Measure Ω) [IsFiniteMeasure P] (α : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (Z : Ω → EReal) :
    rvERealVaR P α (fun ω ↦ (γ : EReal) * Z ω) = (γ : EReal) * rvERealVaR P α Z := by
  have hγpos : (0 : EReal) < (γ : EReal) := EReal.coe_pos.mpr hγ
  by_cases hα : α < 1
  · refine ereal_eq_of_coe_le_iff fun z ↦ ?_
    rw [coe_le_rvERealVaR_iff P hα]
    have hset : {ω | (γ : EReal) * Z ω < (z : EReal)} = {ω | Z ω < ((z / γ : ℝ) : EReal)} := by
      ext ω; simp only [mem_ofPred_eq]
      cases h : Z ω using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos hγpos, EReal.bot_lt_coe]
      | top => simp [EReal.mul_top_of_pos hγpos]
      | coe r => norm_cast; rw [lt_div_iff₀ hγ, mul_comm]
    have hle : (z : EReal) ≤ (γ : EReal) * rvERealVaR P α Z ↔
        ((z / γ : ℝ) : EReal) ≤ rvERealVaR P α Z := by
      cases hv : rvERealVaR P α Z using EReal.rec with
      | bot => simp [EReal.mul_bot_of_pos hγpos, EReal.coe_ne_bot]
      | top => simp [EReal.mul_top_of_pos hγpos]
      | coe r => norm_cast; rw [div_le_iff₀ hγ, mul_comm]
    rw [hset, hle, coe_le_rvERealVaR_iff P hα]
  · rw [rvERealVaR_of_one_le P (not_lt.mp hα), rvERealVaR_of_one_le P (not_lt.mp hα),
      EReal.mul_top_of_pos hγpos]

/-- One-sided Lipschitz bound for `rvERealVaR` under an almost-everywhere additive shift. -/
theorem rvERealVaR_le_add_of_ae_le_add (P : Measure Ω) [IsFiniteMeasure P] (α ε : ℝ)
    {Z₁ Z₂ : Ω → EReal} (h : ∀ᵐ ω ∂P, Z₁ ω ≤ (ε : EReal) + Z₂ ω) :
    rvERealVaR P α Z₁ ≤ (ε : EReal) + rvERealVaR P α Z₂ :=
  (rvERealVaR_mono_ae P α h).trans_eq (rvERealVaR_add_const P α ε Z₂)

/-- Non-expansiveness (1-Lipschitz continuity) of interior `rvERealVaR` for real random variables
under an almost-everywhere uniform bound `|Z₁ - Z₂| ≤ ε`. -/
theorem abs_toReal_rvERealVaR_sub_le (P : Measure Ω) [IsProbabilityMeasure P] {α ε : ℝ}
    (h0 : 0 < α) (h1 : α < 1) {Z₁ Z₂ : Ω → ℝ}
    (h1m : AEMeasurable Z₁ P) (h2m : AEMeasurable Z₂ P)
    (h : ∀ᵐ ω ∂P, |Z₁ ω - Z₂ ω| ≤ ε) :
    |(rvERealVaR P α (fun ω ↦ (Z₁ ω : EReal))).toReal -
      (rvERealVaR P α (fun ω ↦ (Z₂ ω : EReal))).toReal| ≤ ε := by
  have hfin : ∀ {Z : Ω → ℝ}, AEMeasurable Z P →
      ((rvERealVaR P α (fun ω ↦ (Z ω : EReal))).toReal : EReal) =
        rvERealVaR P α (fun ω ↦ (Z ω : EReal)) := fun hZ ↦ EReal.coe_toReal
    (rvERealVaR_ne_top_of_lt_one P h1 (ae_of_all P fun _ ↦ EReal.coe_ne_top _))
    (rvERealVaR_ne_bot_of_pos P h0 (measurable_coe_real_ereal.comp_aemeasurable hZ)
      (ae_of_all P fun _ ↦ EReal.coe_ne_bot _))
  have h12 := rvERealVaR_le_add_of_ae_le_add P α ε (h.mono fun _ hω ↦
    show (Z₁ _ : EReal) ≤ (ε : EReal) + (Z₂ _ : EReal) by norm_cast; linarith [(abs_le.mp hω).2])
  have h21 := rvERealVaR_le_add_of_ae_le_add P α ε (h.mono fun _ hω ↦
    show (Z₂ _ : EReal) ≤ (ε : EReal) + (Z₁ _ : EReal) by norm_cast; linarith [(abs_le.mp hω).1])
  rw [← hfin h1m, ← hfin h2m] at h12 h21; norm_cast at h12 h21
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pushforward invariance of `rvERealVaR`. -/
theorem rvERealVaR_map {Ω' : Type*} [MeasurableSpace Ω'] (P : Measure Ω) (α : ℝ)
    {f : Ω → Ω'} {g : Ω' → EReal} (hf : AEMeasurable f P) (hg : Measurable g) :
    rvERealVaR (P.map f) α g = rvERealVaR P α (g ∘ f) := by
  rw [rvERealVaR_def, rvERealVaR_def]
  split_ifs with hα
  · congr 1; congr 1; ext z; simp only [mem_ofPred_eq]
    rw [map_measureReal_apply_of_aemeasurable hf (s := {ω | g ω < (z : EReal)})
      (hg measurableSet_Iio)]; rfl
  · rfl

/-- Law invariance of `rvERealVaR`: identically distributed `EReal`-valued random variables have
the same Value-at-Risk at every level. -/
theorem rvERealVaR_eq_of_map_eq {Ω' : Type*} [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') (α : ℝ) {Z₁ : Ω → EReal} {Z₂ : Ω' → EReal}
    (h1 : AEMeasurable Z₁ P) (h2 : AEMeasurable Z₂ Q) (hmap : P.map Z₁ = Q.map Z₂) :
    rvERealVaR P α Z₁ = rvERealVaR Q α Z₂ := by
  calc rvERealVaR P α Z₁ = rvERealVaR (P.map Z₁) α id := (rvERealVaR_map P α h1 measurable_id).symm
    _ = rvERealVaR (Q.map Z₂) α id := by rw [hmap]
    _ = rvERealVaR Q α Z₂ := rvERealVaR_map Q α h2 measurable_id

/-- As a function of the risk level `α ∈ [0, 1]`, `α ↦ rvERealVaR P (α : ℝ) Z` is right-continuous
at every point of `unitInterval`. -/
theorem continuousWithinAt_rvERealVaR_Ici (P : Measure Ω) [IsFiniteMeasure P] (Z : Ω → EReal)
    (α : I) :
    ContinuousWithinAt (fun t : I ↦ rvERealVaR P (t : ℝ) Z) (Ici α) α := by
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  refine ⟨fun y hy ↦ by
      filter_upwards [self_mem_nhdsWithin] with t ht using hy.trans_le (monotone_rvERealVaR P Z ht),
    fun y hy ↦ ?_⟩
  dsimp only at hy
  rcases eq_or_lt_of_le (unitInterval.le_one α) with hα1 | hα1
  · rw [hα1, rvERealVaR_one] at hy; exact absurd hy not_top_lt
  · obtain ⟨z, hvz, hzy⟩ := EReal.exists_between_coe_real hy
    have hlt := (rvERealVaR_lt_coe_iff P hα1 Z).mp hvz
    let βval : ℝ := min (((α : ℝ) + P.real {ω | Z ω < (z : EReal)}) / 2) (((α : ℝ) + 1) / 2)
    have hαβ : (α : ℝ) < βval := lt_min (by linarith) (by linarith)
    let β : I := ⟨βval, (unitInterval.nonneg α).trans hαβ.le,
      ((min_le_right _ _).trans_lt (by linarith)).le⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (show α < β from hαβ))] with t ht
    have ht' : (t : ℝ) < βval := ht
    exact ((rvERealVaR_lt_coe_iff P (ht'.trans ((min_le_right _ _).trans_lt (by linarith))) Z).mpr
      (ht'.trans ((min_le_left _ _).trans_lt (by linarith)))).trans hzy

end ERealVaRProperties

/-! ### Risk-level budget set and Value-at-Risk Decomposition Theorem -/

section VaRDecomposition

/-- The risk-level budget set $\mathcal{Z}_\alpha(\nu)$ of measurable risk-level allocations
`ζ : E → I` whose expected risk level under `ν` is at most `α`:
$$\mathcal{Z}_\alpha(\nu) := \Bigl\{ \zeta : E \to [0, 1] \;\Big|\;
  \zeta \text{ is measurable and } \int_E \zeta(y)\,d\nu(y) \le \alpha \Bigr\}.$$ -/
def riskLevelBudget {E : Type*} [MeasurableSpace E] (ν : Measure E) (α : ℝ) : Set (E → I) :=
  {ζ : E → I | Measurable ζ ∧ ∫ y, (ζ y : ℝ) ∂ν ≤ α}

/-- Definitional membership characterization for `ProbabilityTheory.riskLevelBudget`. -/
@[simp, grind =]
lemma mem_riskLevelBudget_iff {E : Type*} [MeasurableSpace E] {ν : Measure E} {α : ℝ}
    {ζ : E → I} :
    ζ ∈ riskLevelBudget ν α ↔ Measurable ζ ∧ ∫ y, (ζ y : ℝ) ∂ν ≤ α :=
  Iff.rfl

/-- `riskLevelBudget` is monotone in the risk level `α`. -/
theorem riskLevelBudget_mono {E : Type*} [MeasurableSpace E] (ν : Measure E) {α₁ α₂ : ℝ}
    (hα : α₁ ≤ α₂) : riskLevelBudget ν α₁ ⊆ riskLevelBudget ν α₂ :=
  fun _ ⟨hm, hint⟩ ↦ ⟨hm, hint.trans hα⟩

/-- Under a probability measure `ν`, the constant allocation `fun _ ↦ α` belongs to
`riskLevelBudget ν α`. -/
theorem const_mem_riskLevelBudget {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] (α : I) : (fun _ : E ↦ α) ∈ riskLevelBudget ν (α : ℝ) :=
  ⟨measurable_const, by simp⟩

/-- At any negative level `α < 0`, the risk-level budget set is empty. -/
theorem riskLevelBudget_of_neg {E : Type*} [MeasurableSpace E] (ν : Measure E)
    {α : ℝ} (hα : α < 0) : riskLevelBudget ν α = ∅ := by
  ext ζ
  simp only [mem_riskLevelBudget_iff, mem_empty_iff_false, iff_false, not_and, not_le]
  intro _
  exact hα.trans_le (integral_nonneg fun y ↦ unitInterval.nonneg (ζ y))

/-- For any risk-level allocation `ζ ∈ riskLevelBudget ν α`, the essential infimum of conditional
Value-at-Risk is a lower bound on the unconditional Value-at-Risk of `κ ∘ₘ ν`. -/
theorem essInf_rvERealVaR_le_bind {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsFiniteMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) {ζ : E → I} (hζ : ζ ∈ riskLevelBudget ν α) :
    essInf (fun y ↦ rvERealVaR (κ y) (ζ y : ℝ) Z) ν ≤ rvERealVaR (κ ∘ₘ ν) α Z := by
  by_cases hα : α < 1
  · refine ereal_le_of_forall_coe_le fun z hz ↦ ?_
    have hs : MeasurableSet {ω | Z ω < (z : EReal)} := hZ measurableSet_Iio
    rw [coe_le_rvERealVaR_iff (κ ∘ₘ ν) hα Z, measureReal_bind_eq_integral ν κ hs]
    have hae : ∀ᵐ y ∂ν, (κ y).real {ω | Z ω < (z : EReal)} ≤ (ζ y : ℝ) := by
      filter_upwards [ae_essInf_le (f := fun y ↦ rvERealVaR (κ y) (ζ y : ℝ) Z) (μ := ν)] with y hy
      have hzy : (z : EReal) ≤ rvERealVaR (κ y) (ζ y : ℝ) Z := hz.trans hy
      rcases lt_or_ge (ζ y : ℝ) 1 with h1 | h1
      · exact (coe_le_rvERealVaR_iff (κ y) h1 Z).mp hzy
      · exact measureReal_le_one.trans h1
    exact (integral_mono_ae (integrable_kernel_measureReal ν κ hs)
      (integrable_unitInterval_coe ν hζ.1) hae).trans hζ.2
  · rw [rvERealVaR_of_one_le (κ ∘ₘ ν) (not_lt.mp hα)]
    exact le_top

private lemma rvERealVaR_bind_le_iSup_iInf {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) α Z ≤
      ⨆ ζ ∈ riskLevelBudget ν α, ⨅ y : E, rvERealVaR (κ y) (ζ y : ℝ) Z := by
  by_cases hα : α < 1
  · refine ereal_le_of_forall_coe_le fun z hz ↦ ?_
    have hle : (κ ∘ₘ ν).real {ω | Z ω < (z : EReal)} ≤ α :=
      (coe_le_rvERealVaR_iff (κ ∘ₘ ν) hα Z).mp hz
    let s : Set Ω := {ω | Z ω < (z : EReal)}
    have hs : MeasurableSet s := hZ measurableSet_Iio
    let ζ : E → I := fun y ↦ ⟨(κ y).real s, measureReal_nonneg, measureReal_le_one⟩
    have hζ_mem : ζ ∈ riskLevelBudget ν α := by
      refine ⟨((Kernel.measurable_coe κ hs).ennreal_toReal).subtype_mk, ?_⟩
      simpa [ζ, s, measureReal_bind_eq_integral ν κ hs] using hle
    refine le_iSup₂_of_le ζ hζ_mem (le_iInf fun y ↦ ?_)
    rcases lt_or_ge (ζ y : ℝ) 1 with h1 | h1
    · exact (coe_le_rvERealVaR_iff (κ y) h1 Z).mpr le_rfl
    · rw [rvERealVaR_of_one_le (κ y) h1]; exact le_top
  · have h1 : 1 ≤ α := not_lt.mp hα
    rw [rvERealVaR_of_one_le (κ ∘ₘ ν) h1]
    have hmem : (fun _ : E ↦ (1 : I)) ∈ riskLevelBudget ν α :=
      riskLevelBudget_mono ν h1 (const_mem_riskLevelBudget ν 1)
    refine le_iSup₂_of_le (fun _ : E ↦ (1 : I)) hmem (le_iInf fun y ↦ ?_)
    simp

/-- **Value-at-Risk Decomposition Theorem (Markov kernel, pointwise maximin form).** For a
probability measure `ν`, a Markov kernel `κ`, a measurable `EReal`-valued random variable `Z`, and
any real risk level `α`,
$$\mathrm{VaR}^{\kappa \circ_m \nu}_\alpha[Z] =
  \sup_{\zeta \in \mathcal{Z}_\alpha(\nu)} \inf_{y \in E}
    \mathrm{VaR}^{\kappa(y)}_{\zeta(y)}[Z].$$ -/
theorem rvERealVaR_bind_eq_iSup_iInf {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) α Z =
      ⨆ ζ ∈ riskLevelBudget ν α, ⨅ y : E, rvERealVaR (κ y) (ζ y : ℝ) Z :=
  le_antisymm (rvERealVaR_bind_le_iSup_iInf ν κ α hZ) <|
    iSup₂_le fun ζ hζ ↦
      (le_essInf_of_ae_le _ (ae_of_all ν fun y ↦
        iInf_le (fun y' ↦ rvERealVaR (κ y') (ζ y' : ℝ) Z) y)).trans
        (essInf_rvERealVaR_le_bind ν κ α hZ hζ)

/-- **Value-at-Risk Decomposition Theorem (Markov kernel, essential-infimum maximin form).** For a
probability measure `ν`, a Markov kernel `κ`, a measurable `EReal`-valued random variable `Z`, and
any real risk level `α`,
$$\mathrm{VaR}^{\kappa \circ_m \nu}_\alpha[Z] =
  \sup_{\zeta \in \mathcal{Z}_\alpha(\nu)}
    \operatorname*{ess\,inf}_{y \sim \nu} \mathrm{VaR}^{\kappa(y)}_{\zeta(y)}[Z].$$ -/
theorem rvERealVaR_bind_eq_iSup_essInf {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) α Z =
      ⨆ ζ ∈ riskLevelBudget ν α, essInf (fun y ↦ rvERealVaR (κ y) (ζ y : ℝ) Z) ν := by
  refine le_antisymm ((rvERealVaR_bind_le_iSup_iInf ν κ α hZ).trans ?_)
    (iSup₂_le fun ζ hζ ↦ essInf_rvERealVaR_le_bind ν κ α hZ hζ)
  exact iSup₂_mono fun ζ _ ↦
    le_essInf_of_ae_le _ (ae_of_all ν fun y ↦ iInf_le (fun y' ↦ rvERealVaR (κ y') (ζ y' : ℝ) Z) y)

/-- **Value-at-Risk Decomposition Theorem (Markov kernel, minimax form).** For a probability
measure `ν`, a Markov kernel `κ`, a measurable `EReal`-valued random variable `Z`, and any real
risk level `α`,
$$\mathrm{VaR}^{\kappa \circ_m \nu}_\alpha[Z] =
  \inf_{\substack{\eta : E \to [0, 1]\text{ meas.} \\ \alpha < \int \eta\,d\nu}}
    \sup_{y \in E :\, 0 < \eta(y)} \mathrm{VaR}^{\kappa(y)}_{\eta(y)}[Z].$$ -/
theorem rvERealVaR_bind_eq_iInf_iSup {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) α Z =
      ⨅ (η : E → I) (_ : Measurable η) (_ : α < ∫ y, (η y : ℝ) ∂ν),
        ⨆ (y : E) (_ : (0 : ℝ) < (η y : ℝ)), rvERealVaR (κ y) (η y : ℝ) Z := by
  rcases lt_or_ge α 0 with hα0 | hα0
  · rw [rvERealVaR_of_neg (κ ∘ₘ ν) hα0]
    refine le_antisymm bot_le ?_
    refine iInf_le_of_le (fun _ : E ↦ (0 : I)) <|
      iInf_le_of_le measurable_const <|
        iInf_le_of_le (by simpa using hα0) ?_
    simp
  · rcases lt_or_ge α 1 with hα1 | hα1
    · refine le_antisymm ?_ ?_
      · refine le_iInf fun η ↦ le_iInf fun hη ↦ le_iInf fun hαη ↦ ?_
        refine ereal_le_of_forall_lt_coe fun z hz ↦ ?_
        have hs : MeasurableSet {ω | Z ω < (z : EReal)} := hZ measurableSet_Iio
        have hle_pt : ∀ y : E, (η y : ℝ) ≤ (κ y).real {ω | Z ω < (z : EReal)} := fun y ↦ by
          rcases eq_or_lt_of_le (unitInterval.nonneg (η y)) with hy0 | hy0
          · rw [← hy0]; exact measureReal_nonneg
          · have hlt_y : rvERealVaR (κ y) (η y : ℝ) Z < (z : EReal) :=
              (le_iSup₂_of_le y hy0 le_rfl).trans_lt hz
            have hη1 : (η y : ℝ) < 1 := by
              by_contra! h1
              rw [rvERealVaR_of_one_le (κ y) h1] at hlt_y
              exact not_top_lt hlt_y
            exact ((rvERealVaR_lt_coe_iff (κ y) hη1 Z).mp hlt_y).le
        have hlt_bind : α < (κ ∘ₘ ν).real {ω | Z ω < (z : EReal)} := by
          rw [measureReal_bind_eq_integral ν κ hs]
          exact hαη.trans_le (integral_mono (integrable_unitInterval_coe ν hη)
            (integrable_kernel_measureReal ν κ hs) hle_pt)
        exact ((rvERealVaR_lt_coe_iff (κ ∘ₘ ν) hα1 Z).mpr hlt_bind).le
      · refine ereal_le_of_forall_lt_coe fun z hz ↦ ?_
        have hlt_p : α < (κ ∘ₘ ν).real {ω | Z ω < (z : EReal)} :=
          (rvERealVaR_lt_coe_iff (κ ∘ₘ ν) hα1 Z).mp hz
        set p : ℝ := (κ ∘ₘ ν).real {ω | Z ω < (z : EReal)}
        have hp_pos : 0 < p := hα0.trans_lt hlt_p
        set c : ℝ := (α / p + 1) / 2
        have hc0 : 0 ≤ c := by
          have : 0 ≤ α / p := div_nonneg hα0 hp_pos.le
          dsimp only [c]; linarith
        have hc1 : c < 1 := by
          have : α / p < 1 := (div_lt_one hp_pos).mpr hlt_p
          dsimp only [c]; linarith
        let s : Set Ω := {ω | Z ω < (z : EReal)}
        have hs : MeasurableSet s := hZ measurableSet_Iio
        let η : E → I := fun y ↦ ⟨c * (κ y).real s, mul_nonneg hc0 measureReal_nonneg,
          (mul_le_mul_of_nonneg_left measureReal_le_one hc0).trans (by linarith)⟩
        have hη_meas : Measurable η :=
          (measurable_const.mul (Kernel.measurable_coe κ hs).ennreal_toReal).subtype_mk
        have hη_int : α < ∫ y, (η y : ℝ) ∂ν := by
          have hint : ∫ y, (η y : ℝ) ∂ν = c * p := by
            change ∫ y, c * (κ y).real s ∂ν = c * (κ ∘ₘ ν).real s
            rw [integral_const_mul, measureReal_bind_eq_integral ν κ hs]
          rw [hint]
          have hcp : c * p = (α + p) / 2 := by
            dsimp only [c]
            field_simp [hp_pos.ne']
          linarith
        refine iInf_le_of_le η <| iInf_le_of_le hη_meas <| iInf_le_of_le hη_int ?_
        refine iSup₂_le fun y hy ↦ ?_
        have hky_pos : 0 < (κ y).real s := by
          by_contra! hle0
          have h0 : (κ y).real s = 0 := le_antisymm hle0 measureReal_nonneg
          have : (η y : ℝ) = 0 := by simp [η, h0]
          linarith
        have hηy_lt_ky : (η y : ℝ) < (κ y).real s := by
          change c * (κ y).real s < (κ y).real s
          nlinarith
        have hηy_lt1 : (η y : ℝ) < 1 := hηy_lt_ky.trans_le measureReal_le_one
        exact ((rvERealVaR_lt_coe_iff (κ y) hηy_lt1 Z).mpr hηy_lt_ky).le
    · rw [rvERealVaR_of_one_le (κ ∘ₘ ν) hα1]
      refine le_antisymm (le_iInf fun η ↦ le_iInf fun hη ↦ le_iInf fun hαη ↦ ?_) le_top
      have hle1 : ∫ y, (η y : ℝ) ∂ν ≤ 1 := by
        calc ∫ y, (η y : ℝ) ∂ν ≤ ∫ _ : E, (1 : ℝ) ∂ν :=
              integral_mono (integrable_unitInterval_coe ν hη) (integrable_const 1)
                fun y ↦ unitInterval.le_one (η y)
          _ = 1 := by simp
      linarith

/-- **Value-at-Risk Decomposition Theorem (regular conditional distribution, pointwise maximin).**
For a probability space `(Ω, P)`, random variables `X : Ω → Ω'` (into a nonempty standard Borel
space) and `Y : Ω → E`, and a measurable `f : Ω' → EReal`,
$$\mathrm{VaR}^P_\alpha[f(X)] =
  \sup_{\zeta \in \mathcal{Z}_\alpha(P_Y)}
    \inf_{y \in E} \mathrm{VaR}^{\mathrm{condDistrib}(X, Y, P)(y)}_{\zeta(y)}[f].$$ -/
theorem rvERealVaR_comp_eq_iSup_iInf_condDistrib {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ)
    {X : Ω → Ω'} {Y : Ω → E} {f : Ω' → EReal}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hf : Measurable f) :
    rvERealVaR P α (f ∘ X) =
      ⨆ ζ ∈ riskLevelBudget (P.map Y) α,
        ⨅ y : E, rvERealVaR (condDistrib X Y P y) (ζ y : ℝ) f := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← rvERealVaR_map P α hX hf, ← condDistrib_comp_map hY hX]
  exact rvERealVaR_bind_eq_iSup_iInf (P.map Y) (condDistrib X Y P) α hf

/-- **Value-at-Risk Decomposition Theorem (regular conditional distribution, essential-infimum
maximin).** -/
theorem rvERealVaR_comp_eq_iSup_essInf_condDistrib {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ)
    {X : Ω → Ω'} {Y : Ω → E} {f : Ω' → EReal}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hf : Measurable f) :
    rvERealVaR P α (f ∘ X) =
      ⨆ ζ ∈ riskLevelBudget (P.map Y) α,
        essInf (fun y ↦ rvERealVaR (condDistrib X Y P y) (ζ y : ℝ) f) (P.map Y) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← rvERealVaR_map P α hX hf, ← condDistrib_comp_map hY hX]
  exact rvERealVaR_bind_eq_iSup_essInf (P.map Y) (condDistrib X Y P) α hf

/-- **Value-at-Risk Decomposition Theorem (real random variable, regular conditional distribution,
pointwise maximin).** -/
theorem rvERealVaR_coe_eq_iSup_iInf_condDistrib {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ)
    {Z : Ω → ℝ} {Y : Ω → E} (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    rvERealVaR P α (fun ω ↦ (Z ω : EReal)) =
      ⨆ ζ ∈ riskLevelBudget (P.map Y) α, ⨅ y : E, erealVaR (condDistrib Z Y P y) (ζ y : ℝ) := by
  simpa only [erealVaR_eq_rvERealVaR, Function.comp_def] using
    rvERealVaR_comp_eq_iSup_iInf_condDistrib P α hZ hY measurable_coe_real_ereal

/-- **Value-at-Risk Decomposition Theorem (real random variable, regular conditional distribution,
essential-infimum maximin).** -/
theorem rvERealVaR_coe_eq_iSup_essInf_condDistrib {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (α : ℝ)
    {Z : Ω → ℝ} {Y : Ω → E} (hZ : AEMeasurable Z P) (hY : AEMeasurable Y P) :
    rvERealVaR P α (fun ω ↦ (Z ω : EReal)) =
      ⨆ ζ ∈ riskLevelBudget (P.map Y) α,
        essInf (fun y ↦ erealVaR (condDistrib Z Y P y) (ζ y : ℝ)) (P.map Y) := by
  simpa only [erealVaR_eq_rvERealVaR, Function.comp_def] using
    rvERealVaR_comp_eq_iSup_essInf_condDistrib P α hZ hY measurable_coe_real_ereal

end VaRDecomposition

/-! ### Conditional VaR Inequalities -/

section ConditionalVaRInequality

/-- **Conditional VaR Inequality (budget-level upper bound).** For any measurable risk-level
allocation `ζ : E → I` with expected level at least `α`, the unconditional Value-at-Risk of
`κ ∘ₘ ν` at level `α` is bounded above by the essential supremum of the conditional Value-at-Risk:
$$\mathrm{VaR}^{\kappa \circ_m \nu}_\alpha[Z] \le
  \operatorname*{ess\,sup}_{y \sim \nu} \mathrm{VaR}^{\kappa(y)}_{\zeta(y)}[Z].$$ -/
theorem rvERealVaR_bind_le_essSup_of_le_integral {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) {ζ : E → I}
    (hζ : Measurable ζ) (hαζ : α ≤ ∫ y, (ζ y : ℝ) ∂ν) :
    rvERealVaR (κ ∘ₘ ν) α Z ≤ essSup (fun y ↦ rvERealVaR (κ y) (ζ y : ℝ) Z) ν := by
  rcases lt_or_ge α 1 with hα1 | hα1
  · refine ereal_le_of_forall_lt_coe fun z hz ↦ ?_
    have hs : MeasurableSet {ω | Z ω < (z : EReal)} := hZ measurableSet_Iio
    have hae_lt : ∀ᵐ y ∂ν, (ζ y : ℝ) < (κ y).real {ω | Z ω < (z : EReal)} := by
      filter_upwards [ae_le_essSup (f := fun y ↦ rvERealVaR (κ y) (ζ y : ℝ) Z) (μ := ν)] with y hy
      have hlt : rvERealVaR (κ y) (ζ y : ℝ) Z < (z : EReal) := hy.trans_lt hz
      have hζ1 : (ζ y : ℝ) < 1 := by
        by_contra! h1
        rw [rvERealVaR_of_one_le (κ y) h1] at hlt
        exact not_top_lt hlt
      exact (rvERealVaR_lt_coe_iff (κ y) hζ1 Z).mp hlt
    have hlt_bind : α < (κ ∘ₘ ν).real {ω | Z ω < (z : EReal)} := by
      rw [measureReal_bind_eq_integral ν κ hs]
      exact hαζ.trans_lt (integral_lt_integral_of_ae_lt (integrable_unitInterval_coe ν hζ)
        (integrable_kernel_measureReal ν κ hs) hae_lt)
    exact ((rvERealVaR_lt_coe_iff (κ ∘ₘ ν) hα1 Z).mpr hlt_bind).le
  · rw [rvERealVaR_of_one_le (κ ∘ₘ ν) hα1]
    have hnonneg : ∀ y : E, 0 ≤ 1 - (ζ y : ℝ) := fun y ↦ sub_nonneg.mpr (unitInterval.le_one (ζ y))
    have hint0 : ∫ y, (1 - (ζ y : ℝ)) ∂ν = 0 := by
      have hle0 : ∫ y, (1 - (ζ y : ℝ)) ∂ν ≤ 0 := by
        rw [integral_sub (integrable_const 1) (integrable_unitInterval_coe ν hζ)]
        simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
        linarith
      exact le_antisymm hle0 (integral_nonneg hnonneg)
    have hae_one : ∀ᵐ y ∂ν, (ζ y : ℝ) = 1 := by
      have h0 := (integral_eq_zero_iff_of_nonneg hnonneg
        ((integrable_const 1).sub (integrable_unitInterval_coe ν hζ))).mp hint0
      filter_upwards [h0] with y hy
      simp only [Pi.zero_apply] at hy
      linarith
    have hae_top : ∀ᵐ y ∂ν, rvERealVaR (κ y) (ζ y : ℝ) Z = ⊤ := by
      filter_upwards [hae_one] with y hy
      rw [hy, rvERealVaR_one]
    have htop : essSup (fun y ↦ rvERealVaR (κ y) (ζ y : ℝ) Z) ν = ⊤ := by
      refine top_unique ?_
      have hconst : essSup (fun _ : E ↦ (⊤ : EReal)) ν = ⊤ := essSup_const ⊤ (NeZero.ne ν)
      rw [← hconst]
      exact (essSup_congr_ae hae_top).ge
    rw [htop]

/-- **Conditional VaR Inequality (constant-level upper bound).** For any level `α ∈ [0, 1]`,
$$\mathrm{VaR}^{\kappa \circ_m \nu}_\alpha[Z] \le
  \operatorname*{ess\,sup}_{y \sim \nu} \mathrm{VaR}^{\kappa(y)}_\alpha[Z].$$ -/
theorem rvERealVaR_bind_le_essSup {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : I) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) (α : ℝ) Z ≤ essSup (fun y ↦ rvERealVaR (κ y) (α : ℝ) Z) ν :=
  rvERealVaR_bind_le_essSup_of_le_integral ν κ (α : ℝ) hZ measurable_const (by simp)

/-- **Conditional VaR Inequality (constant-level lower bound).** For any level `α ∈ [0, 1]`,
$$\operatorname*{ess\,inf}_{y \sim \nu} \mathrm{VaR}^{\kappa(y)}_\alpha[Z] \le
  \mathrm{VaR}^{\kappa \circ_m \nu}_\alpha[Z].$$ -/
theorem essInf_rvERealVaR_le_bind_const {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : I) {Z : Ω → EReal} (hZ : Measurable Z) :
    essInf (fun y ↦ rvERealVaR (κ y) (α : ℝ) Z) ν ≤ rvERealVaR (κ ∘ₘ ν) (α : ℝ) Z :=
  essInf_rvERealVaR_le_bind ν κ (α : ℝ) hZ (const_mem_riskLevelBudget ν α)

/-- **Iterated Conditional VaR Inequality (Markov kernel).** For any risk levels `β, γ ∈ [0, 1]`,
$$\mathrm{VaR}^{\kappa \circ_m \nu}_{\beta \gamma}[Z] \le
  \mathrm{VaR}^\nu_\beta\bigl[y \mapsto \mathrm{VaR}^{\kappa(y)}_\gamma[Z]\bigr].$$ -/
theorem rvERealVaR_bind_mul_le_rvERealVaR_rvERealVaR {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (β γ : I) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) ((β : ℝ) * (γ : ℝ)) Z ≤
      rvERealVaR ν (β : ℝ) (fun y ↦ rvERealVaR (κ y) (γ : ℝ) Z) := by
  rcases eq_or_lt_of_le (unitInterval.le_one β) with hβ1 | hβ1
  · rw [hβ1, rvERealVaR_one]; exact le_top
  · rcases eq_or_lt_of_le (unitInterval.le_one γ) with hγ1 | hγ1
    · simp only [hγ1, rvERealVaR_one]
      rw [rvERealVaR_const ν (unitInterval.nonneg β) hβ1 ⊤]
      exact le_top
    · have hβγ1 : (β : ℝ) * (γ : ℝ) < 1 :=
        (mul_le_mul_of_nonneg_left (unitInterval.le_one γ) (unitInterval.nonneg β)).trans_lt
          (by linarith)
      refine ereal_le_of_forall_lt_coe fun z hz ↦ ?_
      have hlt_ν : (β : ℝ) < ν.real {y | rvERealVaR (κ y) (γ : ℝ) Z < (z : EReal)} :=
        (rvERealVaR_lt_coe_iff ν hβ1 _).mp hz
      let s : Set Ω := {ω | Z ω < (z : EReal)}
      have hs : MeasurableSet s := hZ measurableSet_Iio
      let A : Set E := {y | (γ : ℝ) < (κ y).real s}
      have hA_eq : {y | rvERealVaR (κ y) (γ : ℝ) Z < (z : EReal)} = A := by
        ext y; exact rvERealVaR_lt_coe_iff (κ y) hγ1 Z
      rw [hA_eq] at hlt_ν
      have hA_meas : MeasurableSet A :=
        measurableSet_lt measurable_const (Kernel.measurable_coe κ hs).ennreal_toReal
      have hνA_pos : 0 < ν.real A := (unitInterval.nonneg β).trans_lt hlt_ν
      have hνA_ne : ν A ≠ 0 := by
        intro h0
        simp [measureReal_def, h0] at hνA_pos
      have : NeZero (ν.restrict A) := ⟨by simp [Measure.restrict_eq_zero, hνA_ne]⟩
      have hlt_intA : ∫ _ in A, (γ : ℝ) ∂ν < ∫ y in A, (κ y).real s ∂ν := by
        refine integral_lt_integral_of_ae_lt (integrable_const (γ : ℝ))
          (integrable_kernel_measureReal ν κ hs).integrableOn ?_
        rw [ae_restrict_iff' hA_meas]
        exact ae_of_all ν fun _ hy ↦ hy
      have hγA : (β : ℝ) * (γ : ℝ) ≤ ∫ _ in A, (γ : ℝ) ∂ν := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right hlt_ν.le (unitInterval.nonneg γ)
      have hintA_le : ∫ y in A, (κ y).real s ∂ν ≤ (κ ∘ₘ ν).real s := by
        rw [measureReal_bind_eq_integral ν κ hs]
        exact setIntegral_le_integral (integrable_kernel_measureReal ν κ hs)
          (ae_of_all ν fun _ ↦ measureReal_nonneg)
      exact ((rvERealVaR_lt_coe_iff (κ ∘ₘ ν) hβγ1 Z).mpr
        (hγA.trans_lt (hlt_intA.trans_le hintA_le))).le

/-- **Conditional VaR Inequality (regular conditional distribution, constant-level upper bound).**
-/
theorem rvERealVaR_comp_le_essSup_condDistrib {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (α : I)
    {X : Ω → Ω'} {Y : Ω → E} {f : Ω' → EReal}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hf : Measurable f) :
    rvERealVaR P (α : ℝ) (f ∘ X) ≤
      essSup (fun y ↦ rvERealVaR (condDistrib X Y P y) (α : ℝ) f) (P.map Y) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← rvERealVaR_map P (α : ℝ) hX hf, ← condDistrib_comp_map hY hX]
  exact rvERealVaR_bind_le_essSup (P.map Y) (condDistrib X Y P) α hf

/-- **Iterated Conditional VaR Inequality (regular conditional distribution).** -/
theorem rvERealVaR_comp_mul_le_rvERealVaR_condDistrib {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω'] [Nonempty Ω']
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P] (β γ : I)
    {X : Ω → Ω'} {Y : Ω → E} {f : Ω' → EReal}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hf : Measurable f) :
    rvERealVaR P ((β : ℝ) * (γ : ℝ)) (f ∘ X) ≤
      rvERealVaR (P.map Y) (β : ℝ) (fun y ↦ rvERealVaR (condDistrib X Y P y) (γ : ℝ) f) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  rw [← rvERealVaR_map P ((β : ℝ) * (γ : ℝ)) hX hf, ← condDistrib_comp_map hY hX]
  exact rvERealVaR_bind_mul_le_rvERealVaR_rvERealVaR (P.map Y) (condDistrib X Y P) β γ hf

end ConditionalVaRInequality

/-! ### Right-continuity from upper semicontinuity and monotonicity -/

/-- An upper semicontinuous function `g : E × α → β` that is non-decreasing in its second argument
is right-continuous in its second argument at every point. -/
theorem continuousWithinAt_Ici_of_upperSemicontinuous_monotone
    {E α β : Type*} [TopologicalSpace E] [TopologicalSpace α] [LinearOrder α]
    [TopologicalSpace β] [LinearOrder β] [OrderTopology β]
    {g : E × α → β} (husc : UpperSemicontinuous g)
    (hmono : ∀ x : E, Monotone (fun t ↦ g (x, t))) (x : E) (t : α) :
    ContinuousWithinAt (fun s ↦ g (x, s)) (Ici t) t := by
  rw [continuousWithinAt_iff_lower_upperSemicontinuousWithinAt]
  exact ⟨fun y hy ↦ by
      filter_upwards [self_mem_nhdsWithin] with s hs using hy.trans_le (hmono x hs),
    fun y hy ↦ nhdsWithin_le_nhds
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (husc (x, t) y hy))⟩

/-! ### Quantile family class and the Quantile Transform Lemma -/

section QuantileTransform

/-- The canonical uniform probability measure on `unitInterval` (`I = Set.Icc (0 : ℝ) 1`),
defined as the pushforward of Lebesgue measure restricted to `[0, 1]` along `Set.projIcc`. -/
noncomputable def uniformUnitInterval : Measure I :=
  (volume.restrict (Icc (0 : ℝ) 1)).map (Set.projIcc (0 : ℝ) 1 zero_le_one)

instance isProbabilityMeasure_uniformUnitInterval : IsProbabilityMeasure uniformUnitInterval := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  exact (Measure.isProbabilityMeasure_map_iff
    continuous_projIcc.measurable.aemeasurable).mpr inferInstance

/-- Pushing `uniformUnitInterval` forward along `Subtype.val : I → ℝ` recovers Lebesgue measure
restricted to `[0, 1]`. -/
theorem uniformUnitInterval_map_coe :
    uniformUnitInterval.map (fun t : I ↦ (t : ℝ)) = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformUnitInterval, Measure.map_map measurable_subtype_coe continuous_projIcc.measurable]
  have hae : (Subtype.val ∘ Set.projIcc (0 : ℝ) 1 zero_le_one) =ᵐ[volume.restrict (Icc 0 1)]
      id := by
    change ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all volume fun x hx ↦ congr_arg Subtype.val (Set.projIcc_of_mem zero_le_one hx)
  rw [Measure.map_congr hae, Measure.map_id]

private lemma measureReal_lt_of_map_coe_eq_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {U : Ω → I} (hUm : AEMeasurable U P)
    (hU : P.map (fun ω ↦ (U ω : ℝ)) = volume.restrict (Icc (0 : ℝ) 1)) (t : I) :
    P.real {ω | U ω < t} = (t : ℝ) := by
  have hmap : P.real {ω | U ω < t} = (P.map (fun ω ↦ (U ω : ℝ))).real (Iio (t : ℝ)) := by
    have hm : AEMeasurable (fun ω ↦ (U ω : ℝ)) P :=
      measurable_subtype_coe.comp_aemeasurable hUm
    rw [map_measureReal_apply_of_aemeasurable hm measurableSet_Iio]
    rfl
  rw [hmap, hU, measureReal_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Iio (t : ℝ) ∩ Icc (0 : ℝ) 1 = Ico (0 : ℝ) (t : ℝ) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨hxt, h0x, _⟩ ↦ ⟨h0x, hxt⟩,
      fun ⟨h0x, hxt⟩ ↦ ⟨hxt, h0x, hxt.le.trans (unitInterval.le_one t)⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (unitInterval.nonneg t)]

/-- Under `uniformUnitInterval`, the probability of `[0, t)` equals `t`. -/
theorem uniformUnitInterval_real_Iio (t : I) :
    uniformUnitInterval.real (Iio t) = (t : ℝ) :=
  measureReal_lt_of_map_coe_eq_uniform uniformUnitInterval aemeasurable_id
    uniformUnitInterval_map_coe t

/-- **One-dimensional Quantile Transform Lemma (interior levels).** If `f : [0, 1] → EReal` is
nondecreasing and right-continuous and `U : Ω → [0, 1]` is uniformly distributed on `[0, 1]`,
then `rvERealVaR P β (f ∘ U) = f β` for every `β ∈ [0, 1)`. -/
theorem rvERealVaR_comp_uniform_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → I} (hUm : AEMeasurable U P)
    (hU : P.map (fun ω ↦ (U ω : ℝ)) = volume.restrict (Icc (0 : ℝ) 1))
    {f : I → EReal} (hmono : Monotone f)
    (hrc : ∀ t : I, ContinuousWithinAt f (Ici t) t) {β : I} (hβ : (β : ℝ) < 1) :
    rvERealVaR P (β : ℝ) (f ∘ U) = f β := by
  refine ereal_eq_of_coe_le_iff fun z ↦ ?_
  rw [coe_le_rvERealVaR_iff P hβ (f ∘ U)]
  refine ⟨fun hle ↦ ?_, fun hz ↦ ?_⟩
  · by_contra! hlt
    have hev : f ⁻¹' Iio (z : EReal) ∈ 𝓝[Ici β] β := hrc β (isOpen_Iio.mem_nhds hlt)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let γval : ℝ := min ((β : ℝ) + ε / 2) 1
    have hβγ : (β : ℝ) < γval := lt_min (by linarith) hβ
    let γ : I := ⟨γval, (unitInterval.nonneg β).trans hβγ.le, min_le_right _ _⟩
    have hsub : {ω | U ω < γ} ⊆ {ω | f (U ω) < (z : EReal)} := fun ω hω ↦ by
      rcases lt_or_ge (U ω) β with hltβ | hgeβ
      · exact (hmono hltβ.le).trans_lt hlt
      · refine hball ⟨?_, hgeβ⟩
        have hge_coe : (β : ℝ) ≤ (U ω : ℝ) := hgeβ
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge_coe)]
        have hlt_γ : (U ω : ℝ) < γval := hω
        have hle_half : γval ≤ (β : ℝ) + ε / 2 := min_le_left _ _
        linarith
    have hmeas_lt : (γ : ℝ) ≤ P.real {ω | f (U ω) < (z : EReal)} := by
      rw [← measureReal_lt_of_map_coe_eq_uniform P hUm hU γ]
      exact measureReal_mono hsub
    have hγ_gt : (β : ℝ) < (γ : ℝ) := hβγ
    simp only [Function.comp_apply] at hle
    linarith
  · have hsub : {ω | f (U ω) < (z : EReal)} ⊆ {ω | U ω < β} := fun ω hω ↦ by
      by_contra hnot
      have hge : β ≤ U ω := not_lt.mp hnot
      exact (hz.trans (hmono hge)).not_gt hω
    calc P.real {ω | f (U ω) < (z : EReal)} ≤ P.real {ω | U ω < β} := measureReal_mono hsub
      _ = (β : ℝ) := measureReal_lt_of_map_coe_eq_uniform P hUm hU β

/-- **One-dimensional Quantile Transform Lemma (all levels in `[0, 1]`).** If `f : [0, 1] → EReal`
is nondecreasing, right-continuous, and satisfies `f 1 = ⊤`, and `U : Ω → [0, 1]` is uniformly
distributed on `[0, 1]`, then `rvERealVaR P β (f ∘ U) = f β` for every `β ∈ [0, 1]`. -/
theorem rvERealVaR_comp_uniform {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {U : Ω → I} (hUm : AEMeasurable U P)
    (hU : P.map (fun ω ↦ (U ω : ℝ)) = volume.restrict (Icc (0 : ℝ) 1))
    {f : I → EReal} (hmono : Monotone f)
    (hrc : ∀ t : I, ContinuousWithinAt f (Ici t) t) (hf1 : f 1 = ⊤) (β : I) :
    rvERealVaR P (β : ℝ) (f ∘ U) = f β := by
  rcases eq_or_lt_of_le (unitInterval.le_one β) with hβ1 | hβ1
  · have hβ_eq : β = 1 := Subtype.ext hβ1
    rw [hβ1, rvERealVaR_one, hβ_eq, hf1]
  · exact rvERealVaR_comp_uniform_of_lt_one P hUm hU hmono hrc hβ1

/-- Under `uniformUnitInterval`, `rvERealVaR` of a monotone right-continuous map `f : I → EReal`
with `f 1 = ⊤` recovers `f` at every level `β : I`. -/
theorem rvERealVaR_uniformUnitInterval {f : I → EReal} (hmono : Monotone f)
    (hrc : ∀ t : I, ContinuousWithinAt f (Ici t) t) (hf1 : f 1 = ⊤) (β : I) :
    rvERealVaR uniformUnitInterval (β : ℝ) f = f β :=
  rvERealVaR_comp_uniform uniformUnitInterval aemeasurable_id uniformUnitInterval_map_coe
    hmono hrc hf1 β

/-- The quantile family class $\mathcal{U}(E \times [0, 1])$: jointly measurable maps
`g : E × [0, 1] → EReal` that are nondecreasing and right-continuous in the risk-level coordinate
with terminal value `g (x, 1) = ⊤`. -/
structure IsQuantileFamily {E : Type*} [MeasurableSpace E] (g : E × I → EReal) : Prop where
  /-- `g` is jointly measurable on `E × [0, 1]`. -/
  measurable : Measurable g
  /-- For each `x ∈ E`, `t ↦ g (x, t)` is nondecreasing on `[0, 1]`. -/
  monotone : ∀ x : E, Monotone (fun t : I ↦ g (x, t))
  /-- For each `x ∈ E` and `t ∈ [0, 1]`, `s ↦ g (x, s)` is right-continuous at `t`. -/
  continuousWithinAt_Ici :
    ∀ x : E, ∀ t : I, ContinuousWithinAt (fun s : I ↦ g (x, s)) (Ici t) t
  /-- Terminal risk level condition `g (x, 1) = ⊤`. -/
  apply_one : ∀ x : E, g (x, 1) = ⊤

/-- An upper semicontinuous function `g : E × [0, 1] → EReal` that is nondecreasing in its second
argument and satisfies `g (x, 1) = ⊤` belongs to the quantile family class
$\mathcal{U}(E \times [0, 1])$. -/
theorem IsQuantileFamily.of_upperSemicontinuous {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace (E × I)]
    {g : E × I → EReal} (husc : UpperSemicontinuous g)
    (hmono : ∀ x : E, Monotone (fun t : I ↦ g (x, t))) (h1 : ∀ x : E, g (x, 1) = ⊤) :
    IsQuantileFamily g where
  measurable := measurable_of_Iio fun c ↦ (husc.isOpen_preimage c).measurableSet
  monotone := hmono
  continuousWithinAt_Ici := fun x t ↦
    continuousWithinAt_Ici_of_upperSemicontinuous_monotone husc hmono x t
  apply_one := h1

/-- For any Markov kernel `κ : Kernel E Ω` and measurable `Z : Ω → EReal`, the conditional
Value-at-Risk map `(y, t) ↦ rvERealVaR (κ y) t Z` belongs to $\mathcal{U}(E \times [0, 1])$. -/
theorem isQuantileFamily_rvERealVaR_kernel {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (κ : Kernel E Ω) [IsMarkovKernel κ] {Z : Ω → EReal} (hZ : Measurable Z) :
    IsQuantileFamily (fun p : E × I ↦ rvERealVaR (κ p.1) (p.2 : ℝ) Z) where
  measurable := by
    refine measurable_of_Ici fun c ↦ ?_
    induction c using EReal.rec with
    | bot => simp
    | coe z =>
      have hset :
          (fun p : E × I ↦ rvERealVaR (κ p.1) (p.2 : ℝ) Z) ⁻¹' Ici (z : EReal) =
            {p : E × I | (p.2 : ℝ) = 1} ∪
              ({p : E × I | (p.2 : ℝ) < 1} ∩
                {p : E × I | (κ p.1).real {ω | Z ω < (z : EReal)} ≤ (p.2 : ℝ)}) := by
        ext p
        simp only [mem_preimage, mem_Ici, mem_union, mem_inter_iff, mem_ofPred_eq]
        rcases eq_or_lt_of_le (unitInterval.le_one p.2) with hp1 | hp1
        · simp [hp1]
        · simp only [hp1.ne, hp1, false_or, true_and]
          exact coe_le_rvERealVaR_iff (κ p.1) hp1 Z
      rw [hset]
      have hmeas_t : Measurable fun p : E × I ↦ (p.2 : ℝ) :=
        measurable_subtype_coe.comp measurable_snd
      have hmeas_k : Measurable fun p : E × I ↦ (κ p.1).real {ω | Z ω < (z : EReal)} :=
        ((Kernel.measurable_coe κ (hZ measurableSet_Iio)).ennreal_toReal).comp measurable_fst
      exact (measurableSet_eq_fun hmeas_t measurable_const).union
        ((measurableSet_lt hmeas_t measurable_const).inter (measurableSet_le hmeas_k hmeas_t))
    | top =>
      have hset :
          (fun p : E × I ↦ rvERealVaR (κ p.1) (p.2 : ℝ) Z) ⁻¹' Ici ⊤ =
            ⋂ n : ℕ, {p : E × I | ((n : ℝ) : EReal) ≤ rvERealVaR (κ p.1) (p.2 : ℝ) Z} := by
        ext p
        simp only [mem_preimage, mem_Ici, top_le_iff, mem_iInter, mem_ofPred_eq]
        refine ⟨fun hp _ ↦ hp ▸ le_top, fun h ↦ ?_⟩
        cases hv : rvERealVaR (κ p.1) (p.2 : ℝ) Z using EReal.rec with
        | top => rfl
        | bot => exact absurd (h 0) (by simp [hv])
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_gt r
          have hle := h n
          rw [hv, EReal.coe_le_coe_iff] at hle
          linarith
      rw [hset]
      refine MeasurableSet.iInter fun n ↦ ?_
      have hset_n :
          {p : E × I | ((n : ℝ) : EReal) ≤ rvERealVaR (κ p.1) (p.2 : ℝ) Z} =
            {p : E × I | (p.2 : ℝ) = 1} ∪
              ({p : E × I | (p.2 : ℝ) < 1} ∩
                {p : E × I | (κ p.1).real {ω | Z ω < ((n : ℝ) : EReal)} ≤ (p.2 : ℝ)}) := by
        ext p
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
        rcases eq_or_lt_of_le (unitInterval.le_one p.2) with hp1 | hp1
        · simp [hp1]
        · simp only [hp1.ne, hp1, false_or, true_and]
          exact coe_le_rvERealVaR_iff (κ p.1) hp1 Z
      rw [hset_n]
      have hmeas_t : Measurable fun p : E × I ↦ (p.2 : ℝ) :=
        measurable_subtype_coe.comp measurable_snd
      have hmeas_k : Measurable fun p : E × I ↦ (κ p.1).real {ω | Z ω < ((n : ℝ) : EReal)} :=
        ((Kernel.measurable_coe κ (hZ measurableSet_Iio)).ennreal_toReal).comp measurable_fst
      exact (measurableSet_eq_fun hmeas_t measurable_const).union
        ((measurableSet_lt hmeas_t measurable_const).inter (measurableSet_le hmeas_k hmeas_t))
  monotone := fun y _ _ h ↦ monotone_rvERealVaR (κ y) Z h
  continuousWithinAt_Ici := fun y t ↦ continuousWithinAt_rvERealVaR_Ici (κ y) Z t
  apply_one := fun y ↦ rvERealVaR_one (κ y) Z

private lemma rvERealVaR_dirac_prod_uniform {E : Type*} [MeasurableSpace E]
    {g : E × I → EReal} (hg : IsQuantileFamily g) (y : E) (t : I) :
    rvERealVaR ((Measure.dirac y).prod uniformUnitInterval) (t : ℝ) g = g (y, t) := by
  have hm : Measurable (fun u : I ↦ (y, u)) := measurable_const.prodMk measurable_id
  have hprod : (Measure.dirac y).prod uniformUnitInterval =
      uniformUnitInterval.map (fun u : I ↦ (y, u)) := by
    ext s hs
    rw [Measure.prod_apply hs, lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.map_apply hm hs]
  rw [hprod, rvERealVaR_map uniformUnitInterval (t : ℝ) hm.aemeasurable hg.measurable]
  exact rvERealVaR_uniformUnitInterval (hg.monotone y) (hg.continuousWithinAt_Ici y)
    (hg.apply_one y) t

/-- **Quantile Transform Lemma (product-measure form, pointwise maximin).** For any probability
measure `ν` on `E`, any quantile family `g ∈ U(E × [0, 1])`, and any real risk level `α`,
$$\mathrm{VaR}^{\nu \otimes \mathrm{Unif}[0, 1]}_\alpha[g] =
  \sup_{\zeta \in \mathcal{Z}_\alpha(\nu)} \inf_{y \in E} g(y, \zeta(y)).$$ -/
theorem rvERealVaR_prod_uniformUnitInterval_eq_iSup_iInf {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {g : E × I → EReal} (hg : IsQuantileFamily g)
    (α : ℝ) :
    rvERealVaR (ν.prod uniformUnitInterval) α g =
      ⨆ ζ ∈ riskLevelBudget ν α, ⨅ y : E, g (y, ζ y) := by
  rw [← Measure.compProd_const, Measure.compProd_eq_comp_prod,
    rvERealVaR_bind_eq_iSup_iInf ν (Kernel.id ×ₖ Kernel.const E uniformUnitInterval) α
      hg.measurable]
  refine iSup_congr fun ζ ↦ iSup_congr fun _ ↦ iInf_congr fun y ↦ ?_
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  exact rvERealVaR_dirac_prod_uniform hg y (ζ y)

/-- **Quantile Transform Lemma (product-measure form, essential-infimum maximin).** For any
probability measure `ν` on `E`, any quantile family `g ∈ U(E × [0, 1])`, and any real risk level
`α`,
$$\mathrm{VaR}^{\nu \otimes \mathrm{Unif}[0, 1]}_\alpha[g] =
  \sup_{\zeta \in \mathcal{Z}_\alpha(\nu)}
    \operatorname*{ess\,inf}_{y \sim \nu} g(y, \zeta(y)).$$ -/
theorem rvERealVaR_prod_uniformUnitInterval_eq_iSup_essInf {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] {g : E × I → EReal} (hg : IsQuantileFamily g)
    (α : ℝ) :
    rvERealVaR (ν.prod uniformUnitInterval) α g =
      ⨆ ζ ∈ riskLevelBudget ν α, essInf (fun y ↦ g (y, ζ y)) ν := by
  rw [← Measure.compProd_const, Measure.compProd_eq_comp_prod,
    rvERealVaR_bind_eq_iSup_essInf ν (Kernel.id ×ₖ Kernel.const E uniformUnitInterval) α
      hg.measurable]
  refine iSup_congr fun ζ ↦ iSup_congr fun _ ↦ ?_
  congr 1; ext y
  rw [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  exact rvERealVaR_dirac_prod_uniform hg y (ζ y)

private lemma map_eq_uniformUnitInterval_of_map_coe {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {U : Ω → I} (hUm : AEMeasurable U P)
    (hU : P.map (fun ω ↦ (U ω : ℝ)) = volume.restrict (Icc (0 : ℝ) 1)) :
    P.map U = uniformUnitInterval := by
  have hcomp : (Set.projIcc (0 : ℝ) 1 zero_le_one) ∘ (fun ω ↦ (U ω : ℝ)) = U := by
    funext ω
    exact Set.projIcc_val zero_le_one (U ω)
  have hm_coe : AEMeasurable (fun ω ↦ (U ω : ℝ)) P :=
    measurable_subtype_coe.comp_aemeasurable hUm
  rw [uniformUnitInterval, ← hU,
    AEMeasurable.map_map_of_aemeasurable continuous_projIcc.measurable.aemeasurable hm_coe, hcomp]

/-- **Quantile Transform Lemma (independent random variables, pointwise maximin).** If `Y : Ω → E`
and `U : Ω → [0, 1]` are independent under a probability measure `P` with `U` uniformly
distributed on `[0, 1]`, then for every quantile family `g ∈ U(E × [0, 1])` and every `α : ℝ`,
$$\mathrm{VaR}^P_\alpha[g(Y, U)] =
  \sup_{\zeta \in \mathcal{Z}_\alpha(P_Y)} \inf_{y \in E} g(y, \zeta(y)).$$ -/
theorem rvERealVaR_quantileTransform_eq_iSup_iInf {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → E} {U : Ω → I}
    (hY : AEMeasurable Y P) (hUm : AEMeasurable U P) (hindep : IndepFun Y U P)
    (hU : P.map (fun ω ↦ (U ω : ℝ)) = volume.restrict (Icc (0 : ℝ) 1))
    {g : E × I → EReal} (hg : IsQuantileFamily g) (α : ℝ) :
    rvERealVaR P α (fun ω ↦ g (Y ω, U ω)) =
      ⨆ ζ ∈ riskLevelBudget (P.map Y) α, ⨅ y : E, g (y, ζ y) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hmap : P.map (fun ω ↦ (Y ω, U ω)) = (P.map Y).prod uniformUnitInterval := by
    rw [hindep.map_prod_eq_prod_map_map hY hUm, map_eq_uniformUnitInterval_of_map_coe hUm hU]
  calc rvERealVaR P α (fun ω ↦ g (Y ω, U ω))
      = rvERealVaR (P.map (fun ω ↦ (Y ω, U ω))) α g :=
        (rvERealVaR_map P α (hY.prodMk hUm) hg.measurable).symm
    _ = rvERealVaR ((P.map Y).prod uniformUnitInterval) α g := by rw [hmap]
    _ = ⨆ ζ ∈ riskLevelBudget (P.map Y) α, ⨅ y : E, g (y, ζ y) :=
        rvERealVaR_prod_uniformUnitInterval_eq_iSup_iInf (P.map Y) hg α

/-- **Quantile Transform Lemma (independent random variables, essential-infimum maximin).** -/
theorem rvERealVaR_quantileTransform_eq_iSup_essInf {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] {Y : Ω → E} {U : Ω → I}
    (hY : AEMeasurable Y P) (hUm : AEMeasurable U P) (hindep : IndepFun Y U P)
    (hU : P.map (fun ω ↦ (U ω : ℝ)) = volume.restrict (Icc (0 : ℝ) 1))
    {g : E × I → EReal} (hg : IsQuantileFamily g) (α : ℝ) :
    rvERealVaR P α (fun ω ↦ g (Y ω, U ω)) =
      ⨆ ζ ∈ riskLevelBudget (P.map Y) α, essInf (fun y ↦ g (y, ζ y)) (P.map Y) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hmap : P.map (fun ω ↦ (Y ω, U ω)) = (P.map Y).prod uniformUnitInterval := by
    rw [hindep.map_prod_eq_prod_map_map hY hUm, map_eq_uniformUnitInterval_of_map_coe hUm hU]
  calc rvERealVaR P α (fun ω ↦ g (Y ω, U ω))
      = rvERealVaR (P.map (fun ω ↦ (Y ω, U ω))) α g :=
        (rvERealVaR_map P α (hY.prodMk hUm) hg.measurable).symm
    _ = rvERealVaR ((P.map Y).prod uniformUnitInterval) α g := by rw [hmap]
    _ = ⨆ ζ ∈ riskLevelBudget (P.map Y) α, essInf (fun y ↦ g (y, ζ y)) (P.map Y) :=
        rvERealVaR_prod_uniformUnitInterval_eq_iSup_essInf (P.map Y) hg α

/-- Combining the Value-at-Risk Decomposition Theorem and the Quantile Transform Lemma: the
unconditional Value-at-Risk of `Z` under `κ ∘ₘ ν` equals the Value-at-Risk of its conditional
quantile family `(y, t) ↦ rvERealVaR (κ y) t Z` under `ν ⊗ Unif[0, 1]`. -/
theorem rvERealVaR_bind_eq_prod_uniformUnitInterval {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (κ : Kernel E Ω) [IsMarkovKernel κ]
    (α : ℝ) {Z : Ω → EReal} (hZ : Measurable Z) :
    rvERealVaR (κ ∘ₘ ν) α Z =
      rvERealVaR (ν.prod uniformUnitInterval) α (fun p : E × I ↦ rvERealVaR (κ p.1) (p.2 : ℝ) Z) :=
  (rvERealVaR_bind_eq_iSup_iInf ν κ α hZ).trans
    (rvERealVaR_prod_uniformUnitInterval_eq_iSup_iInf ν
      (isQuantileFamily_rvERealVaR_kernel κ hZ) α).symm

end QuantileTransform

end ProbabilityTheory
