module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Power

import PaperLib.MeasureTheory.Measure.Lattice
import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Map

/-!
# Total-Variation Duality, Translation Overlap, and Hawkes's Regularity Criterion

This module develops variational duality, functoriality, and translation-overlap theory for
`MeasureTheory.etvDist` / `MeasureTheory.tvDist` and additive measure convolution
(`MeasureTheory.Measure.conv`, `MeasureTheory.Measure.convolutionPower`), together with Euclidean
Householder alignment, uniform ball-overlap positivity for measures with nontrivial absolutely
continuous component, and Hawkes's criterion characterizing absolute continuity via translation
continuity of integrals.

## Main declarations

- **Variational duality and functoriality**: `abs_integral_sub_le_mul_tvDist`,
  `sSup_abs_integral_sub_eq_tvDist`, `etvDist_map_eq_of_measurableEquiv`,
  `tvDist_map_eq_of_measurableEquiv`, `etvDist_bind_le`, `tvDist_bind_le`,
  `etvDist_conv_right_le`, `tvDist_conv_right_le`, `etvDist_conv_left_le`,
  `tvDist_conv_left_le`, `etvDist_dirac_conv_dirac_conv`, `tvDist_dirac_conv_dirac_conv`,
  `etvDist_dirac_conv_self_neg`, `tvDist_dirac_conv_self_neg`, `etvDist_dirac_dirac`,
  `tvDist_dirac_dirac`, `etvDist_sum_le_tsum`, `tvDist_sum_le_tsum`,
  `etvDist_conv_left_le_lintegral`, `tvDist_conv_left_le_integral`.
- **Translation-overlap lattice identities**: `Measure.inf_map_of_measurableEquiv`,
  `Measure.dirac_conv_inf_dirac_neg_conv`, `Measure.dirac_neg_conv_inf_dirac_conv`,
  `Measure.inf_dirac_conv_comm`, `Measure.inf_dirac_conv_real_univ_eq`,
  `Measure.inf_dirac_conv_real_univ_pos_iff_tvDist_lt`.
- **Euclidean Householder alignment**: `euclidFirstBasis`, `euclidAlignFirstBasis`,
  `euclidAlignFirstBasis_apply_self`, `measurePreserving_euclidAlignFirstBasis`,
  `map_convolutionPower_linearIsometryEquiv`, `etvDist_dirac_conv_eq_euclidAlignFirstBasis`,
  `tvDist_dirac_conv_eq_euclidAlignFirstBasis`, `map_inf_dirac_conv_euclidAlignFirstBasis`,
  `inf_dirac_conv_eq_euclidAlignFirstBasis`.
- **Absolutely continuous part, ball-overlap positivity, and Hawkes's theorem**: `Measure.absPart`,
  `Measure.absPart_le`, `Measure.absPart_absolutelyContinuous`, `Measure.singularPart_add_absPart`,
  `Measure.absPart_eq_zero_iff_mutuallySingular`,
  `Measure.absPart_ne_zero_iff_not_mutuallySingular`, `Measure.absPart_dirac_conv_ne_zero_iff`,
  `Measure.absPart_conv_ne_zero_of_absPart_ne_zero`,
  `Measure.absPart_conv_ne_zero_of_absPart_ne_zero_left`,
  `continuous_tvDist_dirac_conv_of_absolutelyContinuous`,
  `exists_closedBall_pos_inf_dirac_conv_of_absPart_ne_zero`,
  `exists_closedBall_pos_sInf_inf_dirac_conv_of_absPart_ne_zero`,
  `continuous_integral_add_of_absolutelyContinuous`,
  `absolutelyContinuous_of_continuous_integral_indicator_add`.
- **Witnesses**: `exists_closedBall_pos_inf_dirac_conv_unitBall_real`,
  `not_exists_closedBall_pos_inf_dirac_conv_dirac_zero_real`,
  `not_continuous_integral_indicator_add_dirac_zero_real`.
-/

public section

noncomputable section

open Filter Set ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### 1. Variational duality and functoriality of `etvDist` and `tvDist` -/

section TVDuality

variable {α : Type*} [MeasurableSpace α]

private lemma integral_sub_eq_sub_inf {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hbound : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      ∫ x, f x ∂(μ - (μ ⊓ ν)) - ∫ x, f x ∂(ν - (μ ⊓ ν)) := by
  have : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hint (ρ : Measure α) [IsFiniteMeasure ρ] : Integrable f ρ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
  have h1 : ∫ x, f x ∂μ = ∫ x, f x ∂(μ - (μ ⊓ ν)) + ∫ x, f x ∂(μ ⊓ ν) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : μ ⊓ ν ≤ μ)]
    exact integral_add_measure (hint _) (hint _)
  have h2 : ∫ x, f x ∂ν = ∫ x, f x ∂(ν - (μ ⊓ ν)) + ∫ x, f x ∂(μ ⊓ ν) := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_right : μ ⊓ ν ≤ ν)]
    exact integral_add_measure (hint _) (hint _)
  linarith

/-- **Variational upper bound for total variation**: for finite measures `μ, ν` and measurable
`f : α → ℝ` with `∀ x, |f x| ≤ C`, `|∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C * tvDist μ ν`. -/
theorem abs_integral_sub_le_mul_tvDist {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hbound : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ C * tvDist μ ν := by
  have hb (ρ : Measure α) [IsFiniteMeasure ρ] : |∫ x, f x ∂ρ| ≤ C * ρ.real univ := by
    have hint : Integrable f ρ := Integrable.of_bound hf.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)
    calc |∫ x, f x ∂ρ| ≤ ∫ x, |f x| ∂ρ := abs_integral_le_integral_abs
      _ ≤ ∫ _, C ∂ρ := integral_mono hint.abs (integrable_const C) hbound
      _ = C * ρ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  rw [integral_sub_eq_sub_inf hf hbound, ProbabilityTheory.tvDist_eq_sub_inf_real_univ_add, mul_add]
  exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))

/-- **Variational duality for total variation**: for finite measures `μ, ν`, `tvDist μ ν` equals the
supremum of `|∫ x, f x ∂μ - ∫ x, f x ∂ν|` over measurable `f : α → ℝ` with `∀ x, |f x| ≤ 1`. -/
theorem sSup_abs_integral_sub_eq_tvDist (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    tvDist μ ν =
      sSup { r : ℝ | ∃ f : α → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧
        r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| } := by
  let S : Set ℝ :=
    { r : ℝ | ∃ f : α → ℝ, Measurable f ∧ (∀ x, |f x| ≤ 1) ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν| }
  have hle : ∀ r ∈ S, r ≤ tvDist μ ν := by
    rintro _ ⟨f, hf, hbound, rfl⟩; simpa using abs_integral_sub_le_mul_tvDist hf hbound
  have hmem : tvDist μ ν ∈ S := by
    obtain ⟨H, hH, hμ'H, hν'Hc⟩ := ProbabilityTheory.mutuallySingular_sub_inf (μ := μ) (ν := ν)
    classical
    let f : α → ℝ := fun x ↦ if x ∈ H then -1 else 1
    have hf : Measurable f := Measurable.ite hH measurable_const measurable_const
    have hbound : ∀ x, |f x| ≤ 1 := fun x ↦ by by_cases hx : x ∈ H <;> simp [f, hx]
    have hμ'_int : ∫ x, f x ∂(μ - (μ ⊓ ν)) = (μ - (μ ⊓ ν)).real univ := by
      have hae : f =ᵐ[μ - (μ ⊓ ν)] fun _ ↦ (1 : ℝ) := by
        filter_upwards [compl_mem_ae_iff.2 hμ'H] with x hx; exact ite_eq_right fun h ↦ (hx h).elim
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
    have hν'_int : ∫ x, f x ∂(ν - (μ ⊓ ν)) = -(ν - (μ ⊓ ν)).real univ := by
      have hae : f =ᵐ[ν - (μ ⊓ ν)] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [mem_ae_iff.2 hν'Hc] with x hx; simp [f, hx]
      rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_neg, mul_one]
    refine ⟨f, hf, hbound, ?_⟩
    rw [integral_sub_eq_sub_inf hf hbound, hμ'_int, hν'_int, sub_neg_eq_add,
      ← ProbabilityTheory.tvDist_eq_sub_inf_real_univ_add, abs_of_nonneg tvDist_nonneg]
  exact le_antisymm (le_csSup ⟨tvDist μ ν, hle⟩ hmem) (csSup_le ⟨tvDist μ ν, hmem⟩ hle)

end TVDuality

section TVFunctoriality

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

private lemma etvDist_le_of_sub_inf_bound {μ ν : Measure α} {μ' ν' : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    (h1 : ∀ A, MeasurableSet A → μ' A ≤ ν' A + (μ - (μ ⊓ ν)) univ)
    (h2 : ∀ A, MeasurableSet A → ν' A ≤ μ' A + (ν - (μ ⊓ ν)) univ) :
    etvDist μ' ν' ≤ etvDist μ ν :=
  (etvDist_le_of_forall_le_add h1 h2).trans_eq
    (ProbabilityTheory.etvDist_eq_sub_inf_univ_add (μ := μ) (ν := ν)).symm

/-- Exact invariance of `etvDist` under a measurable equivalence `e : α ≃ᵐ β`. -/
theorem etvDist_map_eq_of_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) :
    etvDist (μ.map e) (ν.map e) = etvDist μ ν :=
  e.etvDist_map μ ν

/-- Exact invariance of `tvDist` under a measurable equivalence `e : α ≃ᵐ β`. -/
theorem tvDist_map_eq_of_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  rw [tvDist, tvDist, etvDist_map_eq_of_measurableEquiv]

/-- **Data-processing inequality for Markov kernels (`ℝ≥0∞`)**. -/
theorem etvDist_bind_le (κ : Kernel α β) [IsMarkovKernel κ] (μ ν : Measure α) :
    etvDist (μ.bind κ) (ν.bind κ) ≤ etvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    have hstep : ∀ (ρ σ : Measure α) [IsFiniteMeasure ρ] [IsFiniteMeasure σ],
        ∀ A, MeasurableSet A → (ρ.bind κ) A ≤ (σ.bind κ) A + (ρ - (ρ ⊓ σ)) univ := by
      intro ρ σ _ _ A hA
      have : IsFiniteMeasure (ρ ⊓ σ) := isFiniteMeasure_of_le ρ inf_le_left
      rw [Measure.bind_apply hA κ.aemeasurable, Measure.bind_apply hA κ.aemeasurable]
      conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : ρ ⊓ σ ≤ ρ)]
      rw [lintegral_add_measure, add_comm]
      refine add_le_add (lintegral_mono' inf_le_right le_rfl) ?_
      calc ∫⁻ x, κ x A ∂(ρ - (ρ ⊓ σ)) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(ρ - (ρ ⊓ σ)) :=
            lintegral_mono fun x ↦ (measure_mono (subset_univ A)).trans_eq (measure_univ (μ := κ x))
        _ = (ρ - (ρ ⊓ σ)) univ := by simp
    exact etvDist_le_of_sub_inf_bound (hstep μ ν)
      fun A hA ↦ by simpa [inf_comm] using hstep ν μ A hA
  · rw [etvDist_of_not_isFiniteMeasure hfin]; exact le_top

/-- **Data-processing inequality for Markov kernels (`ℝ`)**. -/
theorem tvDist_bind_le (κ : Kernel α β) [IsMarkovKernel κ] (μ ν : Measure α) :
    tvDist (μ.bind κ) (ν.bind κ) ≤ tvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    exact ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_bind_le κ μ ν)
  · have hbind : ¬ (IsFiniteMeasure (μ.bind κ) ∧ IsFiniteMeasure (ν.bind κ)) := fun ⟨h1, h2⟩ ↦ hfin
      ⟨⟨by simpa [Measure.comp_apply_univ] using h1.measure_univ_lt_top⟩,
       ⟨by simpa [Measure.comp_apply_univ] using h2.measure_univ_lt_top⟩⟩
    rw [tvDist_of_not_isFiniteMeasure hbind, tvDist_of_not_isFiniteMeasure hfin]

/-- Exact total-variation distance between two Dirac masses (`ℝ≥0∞`). -/
theorem etvDist_dirac_dirac [MeasurableSingletonClass α] [DecidableEq α] (x y : α) :
    etvDist (Measure.dirac x) (Measure.dirac y) = if x = y then 0 else 2 := by
  rw [etvDist_dirac_left]
  by_cases h : x = y
  · subst h; simp
  · have hmem : y ∉ ({x} : Set α) := by simpa [eq_comm] using h
    simp [h, Measure.dirac_apply' y (measurableSet_singleton x), Set.indicator_of_notMem hmem]

/-- Exact total-variation distance between two Dirac masses (`ℝ`). -/
theorem tvDist_dirac_dirac [MeasurableSingletonClass α] [DecidableEq α] (x y : α) :
    tvDist (Measure.dirac x) (Measure.dirac y) = if x = y then 0 else 2 := by
  rw [tvDist, etvDist_dirac_dirac]; split_ifs <;> simp

private lemma eq_zero_of_top_smul_isFinite {μ : Measure α} [IsFiniteMeasure ((∞ : ℝ≥0∞) • μ)] :
    μ = 0 := by
  by_contra hμ
  have hlt := measure_lt_top ((∞ : ℝ≥0∞) • μ) univ
  rw [smul_apply, smul_eq_mul, ENNReal.top_mul (mt Measure.measure_univ_eq_zero.1 hμ)] at hlt
  exact hlt.ne rfl

private lemma isFiniteMeasure_of_smul_isFinite {c : ℝ≥0∞} {μ : Measure α}
    (hc0 : c ≠ 0) [IsFiniteMeasure (c • μ)] : IsFiniteMeasure μ := ⟨by
  have hlt := measure_lt_top (c • μ) univ
  rw [smul_apply, smul_eq_mul] at hlt
  exact lt_top_iff_ne_top.2 fun h ↦ hlt.ne (by rw [h, ENNReal.mul_top hc0])⟩

private lemma etvDist_smul_le_of_isFinite (c : ℝ≥0∞) (μ ν : Measure α)
    [IsFiniteMeasure (c • μ)] [IsFiniteMeasure (c • ν)] :
    etvDist (c • μ) (c • ν) ≤ c * etvDist μ ν := by
  rcases eq_or_ne c 0 with rfl | hc0; · simp
  rcases eq_or_ne c ∞ with rfl | hc_top
  · simp [eq_zero_of_top_smul_isFinite (μ := μ), eq_zero_of_top_smul_isFinite (μ := ν)]
  have := isFiniteMeasure_of_smul_isFinite hc0 (μ := μ)
  have := isFiniteMeasure_of_smul_isFinite hc0 (μ := ν)
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub, mul_add]
  refine add_le_add (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
  · rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← ENNReal.mul_sub fun _ _ ↦ hc_top]
    exact mul_le_mul_right
      (le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν B) A hA) c
  · rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← ENNReal.mul_sub fun _ _ ↦ hc_top]
    exact mul_le_mul_right
      (le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ ν B - μ B) A hA) c

/-- **Subadditivity of `etvDist` over weighted measure sums (`ℝ≥0∞`)**. -/
theorem etvDist_sum_le_tsum {ι : Type*} (w : ι → ℝ≥0∞) (μ ν : ι → Measure α)
    [IsFiniteMeasure (Measure.sum fun n ↦ w n • μ n)]
    [IsFiniteMeasure (Measure.sum fun n ↦ w n • ν n)] :
    etvDist (Measure.sum fun n ↦ w n • μ n) (Measure.sum fun n ↦ w n • ν n) ≤
      ∑' n, w n * etvDist (μ n) (ν n) := by
  have hfin_μ (n : ι) : IsFiniteMeasure (w n • μ n) :=
    isFiniteMeasure_of_le (Measure.sum fun k ↦ w k • μ k) (Measure.le_sum (fun k ↦ w k • μ k) n)
  have hfin_ν (n : ι) : IsFiniteMeasure (w n • ν n) :=
    isFiniteMeasure_of_le (Measure.sum fun k ↦ w k • ν k) (Measure.le_sum (fun k ↦ w k • ν k) n)
  have hstep : ∀ (ρ σ : ι → Measure α), (∀ n, IsFiniteMeasure (ρ n)) →
      ∀ A, MeasurableSet A →
        Measure.sum ρ A ≤ Measure.sum σ A + ∑' n, (ρ n - (ρ n ⊓ σ n)) univ := by
    intro ρ σ hρ A hA
    rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← tsum_add]
    refine tsum_le_tsum fun n ↦ ?_
    have : IsFiniteMeasure (ρ n) := hρ n
    have : IsFiniteMeasure (ρ n ⊓ σ n) := isFiniteMeasure_of_le (ρ n) inf_le_left
    conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : ρ n ⊓ σ n ≤ ρ n)]
    rw [add_apply, add_comm]
    exact add_le_add ((inf_le_right : ρ n ⊓ σ n ≤ σ n) A) (measure_mono (subset_univ A))
  have hr : ∀ A, MeasurableSet A → (Measure.sum fun n ↦ w n • ν n) A ≤
      (Measure.sum fun n ↦ w n • μ n) A + ∑' n, (w n • ν n - (w n • μ n ⊓ w n • ν n)) univ :=
    fun A hA ↦ by simpa [inf_comm] using hstep (fun n ↦ w n • ν n) (fun n ↦ w n • μ n) hfin_ν A hA
  calc etvDist (Measure.sum fun n ↦ w n • μ n) (Measure.sum fun n ↦ w n • ν n)
      ≤ (∑' n, (w n • μ n - (w n • μ n ⊓ w n • ν n)) univ) +
          ∑' n, (w n • ν n - (w n • μ n ⊓ w n • ν n)) univ :=
        etvDist_le_of_forall_le_add (hstep (fun n ↦ w n • μ n) (fun n ↦ w n • ν n) hfin_μ) hr
    _ = ∑' n, etvDist (w n • μ n) (w n • ν n) := by
        rw [← tsum_add]
        exact tsum_congr fun n ↦ (ProbabilityTheory.etvDist_eq_sub_inf_univ_add
          (μ := w n • μ n) (ν := w n • ν n)).symm
    _ ≤ ∑' n, w n * etvDist (μ n) (ν n) :=
        tsum_le_tsum fun n ↦ etvDist_smul_le_of_isFinite (w n) (μ n) (ν n)

/-- **Subadditivity of `tvDist` over weighted measure sums (`ℝ`)**. -/
theorem tvDist_sum_le_tsum {ι : Type*} (w : ι → ℝ≥0∞) (μ ν : ι → Measure α)
    (hsum : Summable fun n ↦ (w n).toReal * tvDist (μ n) (ν n)) :
    tvDist (Measure.sum fun n ↦ w n • μ n) (Measure.sum fun n ↦ w n • ν n) ≤
      ∑' n, (w n).toReal * tvDist (μ n) (ν n) := by
  by_cases hfin : IsFiniteMeasure (Measure.sum fun n ↦ w n • μ n) ∧
      IsFiniteMeasure (Measure.sum fun n ↦ w n • ν n)
  · obtain ⟨_, _⟩ := hfin
    have hfin_μ (n : ι) : IsFiniteMeasure (w n • μ n) :=
      isFiniteMeasure_of_le (Measure.sum fun k ↦ w k • μ k) (Measure.le_sum (fun k ↦ w k • μ k) n)
    have hfin_ν (n : ι) : IsFiniteMeasure (w n • ν n) :=
      isFiniteMeasure_of_le (Measure.sum fun k ↦ w k • ν k) (Measure.le_sum (fun k ↦ w k • ν k) n)
    have hterm (n : ι) :
        w n * etvDist (μ n) (ν n) ≤ ENNReal.ofReal ((w n).toReal * tvDist (μ n) (ν n)) := by
      rcases eq_or_ne (w n) 0 with h0 | h0; · simp [h0]
      rcases eq_or_ne (w n) ∞ with htop | htop
      · have : IsFiniteMeasure ((∞ : ℝ≥0∞) • μ n) := htop ▸ hfin_μ n
        have : IsFiniteMeasure ((∞ : ℝ≥0∞) • ν n) := htop ▸ hfin_ν n
        simp [eq_zero_of_top_smul_isFinite (μ := μ n), eq_zero_of_top_smul_isFinite (μ := ν n)]
      have := isFiniteMeasure_of_smul_isFinite h0 (μ := μ n)
      have := isFiniteMeasure_of_smul_isFinite h0 (μ := ν n)
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop, ofReal_tvDist]
    have hle : etvDist (Measure.sum fun n ↦ w n • μ n) (Measure.sum fun n ↦ w n • ν n) ≤
        ENNReal.ofReal (∑' n, (w n).toReal * tvDist (μ n) (ν n)) :=
      (etvDist_sum_le_tsum w μ ν).trans ((tsum_le_tsum hterm).trans_eq
        (ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ mul_nonneg ENNReal.toReal_nonneg tvDist_nonneg) hsum).symm)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [← tvDist, ENNReal.toReal_ofReal
      (tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg tvDist_nonneg)] at hto
  · rw [tvDist_of_not_isFiniteMeasure hfin]
    exact tsum_nonneg fun n ↦ mul_nonneg ENNReal.toReal_nonneg tvDist_nonneg

end TVFunctoriality

section TVConvolution

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

private lemma conv_apply_eq_lintegral_dirac {μ ρ : Measure α} [SFinite ρ] {A : Set α}
    (hA : MeasurableSet A) : (μ ∗ ρ) A = ∫⁻ x, (Measure.dirac x ∗ ρ) A ∂μ := by
  rw [← lintegral_indicator_one hA, Measure.lintegral_conv (measurable_one.indicator hA)]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.dirac_conv, Measure.map_apply (measurable_const_add x) hA,
    ← lintegral_indicator_one (measurable_const_add x hA)]
  exact lintegral_congr fun y ↦ by by_cases hy : x + y ∈ A <;> simp [hy]

/-- **Right convolution contraction (`ℝ≥0∞`)**. -/
theorem etvDist_conv_right_le (μ ν ρ : Measure α) [IsProbabilityMeasure ρ] :
    etvDist (μ ∗ ρ) (ν ∗ ρ) ≤ etvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    have hstep : ∀ (σ τ : Measure α) [IsFiniteMeasure σ] [IsFiniteMeasure τ],
        ∀ A, MeasurableSet A → (σ ∗ ρ) A ≤ (τ ∗ ρ) A + (σ - (σ ⊓ τ)) univ := by
      intro σ τ _ _ A hA
      have : IsFiniteMeasure (σ ⊓ τ) := isFiniteMeasure_of_le σ inf_le_left
      rw [conv_apply_eq_lintegral_dirac hA, conv_apply_eq_lintegral_dirac hA]
      conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : σ ⊓ τ ≤ σ)]
      rw [lintegral_add_measure, add_comm]
      refine add_le_add (lintegral_mono' inf_le_right le_rfl) ?_
      calc ∫⁻ x, (Measure.dirac x ∗ ρ) A ∂(σ - (σ ⊓ τ))
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(σ - (σ ⊓ τ)) :=
              lintegral_mono fun x ↦ (measure_mono (subset_univ A)).trans_eq
                (measure_univ (μ := Measure.dirac x ∗ ρ))
        _ = (σ - (σ ⊓ τ)) univ := by simp
    exact etvDist_le_of_sub_inf_bound (hstep μ ν)
      fun A hA ↦ by simpa [inf_comm] using hstep ν μ A hA
  · rw [etvDist_of_not_isFiniteMeasure hfin]; exact le_top

/-- **Right convolution contraction (`ℝ`)**. -/
theorem tvDist_conv_right_le (μ ν ρ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] : tvDist (μ ∗ ρ) (ν ∗ ρ) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_conv_right_le μ ν ρ)

/-- **Left convolution contraction (`ℝ≥0∞`)**. -/
theorem etvDist_conv_left_le (ρ μ ν : Measure α) [IsProbabilityMeasure ρ] :
    etvDist (ρ ∗ μ) (ρ ∗ ν) ≤ etvDist μ ν := by
  by_cases hfin : IsFiniteMeasure μ ∧ IsFiniteMeasure ν
  · obtain ⟨_, _⟩ := hfin
    have hstep : ∀ (σ τ : Measure α) [IsFiniteMeasure σ] [IsFiniteMeasure τ],
        ∀ A, MeasurableSet A → (ρ ∗ σ) A ≤ (ρ ∗ τ) A + (σ - (σ ⊓ τ)) univ := by
      intro σ τ _ _ A hA
      have : IsFiniteMeasure (σ ⊓ τ) := isFiniteMeasure_of_le σ inf_le_left
      rw [conv_apply_eq_lintegral_dirac hA, conv_apply_eq_lintegral_dirac hA]
      calc ∫⁻ x, (Measure.dirac x ∗ σ) A ∂ρ
            ≤ ∫⁻ x, ((Measure.dirac x ∗ τ) A + (σ - (σ ⊓ τ)) univ) ∂ρ := by
              refine lintegral_mono fun x ↦ ?_
              rw [Measure.dirac_conv, Measure.dirac_conv,
                Measure.map_apply (measurable_const_add x) hA,
                Measure.map_apply (measurable_const_add x) hA]
              conv_lhs => rw [← Measure.sub_add_cancel_of_le (inf_le_left : σ ⊓ τ ≤ σ)]
              rw [add_apply, add_comm]
              exact add_le_add ((inf_le_right : σ ⊓ τ ≤ τ) _) (measure_mono (subset_univ _))
        _ = (∫⁻ x, (Measure.dirac x ∗ τ) A ∂ρ) + (σ - (σ ⊓ τ)) univ := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                measure_univ (μ := ρ), mul_one]
    exact etvDist_le_of_sub_inf_bound (hstep μ ν)
      fun A hA ↦ by simpa [inf_comm] using hstep ν μ A hA
  · rw [etvDist_of_not_isFiniteMeasure hfin]; exact le_top

/-- **Left convolution contraction (`ℝ`)**. -/
theorem tvDist_conv_left_le (ρ μ ν : Measure α) [IsProbabilityMeasure ρ]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : tvDist (ρ ∗ μ) (ρ ∗ ν) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top μ ν) (etvDist_conv_left_le ρ μ ν)

/-- **Convexity bound for convolution against a fixed finite measure (`ℝ≥0∞`)** (requiring no
measurability of the integrand `x ↦ etvDist (Measure.dirac x ∗ ρ) ρ`). -/
theorem etvDist_conv_left_le_lintegral (μ ρ : Measure α) [IsProbabilityMeasure μ]
    [IsFiniteMeasure ρ] :
    etvDist (μ ∗ ρ) ρ ≤ ∫⁻ x, etvDist (Measure.dirac x ∗ ρ) ρ ∂μ := by
  have hmass : (μ ∗ ρ) univ = ρ univ := by
    rw [conv_apply_eq_lintegral_dirac MeasurableSet.univ]
    simp [Measure.dirac_conv, Measure.map_apply (measurable_const_add _) MeasurableSet.univ]
  rw [etvDist_eq_two_mul_iSup_sub hmass, ENNReal.mul_iSup]
  refine iSup_le fun A ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hA ↦ ?_
  have hle : 2 * (μ ∗ ρ) A ≤ 2 * ρ A + ∫⁻ x, etvDist (Measure.dirac x ∗ ρ) ρ ∂μ := by
    rw [conv_apply_eq_lintegral_dirac hA, ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
    calc ∫⁻ x, 2 * (Measure.dirac x ∗ ρ) A ∂μ
          ≤ ∫⁻ x, (2 * ρ A + etvDist (Measure.dirac x ∗ ρ) ρ) ∂μ := by
            refine lintegral_mono fun x ↦ ?_
            have hxm : (Measure.dirac x ∗ ρ) univ = ρ univ := by
              rw [Measure.dirac_conv, Measure.map_apply (measurable_const_add x) MeasurableSet.univ]
              simp
            calc 2 * (Measure.dirac x ∗ ρ) A
                  ≤ 2 * ρ A + 2 * ((Measure.dirac x ∗ ρ) A - ρ A) :=
                    (mul_le_mul_right le_add_tsub 2).trans_eq (mul_add _ _ _)
              _ ≤ 2 * ρ A + etvDist (Measure.dirac x ∗ ρ) ρ := by
                    refine add_le_add_right ?_ _
                    rw [etvDist_eq_two_mul_iSup_sub hxm]
                    exact mul_le_mul_right (le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦
                      (Measure.dirac x ∗ ρ) B - ρ B) A hA) 2
      _ = 2 * ρ A + ∫⁻ x, etvDist (Measure.dirac x ∗ ρ) ρ ∂μ := by
            rw [lintegral_add_left measurable_const, lintegral_const,
              measure_univ (μ := μ), mul_one]
  rw [ENNReal.mul_sub fun _ _ ↦ ENNReal.ofNat_ne_top]
  exact tsub_le_iff_left.2 hle

/-- **Convexity bound for convolution against a fixed finite measure (`ℝ`)**. -/
theorem tvDist_conv_left_le_integral (μ ρ : Measure α) [IsProbabilityMeasure μ]
    [IsFiniteMeasure ρ] (hint : Integrable (fun x ↦ tvDist (Measure.dirac x ∗ ρ) ρ) μ) :
    tvDist (μ ∗ ρ) ρ ≤ ∫ x, tvDist (Measure.dirac x ∗ ρ) ρ ∂μ := by
  have hle : etvDist (μ ∗ ρ) ρ ≤ ENNReal.ofReal (∫ x, tvDist (Measure.dirac x ∗ ρ) ρ ∂μ) :=
    (etvDist_conv_left_le_lintegral μ ρ).trans_eq <|
      (lintegral_congr fun x ↦ (ofReal_tvDist _ _).symm).trans
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ tvDist_nonneg)).symm
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [← tvDist, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ tvDist_nonneg)] at hto

end TVConvolution

section TVGroupTranslation

variable {α : Type*} [MeasurableSpace α] [AddGroup α] [MeasurableAdd₂ α]

private lemma etvDist_dirac_conv_dirac_conv_left (μ : Measure α) [SFinite μ] (x y : α) :
    etvDist (Measure.dirac x ∗ μ) (Measure.dirac y ∗ μ) =
      etvDist (Measure.dirac (-y + x) ∗ μ) μ := by
  rw [← etvDist_map_eq_of_measurableEquiv (MeasurableEquiv.addLeft (-y))]
  have hmap (z : α) : (Measure.dirac z ∗ μ).map (MeasurableEquiv.addLeft (-y)) =
      Measure.dirac (-y + z) ∗ μ := by
    rw [Measure.dirac_conv, Measure.dirac_conv,
      Measure.map_map (MeasurableEquiv.addLeft (-y)).measurable (measurable_const_add z)]
    congr 1; ext w; simp [add_assoc]
  rw [hmap x, hmap y, neg_add_cancel, Measure.dirac_zero_conv]

/-- Reflection symmetry of translation total-variation distance (`ℝ≥0∞`). -/
theorem etvDist_dirac_conv_self_neg (μ : Measure α) [SFinite μ] (a : α) :
    etvDist (Measure.dirac a ∗ μ) μ = etvDist (Measure.dirac (-a) ∗ μ) μ := by
  simpa [etvDist_comm] using etvDist_dirac_conv_dirac_conv_left μ 0 a

/-- Reflection symmetry of translation total-variation distance (`ℝ`). -/
theorem tvDist_dirac_conv_self_neg (μ : Measure α) [SFinite μ] (a : α) :
    tvDist (Measure.dirac a ∗ μ) μ = tvDist (Measure.dirac (-a) ∗ μ) μ := by
  rw [tvDist, tvDist, etvDist_dirac_conv_self_neg]

end TVGroupTranslation

section TVCommGroupTranslation

variable {α : Type*} [MeasurableSpace α] [AddCommGroup α] [MeasurableAdd₂ α]

/-- Translation invariance of `etvDist` between two Dirac shifts on an additive abelian group. -/
theorem etvDist_dirac_conv_dirac_conv (μ : Measure α) [SFinite μ] (x y : α) :
    etvDist (Measure.dirac x ∗ μ) (Measure.dirac y ∗ μ) =
      etvDist (Measure.dirac (x - y) ∗ μ) μ := by
  rw [etvDist_dirac_conv_dirac_conv_left, neg_add_eq_sub]

/-- Translation invariance of `tvDist` between two Dirac shifts on an additive abelian group. -/
theorem tvDist_dirac_conv_dirac_conv (μ : Measure α) [SFinite μ] (x y : α) :
    tvDist (Measure.dirac x ∗ μ) (Measure.dirac y ∗ μ) =
      tvDist (Measure.dirac (x - y) ∗ μ) μ := by
  rw [tvDist, tvDist, etvDist_dirac_conv_dirac_conv]

end TVCommGroupTranslation

/-! ### 2. Translation-overlap lattice identities -/

namespace Measure

section LatticeMap

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Pushforward along a measurable equivalence `e : α ≃ᵐ β` commutes with binary meet. -/
theorem inf_map_of_measurableEquiv (e : α ≃ᵐ β) (μ ν : Measure α) :
    (μ.map e) ⊓ (ν.map e) = (μ ⊓ ν).map e := by
  refine le_antisymm ?_ (le_inf (Measure.map_mono inf_le_left e.measurable)
    (Measure.map_mono inf_le_right e.measurable))
  have hback : ((μ.map e) ⊓ (ν.map e)).map e.symm ≤ μ ⊓ ν :=
    le_inf
      ((Measure.map_mono inf_le_left e.symm.measurable).trans_eq
        (by rw [Measure.map_map e.symm.measurable e.measurable]; simp))
      ((Measure.map_mono inf_le_right e.symm.measurable).trans_eq
        (by rw [Measure.map_map e.symm.measurable e.measurable]; simp))
  calc (μ.map e) ⊓ (ν.map e) = (((μ.map e) ⊓ (ν.map e)).map e.symm).map e := by
        rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ ≤ (μ ⊓ ν).map e := Measure.map_mono hback e.measurable

end LatticeMap

section LatticeGroupOverlap

variable {α : Type*} [MeasurableSpace α] [AddGroup α] [MeasurableAdd₂ α]

/-- Shifting `μ ⊓ (Measure.dirac (-a) ∗ μ)` by `+a` gives `μ ⊓ (Measure.dirac a ∗ μ)`. -/
theorem dirac_conv_inf_dirac_neg_conv (μ : Measure α) [SigmaFinite μ] (a : α) :
    Measure.dirac a ∗ (μ ⊓ (Measure.dirac (-a) ∗ μ)) = μ ⊓ (Measure.dirac a ∗ μ) := by
  have : SigmaFinite (μ ⊓ (Measure.dirac (-a) ∗ μ)) := sigmaFinite_of_le μ inf_le_left
  rw [Measure.dirac_conv]
  change (μ ⊓ (Measure.dirac (-a) ∗ μ)).map (MeasurableEquiv.addLeft a) = _
  rw [← inf_map_of_measurableEquiv (MeasurableEquiv.addLeft a), inf_comm]
  congr 1
  · rw [Measure.dirac_conv, Measure.map_map (MeasurableEquiv.addLeft a).measurable
      (measurable_const_add (-a))]
    have hc : (MeasurableEquiv.addLeft a : α → α) ∘ (fun y ↦ -a + y) = id := by ext y; simp
    rw [hc, Measure.map_id]
  · rw [Measure.dirac_conv]; rfl

/-- Shifting `μ ⊓ (Measure.dirac a ∗ μ)` by `-a` gives `μ ⊓ (Measure.dirac (-a) ∗ μ)`. -/
theorem dirac_neg_conv_inf_dirac_conv (μ : Measure α) [SigmaFinite μ] (a : α) :
    Measure.dirac (-a) ∗ (μ ⊓ (Measure.dirac a ∗ μ)) = μ ⊓ (Measure.dirac (-a) ∗ μ) := by
  simpa using dirac_conv_inf_dirac_neg_conv μ (-a)

/-- Total overlap mass is symmetric under negating the shift vector. -/
theorem inf_dirac_conv_comm (μ : Measure α) [SigmaFinite μ] (a : α) :
    (μ ⊓ (Measure.dirac (-a) ∗ μ)) univ = (μ ⊓ (Measure.dirac a ∗ μ)) univ := by
  have : SigmaFinite (μ ⊓ (Measure.dirac (-a) ∗ μ)) := sigmaFinite_of_le μ inf_le_left
  conv_rhs =>
    rw [← dirac_conv_inf_dirac_neg_conv μ a, Measure.dirac_conv,
      Measure.map_apply (measurable_const_add a) MeasurableSet.univ, preimage_univ]

end LatticeGroupOverlap

section LatticeMonoidOverlap

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] [MeasurableAdd₂ α]

/-- Exact real-valued overlap–variation identity for a Dirac translate of a finite measure `μ`. -/
theorem inf_dirac_conv_real_univ_eq (μ : Measure α) [IsFiniteMeasure μ] (a : α) :
    (μ ⊓ (Measure.dirac a ∗ μ)).real univ = μ.real univ - tvDist (Measure.dirac a ∗ μ) μ / 2 := by
  have hmass : (Measure.dirac a ∗ μ).real univ = μ.real univ := by
    rw [Measure.dirac_conv, measureReal_def,
      Measure.map_apply (measurable_const_add a) MeasurableSet.univ, preimage_univ,
      ← measureReal_def]
  have hid := ProbabilityTheory.two_mul_inf_real_univ_add_tvDist (μ := Measure.dirac a ∗ μ) (ν := μ)
  rw [inf_comm, hmass] at hid; linarith

/-- For a probability measure `μ`, translation overlap is strictly positive iff `tvDist < 2`. -/
theorem inf_dirac_conv_real_univ_pos_iff_tvDist_lt (μ : Measure α) [IsProbabilityMeasure μ]
    (a : α) :
    0 < (μ ⊓ (Measure.dirac a ∗ μ)).real univ ↔ tvDist (Measure.dirac a ∗ μ) μ < 2 := by
  rw [inf_dirac_conv_real_univ_eq, probReal_univ]; constructor <;> intro h <;> linarith

end LatticeMonoidOverlap

end Measure

/-! ### 3. Euclidean Householder alignment (`EuclideanSpace ℝ (Fin d)`) -/

section EuclideanAlignment

/-- The first standard orthonormal basis vector `e₀` of `EuclideanSpace ℝ (Fin d)` (`d ≠ 0`). -/
def euclidFirstBasis (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single (0 : Fin d) (1 : ℝ)

theorem euclidFirstBasis_def (d : ℕ) [NeZero d] :
    euclidFirstBasis d = EuclideanSpace.single (0 : Fin d) (1 : ℝ) := by rfl

@[simp] theorem euclidFirstBasis_apply (d : ℕ) [NeZero d] (i : Fin d) :
    euclidFirstBasis d i = if i = 0 then 1 else 0 := by
  simp [euclidFirstBasis, EuclideanSpace.single, PiLp.single_apply]

@[simp] theorem norm_euclidFirstBasis (d : ℕ) [NeZero d] : ‖euclidFirstBasis d‖ = 1 := by
  simp [euclidFirstBasis, EuclideanSpace.single, PiLp.norm_single]

/-- Explicit involutive Householder linear isometry equivalence on `EuclideanSpace ℝ (Fin d)`
sending `a` to `‖a‖ • euclidFirstBasis d`. -/
def euclidAlignFirstBasis {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  Submodule.reflection (ℝ ∙ (a - ‖a‖ • euclidFirstBasis d))ᗮ

theorem euclidAlignFirstBasis_def {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) :
    euclidAlignFirstBasis a = Submodule.reflection (ℝ ∙ (a - ‖a‖ • euclidFirstBasis d))ᗮ := by rfl

/-- `euclidAlignFirstBasis a` aligns `a` onto the nonnegative ray `‖a‖ • euclidFirstBasis d`. -/
@[simp] theorem euclidAlignFirstBasis_apply_self {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) :
    euclidAlignFirstBasis a a = ‖a‖ • euclidFirstBasis d :=
  Submodule.reflection_sub (by simp [norm_smul])

@[simp] theorem euclidAlignFirstBasis_symm {d : ℕ} [NeZero d] (a : EuclideanSpace ℝ (Fin d)) :
    (euclidAlignFirstBasis a).symm = euclidAlignFirstBasis a := by rfl

@[simp] theorem euclidAlignFirstBasis_zero (d : ℕ) [NeZero d] :
    euclidAlignFirstBasis (0 : EuclideanSpace ℝ (Fin d)) =
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x
  simp [euclidAlignFirstBasis, Submodule.reflection_apply, Submodule.starProjection_top, two_smul]

/-- `euclidAlignFirstBasis a` preserves Lebesgue measure `volume`. -/
theorem measurePreserving_euclidAlignFirstBasis {d : ℕ} [NeZero d]
    (a : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (euclidAlignFirstBasis a) volume volume :=
  LinearIsometryEquiv.measurePreserving (euclidAlignFirstBasis a)

/-- Pushing forward a convolution power along a linear isometry equivalence commutes with
`Measure.convolutionPower`. -/
theorem map_convolutionPower_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [MeasurableAdd₂ F]
    (L : E ≃ₗᵢ[ℝ] F) (μ : Measure E) [SFinite μ] (n : ℕ) :
    (μ.convolutionPower n).map L = (μ.map L).convolutionPower n :=
  Measure.map_convolutionPower μ L.toLinearMap.toAddMonoidHom L.continuous.measurable n

private lemma map_dirac_conv_euclidAlignFirstBasis {d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (a : EuclideanSpace ℝ (Fin d)) :
    (Measure.dirac a ∗ μ).map (euclidAlignFirstBasis a) =
      Measure.dirac (‖a‖ • euclidFirstBasis d) ∗ μ.map (euclidAlignFirstBasis a) := by
  let U := euclidAlignFirstBasis a
  simpa [U, Measure.map_dirac' U.continuous.measurable] using
    Measure.map_conv_addMonoidHom (μ := Measure.dirac a) (ν := μ)
      U.toLinearMap.toAddMonoidHom U.continuous.measurable

/-- Aligning `a` onto the first coordinate axis preserves `etvDist (Measure.dirac a ∗ μ) μ`. -/
theorem etvDist_dirac_conv_eq_euclidAlignFirstBasis {d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (a : EuclideanSpace ℝ (Fin d)) :
    etvDist (Measure.dirac a ∗ μ) μ =
      etvDist (Measure.dirac (‖a‖ • euclidFirstBasis d) ∗ μ.map (euclidAlignFirstBasis a))
        (μ.map (euclidAlignFirstBasis a)) := by
  rw [← etvDist_map_eq_of_measurableEquiv (euclidAlignFirstBasis a).toMeasurableEquiv,
    LinearIsometryEquiv.coe_toMeasurableEquiv, map_dirac_conv_euclidAlignFirstBasis]

/-- Aligning `a` onto the first coordinate axis preserves `tvDist (Measure.dirac a ∗ μ) μ`. -/
theorem tvDist_dirac_conv_eq_euclidAlignFirstBasis {d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (a : EuclideanSpace ℝ (Fin d)) :
    tvDist (Measure.dirac a ∗ μ) μ =
      tvDist (Measure.dirac (‖a‖ • euclidFirstBasis d) ∗ μ.map (euclidAlignFirstBasis a))
        (μ.map (euclidAlignFirstBasis a)) := by
  rw [tvDist, tvDist, etvDist_dirac_conv_eq_euclidAlignFirstBasis]

/-- Pushing forward `μ ⊓ (Measure.dirac a ∗ μ)` along `euclidAlignFirstBasis a` aligns the shift
onto `‖a‖ • euclidFirstBasis d`. -/
theorem map_inf_dirac_conv_euclidAlignFirstBasis {d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (a : EuclideanSpace ℝ (Fin d)) :
    (μ ⊓ (Measure.dirac a ∗ μ)).map (euclidAlignFirstBasis a) =
      (μ.map (euclidAlignFirstBasis a)) ⊓
        (Measure.dirac (‖a‖ • euclidFirstBasis d) ∗ μ.map (euclidAlignFirstBasis a)) := by
  rw [← LinearIsometryEquiv.coe_toMeasurableEquiv,
    ← Measure.inf_map_of_measurableEquiv (euclidAlignFirstBasis a).toMeasurableEquiv,
    LinearIsometryEquiv.coe_toMeasurableEquiv, map_dirac_conv_euclidAlignFirstBasis]

/-- Total overlap mass `(μ ⊓ (Measure.dirac a ∗ μ)) Set.univ` is invariant under Householder
alignment onto `‖a‖ • euclidFirstBasis d`. -/
theorem inf_dirac_conv_eq_euclidAlignFirstBasis {d : ℕ} [NeZero d]
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ] (a : EuclideanSpace ℝ (Fin d)) :
    (μ ⊓ (Measure.dirac a ∗ μ)) univ =
      ((μ.map (euclidAlignFirstBasis a)) ⊓
        (Measure.dirac (‖a‖ • euclidFirstBasis d) ∗ μ.map (euclidAlignFirstBasis a))) univ := by
  rw [← map_inf_dirac_conv_euclidAlignFirstBasis μ a,
    Measure.map_apply (euclidAlignFirstBasis a).continuous.measurable MeasurableSet.univ,
    preimage_univ]

end EuclideanAlignment

/-! ### 4. Absolutely continuous part, ball-overlap positivity, and Hawkes's theorem -/

namespace Measure

section AbsPart

variable {α : Type*} [MeasurableSpace α]

/-- The **absolutely continuous part** of `μ` with respect to `ρ`:
`μ.absPart ρ = ρ.withDensity (μ.rnDeriv ρ)`. -/
def absPart (μ ρ : Measure α) : Measure α := ρ.withDensity (μ.rnDeriv ρ)

theorem absPart_def (μ ρ : Measure α) : μ.absPart ρ = ρ.withDensity (μ.rnDeriv ρ) := by rfl

/-- `μ.absPart ρ` is always absolutely continuous with respect to `ρ`. -/
theorem absPart_absolutelyContinuous (μ ρ : Measure α) : μ.absPart ρ ≪ ρ :=
  withDensity_absolutelyContinuous ρ (μ.rnDeriv ρ)

/-- Whenever `(μ, ρ)` admits a Lebesgue decomposition, `μ.absPart ρ ≤ μ`. -/
theorem absPart_le (μ ρ : Measure α) [HaveLebesgueDecomposition μ ρ] : μ.absPart ρ ≤ μ := by
  conv_rhs => rw [← μ.singularPart_add_rnDeriv ρ]
  exact Measure.le_add_left le_rfl

/-- Lebesgue decomposition identity: `μ.singularPart ρ + μ.absPart ρ = μ`. -/
theorem singularPart_add_absPart (μ ρ : Measure α) [HaveLebesgueDecomposition μ ρ] :
    μ.singularPart ρ + μ.absPart ρ = μ :=
  μ.singularPart_add_rnDeriv ρ

/-- The absolutely continuous part `μ.absPart ρ` vanishes if and only if `μ ⟂ₘ ρ`. -/
@[simp] theorem absPart_eq_zero_iff_mutuallySingular (μ ρ : Measure α)
    [HaveLebesgueDecomposition μ ρ] : μ.absPart ρ = 0 ↔ μ ⟂ₘ ρ := by
  refine ⟨fun h0 ↦ ?_, fun hsing ↦ ?_⟩
  · have hμ : μ = μ.singularPart ρ := by
      conv_lhs => rw [← μ.singularPart_add_absPart ρ, h0, add_zero]
    rw [hμ]; exact μ.mutuallySingular_singularPart ρ
  · obtain ⟨S, hS, hS1, hS2⟩ := hsing.mono_ac (absPart_le μ ρ).absolutelyContinuous .rfl
    rw [← Measure.measure_univ_eq_zero, ← measure_add_measure_compl hS, hS1, zero_add]
    exact absPart_absolutelyContinuous μ ρ hS2

/-- The absolutely continuous part `μ.absPart ρ` is nonzero if and only if `¬ (μ ⟂ₘ ρ)`. -/
theorem absPart_ne_zero_iff_not_mutuallySingular (μ ρ : Measure α)
    [HaveLebesgueDecomposition μ ρ] : μ.absPart ρ ≠ 0 ↔ ¬ (μ ⟂ₘ ρ) :=
  (absPart_eq_zero_iff_mutuallySingular μ ρ).not

end AbsPart

section AbsPartGroup

variable {α : Type*} [MeasurableSpace α]

/-- Left translation preserves non-vanishing of `absPart` with respect to a `σ`-finite
left-translation-invariant reference measure `ρ`. -/
theorem absPart_dirac_conv_ne_zero_iff [AddGroup α] [MeasurableAdd₂ α]
    (μ ρ : Measure α) [SigmaFinite μ] [SigmaFinite ρ] [ρ.IsAddLeftInvariant] (a : α) :
    (Measure.dirac a ∗ μ).absPart ρ ≠ 0 ↔ μ.absPart ρ ≠ 0 := by
  have hemb : MeasurableEmbedding (fun y : α ↦ a + y) :=
    (MeasurableEquiv.addLeft a).measurableEmbedding
  have : SigmaFinite (Measure.dirac a ∗ μ) := by rw [Measure.dirac_conv]; exact hemb.sigmaFinite_map
  rw [absPart_ne_zero_iff_not_mutuallySingular, absPart_ne_zero_iff_not_mutuallySingular]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hμ : (Measure.dirac a ∗ μ).map (fun y ↦ -a + y) = μ := by
      rw [Measure.dirac_conv, Measure.map_map (measurable_const_add (-a)) (measurable_const_add a)]
      have hc : (fun y ↦ -a + y) ∘ (fun y ↦ a + y) = id := by ext y; simp
      rw [hc, Measure.map_id]
    rw [← hμ, ← map_add_left_eq_self ρ (-a)]
    exact (MeasurableEquiv.addLeft (-a)).measurableEmbedding.mutuallySingular_map h
  · rw [Measure.dirac_conv, ← map_add_left_eq_self ρ a]
    exact hemb.mutuallySingular_map h

/-- Convolving on the left with a nonzero `SFinite` measure preserves non-vanishing of `absPart`
with respect to a `σ`-finite left-translation-invariant reference measure `ρ`. -/
theorem absPart_conv_ne_zero_of_absPart_ne_zero [AddMonoid α] [MeasurableAdd₂ α]
    {μ ν ρ : Measure α} [SigmaFinite μ] [SFinite ν] [SigmaFinite ρ] [ρ.IsAddLeftInvariant]
    (hν : ν ≠ 0) (hμ : μ.absPart ρ ≠ 0) : (ν ∗ μ).absPart ρ ≠ 0 := by
  have : SigmaFinite (μ.absPart ρ) := sigmaFinite_of_le μ (absPart_le μ ρ)
  rw [absPart_ne_zero_iff_not_mutuallySingular]
  intro hsing
  have hle : ν ∗ μ.absPart ρ ≤ ν ∗ μ := Measure.le_iff.2 fun A hA ↦ by
    rw [Measure.conv, Measure.conv, Measure.map_apply measurable_add hA,
      Measure.map_apply measurable_add hA]
    exact Measure.prod_mono le_rfl (absPart_le μ ρ) _
  obtain ⟨S, hS, hS1, hS2⟩ := hsing.mono_ac hle.absolutelyContinuous .rfl
  have hzero : (ν ∗ μ.absPart ρ) univ = 0 := by
    rw [← measure_add_measure_compl hS, hS1, zero_add]
    exact Measure.conv_absolutelyContinuous (absPart_absolutelyContinuous μ ρ) hS2
  have hprod : (ν ∗ μ.absPart ρ) univ = ν univ * (μ.absPart ρ) univ := by
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod]
  rw [hprod, mul_eq_zero] at hzero
  exact hzero.elim (fun h1 ↦ hν (Measure.measure_univ_eq_zero.1 h1))
    (fun h2 ↦ hμ (Measure.measure_univ_eq_zero.1 h2))

/-- On an additive abelian monoid, convolving on the right with a nonzero `SFinite` measure also
preserves non-vanishing of `absPart`. -/
theorem absPart_conv_ne_zero_of_absPart_ne_zero_left [AddCommMonoid α] [MeasurableAdd₂ α]
    {μ ν ρ : Measure α} [SigmaFinite μ] [SFinite ν] [SigmaFinite ρ] [ρ.IsAddLeftInvariant]
    (hμ : μ.absPart ρ ≠ 0) (hν : ν ≠ 0) : (μ ∗ ν).absPart ρ ≠ 0 := by
  rw [Measure.conv_comm]; exact absPart_conv_ne_zero_of_absPart_ne_zero hν hμ

end AbsPartGroup

end Measure

section HawkesAndBallOverlap

private lemma tvDist_withDensity_eq_integral_abs_sub {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) {f g : α → ℝ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    tvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
        (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) = ∫ x, |f x - g x| ∂ρ := by
  have hmass : ∀ (h : α → ℝ), Integrable h ρ → (∀ x, 0 ≤ h x) →
      IsFiniteMeasure (ρ.withDensity fun x ↦ ENNReal.ofReal (h x)) ∧
        (ρ.withDensity fun x ↦ ENNReal.ofReal (h x)).real univ = ∫ x, h x ∂ρ := by
    intro h hh hh0
    have hli : ∫⁻ x, ENNReal.ofReal (h x) ∂ρ = ENNReal.ofReal (∫ x, h x ∂ρ) :=
      (ofReal_integral_eq_lintegral_ofReal hh (Eventually.of_forall hh0)).symm
    refine ⟨isFiniteMeasure_withDensity (hli ▸ ENNReal.ofReal_ne_top), ?_⟩
    rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hli,
      ENNReal.toReal_ofReal (integral_nonneg hh0)]
  obtain ⟨_, hμ_mass⟩ := hmass f hf hf0
  obtain ⟨_, hν_mass⟩ := hmass g hg hg0
  have hmin_int : Integrable (fun x ↦ min (f x) (g x)) ρ := hf.inf hg
  have hinf_eq :
      (ρ.withDensity fun x ↦ ENNReal.ofReal (f x)) ⊓ (ρ.withDensity fun x ↦ ENNReal.ofReal (g x)) =
        ρ.withDensity fun x ↦ ENNReal.ofReal (min (f x) (g x)) := by
    rw [Measure.withDensity_inf_of_aemeasurable ρ hf.aemeasurable.ennreal_ofReal
      hg.aemeasurable.ennreal_ofReal]
    congr 1; ext x; exact (Monotone.map_min (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h)).symm
  have hinf_mass := hinf_eq ▸ (hmass _ hmin_int fun x ↦ le_min (hf0 x) (hg0 x)).2
  have hid := ProbabilityTheory.two_mul_inf_real_univ_add_tvDist
    (μ := ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
    (ν := ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
  rw [hμ_mass, hν_mass, hinf_mass] at hid
  calc tvDist (ρ.withDensity fun x ↦ ENNReal.ofReal (f x))
          (ρ.withDensity fun x ↦ ENNReal.ofReal (g x))
      = (∫ x, (f x + g x) ∂ρ) - ∫ x, 2 * min (f x) (g x) ∂ρ := by
          rw [integral_add hf hg, integral_const_mul]; linarith
    _ = ∫ x, (f x + g x - 2 * min (f x) (g x)) ∂ρ :=
          (integral_sub (hf.add hg) (hmin_int.const_mul 2)).symm
    _ = ∫ x, |f x - g x| ∂ρ := integral_congr_ae <| Eventually.of_forall fun x ↦ by
          dsimp only
          rcases le_total (f x) (g x) with h | h
          · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
          · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring

/-- **Strong `L¹` continuity of translations in total variation**: if `μ` is a finite Borel measure
on a topological additive group `G` that is absolutely continuous with respect to a locally finite,
`σ`-finite, compact-inner-regular left-translation-invariant measure `ρ`, then
`x ↦ tvDist (Measure.dirac x ∗ μ) μ` is continuous on `G`. -/
theorem continuous_tvDist_dirac_conv_of_absolutelyContinuous {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableAdd₂ G] {μ ρ : Measure G} [IsFiniteMeasure μ] [IsLocallyFiniteMeasure ρ]
    [SigmaFinite ρ] [ρ.InnerRegularCompactLTTop] [ρ.IsAddLeftInvariant] (hμ : μ ≪ ρ) :
    Continuous fun x : G ↦ tvDist (Measure.dirac x ∗ μ) μ := by
  let f : G → ℝ := fun y ↦ (μ.rnDeriv ρ y).toReal
  have hf_int : Integrable f ρ := Measure.integrable_toReal_rnDeriv
  have hf0 : ∀ y, 0 ≤ f y := fun _ ↦ ENNReal.toReal_nonneg
  have hμ_eq : μ = ρ.withDensity fun y ↦ ENNReal.ofReal (f y) := by
    conv_lhs => rw [← μ.withDensity_rnDeriv_eq ρ hμ]
    exact withDensity_congr_ae (by
      filter_upwards [μ.rnDeriv_lt_top ρ] with y hy using (ENNReal.ofReal_toReal hy.ne).symm)
  have hshift (x : G) :
      Measure.dirac x ∗ μ = ρ.withDensity fun y ↦ ENNReal.ofReal (f (-x + y)) := by
    ext A hA
    rw [Measure.dirac_conv, Measure.map_apply (measurable_const_add x) hA, hμ_eq,
      withDensity_apply _ (measurable_const_add x hA), withDensity_apply _ hA,
      ← lintegral_indicator (measurable_const_add x hA), ← lintegral_indicator hA,
      ← lintegral_add_left_eq_self (fun y ↦ A.indicator (fun z ↦ ENNReal.ofReal (f (-x + z))) y) x]
    exact lintegral_congr fun y ↦ by by_cases hy : x + y ∈ A <;> simp [hy]
  have htv_eq (x : G) : tvDist (Measure.dirac x ∗ μ) μ = ∫ y, |f (-x + y) - f y| ∂ρ := by
    have hshift_int : Integrable (fun y ↦ f (-x + y)) ρ :=
      ((measurePreserving_add_left ρ (-x)).integrable_comp_emb
        (MeasurableEquiv.addLeft (-x)).measurableEmbedding).2 hf_int
    rw [hshift x]; conv_lhs => rw [hμ_eq]
    exact tvDist_withDensity_eq_integral_abs_sub ρ hshift_int hf_int (fun _ ↦ hf0 _) hf0
  have hf_lp : MemLp f 1 ρ := memLp_one_iff_integrable.2 hf_int
  let F : Lp ℝ 1 ρ := hf_lp.toLp f
  have hnorm_eq (x : G) : ‖(DomAddAct.mk (-x) +ᵥ F) - F‖ = ∫ y, |f (-x + y) - f y| ∂ρ := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    have h1 : ((DomAddAct.mk (-x) +ᵥ F : Lp ℝ 1 ρ) : G → ℝ) =ᵐ[ρ] fun y ↦ F (-x + y) :=
      DomAddAct.vadd_Lp_ae_eq (DomAddAct.mk (-x)) F
    have h2 : (fun y ↦ F (-x + y)) =ᵐ[ρ] fun y ↦ f (-x + y) :=
      (measurePreserving_add_left ρ (-x)).quasiMeasurePreserving.ae hf_lp.coeFn_toLp
    filter_upwards [Lp.coeFn_sub (DomAddAct.mk (-x) +ᵥ F) F, h1, h2, hf_lp.coeFn_toLp]
      with y hsub h1y h2y hFy
    rw [hsub, Pi.sub_apply, h1y, h2y, hFy, Real.norm_eq_abs]
  have hcont_diff : Continuous fun x : G ↦ (DomAddAct.mk (-x) +ᵥ F) - F := by
    have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
    exact ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const).sub continuous_const
  exact hcont_diff.norm.congr fun x ↦ by rw [hnorm_eq x, htv_eq x]

/-- **Uniform ball-overlap positivity**: if a finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`
has `μ.absPart volume ≠ 0`, then there exist `δ > 0` and `η > 0` such that
`η ≤ (μ ⊓ (Measure.dirac x ∗ μ)).real Set.univ` for every `x ∈ Metric.closedBall 0 δ`. -/
theorem exists_closedBall_pos_inf_dirac_conv_of_absPart_ne_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (habs : μ.absPart volume ≠ 0) :
    ∃ δ > 0, ∃ η > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
      η ≤ (μ ⊓ (Measure.dirac x ∗ μ)).real univ := by
  let μac := μ.absPart volume
  have hle : μac ≤ μ := Measure.absPart_le μ volume
  have : IsFiniteMeasure μac := isFiniteMeasure_of_le μ hle
  have hmass_pos : 0 < μac.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (mt Measure.measure_univ_eq_zero.1 habs) (measure_ne_top μac univ)
  have hcont := continuous_tvDist_dirac_conv_of_absolutelyContinuous
    (Measure.absPart_absolutelyContinuous μ (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have htend : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ tvDist (Measure.dirac x ∗ μac) μac)
      (𝓝 0) (𝓝 0) := by simpa using (hcont.continuousAt (x := 0)).tendsto
  obtain ⟨r, hr, hball⟩ := Metric.tendsto_nhds_nhds.1 htend (μac.real univ) hmass_pos
  refine ⟨r / 2, half_pos hr, μac.real univ / 2, half_pos hmass_pos, fun x hx ↦ ?_⟩
  have htv_lt : tvDist (Measure.dirac x ∗ μac) μac < μac.real univ := by
    have hdist := hball ((Metric.mem_closedBall.1 hx).trans_lt (half_lt_self hr))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hdist
  have hmono : μac ⊓ (Measure.dirac x ∗ μac) ≤ μ ⊓ (Measure.dirac x ∗ μ) :=
    le_inf (inf_le_left.trans hle) (inf_le_right.trans <| by
      rw [Measure.dirac_conv, Measure.dirac_conv]
      exact Measure.map_mono hle (measurable_const_add x))
  have hreal_mono :
      (μac ⊓ (Measure.dirac x ∗ μac)).real univ ≤ (μ ⊓ (Measure.dirac x ∗ μ)).real univ := by
    have : IsFiniteMeasure (μ ⊓ (Measure.dirac x ∗ μ)) := isFiniteMeasure_of_le μ inf_le_left
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hmono univ)
  have h_eq := Measure.inf_dirac_conv_real_univ_eq μac x
  linarith

/-- Corollary of `exists_closedBall_pos_inf_dirac_conv_of_absPart_ne_zero`: the infimum of the
translation overlap over a small closed ball `Metric.closedBall 0 δ` is strictly positive. -/
theorem exists_closedBall_pos_sInf_inf_dirac_conv_of_absPart_ne_zero {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (habs : μ.absPart volume ≠ 0) :
    ∃ δ > 0, 0 < sInf ((fun x ↦ (μ ⊓ (Measure.dirac x ∗ μ)).real univ) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ) := by
  obtain ⟨δ, hδ, η, hη, hbound⟩ := exists_closedBall_pos_inf_dirac_conv_of_absPart_ne_zero μ habs
  refine ⟨δ, hδ, hη.trans_le (le_csInf ⟨_, ⟨0, Metric.mem_closedBall_self hδ.le, rfl⟩⟩ ?_)⟩
  rintro _ ⟨x, hx, rfl⟩; exact hbound x hx

/-- **Hawkes's theorem (forward direction)**: if `μ` is finite and `μ ≪ ρ` for a locally finite,
`σ`-finite, compact-inner-regular left-translation-invariant measure `ρ` on a topological additive
abelian group `G`, then `x ↦ ∫ y, f (x + y) ∂μ` is continuous for every bounded measurable `f`. -/
theorem continuous_integral_add_of_absolutelyContinuous {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableAdd₂ G] {μ ρ : Measure G} [IsFiniteMeasure μ] [IsLocallyFiniteMeasure ρ]
    [SigmaFinite ρ] [ρ.InnerRegularCompactLTTop] [ρ.IsAddLeftInvariant]
    (hμ : μ ≪ ρ) {f : G → ℝ} {C : ℝ} (hf : Measurable f) (hbound : ∀ z, |f z| ≤ C) :
    Continuous fun x : G ↦ ∫ y, f (x + y) ∂μ := by
  have hcont_tv := continuous_tvDist_dirac_conv_of_absolutelyContinuous hμ
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith [(abs_nonneg (f 0)).trans (hbound 0)]
  have htend0 : Tendsto (fun x : G ↦ tvDist (Measure.dirac x ∗ μ) μ) (𝓝 0) (𝓝 0) := by
    simpa using (hcont_tv.continuousAt (x := 0)).tendsto
  have hsub : Tendsto (fun x : G ↦ x - x₀) (𝓝 x₀) (𝓝 0) := by
    have h : Continuous fun x : G ↦ x - x₀ := continuous_id.sub continuous_const
    simpa using (h.continuousAt (x := x₀)).tendsto
  filter_upwards [(htend0.comp hsub).eventually (Iio_mem_nhds (div_pos hε hC1))] with x htv_lt
  have hint_eq (a : G) : ∫ y, f (a + y) ∂μ = ∫ z, f z ∂(Measure.dirac a ∗ μ) := by
    rw [Measure.dirac_conv,
      integral_map (measurable_const_add a).aemeasurable hf.aestronglyMeasurable]
  rw [Real.dist_eq, hint_eq x, hint_eq x₀]
  calc |∫ z, f z ∂(Measure.dirac x ∗ μ) - ∫ z, f z ∂(Measure.dirac x₀ ∗ μ)|
      ≤ C * tvDist (Measure.dirac (x - x₀) ∗ μ) μ := by
        rw [← tvDist_dirac_conv_dirac_conv]; exact abs_integral_sub_le_mul_tvDist hf hbound
    _ ≤ (C + 1) * tvDist (Measure.dirac (x - x₀) ∗ μ) μ :=
        mul_le_mul_of_nonneg_right (by linarith) tvDist_nonneg
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left htv_lt hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- **Hawkes's theorem (converse direction)**: if `μ` is a finite Borel measure on a topological
additive group `G` such that `x ↦ ∫ y, A.indicator 1 (x + y) ∂μ` is continuous for every measurable
set `A`, then `μ ≪ ρ` for any `σ`-finite, open-positive, right-translation-invariant measure `ρ`. -/
theorem absolutelyContinuous_of_continuous_integral_indicator_add {G : Type*} [AddGroup G]
    [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableAdd₂ G]
    {μ ρ : Measure G} [IsFiniteMeasure μ] [SigmaFinite ρ] [ρ.IsAddRightInvariant]
    [ρ.IsOpenPosMeasure]
    (hcont : ∀ A : Set G, MeasurableSet A →
      Continuous fun x : G ↦ ∫ y, A.indicator (1 : G → ℝ) (x + y) ∂μ) :
    μ ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hρA ↦ ?_
  let g : G → ℝ := fun x ↦ ∫ y, A.indicator (1 : G → ℝ) (x + y) ∂μ
  have hg_cont : Continuous g := hcont A hA
  have hg_eq (x : G) : g x = μ.real ((x + ·) ⁻¹' A) := by
    have hind : (fun y ↦ A.indicator (1 : G → ℝ) (x + y)) =
        ((x + ·) ⁻¹' A).indicator (1 : G → ℝ) := by
      ext y; by_cases hy : x + y ∈ A <;> simp [hy]
    rw [show g x = ∫ y, ((x + ·) ⁻¹' A).indicator (1 : G → ℝ) y ∂μ from by simp only [g, hind],
      integral_indicator_one (measurable_const_add x hA)]
  have hofReal_g (x : G) :
      ENNReal.ofReal (g x) = ∫⁻ y, A.indicator (1 : G → ℝ≥0∞) (x + y) ∂μ := by
    rw [hg_eq, ofReal_measureReal, ← lintegral_indicator_one (measurable_const_add x hA)]
    exact lintegral_congr fun y ↦ by by_cases hy : x + y ∈ A <;> simp [hy]
  have hlint_zero : ∫⁻ x, ENNReal.ofReal (g x) ∂ρ = 0 := by
    simp_rw [hofReal_g]
    have hmeas : Measurable fun p : G × G ↦ A.indicator (1 : G → ℝ≥0∞) (p.1 + p.2) :=
      (measurable_one.indicator hA).comp measurable_add
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    have hinner (y : G) : ∫⁻ x, A.indicator (1 : G → ℝ≥0∞) (x + y) ∂ρ = 0 := by
      rw [lintegral_add_right_eq_self (fun z ↦ A.indicator (1 : G → ℝ≥0∞) z) y,
        lintegral_indicator_one hA, hρA]
    simp [hinner]
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hpos : 0 < g 0 := lt_of_le_of_ne (hg_eq 0 ▸ measureReal_nonneg) (Ne.symm hne)
    have hρU_pos : 0 < ρ {x | 0 < g x} :=
      (isOpen_lt continuous_const hg_cont).measure_pos ρ ⟨0, hpos⟩
    have hae : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[ρ] 0 :=
      (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hg_cont.measurable)).1 hlint_zero
    exact hρU_pos.ne' (measure_mono_null (fun x hx ↦ (ENNReal.ofReal_pos.2 hx).ne') hae)
  rw [hg_eq 0] at hg0
  have hpre : ((0 : G) + ·) ⁻¹' A = A := by ext y; simp
  rw [hpre, measureReal_def, ENNReal.toReal_eq_zero_iff] at hg0
  exact hg0.resolve_right (measure_ne_top μ A)

end HawkesAndBallOverlap

/-! ### 5. Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 1)` -/

section Witnesses

/-- **Positive witness on `EuclideanSpace ℝ (Fin 1)`**: Lebesgue measure restricted to the closed
unit ball satisfies `IsFiniteMeasure`, `≪ volume`, `absPart ≠ 0`, uniform ball-overlap positivity,
and Hawkes's translation continuity. -/
theorem exists_closedBall_pos_inf_dirac_conv_unitBall_real :
    let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    IsFiniteMeasure μ ∧ μ ≪ volume ∧ μ.absPart volume ≠ 0 ∧
      (∃ δ > 0, ∃ η > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ,
        η ≤ (μ ⊓ (Measure.dirac x ∗ μ)).real univ) ∧
      (∀ f : EuclideanSpace ℝ (Fin 1) → ℝ, Measurable f → (∀ z, |f z| ≤ 1) →
        Continuous fun x ↦ ∫ y, f (x + y) ∂μ) := by
  intro μ
  have hfin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hpos : 0 < μ univ := by
    have hball : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    exact hball.trans_le (by
      rw [Measure.restrict_apply_univ]; exact measure_mono Metric.ball_subset_closedBall)
  have habs : μ.absPart volume ≠ 0 := by
    rw [Measure.absPart_def, μ.withDensity_rnDeriv_eq volume hac]
    exact mt (fun h0 ↦ by simp [h0] at hpos) (ne_of_gt hpos).symm
  exact ⟨hfin, hac, habs, exists_closedBall_pos_inf_dirac_conv_of_absPart_ne_zero μ habs,
    fun _ hf hb ↦ continuous_integral_add_of_absolutelyContinuous hac hf hb⟩

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 1)`**: `Measure.dirac 0` has `absPart = 0` and
zero translation overlap for every nonzero shift, refuting uniform ball-overlap positivity. -/
theorem not_exists_closedBall_pos_inf_dirac_conv_dirac_zero_real :
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) := Measure.dirac 0
    ν.absPart volume = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), x ≠ 0 →
        tvDist (Measure.dirac x ∗ ν) ν = 2 ∧ (ν ⊓ (Measure.dirac x ∗ ν)).real univ = 0) ∧
      ¬ ∃ δ > 0, ∃ η > 0, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) δ,
        η ≤ (ν ⊓ (Measure.dirac x ∗ ν)).real univ := by
  intro ν
  have hsing : ν ⟂ₘ volume :=
    ⟨{(0 : EuclideanSpace ℝ (Fin 1))}ᶜ, (measurableSet_singleton 0).compl, by simp [ν], by
      simp [measure_singleton]⟩
  have hshift (x : EuclideanSpace ℝ (Fin 1)) (hx : x ≠ 0) :
      tvDist (Measure.dirac x ∗ ν) ν = 2 ∧ (ν ⊓ (Measure.dirac x ∗ ν)).real univ = 0 := by
    have htv : tvDist (Measure.dirac x ∗ ν) ν = 2 := by simp [ν, hx]
    refine ⟨htv, ?_⟩
    rw [Measure.inf_dirac_conv_real_univ_eq, htv]; norm_num [ν]
  refine ⟨(Measure.absPart_eq_zero_iff_mutuallySingular ν volume).2 hsing, hshift, ?_⟩
  rintro ⟨δ, hδ, η, hη, hbound⟩
  let x : EuclideanSpace ℝ (Fin 1) := δ • euclidFirstBasis 1
  have hx_norm : ‖x‖ = δ := by simp [x, norm_smul, abs_of_pos hδ]
  have hx_ne : x ≠ 0 := by
    intro h0
    have : ‖x‖ = 0 := by simp [h0]
    linarith
  have hle := hbound x (by simp [Metric.mem_closedBall, dist_zero_right, hx_norm])
  rw [(hshift x hx_ne).2] at hle; linarith

/-- **Sharpness witness for Hawkes's theorem on `EuclideanSpace ℝ (Fin 1)`**: for `Measure.dirac 0`,
the translated integral of the indicator of `{0}` is discontinuous at `0`. -/
theorem not_continuous_integral_indicator_add_dirac_zero_real :
    ¬ Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦
      ∫ y, ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))).indicator
        (1 : EuclideanSpace ℝ (Fin 1) → ℝ) (x + y) ∂(Measure.dirac 0) := by
  intro hcont
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
    ∫ y, ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))).indicator
      (1 : EuclideanSpace ℝ (Fin 1) → ℝ) (x + y) ∂(Measure.dirac 0)
  have h0 : g 0 = 1 := by simp [g]
  have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • euclidFirstBasis 1) atTop (𝓝 0) := by
    have h0' : (0 : EuclideanSpace ℝ (Fin 1)) = (0 : ℝ) • euclidFirstBasis 1 := by simp
    rw [h0']
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).smul_const _
  have hcomp : Tendsto (g ∘ fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • euclidFirstBasis 1) atTop (𝓝 1) := by
    have h : Tendsto (g ∘ fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • euclidFirstBasis 1) atTop (𝓝 (g 0)) :=
      (hcont.continuousAt (x := 0)).tendsto.comp hlim
    rwa [h0] at h
  have hev : (g ∘ fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹) • euclidFirstBasis 1) = fun _ ↦ 0 := by
    ext n
    have hpos : 0 < (n + 1 : ℝ)⁻¹ := inv_pos.2 (by positivity)
    have hne : ((n + 1 : ℝ)⁻¹) • euclidFirstBasis 1 ≠ 0 := fun hzero ↦ by
      have hn : ‖((n + 1 : ℝ)⁻¹) • euclidFirstBasis 1‖ = 0 := by simp [hzero]
      rw [norm_smul, norm_euclidFirstBasis, mul_one, Real.norm_eq_abs, abs_of_pos hpos] at hn
      exact hpos.ne' hn
    simp [g, hne]
  rw [hev] at hcomp
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hcomp
  norm_num at h01

end Witnesses

end MeasureTheory
