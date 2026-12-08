module

public import PaperLib.Probability.Permuton.BrownianSeparable
public import PaperLib.Probability.Permuton.Empirical
public import PaperLib.Probability.Permuton.Wasserstein
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Real

/-!
# Weak Convergence, Convergence in Probability, and Second-Moment Criteria for Permutons

Building on the Borel measurable structure and second countability of `Permuton` from
`PaperLib.Probability.Permuton.Wasserstein` (together with `Permuton.instMeasurableSpace` from
`PaperLib.Probability.Permuton.BrownianSeparable`), this module defines convergence in probability
of random permutons (`Permuton.TendstoInProb`), proves the bounded-continuous test-integral
characterization of convergence in probability via separability of `C(unitSquare, ℝ)` and
compactness of `Permuton`, establishes uniform cell-point approximation for empirical permuton
integrals, derives the second-moment and two-point expectation criteria for convergence in
probability of random empirical permutons, and verifies weak and in-probability convergence of the
identity empirical permutons to `Permuton.id`.

## Main declarations

* `ProbabilityTheory.measurable_empiricalPermuton`,
  `ProbabilityTheory.continuous_integral_boundedContinuousFunction_permuton`: measurability of
  `empiricalPermuton` and weak continuity of bounded continuous test integrals.
* `ProbabilityTheory.unitSquare`, `ProbabilityTheory.projUnitSquare`,
  `ProbabilityTheory.Permuton.TendstoInProb`,
  `ProbabilityTheory.Permuton.tendstoInProb_of_forall_integral_tendstoInMeasure`: unit-square
  retraction, convergence in probability on `Permuton`, and its test-integral characterization.
* `ProbabilityTheory.Permuton.abs_integral_empiricalPermuton_sub_avg_le`,
  `ProbabilityTheory.Permuton.abs_integral_empiricalPermuton_sub_avg_left_le`,
  `ProbabilityTheory.Permuton.tendsto_sup_abs_integral_empiricalPermuton_sub_avg`,
  `ProbabilityTheory.Permuton.tendsto_sup_abs_integral_empiricalPermuton_sub_avg_left`: uniform
  cell-point approximation of empirical permuton integrals.
* `ProbabilityTheory.Permuton.tendstoInProb_empiricalPermuton_of_integral_sq`,
  `ProbabilityTheory.Permuton.tendstoInProb_empiricalPermuton_of_twoPoint_tendsto`: second-moment
  and two-point expectation criteria for convergence in probability of random empirical permutons.
* `ProbabilityTheory.Permuton.tendsto_empiricalPermuton_one`,
  `ProbabilityTheory.Permuton.tendstoInProb_empiricalPermuton_one`: convergence witnesses for the
  identity permutations.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Measurability and Convergence in Probability on `Permuton` -/

/-- The empirical permuton embedding `Equiv.Perm (Fin n) → Permuton` is measurable when
`Equiv.Perm (Fin n)` carries the discrete σ-algebra `⊤`. -/
theorem measurable_empiricalPermuton {n : ℕ} [NeZero n] :
    @Measurable (Equiv.Perm (Fin n)) Permuton ⊤ _ (empiricalPermuton (n := n)) :=
  fun _ _ ↦ trivial

/-- The empirical permuton embedding `Equiv.Perm (Fin n) → Permuton` is measurable for any discrete
measurable structure on `Equiv.Perm (Fin n)`. -/
theorem measurable_empiricalPermuton_of_discrete (n : ℕ) [NeZero n]
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))] :
    Measurable (empiricalPermuton (n := n)) :=
  Measurable.of_discrete

/-- For every bounded continuous function `f : (ℝ × ℝ) →ᵇ ℝ`, the integral functional
`μ ↦ ∫ p, f p ∂μ.toMeasure` is continuous on `Permuton`. -/
theorem continuous_integral_boundedContinuousFunction_permuton (f : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun μ : Permuton ↦ ∫ p, f p ∂μ.toMeasure) := by
  have heq : (fun μ : Permuton ↦ ∫ p, f p ∂μ.toMeasure) =
      (fun π : ProbabilityMeasure (ℝ × ℝ) ↦ ∫ p, f p ∂π) ∘ Permuton.toProbMeasure := by
    ext μ; simp
  rw [heq]
  exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
    Permuton.isClosedEmbedding_toProbMeasure.continuous

/-- The closed unit square `[0, 1] × [0, 1]` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def : unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by rfl

/-- Membership in `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare {p : ℝ × ℝ} :
    p ∈ unitSquare ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [unitSquare_def]; rfl

/-- `unitSquare` is compact in `ℝ × ℝ`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc

/-- `unitSquare` is a compact topological space as a subtype of `ℝ × ℝ`. -/
instance instCompactSpaceUnitSquare : CompactSpace unitSquare :=
  isCompact_iff_compactSpace.mp isCompact_unitSquare

/-- Continuous coordinatewise retraction `projUnitSquare : ℝ × ℝ → unitSquare` onto the closed
unit square via `Set.projIcc 0 1 zero_le_one`. -/
def projUnitSquare (p : ℝ × ℝ) : unitSquare :=
  ⟨((Set.projIcc 0 1 zero_le_one p.1 : ℝ), (Set.projIcc 0 1 zero_le_one p.2 : ℝ)),
    mem_unitSquare.mpr ⟨(Set.projIcc 0 1 zero_le_one p.1).2, (Set.projIcc 0 1 zero_le_one p.2).2⟩⟩

/-- Definitional unfolding of `projUnitSquare`. -/
theorem projUnitSquare_def (p : ℝ × ℝ) :
    projUnitSquare p =
      ⟨((Set.projIcc 0 1 zero_le_one p.1 : ℝ), (Set.projIcc 0 1 zero_le_one p.2 : ℝ)),
        mem_unitSquare.mpr
          ⟨(Set.projIcc 0 1 zero_le_one p.1).2, (Set.projIcc 0 1 zero_le_one p.2).2⟩⟩ := by rfl

/-- `projUnitSquare` fixes every point of `unitSquare`. -/
@[simp, grind =]
theorem val_projUnitSquare_of_mem {p : ℝ × ℝ} (hp : p ∈ unitSquare) :
    (projUnitSquare p : ℝ × ℝ) = p := by
  rw [mem_unitSquare] at hp; rw [projUnitSquare_def]
  ext <;> dsimp <;> rw [Set.coe_projIcc]
  · rw [min_eq_right hp.1.2, max_eq_right hp.1.1]
  · rw [min_eq_right hp.2.2, max_eq_right hp.2.1]

/-- `projUnitSquare` is continuous. -/
theorem continuous_projUnitSquare : Continuous projUnitSquare :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))) _

private def extendUnitSquare (g : C(unitSquare, ℝ)) : (ℝ × ℝ) →ᵇ ℝ :=
  (ContinuousMap.equivBoundedOfCompact unitSquare ℝ g).compContinuous
    ⟨projUnitSquare, continuous_projUnitSquare⟩

private lemma permuton_eq_of_forall_mem_dense_integral_eq {D : Set C(unitSquare, ℝ)}
    (hD : Dense D) {μ ν : Permuton}
    (heq : ∀ g ∈ D,
      ∫ p, extendUnitSquare g p ∂μ.toMeasure = ∫ p, extendUnitSquare g p ∂ν.toMeasure) :
    μ = ν := by
  have hcont (ρ : Permuton) :
      Continuous (fun g : C(unitSquare, ℝ) ↦ ∫ p, extendUnitSquare g p ∂ρ.toMeasure) := by
    rw [continuous_iff_continuousAt]
    intro g
    rw [ContinuousAt, (Metric.nhds_basis_ball (x := g)).tendsto_iff
      (Metric.nhds_basis_ball (x := ∫ p, extendUnitSquare g p ∂ρ.toMeasure))]
    refine fun ε hε ↦ ⟨ε, hε, fun g' hg' ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, ← integral_sub ((extendUnitSquare g').integrable _)
      ((extendUnitSquare g).integrable _), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_lt ?_
    have hle : ∫ p, ‖extendUnitSquare g' p - extendUnitSquare g p‖ ∂ρ.toMeasure ≤
        ∫ _ : ℝ × ℝ, (dist g' g : ℝ) ∂ρ.toMeasure :=
      integral_mono
        (((extendUnitSquare g').integrable _).sub ((extendUnitSquare g).integrable _)).norm
        (integrable_const _) fun p ↦ by
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact ContinuousMap.dist_apply_le_dist (projUnitSquare p)
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
    exact hle.trans_lt (Metric.mem_ball.mp hg')
  have hall := congrFun (Continuous.ext_on hD (hcont μ) (hcont ν) heq)
  have hint_eq (ρ : Permuton) (f : (ℝ × ℝ) →ᵇ ℝ) :
      ∫ p, extendUnitSquare (f.toContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩) p
          ∂ρ.toMeasure = ∫ p, f p ∂ρ.toMeasure :=
    integral_congr_ae (ρ.ae_mem_Icc.mono fun p hp ↦ by
      change f ((projUnitSquare p : ℝ × ℝ)) = f p
      rw [val_projUnitSquare_of_mem (mem_unitSquare.mpr hp)])
  have htend : Tendsto (fun _ : ℕ ↦ μ) atTop (𝓝 ν) :=
    Permuton.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ by
      rw [← hint_eq μ f, ← hint_eq ν f, hall _]; exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds htend

namespace Permuton

/-- **Convergence in probability on `Permuton`**: a sequence of random permutons
`μs n : Ω → Permuton` under measures `P n` converges in probability to `μ₀` when for every weak
neighborhood `U ∈ 𝓝 μ₀`, `(P n).real {ω | μs n ω ∉ U} → 0` as `n → ∞`. -/
def TendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (μs : ℕ → Ω → Permuton) (μ₀ : Permuton) : Prop :=
  ∀ U ∈ 𝓝 μ₀, Tendsto (fun n ↦ (P n).real {ω | μs n ω ∉ U}) atTop (𝓝 0)

/-- Definitional unfolding of `Permuton.TendstoInProb`. -/
theorem tendstoInProb_def {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (μs : ℕ → Ω → Permuton) (μ₀ : Permuton) :
    TendstoInProb P μs μ₀ ↔
      ∀ U ∈ 𝓝 μ₀, Tendsto (fun n ↦ (P n).real {ω | μs n ω ∉ U}) atTop (𝓝 0) := Iff.rfl

/-- Characterization of `Permuton.TendstoInProb`. -/
theorem tendstoInProb_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} {μs : ℕ → Ω → Permuton} {μ₀ : Permuton} :
    TendstoInProb P μs μ₀ ↔
      ∀ U ∈ 𝓝 μ₀, Tendsto (fun n ↦ (P n).real {ω | μs n ω ∉ U}) atTop (𝓝 0) := Iff.rfl

/-- Constant sequence of permutons equal to `μ₀` converges in probability to `μ₀`. -/
@[simp]
theorem tendstoInProb_const {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (μ₀ : Permuton) :
    TendstoInProb P (fun _ _ ↦ μ₀) μ₀ := fun U hU ↦ by
  have hemp : {ω : Ω | μ₀ ∉ U} = ∅ := eq_empty_of_forall_notMem fun _ h ↦ h (mem_of_mem_nhds hU)
  simp [hemp]

/-- Deterministic weak convergence of permutons implies convergence in probability under any
sequence of measures. -/
theorem tendstoInProb_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) {μs : ℕ → Permuton} {μ₀ : Permuton} (h : Tendsto μs atTop (𝓝 μ₀)) :
    TendstoInProb P (fun n _ ↦ μs n) μ₀ := fun U hU ↦ by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually hU] with n hn
  have hemp : {ω : Ω | μs n ∉ U} = ∅ := eq_empty_of_forall_notMem fun _ hnot ↦ hnot hn
  simp [hemp]

/-- **Integral characterization of convergence in probability on `Permuton`**: if for every bounded
continuous test function `f : (ℝ × ℝ) →ᵇ ℝ`, the integrals `ω ↦ ∫ p, f p ∂(μs n ω).toMeasure`
converge in probability to `∫ p, f p ∂μ₀.toMeasure`, then `μs` converges in probability to `μ₀`. -/
theorem tendstoInProb_of_forall_integral_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ n, IsFiniteMeasure (P n)]
    {μs : ℕ → Ω → Permuton} {μ₀ : Permuton}
    (h : ∀ (f : (ℝ × ℝ) →ᵇ ℝ) {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ (P n).real
        {ω | ε ≤ |∫ p, f p ∂(μs n ω).toMeasure - ∫ p, f p ∂μ₀.toMeasure|})
        atTop (𝓝 0)) :
    TendstoInProb P μs μ₀ := by
  obtain ⟨D, -, hD_dense⟩ := TopologicalSpace.exists_countable_dense C(unitSquare, ℝ)
  intro U hU
  obtain ⟨V, hVU, hV_open, hμ₀V⟩ := mem_nhds_iff.mp hU
  let F : D × ℕ → Set Permuton := fun q ↦ {μ |
    |∫ p, extendUnitSquare q.1.1 p ∂μ.toMeasure -
      ∫ p, extendUnitSquare q.1.1 p ∂μ₀.toMeasure| ≤ 1 / ((q.2 : ℝ) + 1)}
  have hF_closed (q : D × ℕ) : IsClosed (F q) :=
    isClosed_le ((continuous_integral_boundedContinuousFunction_permuton
      (extendUnitSquare q.1.1)).sub continuous_const).abs continuous_const
  have hinter_sub : (⋂ q : D × ℕ, F q) ⊆ V := fun μ hμ ↦ by
    rw [mem_iInter] at hμ
    have heq (g : C(unitSquare, ℝ)) (hg : g ∈ D) :
        ∫ p, extendUnitSquare g p ∂μ.toMeasure = ∫ p, extendUnitSquare g p ∂μ₀.toMeasure :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun m ↦ hμ (⟨g, hg⟩, m)))
        (abs_nonneg _)))
    rwa [permuton_eq_of_forall_mem_dense_integral_eq hD_dense heq]
  have hcov : Vᶜ ⊆ ⋃ q : D × ℕ, (F q)ᶜ := fun μ hμV ↦ by
    by_contra hnot; simp only [mem_iUnion, mem_compl_iff, not_exists, not_not] at hnot
    exact hμV (hinter_sub (mem_iInter.mpr hnot))
  obtain ⟨S, hS⟩ := hV_open.isClosed_compl.isCompact.elim_finite_subcover
    (fun q : D × ℕ ↦ (F q)ᶜ) (fun q ↦ (hF_closed q).isOpen_compl) hcov
  have hle_sum (n : ℕ) : (P n).real {ω | μs n ω ∉ U} ≤
      ∑ q ∈ S, (P n).real {ω | 1 / ((q.2 : ℝ) + 1) ≤
        |∫ p, extendUnitSquare q.1.1 p ∂(μs n ω).toMeasure -
          ∫ p, extendUnitSquare q.1.1 p ∂μ₀.toMeasure|} := by
    have hset : {ω : Ω | μs n ω ∉ U} ⊆ ⋃ q ∈ S, {ω : Ω | 1 / ((q.2 : ℝ) + 1) ≤
        |∫ p, extendUnitSquare q.1.1 p ∂(μs n ω).toMeasure -
          ∫ p, extendUnitSquare q.1.1 p ∂μ₀.toMeasure|} := fun ω hω ↦ by
      obtain ⟨q, hqS, hnq⟩ := mem_iUnion₂.mp (hS fun hV ↦ hω (hVU hV))
      change ¬ (|∫ p, extendUnitSquare q.1.1 p ∂(μs n ω).toMeasure -
        ∫ p, extendUnitSquare q.1.1 p ∂μ₀.toMeasure| ≤ 1 / ((q.2 : ℝ) + 1)) at hnq
      exact mem_iUnion₂.mpr ⟨q, hqS, (not_le.mp hnq).le⟩
    refine (measureReal_mono hset (measure_ne_top _ _)).trans
      (ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) ?_)
    calc P n (⋃ q ∈ S, _) ≤ ∑ q ∈ S, P n _ := measure_biUnion_finset_le S _
      _ = ENNReal.ofReal (∑ q ∈ S, (P n).real _) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
          exact Finset.sum_congr rfl fun _ _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle_sum
    (by simpa using tendsto_finsetSum S fun q _ ↦ h (extendUnitSquare q.1.1) (by positivity))

end Permuton

/-! ### 2. Empirical Permuton Cell-Point Approximation and Second-Moment Convergence -/

namespace Permuton

private lemma abs_integral_empiricalPermuton_sub_avg_of_mem_cell_le {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) (f : (ℝ × ℝ) →ᵇ ℝ) {c : Fin n → ℝ × ℝ}
    (hc : ∀ i : Fin n, c i ∈ empiricalCell n i (σ i)) {ε : ℝ}
    (hosc : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, dist p q ≤ (n : ℝ)⁻¹ → |f p - f q| ≤ ε) :
    |∫ p, f p ∂(empiricalPermuton σ).toMeasure - (n : ℝ)⁻¹ * ∑ i : Fin n, f (c i)| ≤ ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hint_emp : ∫ p, f p ∂(empiricalPermuton σ).toMeasure =
      ∑ i : Fin n, (n : ℝ) * ∫ p in empiricalCell n i (σ i), f p := by
    have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        Integrable f (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i))) := by
      intro i _
      have hvol : volume (empiricalCell n i (σ i)) < ∞ := by
        rw [volume_empiricalCell]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have : IsFiniteMeasure
          (ENNReal.ofReal (n : ℝ) • volume.restrict (empiricalCell n i (σ i))) := ⟨by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol⟩
      exact f.integrable _
    rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def, integral_finsetSum_measure hfin]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg n)]
  have hcell_sub (i j : Fin n) : empiricalCell n i j ⊆ unitSquare := fun p hp ↦ by
    rw [empiricalCell_def, mem_prod] at hp
    exact mem_unitSquare.mpr
      ⟨⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hp.1.1,
        hp.1.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt))⟩,
       ⟨(div_nonneg (Nat.cast_nonneg _) hn_pos.le).trans hp.2.1,
        hp.2.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))⟩⟩
  have hcell_dist (i j : Fin n) {p q : ℝ × ℝ}
      (hp : p ∈ empiricalCell n i j) (hq : q ∈ empiricalCell n i j) : dist p q ≤ (n : ℝ)⁻¹ := by
    rw [empiricalCell_def, mem_prod, mem_Icc, mem_Icc] at hp hq
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
    have hwidth (a : Fin n) : ((a : ℝ) + 1) / n - (a : ℝ) / n = (n : ℝ)⁻¹ := by
      field_simp [hn_ne]; ring
    exact ⟨abs_le.mpr ⟨by linarith [hwidth i, hp.1.1, hq.1.2],
        by linarith [hwidth i, hp.1.2, hq.1.1]⟩,
      abs_le.mpr ⟨by linarith [hwidth j, hp.2.1, hq.2.2],
        by linarith [hwidth j, hp.2.2, hq.2.1]⟩⟩
  have hvol_real (i : Fin n) :
      (volume.restrict (empiricalCell n i (σ i))).real univ = ((n : ℝ) ^ 2)⁻¹ := by
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      volume_empiricalCell, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
    ring
  have hterm_le (i : Fin n) :
      |((n : ℝ) * ∫ p in empiricalCell n i (σ i), f p) - (n : ℝ)⁻¹ * f (c i)| ≤ (n : ℝ)⁻¹ * ε := by
    have : IsFiniteMeasure (volume.restrict (empiricalCell n i (σ i))) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, volume_empiricalCell]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hsub : ((n : ℝ) * ∫ p in empiricalCell n i (σ i), f p) - (n : ℝ)⁻¹ * f (c i) =
        (n : ℝ) * ∫ p in empiricalCell n i (σ i), (f p - f (c i)) := by
      rw [integral_sub (f.integrable _) (integrable_const _), integral_const, smul_eq_mul,
        mul_sub, hvol_real i, ← mul_assoc]; congr 1; field_simp [hn_ne]
    rw [hsub, abs_mul, abs_of_pos hn_pos, ← Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hn_pos.le).trans ?_
    have hle_on : ∀ᵐ p ∂(volume.restrict (empiricalCell n i (σ i))), ‖f p - f (c i)‖ ≤ ε := by
      filter_upwards [ae_restrict_mem (measurableSet_empiricalCell n i (σ i))] with p hp
      rw [Real.norm_eq_abs]
      exact hosc p (hcell_sub i (σ i) hp) (c i) (hcell_sub i (σ i) (hc i))
        (hcell_dist i (σ i) hp (hc i))
    have h1 := integral_mono_ae ((f.integrable _).sub (integrable_const _)).norm
      (integrable_const ε) hle_on
    rw [integral_const, smul_eq_mul, hvol_real i] at h1
    refine (mul_le_mul_of_nonneg_left h1 hn_pos.le).trans_eq ?_; field_simp [hn_ne]
  rw [hint_emp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin n, |((n : ℝ) * ∫ p in empiricalCell n i (σ i), f p) - (n : ℝ)⁻¹ * f (c i)|
      ≤ ∑ _i : Fin n, (n : ℝ)⁻¹ * ε := Finset.sum_le_sum fun i _ ↦ hterm_le i
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

private lemma cell_corner_mem {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (((i.val + 1 : ℝ) / n), ((σ i).val + 1 : ℝ) / n) ∈ empiricalCell n i (σ i) ∧
      (((i.val : ℝ) / n), ((σ i).val : ℝ) / n) ∈ empiricalCell n i (σ i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  simp only [empiricalCell_def, mem_prod, mem_Icc]
  exact ⟨⟨⟨div_le_div_of_nonneg_right (by linarith) hn_pos.le, le_rfl⟩,
      ⟨div_le_div_of_nonneg_right (by linarith) hn_pos.le, le_rfl⟩⟩,
    ⟨⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩,
      ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) hn_pos.le⟩⟩⟩

/-- **Cell-point approximation bound (upper-right vertices)**: for `f : (ℝ × ℝ) →ᵇ ℝ`, `n ≥ 1`, and
any `σ : Equiv.Perm (Fin n)`, the difference between `∫ f d(empiricalPermuton σ)` and the
`((i + 1) / n, (σ(i) + 1) / n)` sample average is bounded by the `1 / n` oscillation modulus of `f`
on `[0, 1]²`. -/
theorem abs_integral_empiricalPermuton_sub_avg_le {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) (f : (ℝ × ℝ) →ᵇ ℝ) {ε : ℝ}
    (hosc : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, dist p q ≤ (n : ℝ)⁻¹ → |f p - f q| ≤ ε) :
    |∫ p, f p ∂(empiricalPermuton σ).toMeasure -
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (((i.val + 1 : ℝ) / n), ((σ i).val + 1 : ℝ) / n)| ≤ ε :=
  abs_integral_empiricalPermuton_sub_avg_of_mem_cell_le σ f (fun i ↦ (cell_corner_mem σ i).1) hosc

/-- **Cell-point approximation bound (lower-left vertices)**: variant of
`abs_integral_empiricalPermuton_sub_avg_le` at the points `(i / n, σ(i) / n)`. -/
theorem abs_integral_empiricalPermuton_sub_avg_left_le {n : ℕ} [NeZero n]
    (σ : Equiv.Perm (Fin n)) (f : (ℝ × ℝ) →ᵇ ℝ) {ε : ℝ}
    (hosc : ∀ p ∈ unitSquare, ∀ q ∈ unitSquare, dist p q ≤ (n : ℝ)⁻¹ → |f p - f q| ≤ ε) :
    |∫ p, f p ∂(empiricalPermuton σ).toMeasure -
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (((i.val : ℝ) / n), ((σ i).val : ℝ) / n)| ≤ ε :=
  abs_integral_empiricalPermuton_sub_avg_of_mem_cell_le σ f (fun i ↦ (cell_corner_mem σ i).2) hosc

private lemma inv_nat_lt_of_one_div_succ_lt {N m : ℕ} {δ : ℝ}
    (hN : 1 / ((N : ℝ) + 1) < δ) (hm : N + 1 ≤ m) : (m : ℝ)⁻¹ < δ :=
  (inv_anti₀ (by positivity) (by exact_mod_cast hm) :
    (m : ℝ)⁻¹ ≤ ((N : ℝ) + 1)⁻¹).trans_lt (by rwa [← one_div])

private lemma tendsto_sup_abs_integral_empiricalPermuton_sub_avg_aux (f : (ℝ × ℝ) →ᵇ ℝ)
    (c : ∀ n : ℕ, [NeZero n] → Equiv.Perm (Fin n) → Fin n → ℝ × ℝ)
    (hc : ∀ (n : ℕ) [NeZero n] (σ : Equiv.Perm (Fin n)) (i : Fin n),
      c n σ i ∈ empiricalCell n i (σ i)) :
    Tendsto (fun n : ℕ ↦ ⨆ σ : Equiv.Perm (Fin (n + 1)),
        |∫ p, f p ∂(empiricalPermuton σ).toMeasure -
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f (c (n + 1) σ i)|)
      atTop (𝓝 0) := by
  have hunif : UniformContinuousOn f unitSquare :=
    isCompact_unitSquare.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_lt := inv_nat_lt_of_one_div_succ_lt hN (Nat.succ_le_succ hn)
  have hsup_nonneg : 0 ≤ ⨆ σ : Equiv.Perm (Fin (n + 1)),
      |∫ p, f p ∂(empiricalPermuton σ).toMeasure -
        ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f (c (n + 1) σ i)| :=
    le_ciSup_of_le (Finite.bddAbove_range _) (1 : Equiv.Perm (Fin (n + 1))) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  refine (ciSup_le fun σ ↦ abs_integral_empiricalPermuton_sub_avg_of_mem_cell_le σ f
    (hc (n + 1) σ) fun p hp q hq hpq ↦ ?_).trans_lt (half_lt_self hε)
  rw [← Real.dist_eq]; exact (hδ_unif p hp q hq (hpq.trans_lt hn_lt)).le

/-- **Uniform cell-point approximation (upper-right vertices)**: for every `f : (ℝ × ℝ) →ᵇ ℝ`, the
supremum over `σ : Equiv.Perm (Fin (n + 1))` of the difference between `∫ f d(empiricalPermuton σ)`
and the `((i + 1) / (n + 1), (σ(i) + 1) / (n + 1))` sample average tends to `0` as `n → ∞`. -/
theorem tendsto_sup_abs_integral_empiricalPermuton_sub_avg (f : (ℝ × ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ⨆ σ : Equiv.Perm (Fin (n + 1)),
        |∫ p, f p ∂(empiricalPermuton σ).toMeasure - ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            f (((i.val + 1 : ℝ) / (n + 1 : ℕ)), ((σ i).val + 1 : ℝ) / (n + 1 : ℕ))|)
      atTop (𝓝 0) :=
  tendsto_sup_abs_integral_empiricalPermuton_sub_avg_aux f
    (fun n _ σ i ↦ (((i.val + 1 : ℝ) / n), ((σ i).val + 1 : ℝ) / n))
    (fun _ _ σ i ↦ (cell_corner_mem σ i).1)

/-- **Uniform cell-point approximation (lower-left vertices)**: variant of
`tendsto_sup_abs_integral_empiricalPermuton_sub_avg` at `(i / (n + 1), σ(i) / (n + 1))`. -/
theorem tendsto_sup_abs_integral_empiricalPermuton_sub_avg_left (f : (ℝ × ℝ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ⨆ σ : Equiv.Perm (Fin (n + 1)),
        |∫ p, f p ∂(empiricalPermuton σ).toMeasure - ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            f (((i.val : ℝ) / (n + 1 : ℕ)), ((σ i).val : ℝ) / (n + 1 : ℕ))|)
      atTop (𝓝 0) :=
  tendsto_sup_abs_integral_empiricalPermuton_sub_avg_aux f
    (fun n _ σ i ↦ (((i.val : ℝ) / n), ((σ i).val : ℝ) / n))
    (fun _ _ σ i ↦ (cell_corner_mem σ i).2)

/-- **Second-moment criterion for convergence in probability of empirical permutons**: if for every
`f : (ℝ × ℝ) →ᵇ ℝ`, the first and second moments of the discrete cell-point average
`(N n)⁻¹ ∑ i, f ((i + 1) / N n, (σ n ω i + 1) / N n)` converge to `∫ f dμ₀` and `(∫ f dμ₀)²`,
then `empiricalPermuton (σ n ω) → μ₀` in probability. -/
theorem tendstoInProb_empiricalPermuton_of_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {σ : ∀ n, Ω → Equiv.Perm (Fin (N n))}
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (N n)))]
    [∀ n, DiscreteMeasurableSpace (Equiv.Perm (Fin (N n)))]
    (hσ : ∀ n, Measurable (σ n)) {μ₀ : Permuton}
    (hmean : ∀ f : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, ((N n : ℝ)⁻¹ * ∑ i : Fin (N n),
        f (((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n)) ∂(P n))
        atTop (𝓝 (∫ p, f p ∂μ₀.toMeasure)))
    (hsq : ∀ f : (ℝ × ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, (((N n : ℝ)⁻¹ * ∑ i : Fin (N n),
        f (((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n)) ^ 2) ∂(P n))
        atTop (𝓝 ((∫ p, f p ∂μ₀.toMeasure) ^ 2))) :
    TendstoInProb P (fun n ω ↦ empiricalPermuton (σ n ω)) μ₀ := by
  refine tendstoInProb_of_forall_integral_tendstoInMeasure fun f ε hε ↦ ?_
  let S : ∀ n : ℕ, Ω → ℝ := fun n ω ↦
    (N n : ℝ)⁻¹ * ∑ i : Fin (N n), f (((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n)
  let c : ℝ := ∫ p, f p ∂μ₀.toMeasure
  have hS_meas (n : ℕ) : Measurable (S n) :=
    (Measurable.of_discrete (α := Equiv.Perm (Fin (N n))) (f := fun τ ↦
      (N n : ℝ)⁻¹ * ∑ i : Fin (N n),
        f (((i.val + 1 : ℝ) / N n), ((τ i).val + 1 : ℝ) / N n))).comp (hσ n)
  have hS_bd (n : ℕ) (ω : Ω) : ‖S n ω‖ ≤ ‖f‖ := by
    have hn_pos : (0 : ℝ) < N n := Nat.cast_pos.mpr (NeZero.pos (N n))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ f.norm_coe_le_norm _)) (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hS_int (n : ℕ) : Integrable (S n) (P n) :=
    Integrable.of_bound (hS_meas n).aestronglyMeasurable ‖f‖ (Eventually.of_forall (hS_bd n))
  have hS_sq_int (n : ℕ) : Integrable (fun ω ↦ (S n ω) ^ 2) (P n) :=
    Integrable.of_bound ((hS_meas n).pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (hS_bd n ω) 2)
  have hL2_tendsto : Tendsto (fun n ↦ ∫ ω, (S n ω - c) ^ 2 ∂(P n)) atTop (𝓝 0) := by
    have hL2_eq (n : ℕ) : ∫ ω, (S n ω - c) ^ 2 ∂(P n) =
        ∫ ω, (S n ω) ^ 2 ∂(P n) - 2 * c * ∫ ω, S n ω ∂(P n) + c ^ 2 := by
      have hsub : (fun ω ↦ (S n ω - c) ^ 2) = fun ω ↦ (S n ω ^ 2 - 2 * c * S n ω) + c ^ 2 :=
        funext fun ω ↦ by ring
      rw [hsub, integral_add (f := fun ω ↦ S n ω ^ 2 - 2 * c * S n ω) (g := fun _ ↦ c ^ 2)
          ((hS_sq_int n).sub ((hS_int n).const_mul _)) (integrable_const _),
        integral_sub (f := fun ω ↦ S n ω ^ 2) (g := fun ω ↦ 2 * c * S n ω)
          (hS_sq_int n) ((hS_int n).const_mul _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    simp_rw [hL2_eq]
    have hlim : Tendsto (fun n ↦
        ∫ ω, (S n ω) ^ 2 ∂(P n) - 2 * c * ∫ ω, S n ω ∂(P n) + c ^ 2)
        atTop (𝓝 (c ^ 2 - 2 * c * c + c ^ 2)) :=
      ((hsq f).sub ((tendsto_const_nhds (f := atTop) (x := 2 * c)).mul (hmean f))).add
        (tendsto_const_nhds (f := atTop) (x := c ^ 2))
    simpa [show c ^ 2 - 2 * c * c + c ^ 2 = 0 by ring] using hlim
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_unitSquare.uniformContinuousOn_of_continuous f.continuous.continuousOn)
    (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  have hmarkov : ∀ᶠ n in atTop,
      (P n).real {ω | ε ≤ |∫ p, f p ∂(empiricalPermuton (σ n ω)).toMeasure - c|} ≤
        (∫ ω, (S n ω - c) ^ 2 ∂(P n)) / (ε / 2) ^ 2 := by
    filter_upwards [hN.eventually (eventually_ge_atTop (M + 1))] with n hn
    have hm_inv := inv_nat_lt_of_one_div_succ_lt hM hn
    have happrox (ω : Ω) : |∫ p, f p ∂(empiricalPermuton (σ n ω)).toMeasure - S n ω| ≤ ε / 2 :=
      abs_integral_empiricalPermuton_sub_avg_le (σ n ω) f fun p hp q hq hpq ↦ by
        rw [← Real.dist_eq]; exact (hδ_unif p hp q hq (hpq.trans_lt hm_inv)).le
    have hsub : {ω : Ω | ε ≤ |∫ p, f p ∂(empiricalPermuton (σ n ω)).toMeasure - c|} ⊆
        {ω : Ω | (ε / 2) ^ 2 ≤ (S n ω - c) ^ 2} := fun ω hω ↦ by
      change ε ≤ _ at hω
      have h2 : ε / 2 ≤ |S n ω - c| :=
        by linarith [hω, abs_sub_le (∫ p, f p ∂(empiricalPermuton (σ n ω)).toMeasure) (S n ω) c,
          happrox ω]
      simpa [sq_abs] using pow_le_pow_left₀ (half_pos hε).le h2 2
    have hint_diff : Integrable (fun ω ↦ (S n ω - c) ^ 2) (P n) :=
      ((hS_sq_int n).sub ((hS_int n).const_mul (2 * c))).add (integrable_const (c ^ 2)) |>.congr
        (Eventually.of_forall fun ω ↦ by dsimp; ring)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((le_div_iff₀' (sq_pos_of_pos (half_pos hε))).mpr (mul_meas_ge_le_integral_of_nonneg
        (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_diff ((ε / 2) ^ 2)))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hmarkov
    (by simpa using hL2_tendsto.div_const ((ε / 2) ^ 2))

/-- **Two-point sample convergence criterion for random empirical permutons**: if the two-point
uniform sample from `σ n ω` converges in distribution (via expectations of all
`g : (ℝ × ℝ) × (ℝ × ℝ) →ᵇ ℝ`) to `μ₀.toMeasure.prod μ₀.toMeasure`, then
`empiricalPermuton (σ n ω) → μ₀` in probability. -/
theorem tendstoInProb_empiricalPermuton_of_twoPoint_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {σ : ∀ n, Ω → Equiv.Perm (Fin (N n))}
    [∀ n, MeasurableSpace (Equiv.Perm (Fin (N n)))]
    [∀ n, DiscreteMeasurableSpace (Equiv.Perm (Fin (N n)))]
    (hσ : ∀ n, Measurable (σ n)) {μ₀ : Permuton}
    (htwo : ∀ g : ((ℝ × ℝ) × (ℝ × ℝ)) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, ((N n : ℝ) ^ 2)⁻¹ * ∑ i : Fin (N n), ∑ j : Fin (N n),
        g ((((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n),
           (((j.val + 1 : ℝ) / N n), ((σ n ω j).val + 1 : ℝ) / N n)) ∂(P n))
        atTop (𝓝 (∫ q, g q ∂(μ₀.toMeasure.prod μ₀.toMeasure)))) :
    TendstoInProb P (fun n ω ↦ empiricalPermuton (σ n ω)) μ₀ := by
  refine tendstoInProb_empiricalPermuton_of_integral_sq hN hσ (μ₀ := μ₀) (fun f ↦ ?_) (fun f ↦ ?_)
  · let g₁ : ((ℝ × ℝ) × (ℝ × ℝ)) →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
    have hg₁ (n : ℕ) (ω : Ω) :
        ((N n : ℝ) ^ 2)⁻¹ * ∑ i : Fin (N n), ∑ j : Fin (N n),
          g₁ ((((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n),
              (((j.val + 1 : ℝ) / N n), ((σ n ω j).val + 1 : ℝ) / N n)) =
          (N n : ℝ)⁻¹ * ∑ i : Fin (N n),
            f (((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n) := by
      have hn_ne : (N n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (N n))
      simp only [g₁, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← mul_assoc]; field_simp [hn_ne]
    have hlim : ∫ q, g₁ q ∂(μ₀.toMeasure.prod μ₀.toMeasure) = ∫ p, f p ∂μ₀.toMeasure := by
      change ∫ q, f q.1 ∂(μ₀.toMeasure.prod μ₀.toMeasure) = ∫ p, f p ∂μ₀.toMeasure
      rw [integral_prod (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ f q.1) (g₁.integrable _)]; simp
    simpa only [hg₁, hlim] using htwo g₁
  · let g₂ : ((ℝ × ℝ) × (ℝ × ℝ)) →ᵇ ℝ :=
      (f.compContinuous ⟨Prod.fst, continuous_fst⟩) * (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
    have hg₂ (n : ℕ) (ω : Ω) :
        ((N n : ℝ) ^ 2)⁻¹ * ∑ i : Fin (N n), ∑ j : Fin (N n),
          g₂ ((((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n),
              (((j.val + 1 : ℝ) / N n), ((σ n ω j).val + 1 : ℝ) / N n)) =
          ((N n : ℝ)⁻¹ * ∑ i : Fin (N n),
            f (((i.val + 1 : ℝ) / N n), ((σ n ω i).val + 1 : ℝ) / N n)) ^ 2 := by
      simp only [g₂, mul_apply, BoundedContinuousFunction.compContinuous_apply,
        ContinuousMap.coe_mk]
      rw [← Finset.sum_mul_sum, sq, mul_pow]; ring
    have hlim : ∫ q, g₂ q ∂(μ₀.toMeasure.prod μ₀.toMeasure) = (∫ p, f p ∂μ₀.toMeasure) ^ 2 := by
      change ∫ q, f q.1 * f q.2 ∂(μ₀.toMeasure.prod μ₀.toMeasure) = (∫ p, f p ∂μ₀.toMeasure) ^ 2
      rw [integral_prod_mul, sq]
    simpa only [hg₂, hlim] using htwo g₂

/-! ### 3. Identity Permutation Convergence Witnesses -/

/-- **Identity permutation convergence**: the empirical permutons
`empiricalPermuton (1 : Equiv.Perm (Fin (n + 1)))` converge weakly to the diagonal permuton
`Permuton.id` as `n → ∞`. -/
theorem tendsto_empiricalPermuton_one :
    Tendsto (fun n : ℕ ↦ empiricalPermuton (1 : Equiv.Perm (Fin (n + 1))))
      atTop (𝓝 Permuton.id) := by
  rw [tendsto_iff_forall_integral_tendsto]
  intro f
  have havg : Tendsto (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        f (((i.val + 1 : ℝ) / (n + 1 : ℕ)),
          (((1 : Equiv.Perm (Fin (n + 1))) i).val + 1 : ℝ) / (n + 1 : ℕ)))
      atTop (𝓝 (∫ p, f p ∂Permuton.id.toMeasure)) := by
    have hunif : UniformContinuousOn f unitSquare :=
      isCompact_unitSquare.uniformContinuousOn_of_continuous f.continuous.continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn1_pos.ne'
    have hinv_lt := inv_nat_lt_of_one_div_succ_lt hN (Nat.succ_le_succ hn)
    have hid_int : ∫ p, f p ∂Permuton.id.toMeasure = ∑ i : Fin (n + 1),
        ∫ u in ((i.val : ℝ) / (n + 1 : ℕ))..((i.val + 1 : ℝ) / (n + 1 : ℕ)), f (u, u) := by
      rw [Permuton.id_def, integral_map (by fun_prop) f.continuous.aestronglyMeasurable,
        integral_unitUniformMeasure]
      have hsum := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun u : ℝ ↦ f (u, u)) (μ := volume)
        (a := fun k : ℕ ↦ (k : ℝ) / ((n + 1 : ℕ) : ℝ)) (n := n + 1)
        fun k _ ↦ (f.continuous.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _
      simp only [Nat.cast_zero, zero_div, div_self hn1_ne] at hsum
      rw [← hsum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.cast_add, Nat.cast_one]
    have hterm_le (i : Fin (n + 1)) :
        |((n + 1 : ℕ) : ℝ)⁻¹ * f (((i.val + 1 : ℝ) / (n + 1 : ℕ)),
            (((1 : Equiv.Perm (Fin (n + 1))) i).val + 1 : ℝ) / (n + 1 : ℕ)) -
          ∫ u in ((i.val : ℝ) / (n + 1 : ℕ))..((i.val + 1 : ℝ) / (n + 1 : ℕ)), f (u, u)| ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ * (ε / 2) := by
      have hle_ab : (i.val : ℝ) / (n + 1 : ℕ) ≤ (i.val + 1 : ℝ) / (n + 1 : ℕ) :=
        div_le_div_of_nonneg_right (by linarith) hn1_pos.le
      have hwidth : (i.val + 1 : ℝ) / (n + 1 : ℕ) - (i.val : ℝ) / (n + 1 : ℕ) =
          ((n + 1 : ℕ) : ℝ)⁻¹ := by field_simp [hn1_ne]; ring
      have hc_eq : ((n + 1 : ℕ) : ℝ)⁻¹ * f (((i.val + 1 : ℝ) / (n + 1 : ℕ)),
            (((1 : Equiv.Perm (Fin (n + 1))) i).val + 1 : ℝ) / (n + 1 : ℕ)) =
          ∫ _u in ((i.val : ℝ) / (n + 1 : ℕ))..((i.val + 1 : ℝ) / (n + 1 : ℕ)),
            f (((i.val + 1 : ℝ) / (n + 1 : ℕ)), ((i.val + 1 : ℝ) / (n + 1 : ℕ))) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hwidth]; simp
      have hint_d : IntervalIntegrable (fun u : ℝ ↦ f (u, u)) volume
          ((i.val : ℝ) / (n + 1 : ℕ)) ((i.val + 1 : ℝ) / (n + 1 : ℕ)) :=
        (f.continuous.comp (continuous_id.prodMk continuous_id)).intervalIntegrable _ _
      rw [hc_eq, ← intervalIntegral.integral_sub intervalIntegrable_const hint_d,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
        fun u hu ↦ ?_).trans ?_
      · rw [Set.uIoc_of_le hle_ab] at hu
        have hu_0 : 0 ≤ u := (div_nonneg (Nat.cast_nonneg _) hn1_pos.le).trans hu.1.le
        have hu_1 : u ≤ 1 := hu.2.trans ((div_le_one hn1_pos).mpr
          (by exact_mod_cast Nat.succ_le_of_lt i.isLt))
        have hi1_1 : (i.val + 1 : ℝ) / (n + 1 : ℕ) ≤ 1 :=
          (div_le_one hn1_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
        have hdist : dist (((i.val + 1 : ℝ) / (n + 1 : ℕ)), ((i.val + 1 : ℝ) / (n + 1 : ℕ)))
            (u, u) < δ := by
          rw [Prod.dist_eq, max_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          refine lt_of_le_of_lt ?_ hinv_lt; rw [← hwidth]; linarith [hu.1]
        rw [Real.norm_eq_abs, ← Real.dist_eq]
        exact (hδ_unif _ (mem_unitSquare.mpr ⟨⟨by positivity, hi1_1⟩, ⟨by positivity, hi1_1⟩⟩)
          _ (mem_unitSquare.mpr ⟨⟨hu_0, hu_1⟩, ⟨hu_0, hu_1⟩⟩) hdist).le
      · rw [abs_of_nonneg (sub_nonneg.mpr hle_ab), hwidth, mul_comm]
    rw [Real.dist_eq, hid_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
    calc ∑ i : Fin (n + 1), _ ≤ ∑ _i : Fin (n + 1), ((n + 1 : ℕ) : ℝ)⁻¹ * (ε / 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, mul_inv_cancel₀ hn1_ne, one_mul]
      _ < ε := half_lt_self hε
  have hdiff : Tendsto (fun n : ℕ ↦
      ∫ p, f p ∂(empiricalPermuton (1 : Equiv.Perm (Fin (n + 1)))).toMeasure -
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        f (((i.val + 1 : ℝ) / (n + 1 : ℕ)),
          (((1 : Equiv.Perm (Fin (n + 1))) i).val + 1 : ℝ) / (n + 1 : ℕ)))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs]
        exact le_ciSup (f := fun σ : Equiv.Perm (Fin (n + 1)) ↦
          |∫ p, f p ∂(empiricalPermuton σ).toMeasure - ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            f (((i.val + 1 : ℝ) / (n + 1 : ℕ)), ((σ i).val + 1 : ℝ) / (n + 1 : ℕ))|)
          (Finite.bddAbove_range _) 1)
      (tendsto_sup_abs_integral_empiricalPermuton_sub_avg f)
  simpa using hdiff.add havg

/-- The deterministic identity permutation sequence converges in probability to `Permuton.id` under
any sequence of measures. -/
theorem tendstoInProb_empiricalPermuton_one {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) :
    TendstoInProb P (fun n _ ↦ empiricalPermuton (1 : Equiv.Perm (Fin (n + 1)))) Permuton.id :=
  tendstoInProb_of_tendsto P tendsto_empiricalPermuton_one

end Permuton

end ProbabilityTheory
