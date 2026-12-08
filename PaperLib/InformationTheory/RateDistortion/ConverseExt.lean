module

public import PaperLib.InformationTheory.RateDistortion.Remote
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ConditionalProbability

import PaperLib.InformationTheory.ChannelCapacity.Defs
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Operational-to-Information Rate-Distortion Converse

Single-letterization and weak converse theorems for direct and remote rate-distortion block codes
on measurable spaces:

1. **Coordinate-averaged Markov kernel & single-letterization**: for any deterministic $(S, M)$
   block code, averaging coordinate conditional laws produces a single-letter Markov kernel whose
   average distortion equals the block distortion and whose mutual information is bounded by
   $\frac{\log M}{S}$.
2. **Arbitrary measurable alphabets (strict distortion threshold)**: whenever $(R, D)$ is
   operationally achievable, $R_{\mathrm{rem}}(D') \le R \log 2$ and $R(D') \le R \log 2$
   for every $D' > D$.
3. **Strictly interior distortion & finite reconstruction alphabets**: under an interior finite-rate
   kernel or on finite reconstruction alphabets `[Finite β]`, Hilbert-space convex-combination
   compactness (Mazur's theorem in $L^2(P_Y)$) and weak lower semicontinuity of KL divergence
   yield $R_{\mathrm{rem}}(D) \le R \log 2$ and $R(D) \le R \log 2$ at the exact threshold $D$.

## Main declarations

- `InformationTheory.exists_kernel_of_rateDistortionCode`,
  `InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_lt`,
  `InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_lt_of_bdd`,
  `InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_exists_lt`,
  `InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_isAchievableRemoteRD`,
  `InformationTheory.remoteInfoRateDistortion_le_mul_log_two_of_fintype`.
- `InformationTheory.infoRateDistortion_le_remoteInfoRateDistortion_map_diag`,
  `InformationTheory.infoRateDistortion_le_mul_log_two_of_lt`,
  `InformationTheory.infoRateDistortion_le_mul_log_two_of_isAchievableRemoteRD`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

/-! ### Operational-to-information rate-distortion converse -/

section Converse

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ι → ℕ → M} {l : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, zero_apply, Finset.sum_empty]
  | @insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma nnreal_smul_measure_apply {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0) (μ : Measure α) (A : Set α) : (c • μ) A = (c : ℝ≥0∞) * μ A := rfl

private lemma lintegral_finset_sum_measure' {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, lintegral_zero_measure, Finset.sum_empty]
  | @insert a t ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum' {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : Measure α) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma coe_sum_nnreal_eq_one {ι : Type*} {s : Finset ι} {w : ι → ℝ≥0}
    (hw : ∑ i ∈ s, w i = 1) : ∑ i ∈ s, (w i : ℝ≥0∞) = 1 := by
  exact_mod_cast hw

private lemma mutualInfoRV_id_le_of_fintype {ι Ω : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Nonempty ι] [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (f : Ω → ι) (hf : Measurable f) :
    mutualInfoRV id f Q ≤ ENNReal.ofReal (Real.log (Nat.card ι)) := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  have hm : Measurable (fun ω ↦ (ω, f ω)) := measurable_id'.prodMk hf
  let ρ : Measure (Ω × ι) := Q.map (fun ω ↦ (ω, f ω))
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hρ_fst : ρ.fst = Q := by
    dsimp only [ρ]; rw [Measure.fst_map_prodMk measurable_id' hf, Measure.map_id']
  let u : Measure ι := (PMF.uniformFintype ι).toMeasure
  have : IsProbabilityMeasure u := PMF.toMeasure.isProbabilityMeasure _
  let π : Measure (Ω × ι) := Q.prod u
  have hle_kl : mutualInfoRV id f Q ≤ klDiv ρ π := by
    rw [mutualInfoRV_def]; change mutualInfo ρ ≤ klDiv ρ (Q.prod u)
    rw [← hρ_fst]; exact mutualInfo_le_klDiv_fst_prod ρ u
  have hle_smul : ∀ E : Set (Ω × ι), MeasurableSet E →
      ρ E ≤ (Fintype.card ι : ℝ≥0∞) * π E := fun E hE ↦ by
    have hm_ind : Measurable fun ω ↦ ∑ m : ι, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, m) :=
      Finset.measurable_sum Finset.univ fun m _ ↦
        measurable_const.indicator (measurable_prodMk_right hE)
    have hπE : π E = ∫⁻ ω, (Fintype.card ι : ℝ≥0∞)⁻¹ *
        ∑ m : ι, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, m) ∂Q := by
      dsimp only [π, u]; rw [Measure.prod_apply hE]; refine lintegral_congr fun ω ↦ ?_
      rw [PMF.toMeasure_apply_fintype (PMF.uniformFintype ι) (Prod.mk ω ⁻¹' E)]
      have hterm : ∀ m : ι, (Prod.mk ω ⁻¹' E).indicator (PMF.uniformFintype ι) m =
          (Fintype.card ι : ℝ≥0∞)⁻¹ * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, m) := fun m ↦ by
        change (Prod.mk ω ⁻¹' E).indicator (fun _ ↦ (Fintype.card ι : ℝ≥0∞)⁻¹) m = _
        by_cases hm' : (ω, m) ∈ E <;> simp [hm']
      simp_rw [hterm, ← Finset.mul_sum]
    have hρE : ρ E = ∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, f ω) ∂Q := by
      dsimp only [ρ]; rw [Measure.map_apply hm hE]
      calc Q ((fun ω ↦ (ω, f ω)) ⁻¹' E)
          = ∫⁻ _ in (fun ω ↦ (ω, f ω)) ⁻¹' E, (1 : ℝ≥0∞) ∂Q := by rw [setLIntegral_const, one_mul]
        _ = ∫⁻ ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, f ω) ∂Q := by
            rw [← lintegral_indicator (hE.preimage hm) (fun _ ↦ (1 : ℝ≥0∞))]; rfl
    have hpt : ∀ ω : Ω, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, f ω) ≤
        (Fintype.card ι : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞)⁻¹ *
          ∑ m : ι, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, m)) := fun ω ↦ by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _), one_mul]
      exact Finset.single_le_sum (f := fun m : ι ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, m))
        (fun _ _ ↦ zero_le) (Finset.mem_univ (f ω))
    have hpi_eq : (Fintype.card ι : ℝ≥0∞) * π E =
        ∫⁻ ω, (Fintype.card ι : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞)⁻¹ *
          ∑ m : ι, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω, m)) ∂Q := by
      rw [hπE, ← lintegral_const_mul _ (hm_ind.const_mul _)]
    exact (hρE.trans_le (lintegral_mono hpt)).trans_eq hpi_eq.symm
  have hρπ : ρ ≪ π := Measure.AbsolutelyContinuous.mk fun E hE hπ0 ↦ by
    have h := hle_smul E hE; rw [hπ0, mul_zero] at h; exact le_antisymm h (by positivity)
  have hrn_le : ∀ᵐ p ∂π, (ρ.rnDeriv π p).toReal ≤ (Fintype.card ι : ℝ) := by
    have hle_ae : ρ.rnDeriv π ≤ᵐ[π] fun _ ↦ (Fintype.card ι : ℝ≥0∞) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ρ π)
        fun s hs _ ↦ ?_
      rw [setLIntegral_const]; exact (Measure.setLIntegral_rnDeriv hρπ s).trans_le (hle_smul s hs)
    filter_upwards [hle_ae] with p hp
    exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _) (by simpa using hp)
  have hkl_le : klDiv ρ π ≤ ENNReal.ofReal (Real.log (Fintype.card ι)) := by
    rw [klDiv_eq_lintegral_klFun_of_ac hρπ]
    let g : Ω × ι → ℝ := fun p ↦
      (ρ.rnDeriv π p).toReal * Real.log (Fintype.card ι) + 1 - (ρ.rnDeriv π p).toReal
    have hg_int : Integrable g π :=
      ((Measure.integrable_toReal_rnDeriv.mul_const _).add (integrable_const 1)).sub
        Measure.integrable_toReal_rnDeriv
    have hg_eq : ∫ p, g p ∂π = Real.log (Fintype.card ι) := by
      have h1 : (∫ p, ((ρ.rnDeriv π p).toReal * Real.log (Fintype.card ι) + 1 -
          (ρ.rnDeriv π p).toReal) ∂π) =
          (∫ p, ((ρ.rnDeriv π p).toReal * Real.log (Fintype.card ι) + 1) ∂π) -
            ∫ p, (ρ.rnDeriv π p).toReal ∂π :=
        integral_sub ((Measure.integrable_toReal_rnDeriv.mul_const _).add (integrable_const 1))
          Measure.integrable_toReal_rnDeriv
      have h2 : (∫ p, ((ρ.rnDeriv π p).toReal * Real.log (Fintype.card ι) + 1) ∂π) =
          (∫ p, (ρ.rnDeriv π p).toReal * Real.log (Fintype.card ι) ∂π) + ∫ _, (1 : ℝ) ∂π :=
        integral_add (Measure.integrable_toReal_rnDeriv.mul_const _) (integrable_const 1)
      dsimp only [g]; rw [h1, h2, integral_mul_const, Measure.integral_toReal_rnDeriv hρπ,
        integral_const, smul_eq_mul]
      simp only [probReal_univ, one_mul]; ring
    have hbound : ∀ r : ℝ, 0 ≤ r → r ≤ Fintype.card ι →
        klFun r ≤ r * Real.log (Fintype.card ι) + 1 - r := fun r hr0 hrle ↦ by
      rw [klFun_apply]
      have hmul : r * Real.log r ≤ r * Real.log (Fintype.card ι) := by
        rcases hr0.eq_or_lt with rfl | hr_pos
        · simp
        · exact mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos hrle) hr0
      linarith
    have h_ae : (fun p ↦ ENNReal.ofReal (klFun (ρ.rnDeriv π p).toReal)) ≤ᵐ[π]
        fun p ↦ ENNReal.ofReal (g p) :=
      hrn_le.mono fun p hp ↦ ENNReal.ofReal_le_ofReal (hbound _ ENNReal.toReal_nonneg hp)
    have hnn_g : 0 ≤ᵐ[π] g :=
      hrn_le.mono fun p hp ↦
        (klFun_nonneg ENNReal.toReal_nonneg).trans (hbound _ ENNReal.toReal_nonneg hp)
    calc ∫⁻ p, ENNReal.ofReal (klFun (ρ.rnDeriv π p).toReal) ∂π
        ≤ ∫⁻ p, ENNReal.ofReal (g p) ∂π := lintegral_mono_ae h_ae
      _ = ENNReal.ofReal (∫ p, g p ∂π) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int hnn_g).symm
      _ = ENNReal.ofReal (Real.log (Fintype.card ι)) := by rw [hg_eq]
  exact hle_kl.trans hkl_le

private lemma sum_mutualInfoRV_eval_le_of_fintype {ι Ω : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (S : ℕ) (f : (Fin S → Ω) → ι) (hf : Measurable f) :
    ∑ i : Fin S, mutualInfoRV (fun y ↦ y i) f (Measure.pi fun _ : Fin S ↦ Q) ≤
      mutualInfoRV id f (Measure.pi fun _ : Fin S ↦ Q) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let Q_S : Measure (Fin S → Ω) := Measure.pi fun _ : Fin S ↦ Q
  let p_f : Measure ι := Q_S.map f
  let κ : ProbabilityTheory.Kernel ι (Fin S → Ω) :=
    { toFun := fun m ↦ if Q_S (f ⁻¹' {m}) = 0 then Q_S else Q_S[|f ⁻¹' {m}]
      measurable' := measurable_of_countable _ }
  have : ProbabilityTheory.IsMarkovKernel κ := ⟨fun m ↦ by
    dsimp only [κ, Kernel.coe_mk]; split_ifs with hm
    · infer_instance
    · exact cond_isProbabilityMeasure hm⟩
  have hm_pair : Measurable (fun y : Fin S → Ω ↦ (f y, y)) := hf.prodMk measurable_id'
  have hjoint_eq : p_f ⊗ₘ κ = Q_S.map (fun y ↦ (f y, y)) := by
    ext E hE; dsimp only [p_f]; rw [Measure.compProd_apply hE]; simp only [lintegral_fintype]
    have hmap_eq : (Q_S.map (fun y ↦ (f y, y))) E =
        ∫⁻ y : Fin S → Ω, ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y ∂Q_S := by
      rw [Measure.map_apply hm_pair hE]
      calc Q_S ((fun y ↦ (f y, y)) ⁻¹' E)
          = ∫⁻ _ in (fun y ↦ (f y, y)) ⁻¹' E, (1 : ℝ≥0∞) ∂Q_S := by rw [setLIntegral_const, one_mul]
        _ = ∫⁻ y : Fin S → Ω, ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y ∂Q_S := by
            rw [← lintegral_indicator (hE.preimage hm_pair) (fun _ ↦ (1 : ℝ≥0∞))]; rfl
    rw [hmap_eq]
    have hsplit : (∫⁻ y : Fin S → Ω, ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y ∂Q_S) =
        ∑ m : ι, ∫⁻ y in f ⁻¹' {m}, ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y ∂Q_S := by
      have hunion : (⋃ m : ι, f ⁻¹' {m}) = Set.univ := by ext y; simp
      have hdisj : Pairwise fun m₁ m₂ : ι ↦ Disjoint (f ⁻¹' {m₁}) (f ⁻¹' {m₂}) :=
        fun m₁ m₂ hm ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hm (Eq.trans hy₁.symm hy₂)
      have hsum := lintegral_iUnion (μ := Q_S) (fun m ↦ hf (measurableSet_singleton m)) hdisj
        (fun y ↦ ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y)
      rw [hunion, Measure.restrict_univ] at hsum; rw [hsum, tsum_fintype]
    rw [hsplit]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_comm, Measure.map_apply hf (measurableSet_singleton m)]
    dsimp only [κ, Kernel.coe_mk]; split_ifs with hm
    · have hres0 : Q_S.restrict (f ⁻¹' {m}) = 0 := Measure.restrict_eq_zero.mpr hm
      rw [hm, zero_mul]; simp only [hres0, lintegral_zero_measure]
    · rw [ProbabilityTheory.cond_apply (hf (measurableSet_singleton m)) Q_S (Prod.mk m ⁻¹' E),
        ← mul_assoc, ENNReal.mul_inv_cancel hm (measure_ne_top Q_S _), one_mul]
      calc Q_S ((f ⁻¹' {m}) ∩ (Prod.mk m ⁻¹' E))
          = ∫⁻ _ in (f ⁻¹' {m}) ∩ (Prod.mk m ⁻¹' E), (1 : ℝ≥0∞) ∂Q_S := by
              rw [setLIntegral_const, one_mul]
        _ = ∫⁻ y, ((f ⁻¹' {m}) ∩ (Prod.mk m ⁻¹' E)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂Q_S := by
              rw [← lintegral_indicator
                ((hf (measurableSet_singleton m)).inter (measurable_prodMk_left hE))]
        _ = ∫⁻ y, (f ⁻¹' {m}).indicator
              (fun y ↦ ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y) y ∂Q_S := by
              refine lintegral_congr fun y ↦ ?_
              by_cases hym : f y = m <;> by_cases hyE : (m, y) ∈ E <;>
                simp [Set.indicator, hym, hyE]
        _ = ∫⁻ y in f ⁻¹' {m}, ((fun y ↦ (f y, y)) ⁻¹' E).indicator 1 y ∂Q_S :=
              lintegral_indicator (hf (measurableSet_singleton m)) _
  have hcoord_eq : ∀ i : Fin S,
      p_f ⊗ₘ (κ.map fun y : Fin S → Ω ↦ y i) = Q_S.map (fun y ↦ (f y, y i)) := fun i ↦ by
    have := ProbabilityTheory.Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
    rw [Measure.compProd_map (measurable_pi_apply i), hjoint_eq]
    have hm1 : Measurable (Prod.map (id : ι → ι) (fun y : Fin S → Ω ↦ y i)) :=
      measurable_id.prodMap (measurable_pi_apply i)
    rw [Measure.map_map hm1 hm_pair]; rfl
  have hmi_top : mutualInfoRV id f Q_S = ∫⁻ m : ι, klDiv (κ m) Q_S ∂p_f := by
    rw [mutualInfoRV_def, ← mutualInfo_swap]
    have hm : Measurable (fun ω : Fin S → Ω ↦ (id ω, f ω)) := measurable_id'.prodMk hf
    have hswap : (Q_S.map fun ω ↦ (id ω, f ω)).map Prod.swap = Q_S.map (fun y ↦ (f y, y)) := by
      rw [Measure.map_map measurable_swap hm]; rfl
    rw [hswap, ← hjoint_eq, mutualInfo_def, Measure.fst_compProd]
    have hsnd : (p_f ⊗ₘ κ).snd = Q_S := by
      rw [hjoint_eq, Measure.snd_map_prodMk hf measurable_id', Measure.map_id']
    rw [hsnd, ← Measure.compProd_const]; exact TauCeti.klDiv_compProd_right
  have hmi_coord : ∀ i : Fin S,
      mutualInfoRV (fun y ↦ y i) f Q_S =
        ∫⁻ m : ι, klDiv ((κ m).map fun y : Fin S → Ω ↦ y i) Q ∂p_f := fun i ↦ by
    have := ProbabilityTheory.Kernel.IsMarkovKernel.map κ (measurable_pi_apply i)
    rw [mutualInfoRV_comm (measurable_pi_apply i).aemeasurable hf.aemeasurable, mutualInfoRV_def]
    change mutualInfo (Q_S.map fun y ↦ (f y, y i)) = _
    rw [← hcoord_eq i, mutualInfo_def, Measure.fst_compProd]
    have hsnd : (p_f ⊗ₘ (κ.map fun y : Fin S → Ω ↦ y i)).snd = Q := by
      rw [hcoord_eq i, Measure.snd_map_prodMk hf (measurable_pi_apply i)]
      exact (measurePreserving_eval (fun _ : Fin S ↦ Q) i).map_eq
    rw [hsnd, ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun m ↦ ?_
    rw [ProbabilityTheory.Kernel.const_apply,
      ProbabilityTheory.Kernel.map_apply κ (measurable_pi_apply i) m]
  change ∑ i : Fin S, mutualInfoRV (fun y ↦ y i) f Q_S ≤ mutualInfoRV id f Q_S
  rw [hmi_top]; refine (Finset.sum_le_sum fun i _ ↦ (hmi_coord i).le).trans ?_
  rw [← lintegral_finset_sum' Finset.univ p_f
    (fun i m ↦ klDiv ((κ m).map fun y : Fin S → Ω ↦ y i) Q) fun _ _ ↦ measurable_of_countable _]
  exact lintegral_mono fun m ↦ sum_klDiv_eval_le_klDiv_pi (κ m) (fun _ ↦ Q)

private def convexCombKernel {ι β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (s : Finset ι) (w : ι → ℝ≥0) (κ : ι → ProbabilityTheory.Kernel γ β) :
    ProbabilityTheory.Kernel γ β where
  toFun y := ∑ i ∈ s, w i • κ i y
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [finset_sum_measure_apply s, nnreal_smul_measure_apply]
    exact Finset.measurable_sum s fun i _ ↦ measurable_const.mul ((κ i).measurable_coe hA)

private lemma isMarkovKernel_convexCombKernel {ι β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (κ : ι → ProbabilityTheory.Kernel γ β) [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] :
    ProbabilityTheory.IsMarkovKernel (convexCombKernel s w κ) := ⟨fun y ↦ ⟨by
  dsimp only [convexCombKernel, Kernel.coe_mk]; rw [finset_sum_measure_apply s]
  simp_rw [nnreal_smul_measure_apply, measure_univ, mul_one]; exact coe_sum_nnreal_eq_one hw⟩⟩

private lemma remoteJointMeasure_convexCombKernel {α ι β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (s : Finset ι) (w : ι → ℝ≥0)
    (hw : ∑ i ∈ s, w i = 1) (P : Measure (α × γ)) [IsProbabilityMeasure P]
    (κ : ι → ProbabilityTheory.Kernel γ β) [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] :
    remoteJointMeasure P (convexCombKernel s w κ) =
      ∑ i ∈ s, w i • remoteJointMeasure P (κ i) := by
  have := isMarkovKernel_convexCombKernel s w hw κ
  ext A hA; rw [remoteJointMeasure_def, Measure.compProd_apply hA, finset_sum_measure_apply s]
  simp_rw [nnreal_smul_measure_apply]
  have hpt : ∀ a : α × γ, ((convexCombKernel s w κ) a.2) (Prod.mk a ⁻¹' A) =
      ∑ i ∈ s, (w i : ℝ≥0∞) * ((κ i) a.2) (Prod.mk a ⁻¹' A) := fun a ↦ by
    change (∑ i ∈ s, w i • κ i a.2) (Prod.mk a ⁻¹' A) = _
    rw [finset_sum_measure_apply s]; rfl
  have hm_prod : ∀ i : ι, Measurable fun a : α × γ ↦ ((κ i) a.2) (Prod.mk a ⁻¹' A) := fun i ↦
    ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (κ := ProbabilityTheory.Kernel.prodMkLeft α (κ i)) hA
  change (∫⁻ a : α × γ, ((convexCombKernel s w κ) a.2) (Prod.mk a ⁻¹' A) ∂P) = _
  simp_rw [hpt]
  rw [lintegral_finset_sum' s P (fun i a ↦ (w i : ℝ≥0∞) * ((κ i) a.2) (Prod.mk a ⁻¹' A))
    fun i _ ↦ measurable_const.mul (hm_prod i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_const_mul _ (hm_prod i)]
  have hrhs : (remoteJointMeasure P (κ i)) A =
      ∫⁻ a : α × γ, ((κ i) a.2) (Prod.mk a ⁻¹' A) ∂P := by
    rw [remoteJointMeasure_def, Measure.compProd_apply hA]; rfl
  rw [hrhs]

private def remoteProj (γ β : Type*) : (γ × γ) × β → γ × β := fun q ↦ (q.1.2, q.2)

private lemma measurable_remoteProj (γ β : Type*) [MeasurableSpace β] [MeasurableSpace γ] :
    Measurable (remoteProj γ β) := (measurable_snd.comp measurable_fst).prodMk measurable_snd

private lemma compProd_eq_map_remoteJointMeasure_diag {β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    (η : ProbabilityTheory.Kernel γ β) [ProbabilityTheory.IsMarkovKernel η] :
    (remoteJointMeasure (P_Y.map fun y ↦ (y, y)) η).map (remoteProj γ β) = P_Y ⊗ₘ η := by
  ext A hA
  rw [Measure.map_apply (measurable_remoteProj γ β) hA, remoteJointMeasure_def,
    Measure.compProd_apply (hA.preimage (measurable_remoteProj γ β)), Measure.compProd_apply hA,
    lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left
      (hA.preimage (measurable_remoteProj γ β))) (measurable_id'.prodMk measurable_id')]
  refine lintegral_congr fun y ↦ ?_; simp only [ProbabilityTheory.Kernel.comap_apply]; rfl

private lemma compProd_convexCombKernel {ι β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1) (P_Y : Measure γ)
    [IsProbabilityMeasure P_Y] (κ : ι → ProbabilityTheory.Kernel γ β)
    [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] :
    P_Y ⊗ₘ convexCombKernel s w κ = ∑ i ∈ s, w i • (P_Y ⊗ₘ κ i) := by
  have := isMarkovKernel_convexCombKernel s w hw κ
  rw [← compProd_eq_map_remoteJointMeasure_diag P_Y (convexCombKernel s w κ),
    remoteJointMeasure_convexCombKernel s w hw]
  ext A hA; rw [Measure.map_apply (measurable_remoteProj γ β) hA]
  rw [finset_sum_measure_apply s, finset_sum_measure_apply s]
  simp_rw [nnreal_smul_measure_apply, ← compProd_eq_map_remoteJointMeasure_diag P_Y (κ _),
    Measure.map_apply (measurable_remoteProj γ β) hA]

private lemma mutualInfo_compProd_convexCombKernel_le {ι β γ : Type*} [MeasurableSpace β]
    [MeasurableSpace γ] (s : Finset ι) (w : ι → ℝ≥0) (hw : ∑ i ∈ s, w i = 1)
    (P_Y : Measure γ) [IsProbabilityMeasure P_Y] (κ : ι → ProbabilityTheory.Kernel γ β)
    [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] :
    mutualInfo (P_Y ⊗ₘ convexCombKernel s w κ) ≤
      ∑ i ∈ s, (w i : ℝ≥0∞) * mutualInfo (P_Y ⊗ₘ κ i) := by
  have := isMarkovKernel_convexCombKernel s w hw κ
  have hfst : (P_Y ⊗ₘ convexCombKernel s w κ).fst = P_Y := Measure.fst_compProd _ _
  have hsnd : (P_Y ⊗ₘ convexCombKernel s w κ).snd = ∑ i ∈ s, w i • (P_Y ⊗ₘ κ i).snd := by
    ext A hA; rw [Measure.snd_apply hA, compProd_convexCombKernel s w hw]
    rw [finset_sum_measure_apply s, finset_sum_measure_apply s]
    simp_rw [nnreal_smul_measure_apply, Measure.snd_apply hA]
  have hprod : (P_Y ⊗ₘ convexCombKernel s w κ).fst.prod (P_Y ⊗ₘ convexCombKernel s w κ).snd =
      ∑ i ∈ s, w i • ((P_Y ⊗ₘ κ i).fst.prod (P_Y ⊗ₘ κ i).snd) := by
    rw [hfst, hsnd]; ext A hA; rw [Measure.prod_apply hA, finset_sum_measure_apply s]
    have hpt : ∀ y : γ, (∑ i ∈ s, w i • (P_Y ⊗ₘ κ i).snd) (Prod.mk y ⁻¹' A) =
        ∑ i ∈ s, (w i : ℝ≥0∞) * (P_Y ⊗ₘ κ i).snd (Prod.mk y ⁻¹' A) := fun y ↦ by
      rw [finset_sum_measure_apply s]; rfl
    simp_rw [hpt]
    rw [lintegral_finset_sum' s P_Y
      (fun i y ↦ (w i : ℝ≥0∞) * (P_Y ⊗ₘ κ i).snd (Prod.mk y ⁻¹' A))
      fun i _ ↦ measurable_const.mul (measurable_measure_prodMk_left hA)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lintegral_const_mul _ (measurable_measure_prodMk_left hA), nnreal_smul_measure_apply,
      Measure.fst_compProd, Measure.prod_apply hA]
  have hkl : klDiv (∑ i ∈ s, w i • (P_Y ⊗ₘ κ i))
      (∑ i ∈ s, w i • ((P_Y ⊗ₘ κ i).fst.prod (P_Y ⊗ₘ κ i).snd)) ≤
      ∑ i ∈ s, (w i : ℝ≥0∞) * mutualInfo (P_Y ⊗ₘ κ i) := by
    simpa only [mutualInfo_def] using klDiv_finset_sum_le (μ := fun i ↦ P_Y ⊗ₘ κ i)
      (ν := fun i ↦ (P_Y ⊗ₘ κ i).fst.prod (P_Y ⊗ₘ κ i).snd) hw
  rw [mutualInfo_def, hprod, compProd_convexCombKernel s w hw]; exact hkl

private lemma integral_remoteJointMeasure_convexComb {α ι β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (s : Finset ι) (w : ι → ℝ≥0)
    (hw : ∑ i ∈ s, w i = 1) (P : Measure (α × γ)) [IsProbabilityMeasure P]
    (κ : ι → ProbabilityTheory.Kernel γ β) [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)]
    {f : (α × γ) × β → ℝ} (hf : ∀ i ∈ s, Integrable f (remoteJointMeasure P (κ i))) :
    Integrable f (remoteJointMeasure P (convexCombKernel s w κ)) ∧
      (∫ q, f q ∂(remoteJointMeasure P (convexCombKernel s w κ))) =
        ∑ i ∈ s, (w i : ℝ) * ∫ q, f q ∂(remoteJointMeasure P (κ i)) := by
  rw [remoteJointMeasure_convexCombKernel s w hw]; classical
  have hgen : ∀ t : Finset ι, (∀ i ∈ t, Integrable f (remoteJointMeasure P (κ i))) →
      Integrable f (∑ i ∈ t, w i • remoteJointMeasure P (κ i)) ∧
        (∫ q, f q ∂(∑ i ∈ t, w i • remoteJointMeasure P (κ i))) =
          ∑ i ∈ t, (w i : ℝ) * ∫ q, f q ∂(remoteJointMeasure P (κ i)) := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a u ha ih =>
        obtain ⟨hint_u, heq_u⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
        have ha_int : Integrable f (w a • remoteJointMeasure P (κ a)) :=
          (ht a (Finset.mem_insert_self a u)).smul_measure ENNReal.coe_ne_top
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine ⟨ha_int.add_measure hint_u, ?_⟩
        rw [integral_add_measure ha_int hint_u]
        have hsm : (∫ q, f q ∂(w a • remoteJointMeasure P (κ a))) =
            (w a : ℝ) * ∫ q, f q ∂(remoteJointMeasure P (κ a)) := by
          change (∫ q, f q ∂((w a : ℝ≥0∞) • remoteJointMeasure P (κ a))) = _
          rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul]
        rw [hsm, heq_u]
  exact hgen s hf

private def codeCoordKernel {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ] {n M : ℕ}
    (P_Y : Measure γ) (C : RateDistortionCode γ β (n + 1) M) (i : Fin (n + 1)) :
    ProbabilityTheory.Kernel γ β :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ γ) i
  (ProbabilityTheory.Kernel.id ×ₖ
    ProbabilityTheory.Kernel.const γ (Measure.pi fun _ : Fin n ↦ P_Y)).map
    (fun p ↦ C.decoder (C.encoder (e.symm p)) i)

private lemma isMarkovKernel_codeCoordKernel {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {n M : ℕ} (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    (C : RateDistortionCode γ β (n + 1) M) (i : Fin (n + 1)) :
    ProbabilityTheory.IsMarkovKernel (codeCoordKernel P_Y C i) := by
  dsimp only [codeCoordKernel]
  have : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ P_Y) := inferInstance
  exact ProbabilityTheory.Kernel.IsMarkovKernel.map _
    ((Measurable.of_discrete (f := fun m : Fin M ↦ C.decoder m i)).comp
      (C.measurable_encoder.comp
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ γ) i).symm.measurable))

private lemma remoteJointMeasure_codeCoordKernel {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {n M : ℕ} (P : Measure (α × γ))
    [IsProbabilityMeasure P] (C : RateDistortionCode γ β (n + 1) M) (i : Fin (n + 1)) :
    remoteJointMeasure P (codeCoordKernel P.snd C i) =
      (Measure.pi fun _ : Fin (n + 1) ↦ P).map
        (fun z ↦ (z i, C.decoder (C.encoder fun j ↦ (z j).2) i)) := by
  have := isMarkovKernel_codeCoordKernel P.snd C i
  let P_S : Measure (Fin (n + 1) → α × γ) := Measure.pi fun _ : Fin (n + 1) ↦ P
  let P_rest : Measure (Fin n → α × γ) := Measure.pi fun _ : Fin n ↦ P
  let ν_rest : Measure (Fin n → γ) := Measure.pi fun _ : Fin n ↦ P.snd
  have hrest_map : P_rest.map (fun z_rest k ↦ (z_rest k).2) = ν_rest := by
    dsimp only [P_rest, ν_rest]; rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]; rfl
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α × γ) i
  let e_γ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ γ) i
  have hmp : P_S.map e = P.prod P_rest :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ P) i).map_eq
  let F : γ × (Fin n → γ) → β := fun p ↦ C.decoder (C.encoder (e_γ.symm p)) i
  have hF : Measurable F :=
    (Measurable.of_discrete (f := fun m : Fin M ↦ C.decoder m i)).comp
      (C.measurable_encoder.comp e_γ.symm.measurable)
  let Φ : (α × γ) × (Fin n → α × γ) → (α × γ) × β :=
    fun p ↦ (p.1, F (p.1.2, fun k ↦ (p.2 k).2))
  have hΦ : Measurable Φ := measurable_fst.prodMk
    (hF.comp ((measurable_snd.comp measurable_fst).prodMk (Measurable.of_eval fun k ↦
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd))))
  let ψ : (Fin (n + 1) → α × γ) → (α × γ) × β :=
    fun z ↦ (z i, C.decoder (C.encoder fun j ↦ (z j).2) i)
  have hψ_eq : ψ = Φ ∘ e := by
    ext z <;> first | rfl |
      (dsimp only [ψ, Φ, F]; congr 1; refine congrArg C.encoder ?_
       have hcomm : e_γ (fun j ↦ (z j).2) = ((e z).1.2, fun k ↦ ((e z).2 k).2) := by
         ext <;> rfl
       rw [← hcomm, e_γ.symm_apply_apply])
  ext s hs; rw [remoteJointMeasure_def, Measure.compProd_apply hs]
  have hmap : ((Measure.pi fun _ : Fin (n + 1) ↦ P).map ψ) s =
      ((P.prod (Measure.pi fun _ : Fin n ↦ P)).map Φ) s := by
    rw [hψ_eq, ← Measure.map_map hΦ e.measurable, hmp]
  rw [hmap, Measure.map_apply hΦ hs, Measure.prod_apply (hs.preimage hΦ)]
  refine lintegral_congr fun xy ↦ ?_
  rw [ProbabilityTheory.Kernel.comap_apply _ measurable_snd xy]; dsimp only [codeCoordKernel]
  rw [ProbabilityTheory.Kernel.map_apply _ hF, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.id_apply, ProbabilityTheory.Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hF (measurable_const.prodMk measurable_id')]
  have hsub : Measurable fun z_rest : Fin n → α × γ ↦ fun k : Fin n ↦ (z_rest k).2 :=
    Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hFy : Measurable (fun y_rest : Fin n → γ ↦ F (xy.2, y_rest)) :=
    hF.comp (measurable_const.prodMk measurable_id')
  change (Measure.map (fun y_rest : Fin n → γ ↦ F (xy.2, y_rest)) ν_rest) (Prod.mk xy ⁻¹' s) = _
  rw [Measure.map_apply hFy (measurable_prodMk_left hs), ← hrest_map,
    Measure.map_apply hsub ((measurable_prodMk_left hs).preimage hFy)]; rfl

private lemma compProd_codeCoordKernel {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {n M : ℕ} (P_Y : Measure γ) [IsProbabilityMeasure P_Y]
    (C : RateDistortionCode γ β (n + 1) M) (i : Fin (n + 1)) :
    P_Y ⊗ₘ codeCoordKernel P_Y C i =
      (Measure.pi fun _ : Fin (n + 1) ↦ P_Y).map
        (fun y ↦ (y i, C.decoder (C.encoder y) i)) := by
  have := isMarkovKernel_codeCoordKernel P_Y C i
  let P_diag : Measure (γ × γ) := P_Y.map (fun y ↦ (y, y))
  have hP_diag_snd : P_diag.snd = P_Y := by
    dsimp only [P_diag]; rw [Measure.snd_map_prodMk measurable_id' measurable_id', Measure.map_id']
  have hdec : Measurable fun m : Fin M ↦ C.decoder m i := Measurable.of_discrete
  let sub : (Fin (n + 1) → γ × γ) → Fin (n + 1) → γ := fun z j ↦ (z j).2
  have hsub : Measurable sub :=
    Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
  have h1 : Measurable fun z : Fin (n + 1) → γ × γ ↦
      (z i, C.decoder (C.encoder fun j ↦ (z j).2) i) :=
    (measurable_pi_apply i).prodMk (hdec.comp (C.measurable_encoder.comp hsub))
  have h2 : Measurable fun y : Fin (n + 1) → γ ↦ (y i, C.decoder (C.encoder y) i) :=
    (measurable_pi_apply i).prodMk (hdec.comp C.measurable_encoder)
  have hL : P_Y ⊗ₘ codeCoordKernel P_Y C i =
      (remoteJointMeasure P_diag (codeCoordKernel P_diag.snd C i)).map (remoteProj γ β) := by
    rw [hP_diag_snd]; exact (compProd_eq_map_remoteJointMeasure_diag P_Y _).symm
  have hpi : (Measure.pi fun _ : Fin (n + 1) ↦ P_diag).map sub =
      Measure.pi fun _ : Fin (n + 1) ↦ P_Y := by
    rw [Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
    exact congrArg Measure.pi (funext fun _ ↦ hP_diag_snd)
  rw [hL, remoteJointMeasure_codeCoordKernel, Measure.map_map (measurable_remoteProj γ β) h1,
    show remoteProj γ β ∘ (fun z : Fin (n + 1) → γ × γ ↦
      (z i, C.decoder (C.encoder fun j ↦ (z j).2) i)) =
      (fun y : Fin (n + 1) → γ ↦ (y i, C.decoder (C.encoder y) i)) ∘ sub by rfl,
    ← Measure.map_map h2 hsub, hpi]

/-- Single-letterization of any deterministic `(S, M)` remote rate-distortion block code `C`
(`1 ≤ S`, `1 ≤ M`) into a Markov kernel `κ : Kernel γ β` preserving expected distortion and
satisfying `mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal (Real.log M / S)`. -/
theorem exists_kernel_of_rateDistortionCode {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {S M : ℕ} (hS : 1 ≤ S) (hM : 1 ≤ M)
    (P : Measure (α × γ)) [IsProbabilityMeasure P] {d : α → β → ℝ}
    (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_int : ∀ z : β, Integrable (fun q : α × γ ↦ d q.1 z) P)
    (C : RateDistortionCode γ β S M) :
    ∃ κ : ProbabilityTheory.Kernel γ β, ProbabilityTheory.IsMarkovKernel κ ∧
      Integrable (fun q : (α × γ) × β ↦ d q.1.1 q.2) (remoteJointMeasure P κ) ∧
      (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P κ)) =
        remoteAvgBlockDistortion P d C ∧
      mutualInfo (P.snd ⊗ₘ κ) ≤ ENNReal.ofReal (Real.log M / (S : ℝ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S ≠ 0)
  let w : Fin (n + 1) → ℝ≥0 := fun _ ↦ ((n + 1 : ℕ) : ℝ≥0)⁻¹
  have hw : ∑ i : Fin (n + 1), w i = 1 := by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, w]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  let κ_i : Fin (n + 1) → ProbabilityTheory.Kernel γ β := fun i ↦ codeCoordKernel P.snd C i
  have : ∀ i, ProbabilityTheory.IsMarkovKernel (κ_i i) :=
    fun i ↦ isMarkovKernel_codeCoordKernel P.snd C i
  let κ : ProbabilityTheory.Kernel γ β := convexCombKernel Finset.univ w κ_i
  refine ⟨κ, isMarkovKernel_convexCombKernel Finset.univ w hw κ_i, ?_⟩
  let P_S : Measure (Fin (n + 1) → α × γ) := Measure.pi fun _ : Fin (n + 1) ↦ P
  let f : (α × γ) × β → ℝ := fun q ↦ d q.1.1 q.2
  have hf_meas : Measurable f :=
    hd_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let ψ : Fin (n + 1) → (Fin (n + 1) → α × γ) → (α × γ) × β :=
    fun i z ↦ (z i, C.decoder (C.encoder fun j ↦ (z j).2) i)
  have hψ_meas : ∀ i : Fin (n + 1), Measurable (ψ i) := fun i ↦
    (measurable_pi_apply i).prodMk
      ((Measurable.of_discrete (f := fun m : Fin M ↦ C.decoder m i)).comp
        (C.measurable_encoder.comp
          (Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j))))
  have hcoord_int : ∀ i : Fin (n + 1),
      Integrable (fun z : Fin (n + 1) → α × γ ↦ f (ψ i z)) P_S := fun i ↦ by
    have hdom_int : Integrable (fun z : Fin (n + 1) → α × γ ↦
        ∑ m : Fin M, d (z i).1 (C.decoder m i)) P_S :=
      integrable_finsetSum Finset.univ fun m _ ↦
        (measurePreserving_eval (fun _ : Fin (n + 1) ↦ P) i).integrable_comp_of_integrable
          (hd_int (C.decoder m i))
    refine hdom_int.mono' (hf_meas.comp (hψ_meas i)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg _ _)]
    exact Finset.single_le_sum (fun m _ ↦ hd_nonneg (z i).1 (C.decoder m i))
      (Finset.mem_univ (C.encoder fun j ↦ (z j).2))
  have hkern_int : ∀ i : Fin (n + 1), Integrable f (remoteJointMeasure P (κ_i i)) := fun i ↦ by
    dsimp only [κ_i]; rw [remoteJointMeasure_codeCoordKernel]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable (hψ_meas i).aemeasurable).mpr
      (hcoord_int i)
  have hkern_eq : ∀ i : Fin (n + 1),
      (∫ q : (α × γ) × β, f q ∂(remoteJointMeasure P (κ_i i))) =
        ∫ z : Fin (n + 1) → α × γ, f (ψ i z) ∂P_S := fun i ↦ by
    dsimp only [κ_i]; rw [remoteJointMeasure_codeCoordKernel]
    exact integral_map (hψ_meas i).aemeasurable hf_meas.aestronglyMeasurable
  obtain ⟨hint_κ, hint_eq⟩ := integral_remoteJointMeasure_convexComb Finset.univ w hw P κ_i
    (fun i _ ↦ hkern_int i)
  refine ⟨hint_κ, ?_, ?_⟩
  · rw [hint_eq]
    simp_rw [w, NNReal.coe_inv, NNReal.coe_natCast, hkern_eq, ← Finset.mul_sum,
      ← integral_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun i _ ↦ hcoord_int i]
    rw [remoteAvgBlockDistortion_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only [f, ψ]; rw [div_eq_inv_mul]
  · have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    let P_Y_S : Measure (Fin (n + 1) → γ) := Measure.pi fun _ : Fin (n + 1) ↦ P.snd
    have hmi_i : ∀ i : Fin (n + 1),
        mutualInfo (P.snd ⊗ₘ κ_i i) ≤
          mutualInfoRV (fun y : Fin (n + 1) → γ ↦ y i) C.encoder P_Y_S := fun i ↦ by
      dsimp only [κ_i]; rw [compProd_codeCoordKernel]
      have h1 : (Measure.pi fun _ : Fin (n + 1) ↦ P.snd).map
          (fun y ↦ (y i, C.decoder (C.encoder y) i)) =
          P_Y_S.map (fun y ↦ (id (y i), C.decoder (C.encoder y) i)) := rfl
      rw [h1, ← mutualInfoRV_def]
      exact mutualInfoRV_comp_le (measurable_pi_apply i).aemeasurable
        C.measurable_encoder.aemeasurable measurable_id
        (Measurable.of_discrete (f := fun m : Fin M ↦ C.decoder m i))
    have hsum_le : ∑ i : Fin (n + 1), mutualInfo (P.snd ⊗ₘ κ_i i) ≤
        ENNReal.ofReal (Real.log M) := by
      calc ∑ i : Fin (n + 1), mutualInfo (P.snd ⊗ₘ κ_i i)
          ≤ ∑ i : Fin (n + 1), mutualInfoRV (fun y : Fin (n + 1) → γ ↦ y i) C.encoder P_Y_S :=
            Finset.sum_le_sum fun i _ ↦ hmi_i i
        _ ≤ mutualInfoRV id C.encoder P_Y_S :=
            sum_mutualInfoRV_eval_le_of_fintype P.snd (n + 1) C.encoder C.measurable_encoder
        _ ≤ ENNReal.ofReal (Real.log (Nat.card (Fin M))) :=
            mutualInfoRV_id_le_of_fintype P_Y_S C.encoder C.measurable_encoder
        _ = ENNReal.ofReal (Real.log M) := by simp
    have hw_coe : ∀ i : Fin (n + 1), (w i : ℝ≥0∞) = (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) := fun _ ↦ by
      dsimp only [w]
      rw [ENNReal.coe_inv (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), ENNReal.coe_natCast]
    have hw_eq : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)), ENNReal.ofReal_natCast]
    calc mutualInfo (P.snd ⊗ₘ κ)
        ≤ ∑ i : Fin (n + 1), (w i : ℝ≥0∞) * mutualInfo (P.snd ⊗ₘ κ_i i) :=
          mutualInfo_compProd_convexCombKernel_le Finset.univ w hw P.snd κ_i
      _ = (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ∑ i : Fin (n + 1), mutualInfo (P.snd ⊗ₘ κ_i i) := by
          simp_rw [hw_coe]; rw [← Finset.mul_sum]
      _ ≤ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ENNReal.ofReal (Real.log M) :=
          mul_le_mul_of_nonneg_left hsum_le zero_le
      _ = ENNReal.ofReal (Real.log M / ((n + 1 : ℕ) : ℝ)) := by
          rw [hw_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), inv_mul_eq_div]

/-- **Operational-to-information rate-distortion converse (strict distortion threshold)**:
on arbitrary measurable spaces `α, β, γ`, if `(R, D)` is operationally achievable for `(P, d)`
with measurable nonnegative distortion `d` satisfying `∀ z, Integrable (fun q ↦ d q.1 z) P`,
then for every `D' > D`, `remoteInfoRateDistortion P d D' ≤ ENNReal.ofReal (R * Real.log 2)`. -/
theorem remoteInfoRateDistortion_le_mul_log_two_of_lt {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure (α × γ)} [IsProbabilityMeasure P]
    {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_int : ∀ z : β, Integrable (fun q : α × γ ↦ d q.1 z) P) {R D D' : ℝ}
    (hach : IsAchievableRemoteRD P d R D) (hDD' : D < D') :
    remoteInfoRateDistortion P d D' ≤ ENNReal.ofReal (R * Real.log 2) := by
  rcases hach with ⟨_, M, C, hM, hdist⟩
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (hdist (D' - D) (sub_pos.mpr hDD'))
  let S : ℕ := max 1 S₀; have hS1 : 1 ≤ S := le_max_left 1 S₀
  obtain ⟨hM1, hrate⟩ := hM S hS1
  have hdist_le : remoteAvgBlockDistortion P d (C S) ≤ D' := by
    have h := (hS₀ S (le_max_right 1 S₀)).2; linarith
  obtain ⟨κ, hκ, hint, heq, hmi⟩ :=
    exists_kernel_of_rateDistortionCode hS1 hM1 P hd_meas hd_nonneg hd_int (C S)
  have hfeas : remoteInfoRateDistortion P d D' ≤ mutualInfo (P.snd ⊗ₘ κ) := by
    rw [remoteInfoRateDistortion_def]; exact sInf_le ⟨κ, hκ, hint, heq ▸ hdist_le, rfl⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (M S) / (S : ℝ) ≤ R * Real.log 2 := by
    rw [Real.logb, div_div, mul_comm (Real.log 2) (S : ℝ), ← div_div] at hrate
    exact (div_le_iff₀ hlog2).mp hrate
  exact hfeas.trans (hmi.trans (ENNReal.ofReal_le_ofReal hlog_le))

/-- **Operational-to-information rate-distortion converse (bounded distortion, strict threshold)**:
bounded-distortion specialization of `remoteInfoRateDistortion_le_mul_log_two_of_lt` without an
explicit integrability binder. -/
theorem remoteInfoRateDistortion_le_mul_log_two_of_lt_of_bdd {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure (α × γ)} [IsProbabilityMeasure P]
    {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_bdd : ∃ B : ℝ, ∀ x z, d x z ≤ B) {R D D' : ℝ}
    (hach : IsAchievableRemoteRD P d R D) (hDD' : D < D') :
    remoteInfoRateDistortion P d D' ≤ ENNReal.ofReal (R * Real.log 2) := by
  obtain ⟨B, hB⟩ := hd_bdd
  refine remoteInfoRateDistortion_le_mul_log_two_of_lt hd_meas hd_nonneg (fun z ↦ ?_) hach hDD'
  refine Integrable.of_bound
    (hd_meas.comp (measurable_fst.prodMk measurable_const)).aestronglyMeasurable B
    (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg q.1 z)]; exact hB q.1 z

/-- **Operational-to-information rate-distortion converse (strictly interior distortion)**:
on arbitrary measurable spaces `α, β, γ`, if `(R, D)` is operationally achievable and there exists a
feasible Markov kernel `κ₀` achieving expected distortion strictly below `D` with finite mutual
information, then `remoteInfoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2)`. -/
theorem remoteInfoRateDistortion_le_mul_log_two_of_exists_lt {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure (α × γ)} [IsProbabilityMeasure P]
    {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_int : ∀ z : β, Integrable (fun q : α × γ ↦ d q.1 z) P) {R D : ℝ}
    (hach : IsAchievableRemoteRD P d R D)
    (h_strict : ∃ κ₀ : ProbabilityTheory.Kernel γ β, ProbabilityTheory.IsMarkovKernel κ₀ ∧
      Integrable (fun q : (α × γ) × β ↦ d q.1.1 q.2) (remoteJointMeasure P κ₀) ∧
      (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P κ₀)) < D ∧
      mutualInfo (P.snd ⊗ₘ κ₀) ≠ ∞) :
    remoteInfoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2) := by
  obtain ⟨κ₀, hκ₀, hint₀, hdist₀, hmi₀⟩ := h_strict
  set D₀ : ℝ := ∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P κ₀)
  have hgap : 0 < D - D₀ := sub_pos.mpr hdist₀
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set m₀ : ℝ := (mutualInfo (P.snd ⊗ₘ κ₀)).toReal
  let δr : ℝ := δ; have hδr : 0 < δr := NNReal.coe_pos.mpr hδ
  let θ_real : ℝ := min (1 / 2) (δr / (m₀ + 1))
  have hm₀_nn : 0 ≤ m₀ := ENNReal.toReal_nonneg
  have hθ_pos : 0 < θ_real := lt_min (by norm_num) (div_pos hδr (by linarith))
  have hθ_lt1 : θ_real < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let θ : ℝ≥0 := ⟨θ_real, hθ_pos.le⟩
  let a : ℝ≥0 := ⟨1 - θ_real, sub_nonneg.mpr hθ_lt1.le⟩
  have ha_pos : 0 < (a : ℝ) := sub_pos.mpr hθ_lt1
  let ε : ℝ := θ_real * (D - D₀) / (1 - θ_real)
  have hε_pos : 0 < ε := div_pos (mul_pos hθ_pos hgap) ha_pos
  rcases hach with ⟨_, M, C, hM, hdist⟩
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp (hdist ε hε_pos)
  let S : ℕ := max 1 S₀; have hS1 : 1 ≤ S := le_max_left 1 S₀
  obtain ⟨hM1, hrate⟩ := hM S hS1
  have hdist_S : remoteAvgBlockDistortion P d (C S) ≤ D + ε := (hS₀ S (le_max_right 1 S₀)).2
  obtain ⟨κ₁, hκ₁, hint₁, heq₁, hmi₁⟩ :=
    exists_kernel_of_rateDistortionCode hS1 hM1 P hd_meas hd_nonneg hd_int (C S)
  let w : Fin 2 → ℝ≥0 := ![a, θ]
  have hw : ∑ i : Fin 2, w i = 1 := by
    simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact NNReal.eq (sub_add_cancel 1 θ_real)
  let κ_pair : Fin 2 → ProbabilityTheory.Kernel γ β := ![κ₁, κ₀]
  have : ∀ i : Fin 2, ProbabilityTheory.IsMarkovKernel (κ_pair i) := fun i ↦ by
    dsimp only [κ_pair]; fin_cases i <;> assumption
  let κ_mix := convexCombKernel Finset.univ w κ_pair
  have hκ_mix := isMarkovKernel_convexCombKernel Finset.univ w hw κ_pair
  obtain ⟨hint_mix, hdist_eq⟩ := integral_remoteJointMeasure_convexComb Finset.univ w hw P κ_pair
    (fun i _ ↦ by dsimp only [κ_pair]; fin_cases i <;> assumption)
  have hdist_mix : (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P κ_mix)) ≤ D := by
    rw [hdist_eq]; simp only [Fin.sum_univ_two, w, κ_pair, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, heq₁]
    have h1 : (a : ℝ) * remoteAvgBlockDistortion P d (C S) + (θ : ℝ) * D₀ ≤
        (1 - θ_real) * (D + ε) + θ_real * D₀ :=
      add_le_add (mul_le_mul_of_nonneg_left hdist_S ha_pos.le) le_rfl
    have h2 : (1 - θ_real) * (D + ε) + θ_real * D₀ = D := by
      dsimp only [ε]; field_simp [ha_pos.ne']; ring
    linarith
  have hmi_mix : mutualInfo (P.snd ⊗ₘ κ_mix) ≤
      (a : ℝ≥0∞) * mutualInfo (P.snd ⊗ₘ κ₁) + (θ : ℝ≥0∞) * mutualInfo (P.snd ⊗ₘ κ₀) := by
    simpa [Fin.sum_univ_two, w, κ_pair] using
      mutualInfo_compProd_convexCombKernel_le Finset.univ w hw P.snd κ_pair
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (M S) / (S : ℝ) ≤ R * Real.log 2 := by
    rw [Real.logb, div_div, mul_comm (Real.log 2) (S : ℝ), ← div_div] at hrate
    exact (div_le_iff₀ hlog2).mp hrate
  have hterm1 : (a : ℝ≥0∞) * mutualInfo (P.snd ⊗ₘ κ₁) ≤ ENNReal.ofReal (R * Real.log 2) := by
    have ha_le1 : (a : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]; exact Subtype.mk_le_mk.mpr (by linarith)
    calc (a : ℝ≥0∞) * mutualInfo (P.snd ⊗ₘ κ₁)
        ≤ 1 * ENNReal.ofReal (Real.log (M S) / (S : ℝ)) := mul_le_mul' ha_le1 hmi₁
      _ ≤ ENNReal.ofReal (R * Real.log 2) := by rw [one_mul]; exact ENNReal.ofReal_le_ofReal hlog_le
  have hterm2 : (θ : ℝ≥0∞) * mutualInfo (P.snd ⊗ₘ κ₀) ≤ (δ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal (p := θ), ← ENNReal.ofReal_coe_nnreal (p := δ),
      ← ENNReal.ofReal_toReal hmi₀, ← ENNReal.ofReal_mul θ.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : θ_real * (m₀ + 1) ≤ δr := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    change θ_real * m₀ ≤ δr; nlinarith [hθ_pos.le]
  have hfeas : remoteInfoRateDistortion P d D ≤ mutualInfo (P.snd ⊗ₘ κ_mix) := by
    rw [remoteInfoRateDistortion_def]; exact sInf_le ⟨κ_mix, hκ_mix, hint_mix, hdist_mix, rfl⟩
  exact hfeas.trans (hmi_mix.trans (add_le_add hterm1 hterm2))

private lemma hilbert_mazur_convex_comb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x : ℕ → H) (C : ℝ) (hx : ∀ k, ‖x k‖ ≤ C) :
    ∃ (y : H) (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ),
      (∀ k, ∀ j ∈ s k, k ≤ j) ∧ (∀ k j, 0 ≤ w k j) ∧ (∀ k, ∑ j ∈ s k, w k j = 1) ∧
        Tendsto (fun k ↦ ∑ j ∈ s k, w k j • x j) atTop (𝓝 y) := by
  classical
  let K : ℕ → Set H := fun k ↦ closure (convexHull ℝ (x '' Set.Ici k))
  have hx_mem : ∀ k, x k ∈ K k := fun k ↦
    subset_closure (subset_convexHull ℝ (x '' Set.Ici k) ⟨k, (le_rfl : k ≤ k), rfl⟩)
  have hex_min : ∀ k, ∃ v ∈ K k, ‖(0 : H) - v‖ = ⨅ u : K k, ‖(0 : H) - u‖ := fun k ↦
    exists_norm_eq_iInf_of_complete_convex (K := K k) ⟨x k, hx_mem k⟩ isClosed_closure.isComplete
      (convex_convexHull ℝ _).closure 0
  choose v hv_mem hv_norm using hex_min
  simp only [zero_sub, norm_neg] at hv_norm
  have hK_anti : ∀ {k m : ℕ}, k ≤ m → K m ⊆ K k := fun {k m} hkm ↦
    closure_mono (convexHull_mono (Set.image_mono (Set.Ici_subset_Ici.mpr hkm)))
  have hv_le : ∀ {k m : ℕ}, k ≤ m → ‖v k‖ ≤ ‖v m‖ := fun {k m} hkm ↦ by
    rw [hv_norm k]; exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (Subtype.mk (v m) (hK_anti hkm (hv_mem m)))
  have hv_bdd : ∀ k, ‖v k‖ ≤ C := fun k ↦ by
    rw [hv_norm k]; exact (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
      (Subtype.mk (x k) (hx_mem k))).trans (hx k)
  have hsq_cauchy : CauchySeq (fun k ↦ ‖v k‖ ^ 2) :=
    (tendsto_atTop_ciSup (fun _ _ hkm ↦ pow_le_pow_left₀ (norm_nonneg _) (hv_le hkm) 2)
      ⟨C ^ 2, Set.forall_mem_range.2 fun k ↦
        pow_le_pow_left₀ (norm_nonneg _) (hv_bdd k) 2⟩).cauchySeq
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsq_cauchy (ε ^ 2 / 2) (by positivity)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    wlog hkm : k ≤ m generalizing m k
    · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hkm)
    have hmid : (1 / 2 : ℝ) • v k + (1 / 2 : ℝ) • v m ∈ K k :=
      (convex_convexHull ℝ _).closure (hv_mem k) (hK_anti hkm (hv_mem m))
        (by norm_num) (by norm_num) (by norm_num)
    have hle_mid : ‖v k‖ ≤ ‖(1 / 2 : ℝ) • v k + (1 / 2 : ℝ) • v m‖ := by
      rw [hv_norm k]; exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
        (Subtype.mk _ hmid)
    have h2mid : 2 * ‖v k‖ ≤ ‖v k + v m‖ := by
      rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at hle_mid; linarith
    have h4sq : 4 * ‖v k‖ ^ 2 ≤ ‖v k + v m‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (mul_nonneg zero_le_two (norm_nonneg _)) h2mid 2; linarith
    have hpar := parallelogram_law_with_norm ℝ (v k) (v m)
    have hdist_sq : ‖v m‖ ^ 2 - ‖v k‖ ^ 2 < ε ^ 2 / 2 :=
      lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hN m hm k hk)
    rw [dist_eq_norm, norm_sub_rev]; exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  have happrox : ∀ k : ℕ, ∃ (s_k : Finset ℕ) (w_k : ℕ → ℝ),
      (∀ j ∈ s_k, k ≤ j) ∧ (∀ j, 0 ≤ w_k j) ∧ (∑ j ∈ s_k, w_k j = 1) ∧
        ‖(∑ j ∈ s_k, w_k j • x j) - v k‖ < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨z, hz_conv, hz_dist⟩ :=
      Metric.mem_closure_iff.mp (hv_mem k) (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    rw [mem_convexHull_iff_exists_fintype] at hz_conv
    obtain ⟨ι, _, w', z', hw'0, hw'1, hz'mem, rfl⟩ := hz_conv
    choose idx hidx_ge hidx_eq using hz'mem
    let s_k : Finset ℕ := Finset.univ.image idx
    let w_k : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w' i
    have hdisj : ∀ a ∈ s_k, ∀ b ∈ s_k, a ≠ b →
        Disjoint (Finset.univ.filter (fun i ↦ idx i = a))
          (Finset.univ.filter (fun i ↦ idx i = b)) := fun a _ b _ hab ↦
      Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hab (h1.symm.trans h2)
    have huniv : s_k.biUnion (fun j ↦ Finset.univ.filter (fun i ↦ idx i = j)) = Finset.univ := by
      ext i; simp [s_k]
    refine ⟨s_k, w_k, fun j hj ↦ ?_, fun _ ↦ Finset.sum_nonneg fun i _ ↦ hw'0 i, ?_, ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj; exact hidx_ge i
    · dsimp only [w_k]; rw [← Finset.sum_biUnion hdisj, huniv, hw'1]
    · have hsum_eq : (∑ j ∈ s_k, w_k j • x j) = ∑ i : ι, w' i • z' i := by
        dsimp only [w_k]; simp_rw [Finset.sum_smul]
        have hpt : ∀ j ∈ s_k,
            ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w' i • x j =
            ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w' i • z' i := fun j _ ↦
          Finset.sum_congr rfl fun i hi ↦ by rw [← (Finset.mem_filter.mp hi).2, hidx_eq i]
        rw [Finset.sum_congr rfl hpt, ← Finset.sum_biUnion hdisj, huniv]
      rw [hsum_eq, ← dist_eq_norm, dist_comm]; exact hz_dist
  choose s w hs_ge hw_nn hw_sum hnorm_lt using happrox
  refine ⟨y, s, w, hs_ge, hw_nn, hw_sum, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  have h1 : dist (∑ j ∈ s k, w k j • x j) (v k) < ε / 2 := by
    rw [dist_eq_norm]
    exact (hnorm_lt k).trans_le ((Nat.one_div_le_one_div (le_trans (le_max_right N₁ N₂) hk)).trans
      hN₂.le)
  exact (dist_triangle _ (v k) y).trans_lt
    ((add_lt_add h1 (hN₁ k (le_trans (le_max_left N₁ N₂) hk))).trans_eq (add_halves ε))

private lemma mutualInfo_compProd_le_of_ae_tendsto {β γ : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Nonempty β] [MeasurableSpace γ] (P_Y : Measure γ)
    [IsProbabilityMeasure P_Y] (κ_seq : ℕ → ProbabilityTheory.Kernel γ β)
    [∀ k, ProbabilityTheory.IsMarkovKernel (κ_seq k)] (κ_lim : ProbabilityTheory.Kernel γ β)
    [ProbabilityTheory.IsMarkovKernel κ_lim] {p_lim : γ → β → ℝ} (hp_nn : ∀ y z, 0 ≤ p_lim y z)
    (hlim_sing : ∀ y z, (κ_lim y) {z} = ENNReal.ofReal (p_lim y z))
    (hp_ae : ∀ᵐ y ∂P_Y, ∀ z : β,
      Tendsto (fun k ↦ ((κ_seq k y) {z}).toReal) atTop (𝓝 (p_lim y z)))
    {C : ℝ≥0∞} (hC : ∀ k, mutualInfo (P_Y ⊗ₘ κ_seq k) ≤ C) :
    mutualInfo (P_Y ⊗ₘ κ_lim) ≤ C := by
  let : Fintype β := Fintype.ofFinite β
  let N : ℕ := Fintype.card β
  have hN_pos : 0 < N := Fintype.card_pos
  let u_β : Measure β := ((N : ℝ≥0)⁻¹) • ∑ z : β, Measure.dirac z
  have : IsProbabilityMeasure u_β := ⟨by
    dsimp only [u_β]; rw [nnreal_smul_measure_apply, finset_sum_measure_apply Finset.univ]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [ENNReal.coe_inv (show (N : ℝ≥0) ≠ 0 from Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    dsimp only [N]
    rw [ENNReal.coe_natCast, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)]⟩
  have hu_β_sing : ∀ z : β, u_β {z} = (N : ℝ≥0∞)⁻¹ := fun z ↦ by
    dsimp only [u_β]; rw [nnreal_smul_measure_apply, finset_sum_measure_apply Finset.univ]
    simp [Finset.sum_eq_single z]
  have hu_β_ne0 : ∀ z : β, u_β {z} ≠ 0 := fun z ↦ by
    rw [hu_β_sing z]; exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)
  have hkl_prod_eq : ∀ (η : ProbabilityTheory.Kernel γ β) [ProbabilityTheory.IsMarkovKernel η],
      klDiv (P_Y ⊗ₘ η) (P_Y.prod u_β) =
        ∫⁻ y : γ, ∑ z : β, ENNReal.ofReal (klFun (N * ((η y) {z}).toReal)) *
          (N : ℝ≥0∞)⁻¹ ∂P_Y := fun η _ ↦ by
    rw [← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    refine lintegral_congr fun y ↦ ?_
    have : IsProbabilityMeasure (η y) := IsMarkovKernel.isProbabilityMeasure y
    rw [ProbabilityTheory.Kernel.const_apply, TauCeti.klDiv_eq_sum_klFun_singleton hu_β_ne0]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [hu_β_sing z, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      div_inv_eq_mul, mul_comm ((η y) {z}).toReal (N : ℝ)]
  have hkl_snd_eq : ∀ (ν : Measure β) [IsProbabilityMeasure ν],
      klDiv ν u_β = ∑ z : β, ENNReal.ofReal (klFun (N * (ν {z}).toReal)) * (N : ℝ≥0∞)⁻¹ :=
    fun ν _ ↦ by
      rw [TauCeti.klDiv_eq_sum_klFun_singleton hu_β_ne0]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [hu_β_sing z, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        div_inv_eq_mul, mul_comm (ν {z}).toReal (N : ℝ)]
  have hkl_lim_le : klDiv (P_Y ⊗ₘ κ_lim) (P_Y.prod u_β) ≤
      liminf (fun k ↦ klDiv (P_Y ⊗ₘ κ_seq k) (P_Y.prod u_β)) atTop := by
    rw [hkl_prod_eq κ_lim]
    have hpt : (fun y : γ ↦ ∑ z : β, ENNReal.ofReal (klFun (N * ((κ_lim y) {z}).toReal)) *
          (N : ℝ≥0∞)⁻¹) =ᵐ[P_Y]
        fun y : γ ↦ liminf (fun k ↦ ∑ z : β,
          ENNReal.ofReal (klFun (N * ((κ_seq k y) {z}).toReal)) * (N : ℝ≥0∞)⁻¹) atTop := by
      filter_upwards [hp_ae] with y hy
      refine (tendsto_sum_finset Finset.univ fun z _ ↦
        ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp
          (continuous_klFun.tendsto _ |>.comp ?_))
          (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN_pos.ne')))).liminf_eq.symm
      rw [hlim_sing y z, ENNReal.toReal_ofReal (hp_nn y z)]; exact tendsto_const_nhds.mul (hy z)
    rw [lintegral_congr_ae hpt]
    refine (lintegral_liminf_le' fun k ↦ ?_).trans (liminf_le_liminf (Eventually.of_forall
      fun k ↦ (hkl_prod_eq (κ_seq k)).ge))
    exact (Finset.measurable_sum Finset.univ fun z _ ↦
      (continuous_klFun.measurable.comp (measurable_const.mul
        (((κ_seq k).measurable_coe (measurableSet_singleton z)).ennreal_toReal))).ennreal_ofReal.mul
        measurable_const).aemeasurable
  have hsnd_tendsto : Tendsto (fun k ↦ klDiv (P_Y ⊗ₘ κ_seq k).snd u_β) atTop
      (𝓝 (klDiv (P_Y ⊗ₘ κ_lim).snd u_β)) := by
    simp_rw [hkl_snd_eq]
    refine tendsto_sum_finset Finset.univ fun z _ ↦ ENNReal.Tendsto.mul_const
      ((ENNReal.continuous_ofReal.tendsto _).comp (continuous_klFun.tendsto _ |>.comp
        (tendsto_const_nhds.mul ?_)))
      (Or.inr (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN_pos.ne')))
    have hnorm_le1 : ∀ (η : ProbabilityTheory.Kernel γ β) [ProbabilityTheory.IsMarkovKernel η]
        (y : γ), ‖((η y) {z}).toReal‖ ≤ 1 := fun η _ y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      have h1 : (η y) {z} ≤ (η y) Set.univ := measure_mono (Set.subset_univ _)
      rw [IsProbabilityMeasure.measure_univ] at h1
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have hsnd_eval : ∀ (η : ProbabilityTheory.Kernel γ β) [ProbabilityTheory.IsMarkovKernel η],
        ((P_Y ⊗ₘ η).snd {z}).toReal = ∫ y : γ, ((η y) {z}).toReal ∂P_Y := fun η _ ↦ by
      rw [Measure.snd_apply (measurableSet_singleton z), ← Set.univ_prod,
        Measure.compProd_apply (MeasurableSet.univ.prod (measurableSet_singleton z))]
      have hpre : ∀ a : γ, Prod.mk a ⁻¹' (Set.univ ×ˢ ({z} : Set β)) = {z} := fun a ↦ by
        ext b; simp
      simp_rw [hpre]
      have hint_η : Integrable (fun y : γ ↦ ((η y) {z}).toReal) P_Y :=
        Integrable.of_bound ((η.measurable_coe
          (measurableSet_singleton z)).ennreal_toReal).aestronglyMeasurable 1
          (ae_of_all _ (hnorm_le1 η))
      have h_ofReal : (∫⁻ y : γ, (η y) {z} ∂P_Y) =
          ∫⁻ y : γ, ENNReal.ofReal ((η y) {z}).toReal ∂P_Y :=
        lintegral_congr fun y ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      rw [h_ofReal, ← ofReal_integral_eq_lintegral_ofReal hint_η
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
    rw [hsnd_eval κ_lim]; simp_rw [hsnd_eval (κ_seq _)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ ((κ_seq k).measurable_coe
        (measurableSet_singleton z)).ennreal_toReal.aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ (hnorm_le1 (κ_seq k))) ?_
    filter_upwards [hp_ae] with y hy
    rw [hlim_sing y z, ENNReal.toReal_ofReal (hp_nn y z)]; exact hy z
  have h_eq_lim : klDiv (P_Y ⊗ₘ κ_lim) (P_Y.prod u_β) =
      mutualInfo (P_Y ⊗ₘ κ_lim) + klDiv (P_Y ⊗ₘ κ_lim).snd u_β := by
    simpa [Measure.fst_compProd] using klDiv_fst_prod_eq_mutualInfo_add (P_Y ⊗ₘ κ_lim) u_β
  have h_le_seq : ∀ k, klDiv (P_Y ⊗ₘ κ_seq k) (P_Y.prod u_β) ≤
      C + klDiv (P_Y ⊗ₘ κ_seq k).snd u_β := fun k ↦ by
    have h1 := klDiv_fst_prod_eq_mutualInfo_add (P_Y ⊗ₘ κ_seq k) u_β
    rw [Measure.fst_compProd] at h1; exact h1 ▸ add_le_add (hC k) le_rfl
  have hsum_le : mutualInfo (P_Y ⊗ₘ κ_lim) + klDiv (P_Y ⊗ₘ κ_lim).snd u_β ≤
      C + klDiv (P_Y ⊗ₘ κ_lim).snd u_β :=
    calc mutualInfo (P_Y ⊗ₘ κ_lim) + klDiv (P_Y ⊗ₘ κ_lim).snd u_β
        = klDiv (P_Y ⊗ₘ κ_lim) (P_Y.prod u_β) := h_eq_lim.symm
      _ ≤ liminf (fun k ↦ klDiv (P_Y ⊗ₘ κ_seq k) (P_Y.prod u_β)) atTop := hkl_lim_le
      _ ≤ liminf (fun k ↦ C + klDiv (P_Y ⊗ₘ κ_seq k).snd u_β) atTop :=
          liminf_le_liminf (Eventually.of_forall h_le_seq)
      _ = C + klDiv (P_Y ⊗ₘ κ_lim).snd u_β :=
          ((tendsto_const_nhds (x := C)).add hsnd_tendsto).liminf_eq
  exact (ENNReal.add_le_add_iff_right (by
    rw [hkl_snd_eq]; exact (ENNReal.sum_lt_top.mpr fun z _ ↦ ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hN_pos))).ne)).mp hsum_le

/-- **Operational-to-information rate-distortion converse (finite reconstruction alphabet)**:
for arbitrary measurable spaces `α, γ`, finite reconstruction space `[Finite β]` with
`[MeasurableSingletonClass β]`, measurable nonnegative distortion `d` satisfying
`∀ z, Integrable (fun q ↦ d q.1 z) P`, and `IsAchievableRemoteRD P d R D`, we have
`remoteInfoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2)`. -/
theorem remoteInfoRateDistortion_le_mul_log_two_of_isAchievableRemoteRD {α β γ : Type*}
    [MeasurableSpace α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] {P : Measure (α × γ)} [IsProbabilityMeasure P] {d : α → β → ℝ}
    (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_int : ∀ z : β, Integrable (fun q : α × γ ↦ d q.1 z) P) {R D : ℝ}
    (hach : IsAchievableRemoteRD P d R D) :
    remoteInfoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2) := by
  classical
  let : Fintype β := Fintype.ofFinite β
  rcases hach with ⟨_, M, C, hM, hdist⟩
  obtain ⟨hM1_1, _⟩ := hM 1 le_rfl
  let z₀ : β := (C 1).decoder ⟨0, hM1_1⟩ 0
  have : Nonempty β := ⟨z₀⟩
  let P_Y : Measure γ := P.snd
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hex_seq : ∀ k : ℕ, ∃ κ : ProbabilityTheory.Kernel γ β,
      ProbabilityTheory.IsMarkovKernel κ ∧
      Integrable (fun q : (α × γ) × β ↦ d q.1.1 q.2) (remoteJointMeasure P κ) ∧
      (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P κ)) ≤
        D + 1 / ((k : ℝ) + 1) ∧
      mutualInfo (P_Y ⊗ₘ κ) ≤ ENNReal.ofReal (R * Real.log 2) := fun k ↦ by
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp
      (hdist (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat)
    let S : ℕ := max 1 S₀; have hS1 : 1 ≤ S := le_max_left 1 S₀
    obtain ⟨hMS, hrate⟩ := hM S hS1
    obtain ⟨κ, hκ, hint, heq, hmi⟩ :=
      exists_kernel_of_rateDistortionCode hS1 hMS P hd_meas hd_nonneg hd_int (C S)
    have hlog_le : Real.log (M S) / (S : ℝ) ≤ R * Real.log 2 := by
      rw [Real.logb, div_div, mul_comm (Real.log 2) (S : ℝ), ← div_div] at hrate
      exact (div_le_iff₀ hlog2).mp hrate
    exact ⟨κ, hκ, hint, heq ▸ (hS₀ S (le_max_right 1 S₀)).2,
      hmi.trans (ENNReal.ofReal_le_ofReal hlog_le)⟩
  choose κ hκ hint_κ hdist_κ hmi_κ using hex_seq
  let E := EuclideanSpace ℝ β
  let H := MeasureTheory.Lp E 2 P_Y
  let cle := PiLp.continuousLinearEquiv 2 ℝ (fun _ : β ↦ ℝ)
  let g_fn : ℕ → γ → E := fun k y ↦ cle.symm (fun z ↦ ((κ k y) {z}).toReal)
  have hg_meas : ∀ k : ℕ, Measurable (g_fn k) := fun k ↦
    cle.symm.continuous.measurable.comp
      (Measurable.of_eval fun z ↦ ((κ k).measurable_coe (measurableSet_singleton z)).ennreal_toReal)
  have hg_bound : ∀ k y, ‖g_fn k y‖ ≤ √(Fintype.card β : ℝ) := fun k y ↦ by
    refine Real.le_sqrt_of_sq_le ?_; dsimp only [g_fn]; rw [EuclideanSpace.norm_sq_eq]
    calc ∑ z : β, ‖(cle.symm fun z ↦ ((κ k y) {z}).toReal).ofLp z‖ ^ 2
        ≤ ∑ _ : β, (1 : ℝ) := Finset.sum_le_sum fun z _ ↦ ?_
      _ = (Fintype.card β : ℝ) := by simp
    change ‖((κ k y) {z}).toReal‖ ^ 2 ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hle1 : ((κ k y) {z}).toReal ≤ 1 := by
      have h1 : (κ k y) {z} ≤ (κ k y) Set.univ := measure_mono (Set.subset_univ _)
      rw [(hκ k).isProbabilityMeasure y |>.measure_univ] at h1
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    nlinarith [ENNReal.toReal_nonneg (a := (κ k y) {z})]
  have hg_memLp : ∀ k : ℕ, MemLp (g_fn k) 2 P_Y := fun k ↦
    MemLp.of_bound (hg_meas k).aestronglyMeasurable
      (√(Fintype.card β : ℝ)) (ae_of_all _ (hg_bound k))
  let x : ℕ → H := fun k ↦ (hg_memLp k).toLp (g_fn k)
  have hx_norm : ∀ k : ℕ, ‖x k‖ ≤ √(Fintype.card β : ℝ) := fun k ↦ by
    dsimp only [x]; rw [MeasureTheory.Lp.norm_toLp _ (hg_memLp k)]
    have h := eLpNorm_le_of_ae_bound (μ := P_Y) (p := 2) (hg_meas k).aestronglyMeasurable
      (ae_of_all _ (hg_bound k))
    rw [measure_univ, ENNReal.one_rpow, one_mul] at h
    exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) h
  obtain ⟨y_lim, s, w, hs_ge, hw_nn, hw_sum, hy_tendsto⟩ :=
    hilbert_mazur_convex_comb x (√(Fintype.card β : ℝ)) hx_norm
  let x_comb : ℕ → H := fun k ↦ ∑ j ∈ s k, w k j • x j
  have hx_comb_eq : ∀ k : ℕ, (x_comb k : γ → E) =ᵐ[P_Y]
      fun y ↦ ∑ j ∈ s k, w k j • g_fn j y := fun k ↦ by
    dsimp only [x_comb, x]
    have hgen : ∀ u : Finset ℕ,
        ((∑ j ∈ u, w k j • (hg_memLp j).toLp (g_fn j) : H) : γ → E) =ᵐ[P_Y]
        fun y ↦ ∑ j ∈ u, w k j • g_fn j y := fun u ↦ by
      induction u using Finset.induction_on with
      | empty =>
          rw [Finset.sum_empty]
          exact (Lp.coeFn_zero (E := E) (p := 2) (μ := P_Y)).trans (ae_of_all _ fun _ ↦ by simp)
      | @insert a t ha ih =>
          rw [Finset.sum_insert ha]; refine (Lp.coeFn_add _ _).trans ?_
          have ha_eq : (w k a • (hg_memLp a).toLp (g_fn a) : H) =ᵐ[P_Y]
              fun y ↦ w k a • g_fn a y := by
            rw [← MemLp.toLp_const_smul (w k a) (hg_memLp a)]; exact MemLp.coeFn_toLp _
          filter_upwards [ha_eq, ih] with y hy1 hy2
          simp only [Pi.add_apply, Finset.sum_insert ha, hy1, hy2]
    exact hgen (s k)
  obtain ⟨φ, hφ_strict, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hy_tendsto).exists_seq_tendsto_ae
  have hy_aestr : AEStronglyMeasurable (y_lim : γ → E) P_Y := Lp.aestronglyMeasurable y_lim
  let y_rep : γ → E := hy_aestr.mk (y_lim : γ → E)
  have hy_rep_meas : Measurable y_rep := hy_aestr.stronglyMeasurable_mk.measurable
  have hconv_ae : ∀ᵐ y ∂P_Y, Tendsto (fun k ↦ ∑ j ∈ s (φ k), w (φ k) j • g_fn j y)
      atTop (𝓝 (y_rep y)) := by
    filter_upwards [hφ_ae, hy_aestr.ae_eq_mk, ae_all_iff.mpr hx_comb_eq] with y hy1 hy2 hy3
    dsimp only [y_rep]; dsimp only [x_comb] at hy3; rw [← hy2]; exact hy1.congr fun k ↦ hy3 (φ k)
  let w_nn : ℕ → ℕ → ℝ≥0 := fun k j ↦ (w (φ k) j).toNNReal
  have hw_nn_sum : ∀ k, ∑ j ∈ s (φ k), w_nn k j = 1 := fun k ↦ by
    ext; rw [NNReal.coe_sum, NNReal.coe_one]
    simp_rw [w_nn, Real.coe_toNNReal _ (hw_nn _ _)]; exact hw_sum (φ k)
  let κ_conv : ℕ → ProbabilityTheory.Kernel γ β := fun k ↦ convexCombKernel (s (φ k)) (w_nn k) κ
  have hκ_conv : ∀ k, ProbabilityTheory.IsMarkovKernel (κ_conv k) :=
    fun k ↦ isMarkovKernel_convexCombKernel (s (φ k)) (w_nn k) (hw_nn_sum k) κ
  have hconv_sing : ∀ k y z, ((κ_conv k y) {z}).toReal =
      (cle (∑ j ∈ s (φ k), w (φ k) j • g_fn j y)) z := fun k y z ↦ by
    change ((∑ j ∈ s (φ k), w_nn k j • κ j y) {z}).toReal = _
    rw [finset_sum_measure_apply (s (φ k))]; simp_rw [nnreal_smul_measure_apply]
    rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
    have hlin : (cle (∑ j ∈ s (φ k), w (φ k) j • g_fn j y)) z =
        ∑ j ∈ s (φ k), w (φ k) j * (cle (g_fn j y)) z := by
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hlin]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal _ (hw_nn _ _)]; simp [g_fn]
  let raw : γ → β → ℝ := fun y z ↦ (cle (y_rep y)) z
  have hraw_meas : ∀ z : β, Measurable fun y ↦ raw y z := fun z ↦
    (continuous_apply z).comp cle.continuous |>.measurable.comp hy_rep_meas
  have hraw_ae : ∀ᵐ y ∂P_Y, ∀ z : β,
      Tendsto (fun k ↦ ((κ_conv k y) {z}).toReal) atTop (𝓝 (raw y z)) := by
    filter_upwards [hconv_ae] with y hy z; simp_rw [hconv_sing]
    exact ((continuous_apply z).comp cle.continuous).tendsto _ |>.comp hy
  let goodSet : Set γ := {y | (∀ z : β, 0 ≤ raw y z) ∧ ∑ z : β, raw y z = 1}
  have hgood_meas : MeasurableSet goodSet :=
    ((by simp only [Set.ofPred_forall]
         exact MeasurableSet.iInter fun z ↦ measurableSet_le measurable_const (hraw_meas z) :
        MeasurableSet {y : γ | ∀ z : β, 0 ≤ raw y z}).inter
      (measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun z _ ↦ hraw_meas z)
        measurable_const))
  let p_lim : γ → β → ℝ := fun y z ↦ if y ∈ goodSet then raw y z else if z = z₀ then 1 else 0
  have hp_lim_meas : ∀ z : β, Measurable fun y ↦ p_lim y z := fun z ↦
    Measurable.ite hgood_meas (hraw_meas z) measurable_const
  have hp_lim_nn : ∀ y z, 0 ≤ p_lim y z := fun y z ↦ by
    dsimp only [p_lim]; split_ifs with hy hz
    · exact hy.1 z
    · exact zero_le_one
    · exact le_rfl
  have hp_lim_sum : ∀ y, ∑ z : β, p_lim y z = 1 := fun y ↦ by
    dsimp only [p_lim]; split_ifs with hy
    · exact hy.2
    · simp
  have hp_lim_ae : ∀ᵐ y ∂P_Y, ∀ z : β,
      Tendsto (fun k ↦ ((κ_conv k y) {z}).toReal) atTop (𝓝 (p_lim y z)) := by
    filter_upwards [hraw_ae] with y hy
    have hy_good : y ∈ goodSet := by
      refine ⟨fun z ↦ ge_of_tendsto' (hy z) fun k ↦ ENNReal.toReal_nonneg, ?_⟩
      have hsum_t : Tendsto (fun k ↦ ∑ z : β, ((κ_conv k y) {z}).toReal) atTop
          (𝓝 (∑ z : β, raw y z)) := tendsto_sum_finset Finset.univ fun z _ ↦ hy z
      have hsum_1 : ∀ k, (∑ z : β, ((κ_conv k y) {z}).toReal) = 1 := fun k ↦ by
        rw [← ENNReal.toReal_sum fun z _ ↦ measure_ne_top _ _]
        have huniv : (∑ z : β, (κ_conv k y) {z}) = (κ_conv k y) Set.univ := by
          rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun z _ ↦ measurableSet_singleton z)]; congr 1; ext z; simp
        rw [huniv, (hκ_conv k).isProbabilityMeasure y |>.measure_univ, ENNReal.toReal_one]
      simp_rw [hsum_1] at hsum_t
      exact tendsto_nhds_unique hsum_t (tendsto_const_nhds (x := (1 : ℝ)))
    intro z; simpa [p_lim, hy_good] using hy z
  let κ_lim : ProbabilityTheory.Kernel γ β :=
    { toFun := fun y ↦ ∑ z : β, ENNReal.ofReal (p_lim y z) • Measure.dirac z
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
        simp_rw [finset_sum_measure_apply Finset.univ, smul_apply, smul_eq_mul]
        exact Finset.measurable_sum _ fun z _ ↦
          (hp_lim_meas z).ennreal_ofReal.mul measurable_const }
  have hκ_lim : ProbabilityTheory.IsMarkovKernel κ_lim := ⟨fun y ↦ ⟨by
    change (∑ z : β, ENNReal.ofReal (p_lim y z) • Measure.dirac z) Set.univ = 1
    rw [finset_sum_measure_apply Finset.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hp_lim_nn y z), hp_lim_sum y,
      ENNReal.ofReal_one]⟩⟩
  have hκ_lim_sing : ∀ y z, (κ_lim y) {z} = ENNReal.ofReal (p_lim y z) := fun y z ↦ by
    change (∑ z' : β, ENNReal.ofReal (p_lim y z') • Measure.dirac z') {z} = _
    rw [finset_sum_measure_apply Finset.univ]
    exact ((Finset.sum_eq_single z (fun x _ hx ↦ by simp [hx]) (by simp)).trans (by simp))
  have hconv_dist : ∀ k,
      Integrable (fun q : (α × γ) × β ↦ d q.1.1 q.2) (remoteJointMeasure P (κ_conv k)) ∧
      (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P (κ_conv k))) ≤
        D + 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨hint_k, heq_k⟩ := integral_remoteJointMeasure_convexComb (s (φ k)) (w_nn k)
      (hw_nn_sum k) P κ (fun j _ ↦ hint_κ j)
    refine ⟨hint_k, ?_⟩; rw [heq_k]; simp_rw [w_nn, Real.coe_toNNReal _ (hw_nn _ _)]
    have hterm : ∀ j ∈ s (φ k), w (φ k) j *
        (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P (κ j))) ≤
        w (φ k) j * (D + 1 / ((k : ℝ) + 1)) := fun j hj ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (hw_nn _ _)
      have h1 : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        Nat.one_div_le_one_div ((hφ_strict.id_le k).trans (hs_ge (φ k) j hj))
      linarith [hdist_κ j]
    exact (Finset.sum_le_sum hterm).trans_eq (by rw [← Finset.sum_mul, hw_sum (φ k), one_mul])
  have hD_nn : 0 ≤ D := by
    by_contra! hlt; obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hlt)
    have hnn : 0 ≤ ∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P (κ_conv k)) :=
      integral_nonneg fun q ↦ hd_nonneg q.1.1 q.2
    linarith [(hconv_dist k).2]
  have hconv_mi : ∀ k, mutualInfo (P_Y ⊗ₘ κ_conv k) ≤ ENNReal.ofReal (R * Real.log 2) := fun k ↦ by
    calc mutualInfo (P_Y ⊗ₘ κ_conv k)
        ≤ ∑ j ∈ s (φ k), (w_nn k j : ℝ≥0∞) * mutualInfo (P_Y ⊗ₘ κ j) :=
          mutualInfo_compProd_convexCombKernel_le (s (φ k)) (w_nn k) (hw_nn_sum k) P_Y κ
      _ ≤ ∑ j ∈ s (φ k), (w_nn k j : ℝ≥0∞) * ENNReal.ofReal (R * Real.log 2) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hmi_κ j) zero_le
      _ = ENNReal.ofReal (R * Real.log 2) := by
          rw [← Finset.sum_mul, coe_sum_nnreal_eq_one (hw_nn_sum k), one_mul]
  have hlint_eq : ∀ (η : ProbabilityTheory.Kernel γ β) [ProbabilityTheory.IsMarkovKernel η],
      (∫⁻ q : (α × γ) × β, ENNReal.ofReal (d q.1.1 q.2) ∂(remoteJointMeasure P η)) =
        ∫⁻ xy : α × γ, ∑ z : β, (η xy.2) {z} * ENNReal.ofReal (d xy.1 z) ∂P := fun η _ ↦ by
    rw [remoteJointMeasure_def, Measure.lintegral_compProd]
    · refine lintegral_congr fun xy ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply _ measurable_snd xy]; simp only [lintegral_fintype]
      exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
    · exact (hd_meas.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)).ennreal_ofReal
  have hlim_lint : (∫⁻ q : (α × γ) × β, ENNReal.ofReal (d q.1.1 q.2)
      ∂(remoteJointMeasure P κ_lim)) ≤ ENNReal.ofReal D := by
    rw [hlint_eq κ_lim]
    have hm_set : MeasurableSet {y : γ | ∀ z : β,
        Tendsto (fun k ↦ ((κ_conv k y) {z}).toReal) atTop (𝓝 (p_lim y z))} := by
      have h1 : {y : γ | ∀ z : β, Tendsto (fun k ↦ ((κ_conv k y) {z}).toReal) atTop
          (𝓝 (p_lim y z))} = ⋂ z : β, ⋂ m : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
          {y : γ | |((κ_conv k y) {z}).toReal - p_lim y z| < 1 / ((m : ℝ) + 1)} := by
        ext y; simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Metric.tendsto_atTop,
          Real.dist_eq]
        refine ⟨fun h z m ↦ ?_, fun h z ε hε ↦ ?_⟩
        · obtain ⟨N, hN⟩ := h z (1 / ((m : ℝ) + 1)) Nat.one_div_pos_of_nat
          exact ⟨N, fun k hk ↦ hN k hk⟩
        · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
          obtain ⟨N, hN⟩ := h z m; exact ⟨N, fun k hk ↦ (hN k hk).trans hm⟩
      rw [h1]; refine MeasurableSet.iInter fun z ↦ MeasurableSet.iInter fun m ↦
        MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
          MeasurableSet.iInter fun _ ↦ measurableSet_lt
            (continuous_abs.measurable.comp
              (((κ_conv k).measurable_coe (measurableSet_singleton z)).ennreal_toReal.sub
                (hp_lim_meas z))) measurable_const
    have hae_P : ∀ᵐ xy : α × γ ∂P, ∀ z : β,
        Tendsto (fun k ↦ (κ_conv k xy.2) {z}) atTop (𝓝 ((κ_lim xy.2) {z})) := by
      have hp : ∀ᵐ y ∂(P.map Prod.snd), ∀ z : β,
          Tendsto (fun k ↦ ((κ_conv k y) {z}).toReal) atTop (𝓝 (p_lim y z)) := hp_lim_ae
      rw [ae_map_iff measurable_snd.aemeasurable hm_set] at hp
      filter_upwards [hp] with xy hxy z; rw [hκ_lim_sing]
      exact ((ENNReal.continuous_ofReal.tendsto (p_lim xy.2 z)).comp (hxy z)).congr fun k ↦
        ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hpt_eq : (fun xy : α × γ ↦ ∑ z : β, (κ_lim xy.2) {z} * ENNReal.ofReal (d xy.1 z)) =ᵐ[P]
        fun xy : α × γ ↦ liminf (fun k ↦ ∑ z : β, (κ_conv k xy.2) {z} *
          ENNReal.ofReal (d xy.1 z)) atTop := by
      filter_upwards [hae_P] with xy hxy
      exact (tendsto_sum_finset Finset.univ fun z _ ↦
        ENNReal.Tendsto.mul_const (hxy z) (Or.inr ENNReal.ofReal_ne_top)).liminf_eq.symm
    rw [lintegral_congr_ae hpt_eq]
    have hmeas_sum : ∀ k, Measurable fun xy : α × γ ↦
        ∑ z : β, (κ_conv k xy.2) {z} * ENNReal.ofReal (d xy.1 z) := fun k ↦
      Finset.measurable_sum Finset.univ fun z _ ↦
        (((κ_conv k).measurable_coe (measurableSet_singleton z)).comp measurable_snd).mul
          (hd_meas.comp (measurable_fst.prodMk measurable_const)).ennreal_ofReal
    refine (lintegral_liminf_le' fun k ↦ (hmeas_sum k).aemeasurable).trans ?_
    have hle_seq : ∀ k, (∫⁻ xy : α × γ,
        ∑ z : β, (κ_conv k xy.2) {z} * ENNReal.ofReal (d xy.1 z) ∂P) ≤
        ENNReal.ofReal (D + 1 / ((k : ℝ) + 1)) := fun k ↦ by
      rw [← hlint_eq (κ_conv k), ← ofReal_integral_eq_lintegral_ofReal (hconv_dist k).1
        (ae_of_all _ fun q ↦ hd_nonneg q.1.1 q.2)]
      exact ENNReal.ofReal_le_ofReal (hconv_dist k).2
    refine (liminf_le_liminf (Eventually.of_forall hle_seq)).trans_eq ?_
    have ht_lin : Tendsto (fun k : ℕ ↦ D + 1 / ((k : ℝ) + 1)) atTop (𝓝 D) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ D) atTop (𝓝 D)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((ENNReal.continuous_ofReal.tendsto D).comp ht_lin).liminf_eq
  have hint_lim : Integrable (fun q : (α × γ) × β ↦ d q.1.1 q.2)
      (remoteJointMeasure P κ_lim) := by
    refine ⟨(hd_meas.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_of_nonneg (hd_nonneg _ _)]
    exact hlim_lint.trans_lt ENNReal.ofReal_lt_top
  have hdist_lim : (∫ q : (α × γ) × β, d q.1.1 q.2 ∂(remoteJointMeasure P κ_lim)) ≤ D := by
    have h := hlim_lint
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lim
      (ae_of_all _ fun q ↦ hd_nonneg q.1.1 q.2)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hD_nn).mp h
  have hmi_lim := mutualInfo_compProd_le_of_ae_tendsto P_Y κ_conv κ_lim hp_lim_nn hκ_lim_sing
    hp_lim_ae hconv_mi
  have hfeas : remoteInfoRateDistortion P d D ≤ mutualInfo (P_Y ⊗ₘ κ_lim) := by
    rw [remoteInfoRateDistortion_def]; exact sInf_le ⟨κ_lim, hκ_lim, hint_lim, hdist_lim, rfl⟩
  exact hfeas.trans hmi_lim

/-- **Operational-to-information rate-distortion converse on finite alphabets**:
when `α, β` are finite measurable singleton spaces and `γ` is any measurable space,
`remoteInfoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2)` for every achievable `(R, D)`. -/
theorem remoteInfoRateDistortion_le_mul_log_two_of_fintype {α β γ : Type*}
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] {P : Measure (α × γ)} [IsProbabilityMeasure P] {d : α → β → ℝ}
    (hd_nonneg : ∀ x z, 0 ≤ d x z) {R D : ℝ} (hach : IsAchievableRemoteRD P d R D) :
    remoteInfoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2) := by
  let : Fintype α := Fintype.ofFinite α
  have hα_ne : Nonempty α := by
    by_contra h_empty; rw [not_nonempty_iff] at h_empty
    exact absurd (by simp [Set.univ_eq_empty_iff.mpr inferInstance] : P Set.univ = 0) (by simp)
  let B : β → ℝ := fun z ↦ Finset.univ.sup' Finset.univ_nonempty (fun x : α ↦ d x z)
  refine remoteInfoRateDistortion_le_mul_log_two_of_isAchievableRemoteRD
    Measurable.of_discrete hd_nonneg (fun z ↦ ?_) hach
  refine Integrable.of_bound
    ((Measurable.of_discrete (f := fun x : α ↦ d x z)).comp measurable_fst).aestronglyMeasurable
    (B z) (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hd_nonneg q.1 z)]
  exact Finset.le_sup' (fun x : α ↦ d x z) (Finset.mem_univ q.1)

/-- Direct information rate-distortion is bounded above by the remote information rate-distortion
of the diagonal law `P.map (fun x ↦ (x, x))`. -/
theorem infoRateDistortion_le_remoteInfoRateDistortion_map_diag {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (P : Measure α) [IsProbabilityMeasure P]
    (d : α → β → ℝ) (D : ℝ) :
    infoRateDistortion P d D ≤ remoteInfoRateDistortion (P.map fun x ↦ (x, x)) d D := by
  rw [infoRateDistortion_def, remoteInfoRateDistortion_def]
  refine le_sInf fun r ⟨κ, hκ, hint, hdist, hr⟩ ↦ ?_
  have hP_diag_snd : (P.map fun x : α ↦ (x, x)).snd = P := by
    rw [Measure.snd_map_prodMk measurable_id' measurable_id', Measure.map_id']
  let ρ : Measure (α × β) := P ⊗ₘ κ; have hρ_fst : ρ.fst = P := Measure.fst_compProd P κ
  let φ : α × β → (α × α) × β := fun p ↦ ((p.1, p.1), p.2)
  have hφ_meas : Measurable φ := (measurable_fst.prodMk measurable_fst).prodMk measurable_snd
  have hmap_joint : ρ.map φ = remoteJointMeasure (P.map fun x ↦ (x, x)) κ := by
    ext A hA; dsimp only [ρ, φ]
    rw [Measure.map_apply hφ_meas hA, remoteJointMeasure_def, Measure.compProd_apply hA,
      Measure.compProd_apply (hA.preimage hφ_meas), lintegral_map
        (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA)
        (measurable_id'.prodMk measurable_id')]
    refine lintegral_congr fun x ↦ ?_
    rw [ProbabilityTheory.Kernel.comap_apply _ measurable_snd (x, x)]; rfl
  have hint' : Integrable (fun q : (α × α) × β ↦ d q.1.1 q.2) (ρ.map φ) := hmap_joint ▸ hint
  have hint_ρ : Integrable (fun p : α × β ↦ d p.1 p.2) ρ :=
    (integrable_map_measure hint'.aestronglyMeasurable hφ_meas.aemeasurable).mp hint'
  have hdist_ρ : (∫ p : α × β, d p.1 p.2 ∂ρ) ≤ D := by
    have heq : (∫ p : α × β, d p.1 p.2 ∂ρ) =
        ∫ q : (α × α) × β, d q.1.1 q.2 ∂(remoteJointMeasure (P.map fun x ↦ (x, x)) κ) := by
      rw [← hmap_joint]; exact (integral_map hφ_meas.aemeasurable hint'.aestronglyMeasurable).symm
    linarith
  exact sInf_le ⟨ρ, inferInstance, hρ_fst, hint_ρ, hdist_ρ, by rw [hr, hP_diag_snd]⟩

private lemma integrable_map_diag_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {d : α → β → ℝ} (hd_meas : Measurable (Function.uncurry d))
    (hd_int : ∀ z : β, Integrable (fun x : α ↦ d x z) P) (z : β) :
    Integrable (fun q : α × α ↦ d q.1 z) (P.map fun x ↦ (x, x)) :=
  (integrable_map_measure
    (hd_meas.comp (measurable_fst.prodMk measurable_const)).aestronglyMeasurable
    (measurable_id'.prodMk measurable_id').aemeasurable).mpr (hd_int z)

/-- **Direct operational-to-information rate-distortion converse (strict threshold)**:
for arbitrary measurable spaces `α, β`,
`infoRateDistortion P d D' ≤ ENNReal.ofReal (R * Real.log 2)` for every `D' > D` whenever `(R, D)`
is operationally achievable for `P.map (fun x ↦ (x, x))`. -/
theorem infoRateDistortion_le_mul_log_two_of_lt {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} [IsProbabilityMeasure P] {d : α → β → ℝ}
    (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_int : ∀ z : β, Integrable (fun x : α ↦ d x z) P) {R D D' : ℝ}
    (hach : IsAchievableRemoteRD (P.map fun x ↦ (x, x)) d R D) (hDD' : D < D') :
    infoRateDistortion P d D' ≤ ENNReal.ofReal (R * Real.log 2) :=
  (infoRateDistortion_le_remoteInfoRateDistortion_map_diag P d D').trans
    (remoteInfoRateDistortion_le_mul_log_two_of_lt hd_meas hd_nonneg
      (integrable_map_diag_fst hd_meas hd_int) hach hDD')

/-- **Direct operational-to-information rate-distortion converse (finite reconstruction alphabet)**:
for arbitrary measurable space `α` and finite reconstruction space `[Finite β]` with
`[MeasurableSingletonClass β]`, `infoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2)`
whenever `(R, D)` is operationally achievable for `P.map (fun x ↦ (x, x))`. -/
theorem infoRateDistortion_le_mul_log_two_of_isAchievableRemoteRD {α β : Type*}
    [MeasurableSpace α] [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure α} [IsProbabilityMeasure P] {d : α → β → ℝ}
    (hd_meas : Measurable (Function.uncurry d)) (hd_nonneg : ∀ x z, 0 ≤ d x z)
    (hd_int : ∀ z : β, Integrable (fun x : α ↦ d x z) P) {R D : ℝ}
    (hach : IsAchievableRemoteRD (P.map fun x ↦ (x, x)) d R D) :
    infoRateDistortion P d D ≤ ENNReal.ofReal (R * Real.log 2) :=
  (infoRateDistortion_le_remoteInfoRateDistortion_map_diag P d D).trans
    (remoteInfoRateDistortion_le_mul_log_two_of_isAchievableRemoteRD
      hd_meas hd_nonneg (integrable_map_diag_fst hd_meas hd_int) hach)

end Converse

end InformationTheory

end
