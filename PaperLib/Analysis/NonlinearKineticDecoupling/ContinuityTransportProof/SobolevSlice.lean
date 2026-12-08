module

public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovEntropy
public import PaperLib.Analysis.NonlinearKineticDecoupling.TransportMollification
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient

import PaperLib.Analysis.NonlinearKineticDecoupling.FriedrichsCommutator
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Sobolev.WeakDeriv.Coordinates
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Spatial Sobolev Slices

Extracts a.e.-$t$ spatial local integrability and weak Fréchet derivatives from spacetime weak
derivatives, together with spacetime product-measure decomposition and slice $L^q$ seminorm
measurability helpers.

## Main declarations

- `MeasureTheory.ContinuityTransportProof.volume_prod_restrict_Ioo_univ`,
  `MeasureTheory.ContinuityTransportProof.volume_prod_restrict_Ioo_compact`: spacetime
  product-measure decomposition helpers.
- `MeasureTheory.ContinuityTransportProof.measurable_eLpNorm_of_measurable`,
  `MeasureTheory.ContinuityTransportProof.ae_eLpNorm_lt_top_of_lintegral_lt_top`: measurability
  and a.e. finiteness of slice $L^q$ seminorms.
- `MeasureTheory.ContinuityTransportProof.ae_locallyIntegrable_slice`,
  `MeasureTheory.ContinuityTransportProof.ae_hasWeakFDerivOn_of_sobolev`: a.e.-$t$ spatial local
  integrability and `TauCeti.HasWeakFDerivOn` for a spacetime Sobolev vector field.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Convolution Distributions InnerProductSpace Topology

namespace MeasureTheory.ContinuityTransportProof

section MeasureHelpers

/-- Restricting spacetime Lebesgue measure to `(0, T) × ℝ^d` splits as the product of
`volume.restrict (Set.Ioo 0 T)` and spatial `volume`. -/
lemma volume_prod_restrict_Ioo_univ {d : ℕ} (T : ℝ) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (Set.Ioo 0 T ×ˢ Set.univ) =
      (volume.restrict (Set.Ioo 0 T)).prod (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]

/-- Restricting spacetime Lebesgue measure to `(0, T) × K` splits as the product of the
restricted time and space Lebesgue measures. -/
lemma volume_prod_restrict_Ioo_compact {d : ℕ} (T : ℝ) (K : Set (EuclideanSpace ℝ (Fin d))) :
    (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (Set.Ioo 0 T ×ˢ K) =
      (volume.restrict (Set.Ioo 0 T)).prod (volume.restrict K) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]

/-- For a jointly measurable function `g : α → β → E` and an s-finite measure `ν`, the slice
`L^q` seminorm `t ↦ eLpNorm (g t) q ν` is measurable. -/
lemma measurable_eLpNorm_of_measurable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ν : Measure β} [SFinite ν] {g : α → β → E} (q : ℝ≥0∞)
    (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t ↦ eLpNorm (g t) q ν) := by
  by_cases hq0 : q = 0
  · subst hq0
    have h0 : (fun t : α ↦ eLpNorm (g t) 0 ν) = fun _ ↦ 0 := funext fun t ↦
      eLpNorm_exponent_zero ((hg.comp measurable_prodMk_left).aestronglyMeasurable)
    rw [h0]; exact measurable_const
  by_cases hqtop : q = ⊤
  · subst hqtop
    refine measurable_of_Iic fun c ↦ ?_
    rw [show (fun t ↦ eLpNorm (g t) ⊤ ν) ⁻¹' Set.Iic c =
        ⋂ r : {r : ℚ // c < ENNReal.ofReal (r : ℝ)},
          {t : α | ν {x : β | ENNReal.ofReal (r : ℝ) < ‖g t x‖ₑ} = 0} by
      ext t; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_iInter,
        Subtype.forall]
      rw [eLpNorm_exponent_top (f := g t) ((hg.comp measurable_prodMk_left).aestronglyMeasurable)]
      refine ⟨fun hle r hcr ↦ measure_mono_null (fun x hx ↦ not_le_of_gt
        ((hle.trans hcr.le).trans_lt hx)) (ae_iff.mp (eNorm_ae_le_eLpNormEssSup (g t) ν)),
        fun hr ↦ ?_⟩
      by_contra! hlt
      obtain ⟨r, -, hcr, hrt⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
      exact (hrt.trans_le (eLpNormEssSup_le_of_ae_eNorm_bound (ae_iff.mpr (by
        convert hr r hcr using 2; ext x; exact not_le)))).false]
    exact MeasurableSet.iInter fun _ ↦ measurable_measure_prodMk_left
      (measurableSet_lt measurable_const hg.eNorm) (MeasurableSet.singleton 0)
  · have hm : ∀ t, AEStronglyMeasurable (g t) ν := fun t ↦
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
    have heq : (fun t ↦ eLpNorm (g t) q ν) =
        fun t ↦ (∫⁻ x, ‖g t x‖ₑ ^ q.toReal ∂ν) ^ (1 / q.toReal) :=
      funext fun t ↦ eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop (hm t)
    rw [heq]
    have hint : Measurable (fun t ↦ ∫⁻ x, ‖g t x‖ₑ ^ q.toReal ∂ν) :=
      (hg.eNorm.pow_const q.toReal).lintegral_prod_right'
    exact hint.pow_const (1 / q.toReal)

/-- If `∫⁻ t, eLpNorm (g t) q ν ∂μ < ⊤` for a jointly measurable function `g`, then
`eLpNorm (g t) q ν < ⊤` for `μ`-a.e. `t`. -/
lemma ae_eLpNorm_lt_top_of_lintegral_lt_top {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {g : α → β → E} (q : ℝ≥0∞) (hm : Measurable (Function.uncurry g))
    (hlt : ∫⁻ t, eLpNorm (g t) q ν ∂μ < ⊤) :
    ∀ᵐ t ∂μ, eLpNorm (g t) q ν < ⊤ :=
  ae_lt_top (measurable_eLpNorm_of_measurable q hm) hlt.ne

end MeasureHelpers

section SobolevSlice

/-- If `f` is locally integrable on `(0, T) × ℝ^d`, then the spatial slice `f t` is locally
integrable on `ℝ^d` for a.e. `t ∈ (0, T)`. -/
lemma ae_locallyIntegrable_slice {d : ℕ} {T : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → EuclideanSpace ℝ (Fin d) → E}
    (hloc : LocallyIntegrableOn (Function.uncurry f) (Set.Ioo 0 T ×ˢ Set.univ) volume) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), LocallyIntegrable (f t) volume := by
  have hcover : ∀ (m n : ℕ),
      ∀ᵐ t ∂volume.restrict (Set.Ioo (1 / ((m : ℝ) + 2)) (T - 1 / ((m : ℝ) + 2))),
        IntegrableOn (f t) (Metric.closedBall 0 n) volume := fun m n ↦ by
    set J : Set ℝ := Set.Ioo (1 / ((m : ℝ) + 2)) (T - 1 / ((m : ℝ) + 2))
    set Jc : Set ℝ := Set.Icc (1 / ((m : ℝ) + 2)) (T - 1 / ((m : ℝ) + 2))
    set K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 n
    by_cases hne : J.Nonempty
    · have hsub : Jc ×ˢ K ⊆ Set.Ioo 0 T ×ˢ Set.univ := fun p hp ↦
        ⟨⟨lt_of_lt_of_le (by positivity) hp.1.1,
          lt_of_le_of_lt hp.1.2
            (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])⟩,
          trivial⟩
      have hcpt : IsCompact (Jc ×ˢ K) := isCompact_Icc.prod (isCompact_closedBall 0 n)
      have hint : Integrable (Function.uncurry f)
          ((volume.restrict J).prod (volume.restrict K)) := by
        have hI : IntegrableOn (Function.uncurry f) (Jc ×ˢ K) volume :=
          hloc.integrableOn_compact_subset hsub hcpt
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
        exact hI.mono_measure
          (Measure.prod_mono (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl) le_rfl)
      exact hint.prod_right_ae
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have h_all : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ n : ℕ, IntegrableOn (f t) (Metric.closedBall 0 n) volume := by
    rw [ae_all_iff]
    intro n
    have hiUnion :
        (⋃ m : ℕ, Set.Ioo (1 / ((m : ℝ) + 2)) (T - 1 / ((m : ℝ) + 2))) = Set.Ioo 0 T := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioo]
      refine ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨lt_trans (by positivity) hm1,
          lt_trans hm2 (by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity])⟩,
        fun ⟨ht0, htT⟩ ↦ ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min ht0 (sub_pos.mpr htT))
      refine ⟨m, ?_, ?_⟩
      · have : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact this.trans (hm.trans_le (min_le_left _ _))
      · have : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith [this.trans (hm.trans_le (min_le_right _ _))]
    rw [← hiUnion, ae_restrict_iUnion_iff]
    exact fun m ↦ hcover m n
  refine h_all.mono fun t ht ↦ locallyIntegrable_iff.mpr fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  exact (ht ⌈R⌉₊).mono_set (hR.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil R)))

private lemma testFunction_isSmoothCompactTestOn_Ioo {d : ℕ} {T : ℝ}
    (α : ℝ → ℝ) (hα : ContDiff ℝ ∞ α) (hαc : HasCompactSupport α) (hαs : tsupport α ⊆ Set.Ioo 0 T)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      α q.1 * g q.2) := by
  refine ⟨(hα.comp contDiff_fst).mul (hg.comp contDiff_snd), ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (hαc.isCompact.prod hgc.isCompact) fun q hq ↦ ?_
    exact ⟨subset_tsupport α fun h0 ↦ hq (by simp [h0]),
      subset_tsupport g fun h0 ↦ hq (by simp [h0])⟩
  · have hsub : tsupport (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ α q.1 * g q.2) ⊆
        tsupport α ×ˢ Set.univ :=
      closure_minimal (fun q hq ↦ ⟨subset_tsupport α fun h0 ↦ hq (by simp [h0]), trivial⟩)
        ((isClosed_tsupport α).prod isClosed_univ)
    exact fun q hq ↦ ⟨hαs (hsub hq).1, trivial⟩

private lemma pairing_ae_eq_of_weak {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hweak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q)
    (i j : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      (∫ x : EuclideanSpace ℝ (Fin d),
          b t x i * fderiv ℝ g x (EuclideanSpace.single j 1)) =
        -∫ x : EuclideanSpace ℝ (Fin d),
          Db t x (EuclideanSpace.single j 1) i * g x := by
  set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
  set K : Set (EuclideanSpace ℝ (Fin d)) :=
    tsupport g ∪ tsupport (fun x ↦ fderiv ℝ g x ej)
  have hK : IsCompact K := hgc.isCompact.union
    (((hgc.fderiv ℝ).comp_left (ContinuousLinearMap.apply ℝ ℝ ej).map_zero).isCompact)
  obtain ⟨Cg, hCg⟩ := hgc.exists_bound_of_continuous hg.continuous
  obtain ⟨Cdg, hCdg⟩ := ((hgc.fderiv ℝ).comp_left
    (ContinuousLinearMap.apply ℝ ℝ ej).map_zero).exists_bound_of_continuous
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
  set F : ℝ → ℝ := fun t ↦
    (∫ x, b t x i * fderiv ℝ g x ej) + ∫ x, Db t x ej i * g x
  have h1_int : ∀ {J : Set ℝ}, J ⊆ Set.Ioo 0 T → IsCompact J →
      Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        b q.1 q.2 i * fderiv ℝ g q.2 ej)
        ((volume.restrict J).prod (volume.restrict K)) := fun {J} hJ hJc ↦ by
    have hsub : J ×ˢ K ⊆ Set.Ioo 0 T ×ˢ Set.univ := fun p hp ↦ ⟨hJ hp.1, trivial⟩
    have hbK : Integrable (Function.uncurry b) ((volume.restrict J).prod (volume.restrict K)) := by
      have hI := hb_loc.integrableOn_compact_subset hsub (hJc.prod hK)
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    refine (hbK.norm.const_mul (max Cdg 0)).mono' ?_ ?_
    · have hm : AEStronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ b q.1 q.2 i)
          ((volume.restrict J).prod (volume.restrict K)) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
          hbK.aestronglyMeasurable
      exact hm.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const |>.comp
        continuous_snd).aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have hb_le : |b q.1 q.2 i| ≤ ‖Function.uncurry b q‖ := by
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le (b q.1 q.2) i
      exact mul_le_mul ((hCdg q.2).trans (le_max_left _ _)) hb_le
        (abs_nonneg _) (le_max_right _ _)
  have h2_int : ∀ {J : Set ℝ}, J ⊆ Set.Ioo 0 T → IsCompact J →
      Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        Db q.1 q.2 ej i * g q.2)
        ((volume.restrict J).prod (volume.restrict K)) := fun {J} hJ hJc ↦ by
    have hsub : J ×ˢ K ⊆ Set.Ioo 0 T ×ˢ Set.univ := fun p hp ↦ ⟨hJ hp.1, trivial⟩
    have hDbK : Integrable (Function.uncurry Db)
        ((volume.restrict J).prod (volume.restrict K)) := by
      have hI := hDb_loc.integrableOn_compact_subset hsub (hJc.prod hK)
      rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hI
    refine (hDbK.norm.const_mul (max Cg 0)).mono' ?_ ?_
    · have hcl : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          L ej i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ej).continuous
      exact (hcl.comp_aestronglyMeasurable hDbK.aestronglyMeasurable).mul
        (hg.continuous.comp continuous_snd).aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      have hnorm : |Db q.1 q.2 ej i| ≤ ‖Function.uncurry Db q‖ := by
        have h1 : |Db q.1 q.2 ej i| ≤ ‖Db q.1 q.2 ej‖ := by
          rw [← Real.norm_eq_abs]
          exact PiLp.norm_apply_le (Db q.1 q.2 ej) i
        have h2 := (Db q.1 q.2).le_opNorm ej
        have hsing : ‖ej‖ ≤ 1 := by simp [ej]
        exact h1.trans (h2.trans (mul_le_of_le_one_right (norm_nonneg _) hsing))
      exact mul_le_mul ((hCg q.2).trans (le_max_left _ _)) hnorm (abs_nonneg _) (le_max_right _ _)
  have hF_loc : LocallyIntegrableOn F (Set.Ioo 0 T) volume := by
    rw [locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
    intro J hJ hJc
    have h1_proj := (h1_int hJ hJc).integral_prod_left
    have h2_proj := (h2_int hJ hJc).integral_prod_left
    have hsum : Integrable (fun t ↦
        (∫ x in K, b t x i * fderiv ℝ g x ej) +
          ∫ x in K, Db t x ej i * g x) (volume.restrict J) :=
      h1_proj.add h2_proj
    refine hsum.congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [F]; congr 1
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Set.mem_union_right _ hm)]
    · exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Set.mem_union_left _ hm)]
  have hF_orth : ∀ α : ℝ → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α → tsupport α ⊆ Set.Ioo 0 T →
      ∫ t, α t * F t = 0 := by
    intro α hα hαc hαs
    set J := tsupport α
    have hJc : IsCompact J := hαc.isCompact
    have hφ := testFunction_isSmoothCompactTestOn_Ioo α hα hαc hαs g hg hgc
    have hw := hweak i j _ hφ
    obtain ⟨Cα, hCα⟩ := hαc.exists_bound_of_continuous hα.continuous
    have h1_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        α q.1 * (b q.1 q.2 i * fderiv ℝ g q.2 ej))
        ((volume.restrict J).prod (volume.restrict K)) := by
      refine ((h1_int hαs hJc).norm.const_mul (max Cα 0)).mono'
        ((hα.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (h1_int hαs hJc).aestronglyMeasurable) ?_
      filter_upwards with q
      rw [norm_mul]
      exact mul_le_mul ((hCα q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
    have h2_prod : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        α q.1 * (Db q.1 q.2 ej i * g q.2))
        ((volume.restrict J).prod (volume.restrict K)) := by
      refine ((h2_int hαs hJc).norm.const_mul (max Cα 0)).mono'
        ((hα.continuous.comp continuous_fst).aestronglyMeasurable.mul
          (h2_int hαs hJc).aestronglyMeasurable) ?_
      filter_upwards with q
      rw [norm_mul]
      exact mul_le_mul ((hCα q.1).trans (le_max_left _ _)) le_rfl (norm_nonneg _) (le_max_right _ _)
    have h_lhs : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        b q.1 q.2 i * fderiv ℝ (fun x ↦ α q.1 * g x) q.2 ej =
        ∫ t in J, α t * ∫ x, b t x i * fderiv ℝ g x ej := by
      have heq1 : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            b q.1 q.2 i * fderiv ℝ (fun x ↦ α q.1 * g x) q.2 ej =
          ∫ q in J ×ˢ K, α q.1 * (b q.1 q.2 i * fderiv ℝ g q.2 ej) := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ)
          (Set.prod_mono hαs (Set.subset_univ K)) fun q ⟨_, hqJK⟩ ↦ ?_).trans
          (setIntegral_congr_fun (hJc.measurableSet.prod hK.measurableSet) fun q _ ↦ ?_)
        · have hdiff : DifferentiableAt ℝ g q.2 := hg.differentiable (by simp) q.2
          rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul]
          by_cases hq1 : q.1 ∈ J
          · have hq2 : q.2 ∉ K := fun hm ↦ hqJK ⟨hq1, hm⟩
            have hg0 : fderiv ℝ g q.2 ej = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun x ↦ fderiv ℝ g x ej)
                fun hm ↦ hq2 (Set.mem_union_right _ hm)
            simp [hg0]
          · simp [image_eq_zero_of_notMem_tsupport hq1]
        · have hdiff : DifferentiableAt ℝ g q.2 := hg.differentiable (by simp) q.2
          rw [fderiv_const_mul hdiff, smul_apply, smul_eq_mul]; ring
      rw [heq1, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ h1_prod]
      refine setIntegral_congr_fun hJc.measurableSet fun t _ ↦ ?_
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ ?_
      have hg0 : fderiv ℝ g x ej = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ g y ej)
          fun hm ↦ hx (Set.mem_union_right _ hm)
      simp [hg0]
    have h_rhs : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
        Db q.1 q.2 ej i * (α q.1 * g q.2) =
        ∫ t in J, α t * ∫ x, Db t x ej i * g x := by
      have heq2 : ∫ q in Set.Ioo 0 T ×ˢ Set.univ,
            Db q.1 q.2 ej i * (α q.1 * g q.2) =
          ∫ q in J ×ˢ K, α q.1 * (Db q.1 q.2 ej i * g q.2) := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_Ioo.prod MeasurableSet.univ)
          (Set.prod_mono hαs (Set.subset_univ K)) fun q ⟨_, hqJK⟩ ↦ ?_).trans
          (setIntegral_congr_fun (hJc.measurableSet.prod hK.measurableSet) fun _ _ ↦ by ring)
        by_cases hq1 : q.1 ∈ J
        · have hq2 : q.2 ∉ K := fun hm ↦ hqJK ⟨hq1, hm⟩
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hq2 (Set.mem_union_left _ hm)]
        · simp [image_eq_zero_of_notMem_tsupport hq1]
      rw [heq2, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ h2_prod]
      refine setIntegral_congr_fun hJc.measurableSet fun t _ ↦ ?_
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ ?_
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Set.mem_union_left _ hm)]
    have hJ1 : IntegrableOn (fun t ↦ α t * ∫ x, b t x i * fderiv ℝ g x ej) J volume := by
      refine (h1_prod.integral_prod_left).congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ ?_
      have hg0 : fderiv ℝ g x ej = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun y ↦ fderiv ℝ g y ej)
          fun hm ↦ hx (Set.mem_union_right _ hm)
      simp [hg0]
    have hJ2 : IntegrableOn (fun t ↦ α t * ∫ x, Db t x ej i * g x) J volume := by
      refine (h2_prod.integral_prod_left).congr (ae_of_all _ fun t ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun x hx ↦ ?_
      simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (Set.mem_union_left _ hm)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := J) fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]]
    simp_rw [F, mul_add]
    rw [integral_add hJ1 hJ2, ← h_lhs, ← h_rhs, hw, neg_add_cancel]
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hF_loc
    fun α hα hαc hαs ↦ by simpa [smul_eq_mul] using hF_orth α hα hαc hαs
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine hae.mono fun t ht hmem ↦ ?_
  have ht0 := ht hmem
  dsimp only [F] at ht0; linarith

private def bumpKernel {d : ℕ} (m : ℕ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (mollifierBump (E := EuclideanSpace ℝ (Fin d)) (((m : ℝ) + 1)⁻¹) (by positivity)).normed volume

private lemma bumpKernel_contDiff {d : ℕ} (m : ℕ) :
    ContDiff ℝ ∞ (bumpKernel (d := d) m) :=
  ContDiffBump.contDiff_normed _

private lemma bumpKernel_hasCompactSupport {d : ℕ} (m : ℕ) :
    HasCompactSupport (bumpKernel (d := d) m) :=
  ContDiffBump.hasCompactSupport_normed _

private lemma rOut_bumpKernel_tendsto {d : ℕ} :
    Tendsto (fun m : ℕ ↦
      (mollifierBump (E := EuclideanSpace ℝ (Fin d)) (((m : ℝ) + 1)⁻¹) (by positivity)).rOut)
      atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr
      fun m ↦ by simp [mollifierBump_rOut]

/-- If `b` and `Db` are locally integrable on `(0, T) × ℝ^d` and satisfy the weak spatial
derivative identity against smooth compactly supported spacetime test functions, then `b t` has
weak Fréchet derivative `Db t` on `ℝ^d` for a.e. `t ∈ (0, T)`. -/
lemma ae_hasWeakFDerivOn_of_sobolev {d : ℕ} {T : ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Db : ℝ → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hb_loc : LocallyIntegrableOn (Function.uncurry b) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hDb_loc : LocallyIntegrableOn (Function.uncurry Db) (Set.Ioo 0 T ×ˢ Set.univ) volume)
    (hweak : ∀ (i j : Fin d) (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      IsSmoothCompactTestOn (Set.Ioo 0 T ×ˢ Set.univ) φ →
      (∫ q in Set.Ioo 0 T ×ˢ Set.univ,
          b q.1 q.2 i * fderiv ℝ (fun x ↦ φ (q.1, x)) q.2 (EuclideanSpace.single j 1)) =
        -∫ q in Set.Ioo 0 T ×ˢ Set.univ, Db q.1 q.2 (EuclideanSpace.single j 1) i * φ q) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (b t) (Db t) := by
  have hbt_loc := ae_locallyIntegrable_slice hb_loc
  have hDbt_loc := ae_locallyIntegrable_slice hDb_loc
  let cut : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N x ↦
    (⟨(N : ℝ) + 2, (N : ℝ) + 3, by positivity, by linarith⟩ :
      ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) x
  have hcut_cd : ∀ N : ℕ, ContDiff ℝ ∞ (cut N) := fun N ↦ ContDiffBump.contDiff _
  have hcut_one : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.closedBall 0 ((N : ℝ) + 2) → cut N x = 1 := fun N x hx ↦
    ContDiffBump.one_of_mem_closedBall _ hx
  have hcut_supp : ∀ N : ℕ, tsupport (cut N) ⊆ Metric.closedBall 0 ((N : ℝ) + 3) := fun N ↦ by
    dsimp [cut]; rw [ContDiffBump.tsupport_eq]
  let retract : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun N x ↦
    if ‖x‖ ≤ (N : ℝ) + 3 then x else (((N : ℝ) + 3) / ‖x‖) • x
  have hretract_mem : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      retract N x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 3) :=
    fun N x ↦ by
      dsimp only [retract]
      split_ifs with hx
      · simpa [Metric.mem_closedBall, dist_zero_right] using hx
      · have hpos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) (not_le.mp hx).le
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hpos.ne']
  have hretract_eq : ∀ (N : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 3) →
      retract N x = x := fun N x hx ↦ by
    have hx' : ‖x‖ ≤ (N : ℝ) + 3 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp [retract, hx']
  have hretract_cont : ∀ N : ℕ, Continuous (retract N) := fun N ↦ by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    by_cases hx : ‖x‖ < (N : ℝ) + 3
    · have hnhd : {y : EuclideanSpace ℝ (Fin d) | ‖y‖ < (N : ℝ) + 3} ∈ 𝓝 x :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx
      exact continuousAt_id.congr (Filter.eventually_of_mem hnhd fun y (hy : ‖y‖ < (N : ℝ) + 3) ↦ by
        simp [retract, hy.le])
    · have hle : (N : ℝ) + 3 ≤ ‖x‖ := not_lt.mp hx
      have hnhd : {y : EuclideanSpace ℝ (Fin d) | (N : ℝ) + 2 < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (show (N : ℝ) + 2 < ‖x‖ by linarith)
      have hmin : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
          (((N : ℝ) + 3) / max ‖y‖ ((N : ℝ) + 3)) • y) :=
        (continuous_const.div (continuous_norm.max continuous_const) fun y ↦
          (lt_of_lt_of_le (by positivity) (le_max_right _ _)).ne').smul continuous_id
      refine hmin.continuousAt.congr (Filter.eventually_of_mem hnhd fun y _ ↦ ?_)
      dsimp only [retract]
      split_ifs with hy
      · rw [max_eq_right hy, div_self (by positivity), one_smul]
      · rw [max_eq_left (not_le.mp hy).le]
  let KN : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun N ↦ Metric.closedBall 0 ((N : ℝ) + 3)
  have hKN_cpt : ∀ N, CompactSpace (KN N) := fun N ↦
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 ((N : ℝ) + 3))
  let retractSub : ∀ N : ℕ, EuclideanSpace ℝ (Fin d) → KN N := fun N x ↦
    ⟨retract N x, hretract_mem N x⟩
  have hretractSub_cont : ∀ N, Continuous (retractSub N) := fun N ↦
    (hretract_cont N).subtype_mk _
  let testSeq : ℕ → ℕ → ℕ → ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun N k m ↦
    fun _ ↦ ((bumpKernel (d := d) m) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun y ↦ cut N y * (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y))
  have htest_cd : ∀ N k m, ContDiff ℝ ∞ (testSeq N k m 0) := fun N k m ↦ by
    have hcont : Continuous (fun y ↦ cut N y *
        (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y)) :=
      (hcut_cd N).continuous.mul
        ((TopologicalSpace.denseSeq C(KN N, ℝ) k).continuous.comp (hretractSub_cont N))
    exact (bumpKernel_hasCompactSupport m).contDiff_convolution_left _
      (bumpKernel_contDiff m) hcont.locallyIntegrable
  have htest_cs : ∀ N k m, HasCompactSupport (testSeq N k m 0) := fun N k m ↦ by
    have hcs_cut : HasCompactSupport (fun y ↦ cut N y *
        (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y)) :=
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ((N : ℝ) + 3))
        ((subset_tsupport _).trans (hcut_supp N))).mul_right
    exact (bumpKernel_hasCompactSupport m).convolution _ hcs_cut
  have hweak_seq : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T),
      ∀ (i j : Fin d) (N k m : ℕ),
        (∫ x : EuclideanSpace ℝ (Fin d),
            b t x i * fderiv ℝ (testSeq N k m 0) x (EuclideanSpace.single j 1)) =
          -∫ x : EuclideanSpace ℝ (Fin d),
            Db t x (EuclideanSpace.single j 1) i * testSeq N k m 0 x := by
    simp_rw [ae_all_iff]
    intro i j N k m
    exact pairing_ae_eq_of_weak hb_loc hDb_loc hweak i j _
      (htest_cd N k m) (htest_cs N k m)
  filter_upwards [hbt_loc, hDbt_loc, hweak_seq] with t hbt hDbt hwt
  rw [TauCeti.hasWeakFDerivOn_iff_coordinates (PiLp.basisFun 2 ℝ (Fin d))]
  intro i
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv_sum : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  let coordCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    ((PiLp.basisFun 2 ℝ (Fin d)).coord i).toContinuousLinearMap
  have hloc_bi : LocallyIntegrableOn (fun x ↦ PiLp.basisFun 2 ℝ (Fin d) |>.coord i (b t x))
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (coordCLM.locallyIntegrableOn_comp (hbt.locallyIntegrableOn _))
  have hloc_Dbi : LocallyIntegrableOn
      (fun x ↦ (coordCLM.comp (Db t x)) v)
      ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d))) volume :=
    coordCLM.locallyIntegrableOn_comp
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).locallyIntegrableOn_comp
        (hDbt.locallyIntegrableOn _))
  rw [TauCeti.hasWeakLineDerivOn_iff hloc_bi hloc_Dbi]
  intro φ hφ hφc _
  have hcoord : ∀ j : Fin d,
      (∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) * b t x i) =
        -∫ x, φ x * Db t x (EuclideanSpace.single j 1) i := fun j ↦ by
    set ej : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, tsupport φ ⊆ Metric.closedBall 0 (N : ℝ) := by
      obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
      exact ⟨⌈R⌉₊, hR.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil R))⟩
    have hts_N : tsupport φ ⊆ Metric.closedBall 0 ((N : ℝ) + 2) :=
      hN.trans (Metric.closedBall_subset_closedBall (by linarith))
    set Ksupp : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 ((N : ℝ) + 4)
    have hKsupp : IsCompact Ksupp := isCompact_closedBall 0 ((N : ℝ) + 4)
    have hφ_KN : Continuous (fun x : KN N ↦ φ x) := hφ.continuous.comp continuous_subtype_val
    let φ_C : C(KN N, ℝ) := ⟨fun x ↦ φ x, hφ_KN⟩
    have hdens := TopologicalSpace.denseRange_denseSeq C(KN N, ℝ)
    have h_approx : ∀ δ > 0, ∃ k m : ℕ,
        ∀ x : EuclideanSpace ℝ (Fin d),
          dist (testSeq N k m 0 x) (φ x) ≤ δ ∧
          dist (fderiv ℝ (testSeq N k m 0) x) (fderiv ℝ φ x) ≤ δ ∧
          tsupport (testSeq N k m 0) ⊆ Ksupp := by
      intro δ hδ
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      obtain ⟨η₁, hη₁, hφ_unif⟩ := Metric.uniformContinuous_iff.mp
        (hφc.uniformContinuous_of_continuous hφ.continuous) (δ / 2) (half_pos hδ)
      obtain ⟨η₂, hη₂, hDφ_unif⟩ := Metric.uniformContinuous_iff.mp
        ((hφc.fderiv ℝ).uniformContinuous_of_continuous (hφ1.continuous_fderiv one_ne_zero))
        (δ / 2) (half_pos hδ)
      obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ,
          (mollifierBump (E := EuclideanSpace ℝ (Fin d)) (((m : ℝ) + 1)⁻¹) (by positivity)).rOut <
            min η₁ η₂ ∧
          (mollifierBump (E := EuclideanSpace ℝ (Fin d)) (((m : ℝ) + 1)⁻¹) (by positivity)).rOut <
            1 := by
        have hpos : 0 < min (min η₁ η₂) 1 := lt_min (lt_min hη₁ hη₂) zero_lt_one
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        have hm' : ((m : ℝ) + 1)⁻¹ < min (min η₁ η₂) 1 := by simpa [one_div] using hm
        refine ⟨m, ?_, ?_⟩
        · rw [mollifierBump_rOut]; exact lt_of_lt_of_le hm' (min_le_left _ _)
        · rw [mollifierBump_rOut]; exact lt_of_lt_of_le hm' (min_le_right _ _)
      have h_m_dist : ∀ x : EuclideanSpace ℝ (Fin d),
          dist ((bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x) (φ x) ≤ δ / 2 ∧
          dist (fderiv ℝ (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x)
            (fderiv ℝ φ x) ≤ δ / 2 := fun x ↦ by
        refine ⟨?_, ?_⟩
        · dsimp only [bumpKernel]
          refine ContDiffBump.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable
            fun y hy ↦ ?_
          have hy' : dist y x < (mollifierBump (E := EuclideanSpace ℝ (Fin d))
              (((m : ℝ) + 1)⁻¹) (by positivity)).rOut := Metric.mem_ball.mp hy
          exact (hφ_unif (hy'.trans hm1 |>.trans_le (min_le_left _ _))).le
        · have hD : fderiv ℝ (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
              (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ φ) x := by
            dsimp only [bumpKernel]
            rw [(hφc.hasFDerivAt_convolution_right _
              (ContDiffBump.continuous_normed _).locallyIntegrable hφ1 x).fderiv,
              convolution_def, convolution_def]
            refine congrArg _ (funext fun y ↦ ContinuousLinearMap.ext fun w ↦ ?_)
            simp only [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
              ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.lsmul_apply,
              smul_apply]
          rw [hD]
          dsimp only [bumpKernel]
          refine ContDiffBump.dist_normed_convolution_le
            (hφ1.continuous_fderiv one_ne_zero).aestronglyMeasurable fun y hy ↦ ?_
          have hy' : dist y x < (mollifierBump (E := EuclideanSpace ℝ (Fin d))
              (((m : ℝ) + 1)⁻¹) (by positivity)).rOut := Metric.mem_ball.mp hy
          exact (hDφ_unif (hy'.trans hm1 |>.trans_le (min_le_right _ _))).le
      -- Now approximate φ_C on KN N by denseSeq k within η_C
      have hgrad_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖fderiv ℝ (bumpKernel (d := d) m) y‖) volume :=
        (((bumpKernel_contDiff (d := d) m).continuous_fderiv
          (by simp)).integrable_of_hasCompactSupport
            ((bumpKernel_hasCompactSupport (d := d) m).fderiv ℝ)).norm
      set ρGrad : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ (bumpKernel (d := d) m) y‖
      have hρGrad_nn : 0 ≤ ρGrad := integral_nonneg fun _ ↦ norm_nonneg _
      set η_C : ℝ := (δ / 2) / (max ρGrad 1)
      have hηC_pos : 0 < η_C := by positivity
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hdens φ_C) η_C hηC_pos
      have hk_sup : ∀ z : KN N, dist (TopologicalSpace.denseSeq C(KN N, ℝ) k z) (φ z) ≤ η_C := by
        intro z
        rw [dist_comm]
        exact (ContinuousMap.dist_apply_le_dist z).trans hk.le
      have hcut_φ : ∀ y : EuclideanSpace ℝ (Fin d),
          cut N y * φ_C (retractSub N y) = φ y := fun y ↦ by
        by_cases hy : y ∈ Metric.closedBall 0 ((N : ℝ) + 2)
        · have hy3 : y ∈ Metric.closedBall 0 ((N : ℝ) + 3) :=
            Metric.closedBall_subset_closedBall (by linarith) hy
          simp [φ_C, hcut_one N y hy, retractSub, hretract_eq N y hy3]
        · have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hts_N hm)
          by_cases hy3 : y ∈ Metric.closedBall 0 ((N : ℝ) + 3)
          · have : φ_C (retractSub N y) = 0 := by
              simp [φ_C, retractSub, hretract_eq N y hy3, hy0]
            simp [this, hy0]
          · have hcut0 : cut N y = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm ↦ hy3 (hcut_supp N hm)
            simp [hcut0, hy0]
      have hdiff_pt : ∀ y : EuclideanSpace ℝ (Fin d),
          ‖cut N y * (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y) - φ y‖ ≤
            η_C := fun y ↦ by
        rw [← hcut_φ y, ← mul_sub, Real.norm_eq_abs, abs_mul]
        have hcut_le : |cut N y| ≤ 1 := by
          have hnn : 0 ≤ cut N y := ContDiffBump.nonneg _
          rw [abs_of_nonneg hnn]
          exact ContDiffBump.le_one _
        have hk_le : |(TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y) -
            φ_C (retractSub N y)| ≤ η_C := by
          change |(TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y) -
              φ (retractSub N y)| ≤ η_C
          simpa [Real.dist_eq] using hk_sup (retractSub N y)
        exact (mul_le_mul hcut_le hk_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      refine ⟨k, m, fun x ↦ ⟨?_, ?_, ?_⟩⟩
      · have hdiff1 : dist (testSeq N k m 0 x)
            ((bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x) ≤ δ / 2 := by
          have h1 : testSeq N k m 0 x -
              (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
              ∫ y, bumpKernel m y *
                ((cut N (x - y) * (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N (x - y))) -
                  φ (x - y)) := by
            simp only [testSeq, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
            rw [← integral_sub]
            · refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
            · exact ((bumpKernel_hasCompactSupport m).convolutionExists_left
                (ContinuousLinearMap.lsmul ℝ ℝ)
                (bumpKernel_contDiff m).continuous
                ((hcut_cd N).continuous.mul
                  ((TopologicalSpace.denseSeq C(KN N, ℝ) k).continuous.comp
                    (hretractSub_cont N))).locallyIntegrable x).integrable
            · exact ((bumpKernel_hasCompactSupport m).convolutionExists_left
                (ContinuousLinearMap.lsmul ℝ ℝ)
                (bumpKernel_contDiff m).continuous hφ.continuous.locallyIntegrable x).integrable
          rw [dist_eq_norm, h1]
          have hint_b : Integrable (fun y ↦ bumpKernel (d := d) m y * η_C) volume :=
            (ContDiffBump.integrable_normed _).mul_const _
          calc ‖∫ y, bumpKernel m y *
                (cut N (x - y) * (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N (x - y)) -
                  φ (x - y))‖
              ≤ ∫ y, ‖bumpKernel m y *
                  (cut N (x - y) * (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N (x - y)) -
                    φ (x - y))‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ y, bumpKernel m y * η_C := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_b
                  (ae_of_all _ fun y ↦ ?_)
                dsimp only
                rw [norm_mul]
                dsimp only [bumpKernel]
                rw [Real.norm_of_nonneg (ContDiffBump.nonneg_normed _ _)]
                exact mul_le_mul_of_nonneg_left (hdiff_pt (x - y)) (ContDiffBump.nonneg_normed _ _)
            _ = η_C := by
                rw [integral_mul_const]
                dsimp only [bumpKernel]
                rw [ContDiffBump.integral_normed, one_mul]
            _ ≤ δ / 2 := div_le_self (by positivity) (le_max_right _ _)
        exact (dist_triangle _ _ _).trans
          ((add_le_add hdiff1 (h_m_dist x).1).trans_eq (add_halves δ))
      · have hdiff1 : dist (fderiv ℝ (testSeq N k m 0) x)
            (fderiv ℝ (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x) ≤ δ / 2 := by
          let gm : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
            cut N y * (TopologicalSpace.denseSeq C(KN N, ℝ) k) (retractSub N y)
          have hgm_cont : Continuous gm := (hcut_cd N).continuous.mul
            ((TopologicalSpace.denseSeq C(KN N, ℝ) k).continuous.comp (hretractSub_cont N))
          have hfd_test : fderiv ℝ (testSeq N k m 0) x =
              ((fderiv ℝ (bumpKernel (d := d) m)) ⋆[
                (ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin d)), volume]
                gm) x := by
            have hfd := (bumpKernel_hasCompactSupport (d := d) m).hasFDerivAt_convolution_left
              (ContinuousLinearMap.lsmul ℝ ℝ) ((bumpKernel_contDiff m).of_le (by simp))
              (hgm_cont.locallyIntegrable (μ := volume)) x
            exact hfd.fderiv
          have hfd_φ : fderiv ℝ (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
              ((fderiv ℝ (bumpKernel (d := d) m)) ⋆[
                (ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanSpace ℝ (Fin d)), volume]
                φ) x := by
            have hfd := (bumpKernel_hasCompactSupport (d := d) m).hasFDerivAt_convolution_left
              (ContinuousLinearMap.lsmul ℝ ℝ) ((bumpKernel_contDiff m).of_le (by simp))
              (hφ.continuous.locallyIntegrable (μ := volume)) x
            exact hfd.fderiv
          have h1 : fderiv ℝ (testSeq N k m 0) x -
              fderiv ℝ (bumpKernel m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) x =
              ∫ y, (gm (x - y) - φ (x - y)) • fderiv ℝ (bumpKernel (d := d) m) y := by
            rw [hfd_test, hfd_φ, convolution_def, convolution_def, ← integral_sub]
            · refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              ext w
              simp [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply]
              ring
            · exact (((bumpKernel_hasCompactSupport m).fderiv ℝ).convolutionExists_left _
                ((bumpKernel_contDiff m).continuous_fderiv (by simp))
                hgm_cont.locallyIntegrable x).integrable
            · exact (((bumpKernel_hasCompactSupport m).fderiv ℝ).convolutionExists_left _
                ((bumpKernel_contDiff m).continuous_fderiv (by simp))
                hφ.continuous.locallyIntegrable x).integrable
          rw [dist_eq_norm, h1]
          have hint_b : Integrable
              (fun y ↦ η_C * ‖fderiv ℝ (bumpKernel (d := d) m) y‖) volume :=
            hgrad_int.const_mul η_C
          calc ‖∫ y, (gm (x - y) - φ (x - y)) • fderiv ℝ (bumpKernel (d := d) m) y‖
              ≤ ∫ y, ‖(gm (x - y) - φ (x - y)) • fderiv ℝ (bumpKernel (d := d) m) y‖ :=
                  norm_integral_le_integral_norm _
            _ ≤ ∫ y, η_C * ‖fderiv ℝ (bumpKernel (d := d) m) y‖ := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_b
                  (ae_of_all _ fun y ↦ ?_)
                dsimp only
                rw [norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hdiff_pt (x - y)) (norm_nonneg _)
            _ = η_C * ρGrad := integral_const_mul _ _
            _ ≤ δ / 2 := by
                have : η_C * ρGrad ≤ η_C * max ρGrad 1 :=
                  mul_le_mul_of_nonneg_left (le_max_left _ _) hηC_pos.le
                refine this.trans_eq ?_
                dsimp only [η_C]
                rw [div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne']
        exact (dist_triangle _ _ _).trans
          ((add_le_add hdiff1 (h_m_dist x).2).trans_eq (add_halves δ))
      · have h_rOut : (mollifierBump (E := EuclideanSpace ℝ (Fin d))
            (((m : ℝ) + 1)⁻¹) (by positivity)).rOut ≤ 1 := hm2.le
        have h_supp_sum : Function.support (testSeq N k m 0) ⊆
            {z | ∃ y₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
              ∃ y₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ((N : ℝ) + 3),
                y₁ + y₂ = z} := by
          intro z hz
          obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ :=
            support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hz
          refine ⟨y₁, ?_, y₂, ?_, rfl⟩
          · have hy1' : y₁ ∈ tsupport (bumpKernel (d := d) m) := subset_tsupport _ hy₁
            dsimp only [bumpKernel] at hy1'
            rw [ContDiffBump.tsupport_normed_eq] at hy1'
            exact Metric.closedBall_subset_closedBall h_rOut hy1'
          · exact hcut_supp N (subset_tsupport _ (Function.support_mul_subset_left _ _ hy₂))
        have h_in_ball : Function.support (testSeq N k m 0) ⊆ Ksupp := by
          intro z hz
          obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := h_supp_sum hz
          rw [Metric.mem_closedBall, dist_zero_right] at hy₁ hy₂ ⊢
          exact (norm_add_le y₁ y₂).trans (by linarith)
        exact closure_minimal h_in_ball hKsupp.isClosed
    have h_pairing : ∀ δ > 0,
        |(∫ x, fderiv ℝ φ x ej * b t x i) + ∫ x, φ x * Db t x ej i| ≤
          δ * ((∫ x in Ksupp, ‖b t x‖) + ∫ x in Ksupp, ‖Db t x‖) := fun δ hδ ↦ by
      obtain ⟨k, m, hm_ap⟩ := h_approx δ hδ
      set g := testSeq N k m 0
      have hg_id : (∫ x, fderiv ℝ g x ej * b t x i) + ∫ x, g x * Db t x ej i = 0 := by
        have hwt_k := hwt i j N k m
        have h1 : (∫ x, fderiv ℝ g x ej * b t x i) =
            ∫ x, b t x i * fderiv ℝ g x ej :=
          integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
        have h2 : (∫ x, g x * Db t x ej i) = ∫ x, Db t x ej i * g x :=
          integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
        rw [h1, h2, hwt_k, neg_add_cancel]
      have hdiff_LHS : |(∫ x, fderiv ℝ φ x ej * b t x i) - ∫ x, fderiv ℝ g x ej * b t x i| ≤
          δ * ∫ x in Ksupp, ‖b t x‖ := by
        have h_int_K : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
            Continuous f → tsupport f ⊆ Ksupp →
            Integrable (fun x ↦ f x * b t x i) volume ∧
              ∫ x, f x * b t x i = ∫ x in Ksupp, f x * b t x i := fun f hf hfs ↦ by
          obtain ⟨Cf, hCf⟩ :=
            (HasCompactSupport.of_support_subset_isCompact hKsupp
              ((subset_tsupport f).trans hfs)).exists_bound_of_continuous hf
          refine ⟨(integrableOn_iff_integrable_of_support_subset (s := Ksupp) fun x hx ↦ by
            by_contra hxK
            exact hx (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hfs hm)])).mp
              (((hbt.integrableOn_isCompact hKsupp).norm.const_mul (max Cf 0)).mono' ?_ ?_),
            (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ksupp) fun x hx ↦ by
              simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfs hm)]).symm⟩
          · exact hf.aestronglyMeasurable.mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
                (hbt.integrableOn_isCompact hKsupp).aestronglyMeasurable)
          · filter_upwards with x
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul ((hCf x).trans (le_max_left _ _))
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b t x) i)
              (abs_nonneg _) (le_max_right _ _)
        have hts_Dφ : tsupport (fun x ↦ fderiv ℝ φ x ej) ⊆ Ksupp :=
          (tsupport_comp_subset (ContinuousLinearMap.apply ℝ ℝ ej).map_zero _).trans
            ((tsupport_fderiv_subset ℝ).trans (hts_N.trans
              (Metric.closedBall_subset_closedBall (by linarith))))
        have hts_Dg : tsupport (fun x ↦ fderiv ℝ g x ej) ⊆ Ksupp :=
          (tsupport_comp_subset (ContinuousLinearMap.apply ℝ ℝ ej).map_zero _).trans
            ((tsupport_fderiv_subset ℝ).trans fun x hx ↦ (hm_ap x).2.2 hx)
        obtain ⟨hi1, he1⟩ := h_int_K _
          ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const) hts_Dφ
        obtain ⟨hi2, he2⟩ := h_int_K _
          (((htest_cd N k m).continuous_fderiv (by simp)).clm_apply continuous_const) hts_Dg
        rw [he1, he2, ← integral_sub hi1.integrableOn hi2.integrableOn]
        calc ‖∫ x in Ksupp, (fderiv ℝ φ x ej * b t x i - fderiv ℝ g x ej * b t x i)‖
            ≤ ∫ x in Ksupp, ‖fderiv ℝ φ x ej * b t x i - fderiv ℝ g x ej * b t x i‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ksupp, δ * ‖b t x‖ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                ((hbt.integrableOn_isCompact hKsupp).norm.const_mul δ)
                (ae_of_all _ fun x ↦ ?_)
              dsimp only
              rw [← sub_mul, norm_mul, Real.norm_eq_abs]
              have hfd_d : ‖fderiv ℝ φ x ej - fderiv ℝ g x ej‖ ≤ δ := by
                have h1 := ((fderiv ℝ φ x - fderiv ℝ g x).le_opNorm ej).trans
                  (mul_le_of_le_one_right (norm_nonneg _) (by simp [ej]))
                exact h1.trans (by simpa [dist_eq_norm, norm_sub_rev] using (hm_ap x).2.1)
              have hb_le : |b t x i| ≤ ‖b t x‖ := by
                rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (b t x) i
              exact mul_le_mul hfd_d hb_le (abs_nonneg _) hδ.le
          _ = δ * ∫ x in Ksupp, ‖b t x‖ := integral_const_mul _ _
      have hdiff_RHS : |(∫ x, φ x * Db t x ej i) - ∫ x, g x * Db t x ej i| ≤
          δ * ∫ x in Ksupp, ‖Db t x‖ := by
        have h_int_K : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
            Continuous f → tsupport f ⊆ Ksupp →
            Integrable (fun x ↦ f x * Db t x ej i) volume ∧
              ∫ x, f x * Db t x ej i = ∫ x in Ksupp, f x * Db t x ej i := fun f hf hfs ↦ by
          obtain ⟨Cf, hCf⟩ :=
            (HasCompactSupport.of_support_subset_isCompact hKsupp
              ((subset_tsupport f).trans hfs)).exists_bound_of_continuous hf
          have hcl : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ]
              EuclideanSpace ℝ (Fin d) ↦ L ej i) :=
            (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
              (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) ej).continuous
          refine ⟨(integrableOn_iff_integrable_of_support_subset (s := Ksupp) fun x hx ↦ by
            by_contra hxK
            exact hx (by simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hxK (hfs hm)])).mp
              (((hDbt.integrableOn_isCompact hKsupp).norm.const_mul (max Cf 0)).mono'
                (hf.aestronglyMeasurable.mul
                  (hcl.comp_aestronglyMeasurable
                    (hDbt.integrableOn_isCompact hKsupp).aestronglyMeasurable)) ?_),
            (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ksupp) fun x hx ↦ by
              simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfs hm)]).symm⟩
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_mul]
          have hnorm : |Db t x ej i| ≤ ‖Db t x‖ := by
            have h1 : |Db t x ej i| ≤ ‖Db t x ej‖ := by
              rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (Db t x ej) i
            exact h1.trans (((Db t x).le_opNorm ej).trans
              (mul_le_of_le_one_right (norm_nonneg _) (by simp [ej])))
          exact mul_le_mul ((hCf x).trans (le_max_left _ _)) hnorm (abs_nonneg _) (le_max_right _ _)
        have hts_φ : tsupport φ ⊆ Ksupp :=
          hts_N.trans (Metric.closedBall_subset_closedBall (by linarith))
        have hts_g : tsupport g ⊆ Ksupp := fun x hx ↦ (hm_ap x).2.2 hx
        obtain ⟨hi1, he1⟩ := h_int_K φ hφ.continuous hts_φ
        obtain ⟨hi2, he2⟩ := h_int_K g (htest_cd N k m).continuous hts_g
        rw [he1, he2, ← integral_sub hi1.integrableOn hi2.integrableOn]
        calc ‖∫ x in Ksupp, (φ x * Db t x ej i - g x * Db t x ej i)‖
            ≤ ∫ x in Ksupp, ‖φ x * Db t x ej i - g x * Db t x ej i‖ :=
                norm_integral_le_integral_norm _
          _ ≤ ∫ x in Ksupp, δ * ‖Db t x‖ := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
                ((hDbt.integrableOn_isCompact hKsupp).norm.const_mul δ)
                (ae_of_all _ fun x ↦ ?_)
              dsimp only
              rw [← sub_mul, norm_mul, Real.norm_eq_abs]
              have hval_d : |φ x - g x| ≤ δ := by
                simpa [Real.dist_eq, abs_sub_comm] using (hm_ap x).1
              have hnorm : |Db t x ej i| ≤ ‖Db t x‖ := by
                have h1 : |Db t x ej i| ≤ ‖Db t x ej‖ := by
                  rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (Db t x ej) i
                exact h1.trans (((Db t x).le_opNorm ej).trans
                  (mul_le_of_le_one_right (norm_nonneg _) (by simp [ej])))
              exact mul_le_mul hval_d hnorm (abs_nonneg _) hδ.le
          _ = δ * ∫ x in Ksupp, ‖Db t x‖ := integral_const_mul _ _
      have htri : (∫ x, fderiv ℝ φ x ej * b t x i) + ∫ x, φ x * Db t x ej i =
          ((∫ x, fderiv ℝ φ x ej * b t x i) - ∫ x, fderiv ℝ g x ej * b t x i) +
            ((∫ x, φ x * Db t x ej i) - ∫ x, g x * Db t x ej i) := by
        linarith
      rw [htri]
      exact (abs_add_le _ _).trans ((add_le_add hdiff_LHS hdiff_RHS).trans_eq (by ring))
    have hzero : (∫ x, fderiv ℝ φ x ej * b t x i) + ∫ x, φ x * Db t x ej i = 0 := by
      set C := (∫ x in Ksupp, ‖b t x‖) + ∫ x in Ksupp, ‖Db t x‖
      have hC_nn : 0 ≤ C := add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
        (integral_nonneg fun _ ↦ norm_nonneg _)
      have h_le : |(∫ x, fderiv ℝ φ x ej * b t x i) + ∫ x, φ x * Db t x ej i| ≤ 0 := by
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        have hδ : 0 < ε / (2 * (C + 1)) := by positivity
        have hp := h_pairing (ε / (2 * (C + 1))) hδ
        have hlt : (ε / (2 * (C + 1))) * C < ε := by
          have h1 : C < C + 1 := by linarith
          calc (ε / (2 * (C + 1))) * C ≤ (ε / (2 * (C + 1))) * (C + 1) :=
                mul_le_mul_of_nonneg_left h1.le hδ.le
            _ = ε / 2 := by field_simp
            _ < ε := half_lt_self hε
        linarith
      exact abs_nonpos_iff.mp h_le
    linarith
  -- Assemble arbitrary direction v = ∑ j, v j • e_j
  have hL_sum : ∫ x, lineDeriv ℝ φ x v • (PiLp.basisFun 2 ℝ (Fin d)).coord i (b t x) =
      ∑ j : Fin d, v j * ∫ x, fderiv ℝ φ x (EuclideanSpace.single j 1) * b t x i := by
    have h_int : ∀ j : Fin d, Integrable
        (fun x ↦ v j * (fderiv ℝ φ x (EuclideanSpace.single j 1) * b t x i)) volume := fun j ↦ by
      have hcl : Continuous (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hcs : HasCompactSupport (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single j 1)) :=
        (hφc.fderiv ℝ).comp_left
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).map_zero
      obtain ⟨C, hC⟩ := hcs.exists_bound_of_continuous hcl
      refine Integrable.const_mul ?_ (v j)
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun x hx ↦ by
        by_contra hx0
        have hfd0 : fderiv ℝ φ x (EuclideanSpace.single j 1) = 0 := by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx0 (tsupport_fderiv_subset ℝ hm)]
        exact hx (by simp [hfd0])).mp
          (((hbt.integrableOn_isCompact hφc.isCompact).norm.const_mul (max C 0)).mono'
            (hcl.aestronglyMeasurable.mul
              ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable
                (hbt.integrableOn_isCompact hφc.isCompact).aestronglyMeasurable)) ?_)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hC x).trans (le_max_left _ _))
        (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (b t x) i)
        (abs_nonneg _) (le_max_right _ _)
    have hpt : (fun x ↦ lineDeriv ℝ φ x v • (PiLp.basisFun 2 ℝ (Fin d)).coord i (b t x)) =
        fun x ↦ ∑ j : Fin d, v j * (fderiv ℝ φ x (EuclideanSpace.single j 1) * b t x i) := by
      ext x
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul,
        show (PiLp.basisFun 2 ℝ (Fin d)).coord i (b t x) = b t x i from rfl]
      conv_lhs => rw [hv_sum, map_sum]
      simp_rw [map_smul, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ h_int j]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hR_sum : ∫ x, φ x • (coordCLM.comp (Db t x)) v =
      ∑ j : Fin d, v j * ∫ x, φ x * Db t x (EuclideanSpace.single j 1) i := by
    have h_int : ∀ j : Fin d, Integrable
        (fun x ↦ v j * (φ x * Db t x (EuclideanSpace.single j 1) i)) volume := fun j ↦ by
      obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ.continuous
      have hcl : Continuous (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
          L (EuclideanSpace.single j 1) i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d))
            (EuclideanSpace.single j 1)).continuous
      refine Integrable.const_mul ?_ (v j)
      refine (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun x hx ↦ by
        by_contra hx0
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hx0])).mp
          (((hDbt.integrableOn_isCompact hφc.isCompact).norm.const_mul (max C 0)).mono'
            (hφ.continuous.aestronglyMeasurable.mul
              (hcl.comp_aestronglyMeasurable
                (hDbt.integrableOn_isCompact hφc.isCompact).aestronglyMeasurable)) ?_)
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      have hnorm : |Db t x (EuclideanSpace.single j 1) i| ≤ ‖Db t x‖ := by
        have h1 : |Db t x (EuclideanSpace.single j 1) i| ≤
            ‖Db t x (EuclideanSpace.single j 1)‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ i
        exact h1.trans (((Db t x).le_opNorm _).trans
          (mul_le_of_le_one_right (norm_nonneg _) (by simp)))
      exact mul_le_mul ((hC x).trans (le_max_left _ _)) hnorm (abs_nonneg _) (le_max_right _ _)
    have hpt : (fun x ↦ φ x • (coordCLM.comp (Db t x)) v) =
        fun x ↦ ∑ j : Fin d, v j * (φ x * Db t x (EuclideanSpace.single j 1) i) := by
      ext x
      rw [smul_eq_mul, ContinuousLinearMap.comp_apply]
      conv_lhs =>
        rw [hv_sum, map_sum, map_sum]
        simp only [map_smul, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change φ x * (v j * Db t x (EuclideanSpace.single j 1) i) =
        v j * (φ x * Db t x (EuclideanSpace.single j 1) i)
      ring
    rw [hpt, integral_finsetSum Finset.univ fun j _ ↦ h_int j]
    refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  rw [hL_sum, hR_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoord j, mul_neg]

end SobolevSlice

end MeasureTheory.ContinuityTransportProof
