module

public import PaperLib.Analysis.Semigroups.Semilinear.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Carathéodory–Bielecki Well-Posedness for Semilinear Cauchy Problems

This file establishes global existence and uniqueness of mild solutions on `[0, T]` (`T ≥ 0`) for
semilinear abstract Cauchy problems

`u'(t) = A u(t) + f(t, u(t))` (`t ∈ [0, T]`), `u(0) = x`,

on a real Banach space `X` where `A` generates a strongly continuous semigroup `S`.

Under `L¹(0, T)`-Lipschitz Carathéodory conditions (covering Li–Yong Chapter 2, Proposition 5.3),
we transport the Picard Duhamel operator along a continuous linear equivalence
`W : C([0, T], X) ≃L[ℝ] C([0, T], X)` implementing Bielecki's exponentially weighted norm
`exp (-2 K_S ∫₀ᵗ max(μ(s), 0) ds) ‖u(t)‖`, obtain a strict `(1 / 2)`-contraction on the complete
Banach space `C([0, T], X)`, and specialize to globally Lipschitz autonomous nonlinearities
`g : X → X`.

## Main declarations

* `SemilinearEvolution.existsUnique_semilinearMildSolution_of_integrableOn_lipschitz`:
  general `L¹(0, T)` Carathéodory existence and uniqueness of mild solutions.
* `SemilinearEvolution.existsUnique_semilinearMildSolution_liYong`:
  Li–Yong `L¹(0, T)` form with `‖f s 0‖ ≤ μ s`.
* `SemilinearEvolution.existsUnique_semilinearMildSolution_of_lipschitz`:
  autonomous globally Lipschitz specialization.
* `SemilinearEvolution.semilinearMildSolution_witness_exp_decay`:
  positive exponential relaxation witness on `ℝ`.
* `SemilinearEvolution.semilinearMildSolution_counterexample_peano`:
  non-uniqueness counterexample showing sharpness of the Lipschitz hypothesis.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped Topology NNReal

namespace SemilinearEvolution

section WellPosedness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma integrableOn_Ioc_duhamel_of_integrableOn (S : StronglyContinuousSemigroup X)
    {T : ℝ} {g : ℝ → X} (hg : IntegrableOn g (Set.Icc 0 T) volume)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntegrableOn (fun s ↦ S.realOperator (t - s) (g s)) (Set.Ioc 0 t) volume := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * T)
  have hScont : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
    continuousOn_univ.mp
      (S.continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)
  have hmeas : AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (g s))
      (volume.restrict (Set.Ioc 0 t)) :=
    hScont.comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk
        (hg.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable)
  refine ((hg.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).norm.const_mul
    K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have htsT : t - s ≤ T := by linarith [hs.1, ht.2]
  calc ‖S.realOperator (t - s) (g s)‖
      ≤ ‖S.realOperator (t - s)‖ * ‖g s‖ := (S.realOperator _).le_opNorm _
    _ ≤ K * ‖g s‖ := mul_le_mul_of_nonneg_right
        (hb.norm_le_mul_exp_max_zero_mul_of_le hts0 htsT) (norm_nonneg _)

private lemma continuousOn_duhamelIntegral_of_integrableOn (S : StronglyContinuousSemigroup X)
    {T : ℝ} {g : ℝ → X} (hg : IntegrableOn g (Set.Icc 0 T) volume) :
    ContinuousOn (fun t ↦ ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (g s)) (Set.Icc 0 T) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * T)
  have hK0 : 0 ≤ K := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  have hScont : Continuous (fun p : ℝ × X ↦ S.realOperator p.1 p.2) :=
    continuousOn_univ.mp
      (S.continuousOn_realOperator_apply continuousOn_fst continuousOn_snd)
  let F : ℝ → ℝ → X :=
    fun t s ↦ (Set.Ioc 0 t).indicator (fun s ↦ S.realOperator (t - s) (g s)) s
  have hmeas_all : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict (Set.Icc 0 T)) := by
    intro t
    have hm : AEStronglyMeasurable (fun s ↦ S.realOperator (t - s) (g s))
        (volume.restrict (Set.Icc 0 T)) :=
      hScont.comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
    exact hm.indicator measurableSet_Ioc
  have hint_eq : ∀ t ∈ Set.Icc 0 T,
      (∫ s in Set.Ioc 0 t, S.realOperator (t - s) (g s)) =
        ∫ s in Set.Icc 0 T, F t s := fun t ht ↦ by
    have hinter : Set.Icc 0 T ∩ Set.Ioc 0 t = Set.Ioc 0 t :=
      inter_eq_right.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
    dsimp only [F]
    rw [setIntegral_indicator measurableSet_Ioc, hinter]
  refine ContinuousOn.congr (fun t₀ ht₀ ↦ ?_) fun t ht ↦ hint_eq t ht
  refine continuousWithinAt_of_dominated (μ := volume.restrict (Set.Icc 0 T))
    (bound := fun s ↦ K * ‖g s‖)
    (Eventually.of_forall hmeas_all) ?_ (hg.norm.const_mul K) ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
    dsimp only [F]
    by_cases hst : s ∈ Set.Ioc 0 t
    · rw [Set.indicator_of_mem hst]
      have hts0 : 0 ≤ t - s := sub_nonneg.mpr hst.2
      have htsT : t - s ≤ T := by linarith [hst.1, ht.2]
      exact ((S.realOperator _).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb.norm_le_mul_exp_max_zero_mul_of_le hts0 htsT)
          (norm_nonneg _))
    · rw [Set.indicator_of_notMem hst, norm_zero]
      exact mul_nonneg hK0 (norm_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne t₀)] with s _ hsne
    rcases le_or_gt s 0 with hs0 | hs0
    · have hzero : ∀ t : ℝ, F t s = 0 := fun t ↦ by
        dsimp only [F]
        exact Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 t ↦ hs0.not_gt h.1) _
      simpa [hzero] using (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ ↦ (0 : X))
        (Set.Icc 0 T) t₀)
    · rcases lt_or_gt_of_ne hsne with hst₀ | ht₀s
      · have hcont_all : Continuous (fun t : ℝ ↦ S.realOperator (t - s) (g s)) :=
          (S.continuous_realOperator_apply (g s)).comp (continuous_id.sub continuous_const)
        refine hcont_all.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hst₀)] with t ht
          dsimp only [F]
          exact Set.indicator_of_mem (⟨hs0, ht.le⟩ : s ∈ Set.Ioc 0 t) _
        · dsimp only [F]
          exact Set.indicator_of_mem (⟨hs0, hst₀.le⟩ : s ∈ Set.Ioc 0 t₀) _
      · refine (continuousWithinAt_const :
            ContinuousWithinAt (fun _ : ℝ ↦ (0 : X)) (Set.Icc 0 T) t₀).congr_of_eventuallyEq
          ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht₀s)] with t ht
          dsimp only [F]
          exact Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 t ↦ ht.not_ge h.2) _
        · dsimp only [F]
          exact Set.indicator_of_notMem (fun h : s ∈ Set.Ioc 0 t₀ ↦ ht₀s.not_ge h.2) _

omit [CompleteSpace X] in
private noncomputable def bieleckiEquiv {T : ℝ} (hT : 0 ≤ T) (K : ℝ) (A : ℝ → ℝ)
    (hA : ContinuousOn A (Set.Icc 0 T)) : C(Set.Icc 0 T, X) ≃L[ℝ] C(Set.Icc 0 T, X) :=
  let φ : Set.Icc 0 T → ℝ := fun t ↦ Real.exp (-2 * K * A t.1)
  let φInv : Set.Icc 0 T → ℝ := fun t ↦ Real.exp (2 * K * A t.1)
  have hA_cont : Continuous (fun t : Set.Icc 0 T ↦ A t.1) :=
    continuousOn_iff_continuous_domRestrict.mp hA
  have hφ_cont : Continuous φ := Real.continuous_exp.comp (continuous_const.mul hA_cont)
  have hφInv_cont : Continuous φInv := Real.continuous_exp.comp (continuous_const.mul hA_cont)
  let L : C(Set.Icc 0 T, X) →ₗ[ℝ] C(Set.Icc 0 T, X) :=
    { toFun := fun u ↦ ⟨fun t ↦ φ t • u t, hφ_cont.smul u.continuous⟩
      map_add' := fun u v ↦ by ext t; exact smul_add (φ t) (u t) (v t)
      map_smul' := fun c u ↦ by ext t; exact smul_comm (φ t) c (u t) }
  let LInv : C(Set.Icc 0 T, X) →ₗ[ℝ] C(Set.Icc 0 T, X) :=
    { toFun := fun v ↦ ⟨fun t ↦ φInv t • v t, hφInv_cont.smul v.continuous⟩
      map_add' := fun u v ↦ by ext t; exact smul_add (φInv t) (u t) (v t)
      map_smul' := fun c u ↦ by ext t; exact smul_comm (φInv t) c (u t) }
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  let φMap : C(Set.Icc 0 T, ℝ) := ⟨φ, hφ_cont⟩
  let φInvMap : C(Set.Icc 0 T, ℝ) := ⟨φInv, hφInv_cont⟩
  have hL_bdd : ∀ u : C(Set.Icc 0 T, X), ‖L u‖ ≤ ‖φMap‖ * ‖u‖ := fun u ↦ by
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun t ↦ ?_
    change ‖φ t • u t‖ ≤ ‖φMap‖ * ‖u‖
    rw [norm_smul]
    exact mul_le_mul (φMap.norm_coe_le_norm t) (u.norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _)
  have hLInv_bdd : ∀ v : C(Set.Icc 0 T, X), ‖LInv v‖ ≤ ‖φInvMap‖ * ‖v‖ := fun v ↦ by
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun t ↦ ?_
    change ‖φInv t • v t‖ ≤ ‖φInvMap‖ * ‖v‖
    rw [norm_smul]
    exact mul_le_mul (φInvMap.norm_coe_le_norm t) (v.norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _)
  let Lc := L.mkContinuous ‖φMap‖ hL_bdd
  let LInvc := LInv.mkContinuous ‖φInvMap‖ hLInv_bdd
  { toLinearEquiv :=
      { toFun := Lc
        invFun := LInvc
        map_add' := Lc.map_add
        map_smul' := Lc.map_smul
        left_inv := fun u ↦ by
          ext t
          change φInv t • (φ t • u t) = u t
          rw [smul_smul, ← Real.exp_add]
          have hexp : 2 * K * A t.1 + -2 * K * A t.1 = 0 := by ring
          rw [hexp, Real.exp_zero, one_smul]
        right_inv := fun v ↦ by
          ext t
          change φ t • (φInv t • v t) = v t
          rw [smul_smul, ← Real.exp_add]
          have hexp : -2 * K * A t.1 + 2 * K * A t.1 = 0 := by ring
          rw [hexp, Real.exp_zero, one_smul] }
    continuous_toFun := Lc.continuous
    continuous_invFun := LInvc.continuous }

omit [CompleteSpace X] in
private lemma bieleckiEquiv_apply {T : ℝ} (hT : 0 ≤ T) (K : ℝ) (A : ℝ → ℝ)
    (hA : ContinuousOn A (Set.Icc 0 T)) (u : C(Set.Icc 0 T, X)) (t : Set.Icc 0 T) :
    bieleckiEquiv hT K A hA u t = Real.exp (-2 * K * A t.1) • u t :=
  rfl

omit [CompleteSpace X] in
private lemma bieleckiEquiv_symm_apply {T : ℝ} (hT : 0 ≤ T) (K : ℝ) (A : ℝ → ℝ)
    (hA : ContinuousOn A (Set.Icc 0 T)) (v : C(Set.Icc 0 T, X)) (t : Set.Icc 0 T) :
    (bieleckiEquiv hT K A hA).symm v t = Real.exp (2 * K * A t.1) • v t :=
  rfl

private lemma picard_contractingWith {T : ℝ} (hT : 0 ≤ T) (S : StronglyContinuousSemigroup X)
    {f : ℝ → X → X} {μ : ℝ → ℝ}
    (hμ_pos_int : IntegrableOn (fun s ↦ max (μ s) 0) (Set.Icc 0 T) volume)
    (hf_meas : ∀ u : C(Set.Icc 0 T, X),
      AEStronglyMeasurable
        (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩))
        (volume.restrict (Set.Icc 0 T)))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂ : X, ‖f s x₁ - f s x₂‖ ≤ μ s * ‖x₁ - x₂‖)
    (hf_zero : IntegrableOn (fun s ↦ f s 0) (Set.Icc 0 T) volume) (x : X) :
    ∃ K : ℝ, 0 < K ∧ (∀ r ∈ Set.Icc 0 T, ‖S.realOperator r‖ ≤ K) ∧
      let μpos : ℝ → ℝ := fun s ↦ max (μ s) 0
      let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, μpos s
      ∃ hA : ContinuousOn A (Set.Icc 0 T),
        let W := bieleckiEquiv (X := X) hT K A hA
        ∃ Φ : C(Set.Icc 0 T, X) → C(Set.Icc 0 T, X),
          (∀ (u : C(Set.Icc 0 T, X)) (t : Set.Icc 0 T),
            Φ u t = S.duhamelFlow
              (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩)) x t.1) ∧
          ContractingWith (1 / 2 : ℝ≥0) (W ∘ Φ ∘ W.symm) := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let K : ℝ := M * Real.exp (max ω 0 * T)
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ M := hb.one_le
    have h2 : 1 ≤ Real.exp (max ω 0 * T) :=
      Real.one_le_exp (mul_nonneg (le_max_right ω 0) hT)
    nlinarith
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hSK : ∀ r ∈ Set.Icc 0 T, ‖S.realOperator r‖ ≤ K := fun r hr ↦
    hb.norm_le_mul_exp_max_zero_mul_of_le hr.1 hr.2
  let μpos : ℝ → ℝ := fun s ↦ max (μ s) 0
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, μpos s
  have hμpos_ii : IntervalIntegrable μpos volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hμ_pos_int
  have hA_ac : AbsolutelyContinuousOnInterval A 0 T :=
    hμpos_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hA_ac.continuousOn'
  let W := bieleckiEquiv (X := X) hT K A hA_cont
  have hf_int : ∀ u : C(Set.Icc 0 T, X),
      IntegrableOn (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩))
        (Set.Icc 0 T) volume := fun u ↦ by
    have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty (Set.Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
    refine ((hμ_pos_int.mul_const ‖u‖).add hf_zero.norm).mono' (hf_meas u) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    let us := u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩
    calc ‖f s us‖
        = ‖(f s us - f s 0) + f s 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f s us - f s 0‖ + ‖f s 0‖ := norm_add_le _ _
      _ ≤ μ s * ‖us - 0‖ + ‖f s 0‖ := add_le_add (hf_lip s hs us 0) le_rfl
      _ ≤ μpos s * ‖u‖ + ‖f s 0‖ := by
          rw [sub_zero]
          refine add_le_add (mul_le_mul (le_max_left (μ s) 0)
            (u.norm_coe_le_norm _) (norm_nonneg _) (le_max_right _ _)) le_rfl
  let Φ : C(Set.Icc 0 T, X) → C(Set.Icc 0 T, X) := fun u ↦
    ⟨fun t ↦ S.duhamelFlow
        (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩)) x t.1,
      by
        have h1 : ContinuousOn (fun t : ℝ ↦ S.realOperator t x) (Set.Icc 0 T) :=
          (S.realOperator_continuousOn_Ici x).mono Icc_subset_Ici_self
        have h2 : ContinuousOn
            (fun t : ℝ ↦ ∫ s in Set.Ioc 0 t, S.realOperator (t - s)
              (f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩)))
            (Set.Icc 0 T) :=
          continuousOn_duhamelIntegral_of_integrableOn S (hf_int u)
        have hsum : ContinuousOn (fun t : ℝ ↦ S.duhamelFlow
            (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩)) x t)
            (Set.Icc 0 T) :=
          (h1.add h2).congr fun t _ ↦ by
            dsimp only [Pi.add_apply]
            rw [S.duhamel_apply]
        exact continuousOn_iff_continuous_domRestrict.mp hsum⟩
  refine ⟨K, hKpos, hSK, hA_cont, Φ, fun u t ↦ rfl, ?_⟩
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  have : Nonempty (Set.Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
  refine (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (norm_nonneg _))).2 fun t ↦ ?_
  let u₁ : C(Set.Icc 0 T, X) := W.symm v₁
  let u₂ : C(Set.Icc 0 T, X) := W.symm v₂
  let g₁ : ℝ → X := fun s ↦ f s (u₁ ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩)
  let g₂ : ℝ → X := fun s ↦ f s (u₂ ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩)
  have ht_mem : t.1 ∈ Set.Icc 0 T := t.property
  have hsub : Set.Ioc 0 t.1 ⊆ Set.Icc 0 T :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)
  have hint1 := integrableOn_Ioc_duhamel_of_integrableOn S (hf_int u₁) ht_mem
  have hint2 := integrableOn_Ioc_duhamel_of_integrableOn S (hf_int u₂) ht_mem
  have hdiff_eq : (W (Φ u₁) - W (Φ u₂)) t =
      Real.exp (-2 * K * A t.1) •
        ∫ s in Set.Ioc 0 t.1,
          (S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s)) := by
    rw [ContinuousMap.sub_apply]
    change bieleckiEquiv hT K A hA_cont (Φ u₁) t - bieleckiEquiv hT K A hA_cont (Φ u₂) t = _
    rw [bieleckiEquiv_apply, bieleckiEquiv_apply, ← smul_sub]
    congr 1
    change S.duhamelFlow g₁ x t.1 - S.duhamelFlow g₂ x t.1 = _
    rw [S.duhamel_apply, S.duhamel_apply, add_sub_add_left_eq_sub, ← integral_sub hint1 hint2]
  have hpt : ∀ s ∈ Set.Ioc 0 t.1,
      ‖S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s)‖ ≤
        (μpos s * Real.exp (2 * K * A s)) * (K * ‖v₁ - v₂‖) := fun s hs ↦ by
    have hs_mem : s ∈ Set.Icc 0 T := hsub hs
    have hts_mem : t.1 - s ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1, ht_mem.2]⟩
    have hu_diff :
        u₁ ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩ -
          u₂ ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩ =
          Real.exp (2 * K * A s) • (v₁ - v₂) ⟨s, hs_mem⟩ := by
      have hproj : (⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩ : Set.Icc 0 T) =
          ⟨s, hs_mem⟩ := Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem hT hs_mem))
      rw [hproj]
      dsimp only [u₁, u₂]
      rw [bieleckiEquiv_symm_apply, bieleckiEquiv_symm_apply, ← smul_sub,
        ContinuousMap.sub_apply]
    calc ‖S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s)‖
        = ‖S.realOperator (t.1 - s) (g₁ s - g₂ s)‖ := by rw [map_sub]
      _ ≤ ‖S.realOperator (t.1 - s)‖ * ‖g₁ s - g₂ s‖ := (S.realOperator _).le_opNorm _
      _ ≤ K * (μpos s * ‖u₁ ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩ -
            u₂ ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩‖) := by
          refine mul_le_mul (hSK _ hts_mem) ?_ (norm_nonneg _) hKpos.le
          exact (hf_lip s hs_mem _ _).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ = K * (μpos s * (Real.exp (2 * K * A s) * ‖(v₁ - v₂) ⟨s, hs_mem⟩‖)) := by
          rw [hu_diff, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      _ ≤ K * (μpos s * (Real.exp (2 * K * A s) * ‖v₁ - v₂‖)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ((v₁ - v₂).norm_coe_le_norm ⟨s, hs_mem⟩)
              (Real.exp_nonneg _)) (le_max_right _ _)) hKpos.le
      _ = (μpos s * Real.exp (2 * K * A s)) * (K * ‖v₁ - v₂‖) := by ring
  have hExp_ac : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (2 * K * A r)) 0 T :=
    (hA_ac.const_smul (2 * K)).comp_of_contDiffAt
      (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hExp_ac_t : AbsolutelyContinuousOnInterval (fun r ↦ Real.exp (2 * K * A r)) 0 t.1 :=
    hExp_ac.mono (by rw [uIcc_of_le ht_mem.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht_mem.2)
  have hExp_deriv_ae :
      ∀ᵐ s ∂volume.restrict (Set.Icc 0 t.1),
        deriv (fun r ↦ Real.exp (2 * K * A r)) s = 2 * K * μpos s * Real.exp (2 * K * A s) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hμpos_ii.ae_hasDerivAt_integral] with s hs_int hsI
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hsI.1, hsI.2.trans ht_mem.2⟩
    have hAd : HasDerivAt A (μpos s) s :=
      hs_int (uIcc_of_le hT ▸ hs_mem) 0 (uIcc_of_le hT ▸ left_mem_Icc.mpr hT)
    have hEd : HasDerivAt (fun r ↦ Real.exp (2 * K * A r))
        (Real.exp (2 * K * A s) * (2 * K * μpos s)) s := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_exp (2 * K * A s)).comp s (hAd.const_mul (2 * K))
    rw [hEd.deriv]
    ring
  have hFTC_exp : ∫ s in Set.Ioc 0 t.1, 2 * K * μpos s * Real.exp (2 * K * A s) =
      Real.exp (2 * K * A t.1) - 1 := by
    rw [← intervalIntegral.integral_of_le ht_mem.1]
    have hcongr : ∫ s in (0 : ℝ)..t.1, 2 * K * μpos s * Real.exp (2 * K * A s) =
        ∫ s in (0 : ℝ)..t.1, deriv (fun r ↦ Real.exp (2 * K * A r)) s := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Icc).mp hExp_deriv_ae
      filter_upwards [hae] with s hs hmem
      have hmem' : s ∈ Set.Ioc 0 t.1 := uIoc_of_le ht_mem.1 ▸ hmem
      exact (hs (Ioc_subset_Icc_self hmem')).symm
    rw [hcongr, hExp_ac_t.integral_deriv_eq_sub]
    simp [A]
  have hRhs_int : IntegrableOn (fun s ↦ (μpos s * Real.exp (2 * K * A s)) * (K * ‖v₁ - v₂‖))
      (Set.Ioc 0 t.1) volume := by
    have h1 : IntegrableOn (fun s ↦ μpos s * Real.exp (2 * K * A s)) (Set.Icc 0 T) volume := by
      have hAc : ContinuousOn (fun s ↦ Real.exp (2 * K * A s)) (Set.Icc 0 T) :=
        Real.continuous_exp.continuousOn.comp (continuousOn_const.mul hA_cont)
          (fun _ _ ↦ Set.mem_univ _)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
      refine (hμ_pos_int.norm.mul_const (max C 0)).mono'
        (hμ_pos_int.aestronglyMeasurable.mul (hAc.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC s hs).trans (le_max_left _ _)) (norm_nonneg _)
    exact (h1.mono_set hsub).mul_const _
  have hIoc_le : ‖∫ s in Set.Ioc 0 t.1,
        (S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s))‖ ≤
      ((Real.exp (2 * K * A t.1) - 1) / 2) * ‖v₁ - v₂‖ := by
    calc ‖∫ s in Set.Ioc 0 t.1,
            (S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s))‖
        ≤ ∫ s in Set.Ioc 0 t.1,
            ‖S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ s in Set.Ioc 0 t.1,
            (μpos s * Real.exp (2 * K * A s)) * (K * ‖v₁ - v₂‖) :=
          setIntegral_mono_on (hint1.sub hint2).norm hRhs_int measurableSet_Ioc hpt
      _ = ((∫ s in Set.Ioc 0 t.1, 2 * K * μpos s * Real.exp (2 * K * A s)) / 2) *
            ‖v₁ - v₂‖ := by
          rw [integral_mul_const]
          have hpull : (∫ s in Set.Ioc 0 t.1, 2 * K * μpos s * Real.exp (2 * K * A s)) =
              (2 * K) * ∫ s in Set.Ioc 0 t.1, μpos s * Real.exp (2 * K * A s) := by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
          rw [hpull]
          field_simp
      _ = ((Real.exp (2 * K * A t.1) - 1) / 2) * ‖v₁ - v₂‖ := by rw [hFTC_exp]
  have hexp : Real.exp (-2 * K * A t.1) * Real.exp (2 * K * A t.1) = 1 := by
    rw [← Real.exp_add]
    simp
  calc ‖(W (Φ (W.symm v₁)) - W (Φ (W.symm v₂))) t‖
      = Real.exp (-2 * K * A t.1) *
          ‖∫ s in Set.Ioc 0 t.1,
            (S.realOperator (t.1 - s) (g₁ s) - S.realOperator (t.1 - s) (g₂ s))‖ := by
          rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    _ ≤ Real.exp (-2 * K * A t.1) * (((Real.exp (2 * K * A t.1) - 1) / 2) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left hIoc_le (Real.exp_nonneg _)
    _ ≤ Real.exp (-2 * K * A t.1) * ((Real.exp (2 * K * A t.1) / 2) * ‖v₁ - v₂‖) := by
          have h1 : (Real.exp (2 * K * A t.1) - 1) / 2 ≤ Real.exp (2 * K * A t.1) / 2 := by linarith
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
            (Real.exp_nonneg _)
    _ = ((Real.exp (-2 * K * A t.1) * Real.exp (2 * K * A t.1)) / 2) * ‖v₁ - v₂‖ := by ring
    _ = 1 / 2 * ‖v₁ - v₂‖ := by rw [hexp]

/-- **Carathéodory–Bielecki well-posedness (`L¹`-Lipschitz case)**: on a real Banach space `X`
with strongly continuous semigroup `S` and `T ≥ 0`, if `f : ℝ → X → X` maps every continuous
trajectory on `[0, T]` to a strongly measurable function on `[0, T]`, `s ↦ f s 0` is integrable
on `[0, T]`, and `‖f s x₁ - f s x₂‖ ≤ μ s * ‖x₁ - x₂‖` on `[0, T]` with `μ ∈ L¹([0, T])`, then for
every initial value `x : X` there exists a mild solution `u` on `[0, T]` that is unique on
`[0, T]`. -/
theorem existsUnique_semilinearMildSolution_of_integrableOn_lipschitz
    (S : StronglyContinuousSemigroup X) {f : ℝ → X → X} {T : ℝ} (hT : 0 ≤ T)
    {μ : ℝ → ℝ} (hμ : IntegrableOn μ (Set.Icc 0 T) volume)
    (hf_meas : ∀ u : C(Set.Icc 0 T, X),
      AEStronglyMeasurable
        (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩))
        (volume.restrict (Set.Icc 0 T)))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂ : X, ‖f s x₁ - f s x₂‖ ≤ μ s * ‖x₁ - x₂‖)
    (hf_zero : IntegrableOn (fun s ↦ f s 0) (Set.Icc 0 T) volume) (x : X) :
    ∃ u : ℝ → X, IsSemilinearMildSolution S f T x u ∧
      ∀ v : ℝ → X, IsSemilinearMildSolution S f T x v → Set.EqOn v u (Set.Icc 0 T) := by
  have hμpos : IntegrableOn (fun s ↦ max (μ s) 0) (Set.Icc 0 T) volume :=
    hμ.sup (integrableOn_const (hs := measure_Icc_lt_top.ne))
  obtain ⟨K, _, _, hA, Φ, hΦ_eq, hContr⟩ :=
    picard_contractingWith hT S hμpos hf_meas hf_lip hf_zero x
  let W := bieleckiEquiv (X := X) hT K _ hA
  have : Nonempty C(Set.Icc 0 T, X) := ⟨ContinuousMap.const (Set.Icc 0 T) x⟩
  let vStar := ContractingWith.fixedPoint (W ∘ Φ ∘ W.symm) hContr
  let uStarMap : C(Set.Icc 0 T, X) := W.symm vStar
  have huStar_fix : Φ uStarMap = uStarMap := by
    have hfix : (W ∘ Φ ∘ W.symm) vStar = vStar := hContr.fixedPoint_isFixedPt
    change W (Φ uStarMap) = vStar at hfix
    have h := congrArg W.symm hfix
    simpa [uStarMap] using h
  let uStar : ℝ → X := fun t ↦ uStarMap ⟨Set.projIcc 0 T hT t, (Set.projIcc 0 T hT t).property⟩
  have huStar_proj : (fun s ↦ f s (uStar s)) =
      fun s ↦ f s (uStarMap ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩) := rfl
  have huStar_int : IntegrableOn (fun s ↦ f s (uStar s)) (Set.Icc 0 T) volume := by
    have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty (Set.Icc 0 T) := ⟨⟨0, left_mem_Icc.mpr hT⟩⟩
    rw [huStar_proj]
    refine ((hμpos.mul_const ‖uStarMap‖).add hf_zero.norm).mono' (hf_meas uStarMap) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    let us := uStarMap ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩
    calc ‖f s us‖
        = ‖(f s us - f s 0) + f s 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f s us - f s 0‖ + ‖f s 0‖ := norm_add_le _ _
      _ ≤ μ s * ‖us - 0‖ + ‖f s 0‖ := add_le_add (hf_lip s hs us 0) le_rfl
      _ ≤ max (μ s) 0 * ‖uStarMap‖ + ‖f s 0‖ := by
          rw [sub_zero]
          refine add_le_add (mul_le_mul (le_max_left (μ s) 0)
            (uStarMap.norm_coe_le_norm _) (norm_nonneg _) (le_max_right _ _)) le_rfl
  have huStar_cont : ContinuousOn uStar (Set.Icc 0 T) :=
    (uStarMap.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc) _)).continuousOn
  refine ⟨uStar, ?_, fun v hv t ht ↦ ?_⟩
  · rw [isSemilinearMildSolution_iff]
    refine ⟨inferInstance, huStar_cont, fun t ht ↦ ⟨?_, ?_⟩⟩
    · exact integrableOn_Ioc_duhamel_of_integrableOn S huStar_int ht
    · have hproj : (⟨Set.projIcc 0 T hT t, (Set.projIcc 0 T hT t).property⟩ : Set.Icc 0 T) =
          ⟨t, ht⟩ := Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem hT ht))
      have hval : uStar t = Φ uStarMap ⟨t, ht⟩ := by
        change uStarMap ⟨Set.projIcc 0 T hT t, (Set.projIcc 0 T hT t).property⟩ = _
        rw [hproj, huStar_fix]
      rw [hval, hΦ_eq]
  · let vMap : C(Set.Icc 0 T, X) :=
      ⟨fun t ↦ v t.1, continuousOn_iff_continuous_domRestrict.mp hv.continuousOn⟩
    have hv_fix : Φ vMap = vMap := by
      ext ⟨s, hs⟩
      rw [hΦ_eq]
      change S.duhamelFlow
        (fun r ↦ f r (vMap ⟨Set.projIcc 0 T hT r, (Set.projIcc 0 T hT r).property⟩)) x s = v s
      rw [hv.eq_duhamel hs, S.duhamel_apply, S.duhamel_apply]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
      have hr_mem : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans hs.2⟩
      have hrp : (⟨Set.projIcc 0 T hT r, (Set.projIcc 0 T hT r).property⟩ : Set.Icc 0 T) =
          ⟨r, hr_mem⟩ := Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem hT hr_mem))
      rw [hrp]
      rfl
    have hw_fix : Function.IsFixedPt (W ∘ Φ ∘ W.symm) (W vMap) := by
      change W (Φ (W.symm (W vMap))) = W vMap
      rw [W.symm_apply_apply, hv_fix]
    have hw_eq : W vMap = vStar := hContr.fixedPoint_unique hw_fix
    have hv_eq : vMap = uStarMap := by
      have h := congrArg W.symm hw_eq
      simpa [uStarMap] using h
    have hproj : (⟨Set.projIcc 0 T hT t, (Set.projIcc 0 T hT t).property⟩ : Set.Icc 0 T) =
        ⟨t, ht⟩ := Subtype.ext (congrArg Subtype.val (Set.projIcc_of_mem hT ht))
    have h1 := congrArg (fun m : C(Set.Icc 0 T, X) ↦ m ⟨t, ht⟩) hv_eq
    change v t = uStarMap ⟨t, ht⟩ at h1
    change v t = uStarMap ⟨Set.projIcc 0 T hT t, (Set.projIcc 0 T hT t).property⟩
    rw [hproj]
    exact h1

/-- **Li–Yong `L¹`-Lipschitz mild well-posedness** (`Li–Yong`, Chapter 2, Proposition 5.3):
if `‖f s x₁ - f s x₂‖ ≤ μ s * ‖x₁ - x₂‖` and `‖f s 0‖ ≤ μ s` for all `s ∈ [0, T]` with
`μ ∈ L¹([0, T])`, and `s ↦ f s (u s)` is strongly measurable on `[0, T]` for every continuous
`u ∈ C([0, T], X)`, then for every `x : X` there exists a mild solution on `[0, T]` that is unique
on `[0, T]`. -/
theorem existsUnique_semilinearMildSolution_liYong
    (S : StronglyContinuousSemigroup X) {f : ℝ → X → X} {T : ℝ} (hT : 0 ≤ T)
    {μ : ℝ → ℝ} (hμ : IntegrableOn μ (Set.Icc 0 T) volume)
    (hf_meas : ∀ u : C(Set.Icc 0 T, X),
      AEStronglyMeasurable
        (fun s ↦ f s (u ⟨Set.projIcc 0 T hT s, (Set.projIcc 0 T hT s).property⟩))
        (volume.restrict (Set.Icc 0 T)))
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x₁ x₂ : X, ‖f s x₁ - f s x₂‖ ≤ μ s * ‖x₁ - x₂‖)
    (hf_zero_bound : ∀ s ∈ Set.Icc 0 T, ‖f s 0‖ ≤ μ s) (x : X) :
    ∃ u : ℝ → X, IsSemilinearMildSolution S f T x u ∧
      ∀ v : ℝ → X, IsSemilinearMildSolution S f T x v → Set.EqOn v u (Set.Icc 0 T) := by
  have hf_zero : IntegrableOn (fun s ↦ f s 0) (Set.Icc 0 T) volume := by
    refine hμ.norm.mono' (hf_meas (ContinuousMap.const (Set.Icc 0 T) 0)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (hf_zero_bound s hs).trans (le_abs_self _)
  exact existsUnique_semilinearMildSolution_of_integrableOn_lipschitz
    S hT hμ hf_meas hf_lip hf_zero x

/-- **Globally Lipschitz autonomous mild well-posedness**: if `g : X → X` is globally Lipschitz
(`∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ L * ‖x₁ - x₂‖`) on a real Banach space `X`, then for any strongly
continuous semigroup `S`, `T ≥ 0`, and `x : X`, the autonomous Cauchy problem
`u'(t) = A u(t) + g(u(t))`, `u(0) = x` admits a mild solution on `[0, T]` that is unique on
`[0, T]`. -/
theorem existsUnique_semilinearMildSolution_of_lipschitz
    (S : StronglyContinuousSemigroup X) {g : X → X} {L : ℝ}
    (hg_lip : ∀ x₁ x₂ : X, ‖g x₁ - g x₂‖ ≤ L * ‖x₁ - x₂‖)
    {T : ℝ} (hT : 0 ≤ T) (x : X) :
    ∃ u : ℝ → X, IsSemilinearMildSolution S (fun _ y ↦ g y) T x u ∧
      ∀ v : ℝ → X, IsSemilinearMildSolution S (fun _ y ↦ g y) T x v →
        Set.EqOn v u (Set.Icc 0 T) := by
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
    refine ⟨ε / (max L 1),
      div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)), fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    have hmax : L ≤ max L 1 := le_max_left _ _
    have hpos : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    calc ‖g z - g y‖ ≤ L * ‖z - y‖ := hg_lip z y
      _ ≤ max L 1 * ‖z - y‖ := mul_le_mul_of_nonneg_right hmax (norm_nonneg _)
      _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hz hpos
      _ = ε := mul_div_cancel₀ ε hpos.ne'
  refine existsUnique_semilinearMildSolution_of_integrableOn_lipschitz S hT
    (μ := fun _ ↦ L) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun u ↦ (hg_cont.comp (u.continuous.comp
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_projIcc)
        _))).aestronglyMeasurable)
    (fun _ _ x₁ x₂ ↦ hg_lip x₁ x₂)
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) x

end WellPosedness

section Witnesses

/-- **Exponential relaxation witness**: on `X = ℝ` with the identity semigroup (`A = 0`) and
`g(y) = -y`, `t ↦ x * Real.exp (-t)` is the unique mild solution of `u' = -u`, `u(0) = x` on
`[0, T]` for every `T ≥ 0` and `x : ℝ`. -/
theorem semilinearMildSolution_witness_exp_decay (x : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let S := StronglyContinuousSemigroup.id ℝ
    let u : ℝ → ℝ := fun t ↦ x * Real.exp (-t)
    IsSemilinearMildSolution S (fun _ y ↦ -y) T x u ∧
      ∀ v : ℝ → ℝ, IsSemilinearMildSolution S (fun _ y ↦ -y) T x v →
        Set.EqOn v u (Set.Icc 0 T) := by
  intro S u
  have hid : ∀ r : ℝ, S.realOperator r = ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def]
    simp [S]
  have hsol : IsSemilinearMildSolution S (fun _ y ↦ -y) T x u := by
    refine isSemilinearMildSolution_of_continuousOn
      ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn)
      ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).neg.continuousOn)
      fun t ht ↦ ?_
    rw [S.duhamel_apply, hid t, ContinuousLinearMap.id_apply]
    have hcongr : ∫ s in Set.Ioc 0 t, S.realOperator (t - s) (-u s) =
        ∫ s in (0 : ℝ)..t, (-x) * Real.exp (-s) := by
      rw [← intervalIntegral.integral_of_le ht.1]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [hid, ContinuousLinearMap.id_apply]
      dsimp only [u]
      ring
    rw [hcongr]
    have hftc : ∫ s in (0 : ℝ)..t, (-x) * Real.exp (-s) = x * Real.exp (-t) - x := by
      have hint : IntervalIntegrable (fun s ↦ (-x) * Real.exp (-s)) volume 0 t :=
        (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable 0 t
      have hderiv : ∀ s ∈ Set.uIcc 0 t,
          HasDerivAt (fun r ↦ x * Real.exp (-r)) ((-x) * Real.exp (-s)) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (Real.exp (-s) * (-1)) s :=
          (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
        simpa [mul_neg, neg_mul] using h1.const_mul x
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [hftc]
    dsimp only [u]
    ring
  obtain ⟨u₀, hu₀, huniq⟩ := existsUnique_semilinearMildSolution_of_lipschitz S (g := fun y ↦ -y)
    (L := 1) (fun x₁ x₂ ↦ by
      simp only [Real.norm_eq_abs, one_mul]
      rw [← neg_add', abs_neg, sub_eq_add_neg]) hT x
  refine ⟨hsol, fun v hv t ht ↦ ?_⟩
  exact (huniq v hv ht).trans (huniq u hsol ht).symm

/-- **Peano non-uniqueness counterexample**: on `X = ℝ` with the identity semigroup (`A = 0`),
for the non-Lipschitz continuous nonlinearity `g(y) = 2 * Real.sqrt (max y 0)`, `x = 0`, and
`T = 1`, both `u₁ ≡ 0` and `u₂(t) = t ^ 2` are mild solutions on `[0, 1]` with `u₂ 1 ≠ u₁ 1`,
demonstrating that the Lipschitz hypothesis cannot be omitted for uniqueness. -/
theorem semilinearMildSolution_counterexample_peano :
    let S := StronglyContinuousSemigroup.id ℝ
    let g : ℝ → ℝ := fun y ↦ 2 * Real.sqrt (max y 0)
    let u₁ : ℝ → ℝ := fun _ ↦ 0
    let u₂ : ℝ → ℝ := fun t ↦ t ^ 2
    IsSemilinearMildSolution S (fun _ y ↦ g y) 1 0 u₁ ∧
      IsSemilinearMildSolution S (fun _ y ↦ g y) 1 0 u₂ ∧
      u₂ 1 ≠ u₁ 1 := by
  intro S g u₁ u₂
  have hid : ∀ r : ℝ, S.realOperator r = ContinuousLinearMap.id ℝ ℝ := fun r ↦ by
    rw [StronglyContinuousSemigroup.realOperator_def]
    simp [S]
  have h1 : IsSemilinearMildSolution S (fun _ y ↦ g y) 1 0 u₁ := by
    refine isSemilinearMildSolution_of_continuousOn continuousOn_const
      (continuousOn_const (c := g 0)) fun t _ ↦ ?_
    rw [S.duhamel_apply, hid t, ContinuousLinearMap.id_apply, zero_add]
    have hzero : Set.EqOn (fun s ↦ S.realOperator (t - s) (g (u₁ s))) (fun _ ↦ (0 : ℝ))
        (Set.Ioc 0 t) := fun s _ ↦ by
      dsimp only
      rw [hid, ContinuousLinearMap.id_apply]
      simp [g, u₁]
    rw [setIntegral_congr_fun measurableSet_Ioc hzero]
    simp [u₁]
  have h2 : IsSemilinearMildSolution S (fun _ y ↦ g y) 1 0 u₂ := by
    refine isSemilinearMildSolution_of_continuousOn (continuous_id.pow 2).continuousOn
      ((continuous_const.mul (Real.continuous_sqrt.comp
        ((continuous_id.pow 2).max continuous_const))).continuousOn) fun t ht ↦ ?_
    rw [S.duhamel_apply, hid t, ContinuousLinearMap.id_apply, zero_add,
      ← intervalIntegral.integral_of_le ht.1]
    have hcongr : ∫ s in (0 : ℝ)..t, S.realOperator (t - s) (g (u₂ s)) =
        ∫ s in (0 : ℝ)..t, 2 * s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs
      rw [hid, ContinuousLinearMap.id_apply]
      dsimp only [g, u₂]
      rw [max_eq_left (sq_nonneg s), Real.sqrt_sq hs.1]
    rw [hcongr]
    have hderiv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := fun s _ ↦ by
      convert (hasDerivAt_id s).smul (hasDerivAt_id s) using 1
      · funext r; simp [sq]
      · simp [two_mul]
    have hint : IntervalIntegrable (fun s : ℝ ↦ 2 * s) volume 0 t :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simpa [u₂] using hftc.symm
  exact ⟨h1, h2, by norm_num [u₁, u₂]⟩

end Witnesses

end SemilinearEvolution

end
