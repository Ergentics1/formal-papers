/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CenterTrace
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberFactorProof
public import PaperLib.Analysis.OperatorAlgebraClassification.StandardGNS

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Membership of `globalCentralOp` and Central Projections as Cantor Projections

This module proves that `globalCentralOp` belongs to `N` via weak operator closure
(`globalCentralOp_mem_N`), and that every central star projection in `N` is of the form
`cantorProj sk hF` for a measurable set `F ⊆ CantorSpace` (`central_proj_eq_cantorProj`),
using `fiberDensity_centralProj`.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FiberFactorMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

private lemma skSpanVec_actIdx (sk : CountableSkeleton H N) (a : ℕ) (f : ℕ →₀ ℂ) :
    sk.a₀ a (skSpanVec sk f) = skSpanVec sk (f.mapDomain (sk.actIdx a)) := by
  rw [skSpanVec_def]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  symm
  rw [Finsupp.sum_mapDomain_index (fun x ↦ zero_smul ℂ (sk.v₀ x))
    (fun x c₁ c₂ ↦ add_smul c₁ c₂ (sk.v₀ x))]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  simp_rw [map_smul, ← sk.hactIdx a]

private lemma tendsto_finset_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {a : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cond5a_complex {sk : CountableSkeleton H N} {x : CantorSpace} {a : ℕ}
    (h5a : ∀ f : ℕ →₀ ℚ × ℚ,
      (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
        4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re)
    (f : ℕ →₀ ℂ) :
    (gramForm (fiberKernel sk x) (f.mapDomain (sk.actIdx a))
      (f.mapDomain (sk.actIdx a))).re ≤
      4 * (gramForm (fiberKernel sk x) f f).re := by
  have htL := Complex.continuous_re.continuousAt.tendsto.comp
    (gramForm_mapDomain_approxRatFinsupp_tendsto (fiberKernel sk x) (sk.actIdx a) f)
  have htR := (tendsto_const_nhds (x := (4 : ℝ))).mul
    (Complex.continuous_re.continuousAt.tendsto.comp
      (gramForm_approxRatFinsupp_tendsto (fiberKernel sk x) f f))
  exact le_of_tendsto_of_tendsto htL htR
    (Eventually.of_forall fun k ↦ h5a (approxRatFinsupp f k))

private def cond5Set (sk : CountableSkeleton H N) (E : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (M r a : ℕ) : Set CantorSpace :=
  E ∩ {x : CantorSpace |
    (∀ f : ℕ →₀ ℚ × ℚ,
      (gramForm (fiberKernel sk x)
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))
        ((ratToComplexFinsupp f).mapDomain (sk.actIdx a))).re ≤
        4 * (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re) ∧
    (∀ m < M,
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
        2 * (σ x (sk.actIdx a m) m).re + (σ x m m).re < (r + 1 : ℝ)⁻¹)}

private lemma countable_finsupp_rat : Countable (ℕ →₀ ℚ × ℚ) := by
  refine Function.Injective.countable
    (f := fun f : ℕ →₀ ℚ × ℚ ↦ (f.support.sort (· ≤ ·)).map fun n ↦ (n, f n)) ?_
  intro f g hfg
  dsimp only at hfg
  have hmem : ∀ n : ℕ,
      (n ∈ f.support → f n = g n) ∧ (n ∈ g.support → g n = f n) := fun n ↦ by
    refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
    · have h1 : (n, f n) ∈ (f.support.sort (· ≤ ·)).map fun k ↦ (k, f k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
    · have h1 : (n, g n) ∈ (g.support.sort (· ≤ ·)).map fun k ↦ (k, g k) :=
        List.mem_map.mpr ⟨n, (Finset.mem_sort (· ≤ ·)).mpr hn, rfl⟩
      rw [← hfg] at h1
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h1
      obtain ⟨rfl, hval⟩ := Prod.mk.inj hk
      exact hval.symm
  ext n
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.fst ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.fst ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]
  · by_cases hnf : n ∈ f.support
    · exact congrArg Prod.snd ((hmem n).1 hnf)
    · by_cases hng : n ∈ g.support
      · exact congrArg Prod.snd ((hmem n).2 hng).symm
      · simp [Finsupp.notMem_support_iff.mp hnf, Finsupp.notMem_support_iff.mp hng]

private lemma measurableSet_cond5Set (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (M r a : ℕ) : MeasurableSet (cond5Set sk E σ M r a) := by
  have hm_c : ∀ m n : ℕ, Measurable (fun x : CantorSpace ↦ σ x m n) := fun m n ↦
    (measurable_pi_apply n).comp ((measurable_pi_apply m).comp hσ)
  have hm_k : ∀ m n : ℕ, Measurable (fun x : CantorSpace ↦ fiberKernel sk x m n) :=
    measurable_fiberKernel sk
  have hm_gf : ∀ f g : ℕ →₀ ℂ,
      Measurable (fun x : CantorSpace ↦ gramForm (fiberKernel sk x) f g) := fun f g ↦
    measurable_gramForm_of_measurable (fun x ↦ fiberKernel sk x) hm_k f g
  refine hE.inter ?_
  rw [Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    refine @MeasurableSet.iInter _ (ℕ →₀ ℚ × ℚ) _ countable_finsupp_rat _ fun f ↦
      measurableSet_le ?_ ?_
    · exact Complex.continuous_re.measurable.comp (hm_gf _ _)
    · exact measurable_const.mul (Complex.continuous_re.measurable.comp (hm_gf _ _))
  · simp_rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ?_ measurable_const
    refine ((Complex.continuous_re.measurable.comp (hm_k _ _)).sub
      (measurable_const.mul (Complex.continuous_re.measurable.comp (hm_c _ _)))).add
      (Complex.continuous_re.measurable.comp (hm_c _ _))

private def disj5Set (sk : CountableSkeleton H N) (E : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (M r a : ℕ) : Set CantorSpace :=
  cond5Set sk E σ M r a \ ⋃ j ∈ Finset.range a, cond5Set sk E σ M r j

private lemma measurableSet_disj5Set (sk : CountableSkeleton H N) {E : Set CantorSpace}
    (hE : MeasurableSet E) {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (M r a : ℕ) : MeasurableSet (disj5Set sk E σ M r a) :=
  (measurableSet_cond5Set sk hE hσ M r a).diff
    (MeasurableSet.biUnion (Finset.range a).countable_toSet fun j _ ↦
      measurableSet_cond5Set sk hE hσ M r j)

private lemma disj5Set_pairwiseDisjoint (sk : CountableSkeleton H N) (E : Set CantorSpace)
    (σ : CantorSpace → ℕ → ℕ → ℂ) (M r : ℕ) :
    Pairwise fun a b ↦ Disjoint (disj5Set sk E σ M r a) (disj5Set sk E σ M r b) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro x hxa hxb
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · exact hxb.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxa.1)
  · exact hxa.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hxb.1)

private lemma disj5Set_iUnion (sk : CountableSkeleton H N) {E : Set CantorSpace}
    {σ : CantorSpace → ℕ → ℕ → ℂ}
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) (M r : ℕ) :
    ⋃ a : ℕ, disj5Set sk E σ M r a = E := by
  classical
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨a, hxa⟩; exact hxa.1.1
  · intro hxE
    have hex : ∃ a : ℕ, x ∈ cond5Set sk E σ M r a := by
      obtain ⟨a, ha1, ha2⟩ := (hσ_mem x hxE).2.2.2.2.1 M r
      exact ⟨a, hxE, ha1, ha2⟩
    let a := Nat.find hex
    refine ⟨a, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    intro j hj hxj
    exact Nat.find_min hex hj hxj

private lemma cantorProj_inner_eq_zero_of_disjoint (sk : CountableSkeleton H N)
    {A B : Set CantorSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (u v : H) :
    ⟪cantorProj sk hA u, cantorProj sk hB v⟫_ℂ = 0 := by
  have hmul : ⟪cantorProj sk hA u, cantorProj sk hB v⟫_ℂ =
      ⟪cantorProj sk (hB.inter hA) u, v⟫_ℂ := by
    calc ⟪cantorProj sk hA u, cantorProj sk hB v⟫_ℂ
        = ⟪ContinuousLinearMap.adjoint (cantorProj sk hB) (cantorProj sk hA u), v⟫_ℂ := by
          rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪(star (cantorProj sk hB) * cantorProj sk hA) u, v⟫_ℂ := rfl
      _ = ⟪cantorProj sk (hB.inter hA) u, v⟫_ℂ := by
          rw [cantorProj_star sk hB, cantorProj_mul sk hB hA]
  rw [hmul, inner_cantorProj_eq sk (hB.inter hA)]
  have hempty : B ∩ A = ∅ := hAB.symm.inter_eq
  rw [hempty, Measure.restrict_empty, integral_zero_measure]

private lemma norm_sum_cantorProj_a0_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (M r K : ℕ) :
    ‖∑ a ∈ Finset.range K,
        cantorProj sk (measurableSet_disj5Set sk hE hσ M r a) * sk.a₀ a‖ ≤ 2 := by
  let D := fun a ↦ disj5Set sk E σ M r a
  let hD := fun a ↦ measurableSet_disj5Set sk hE hσ M r a
  let T := ∑ a ∈ Finset.range K, cantorProj sk (hD a) * sk.a₀ a
  refine ContinuousLinearMap.opNorm_le_bound T (by norm_num) fun w ↦ ?_
  have hcont : Continuous fun v : H ↦ ‖T v‖ - 2 * ‖v‖ :=
    (T.continuous.norm).sub (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : H, ‖T v‖ - 2 * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    let f := skSpanWitness sk u
    have hu_eq : (u : H) = skSpanVec sk f := (skSpanVec_witness sk u).symm
    change ‖T (u : H)‖ - 2 * ‖(u : H)‖ ≤ 0
    rw [hu_eq]
    have hsq : ‖T (skSpanVec sk f)‖ ^ 2 ≤ (2 * ‖skSpanVec sk f‖) ^ 2 := by
      have hnorm_sum : ‖T (skSpanVec sk f)‖ ^ 2 =
          ∑ a ∈ Finset.range K,
            ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 := by
        have hc : ((‖T (skSpanVec sk f)‖ ^ 2 : ℝ) : ℂ) =
            ⟪T (skSpanVec sk f), T (skSpanVec sk f)⟫_ℂ := by
          simp
        have hc2 : ⟪T (skSpanVec sk f), T (skSpanVec sk f)⟫_ℂ =
            ∑ a ∈ Finset.range K,
              ((‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 : ℝ) : ℂ) := by
          have happ : T (skSpanVec sk f) =
              ∑ a ∈ Finset.range K, cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f)) := by
            dsimp only [T]
            rw [FunLike.coe_sum, Finset.sum_apply]
            rfl
          rw [happ, sum_inner]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [inner_sum, Finset.sum_eq_single a]
          · simp
          · intro b _ hba
            exact cantorProj_inner_eq_zero_of_disjoint sk (hD a) (hD b)
              (disj5Set_pairwiseDisjoint sk E σ M r hba.symm) _ _
          · intro ha'; exact absurd ha ha'
        exact Complex.ofReal_inj.mp (hc.trans (hc2.trans (by push_cast; rfl)))
      rw [hnorm_sum]
      have hterm : ∀ a ∈ Finset.range K,
          ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 ≤
            ∫ x in D a, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := fun a _ ↦ by
        rw [norm_sq_cantorProj sk (hD a), skSpanVec_actIdx]
        have hae := cantorRealDensity_skSpanVec sk (f.mapDomain (sk.actIdx a))
        have hint1 : IntegrableOn
            (fun x ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
              (skSpanVec sk (f.mapDomain (sk.actIdx a))) x) (D a) (skMeasure sk) := by
          rw [skMeasure_def]
          have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
            isFiniteMeasure_skMeasure sk
          exact (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm _
            (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm _)).integrableOn
        have hint2 : IntegrableOn
            (fun x ↦ 4 * (gramForm (fiberKernel sk x) f f).re) (D a) (skMeasure sk) :=
          ((integrable_gramForm_fiberKernel sk f f).re.const_mul 4).integrableOn
        have hle_ae : ∀ᵐ x ∂(skMeasure sk).restrict (D a),
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk)
              (skSpanVec sk (f.mapDomain (sk.actIdx a))) x ≤
              4 * (gramForm (fiberKernel sk x) f f).re := by
          rw [ae_restrict_iff' (hD a)]
          filter_upwards [hae] with x hx_eq hxD
          have hre := congrArg Complex.re hx_eq
          simp only [Complex.ofReal_re] at hre
          rw [hre]
          exact cond5a_complex hxD.1.2.1 f
        exact integral_mono_ae hint1 hint2 hle_ae
      have hsum_le : ∑ a ∈ Finset.range K,
            ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2 ≤
          ∑ a ∈ Finset.range K,
            ∫ x in D a, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk :=
        Finset.sum_le_sum hterm
      have hbi : ∑ a ∈ Finset.range K,
            ∫ x in D a, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk =
          ∫ x in ⋃ a ∈ Finset.range K, D a,
            4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := by
        symm
        exact integral_biUnion_finset (Finset.range K) (fun i _ ↦ hD i)
          (fun i _ j _ hij ↦ disj5Set_pairwiseDisjoint sk E σ M r hij)
          (fun i _ ↦ ((integrable_gramForm_fiberKernel sk f f).re.const_mul 4).integrableOn)
      calc ∑ a ∈ Finset.range K,
              ‖cantorProj sk (hD a) (sk.a₀ a (skSpanVec sk f))‖ ^ 2
          ≤ ∫ x in ⋃ a ∈ Finset.range K, D a,
              4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := hsum_le.trans_eq hbi
        _ ≤ ∫ x, 4 * (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk := by
            refine setIntegral_le_integral
              ((integrable_gramForm_fiberKernel sk f f).re.const_mul 4) ?_
            filter_upwards [ae_goodFiber sk] with x hgood
            exact mul_nonneg (by norm_num) (hgood.psd f)
        _ = 4 * ∫ x, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk :=
            integral_const_mul _ _
        _ = 4 * ‖skSpanVec sk f‖ ^ 2 := by rw [integral_gramForm_fiberKernel_eq sk f]
        _ = (2 * ‖skSpanVec sk f‖) ^ 2 := by ring
    exact sub_nonpos.mpr (le_of_sq_le_sq hsq (by positivity))
  exact sub_nonpos.mp (hle0 w)

private lemma cond5b_fiber_dist_sq {sk : CountableSkeleton H N} {x : CantorSpace}
    (hgood : GoodFiber sk x) {c : ℕ → ℕ → ℂ} (hc : IsFiberCentralMatrix sk x c)
    (a m : ℕ) :
    ‖fiberOp sk x hgood a (fiberSpanVec sk x (Finsupp.single m 1)) -
        fiberCentralOp hgood hc (fiberSpanVec sk x (Finsupp.single m 1))‖ ^ 2 =
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re -
        2 * (c (sk.actIdx a m) m).re + (c m m).re := by
  let Q := fiberCentralOp hgood hc
  let vm := fiberSpanVec sk x (Finsupp.single m 1)
  have hQ_sa : star Q = Q := fiberCentralOp_star hgood hc
  have hQ_idem : Q * Q = Q := fiberCentralOp_mul hgood hc
  have h1 : ‖fiberOp sk x hgood a vm - Q vm‖ ^ 2 =
      (⟪fiberOp sk x hgood a vm - Q vm, fiberOp sk x hgood a vm - Q vm⟫_ℂ).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  rw [h1, inner_sub_left, inner_sub_right, inner_sub_right]
  have h11 : (⟪fiberOp sk x hgood a vm, fiberOp sk x hgood a vm⟫_ℂ).re =
      (fiberKernel sk x (sk.actIdx a m) (sk.actIdx a m)).re := by
    dsimp only [vm]
    rw [fiberOp_apply_single hgood a m, inner_fiberSpanVec_eq_kernel hgood]
  have h22 : (⟪Q vm, Q vm⟫_ℂ).re = (c m m).re := by
    have hqq : ⟪Q vm, Q vm⟫_ℂ = c m m := by
      calc ⟪Q vm, Q vm⟫_ℂ = ⟪vm, (star Q * Q) vm⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint]
            rfl
        _ = ⟪vm, Q vm⟫_ℂ := by rw [hQ_sa, hQ_idem]
        _ = ⟪Q vm, vm⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
        _ = c m m := inner_fiberCentralOp_single hgood hc m m
    rw [hqq]
  have h12 : (⟪fiberOp sk x hgood a vm, Q vm⟫_ℂ).re = (c (sk.actIdx a m) m).re := by
    have heq : ⟪fiberOp sk x hgood a vm, Q vm⟫_ℂ = c (sk.actIdx a m) m := by
      dsimp only [vm]
      rw [fiberOp_apply_single hgood a m, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
      exact inner_fiberCentralOp_single hgood hc (sk.actIdx a m) m
    rw [heq]
  have h21 : (⟪Q vm, fiberOp sk x hgood a vm⟫_ℂ).re = (c (sk.actIdx a m) m).re := by
    rw [← inner_conj_symm]
    have heq : ⟪fiberOp sk x hgood a vm, Q vm⟫_ℂ = c (sk.actIdx a m) m := by
      dsimp only [vm]
      rw [fiberOp_apply_single hgood a m, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hQ_sa]
      exact inner_fiberCentralOp_single hgood hc (sk.actIdx a m) m
    rw [heq, Complex.conj_re]
  simp only [Complex.sub_re, h11, h12, h21, h22]
  ring

lemma globalCentralOp_mem_N (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {σ : CantorSpace → ℕ → ℕ → ℂ} (hσ : Measurable σ)
    (hσ_mem : ∀ x ∈ E, IsFiberCentralMatrix sk x (σ x)) :
    globalCentralOp sk hE hσ hσ_mem ∈ N := by
  let P := globalCentralOp sk hE hσ hσ_mem
  let μU : ℝ := (skMeasure sk Set.univ).toReal
  let approx : ∀ k : ℕ, ∃ T : H →L[ℂ] H, T ∈ N ∧ ‖T‖ ≤ 2 ∧
      ∀ m < k, ∀ n < k,
        ‖⟪T (sk.v₀ m), sk.v₀ n⟫_ℂ - ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ‖ ≤
          2 * (k + 1 : ℝ)⁻¹ := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨0, N.zero_mem, by norm_num, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
    · let Ck : ℝ :=
          (Finset.range k).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
            (fun n ↦ ‖sk.v₀ n‖) + 1
      have hCk_pos : 0 < Ck := by
        have h0 : 0 ≤ (Finset.range k).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
            (fun n ↦ ‖sk.v₀ n‖) :=
          le_trans (norm_nonneg _) (Finset.le_sup' (fun n ↦ ‖sk.v₀ n‖)
            (Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)))
        dsimp only [Ck]; linarith
      obtain ⟨r, hr⟩ := exists_nat_gt (((μU + Ck ^ 2 + 1) * (k + 1 : ℝ)) ^ 2)
      let D := fun a ↦ disj5Set sk E σ k r a
      let hD := fun a ↦ measurableSet_disj5Set sk hE hσ k r a
      have hD_iUnion : ⋃ a : ℕ, D a = E := disj5Set_iUnion sk hσ_mem k r
      have hD_range_iUnion : ⋃ K : ℕ, ⋃ a ∈ Finset.range K, D a = E := by
        rw [← hD_iUnion]
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨_, a, _, hx⟩; exact ⟨a, hx⟩
        · rintro ⟨a, hx⟩; exact ⟨a + 1, a, Nat.lt_succ_self a, hx⟩
      have hD_disj : Pairwise fun a b ↦ Disjoint (D a) (D b) :=
        disj5Set_pairwiseDisjoint sk E σ k r
      have h_tail : ∀ m < k, ∀ n < k, ∃ K : ℕ,
          ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk <
            (k + 1 : ℝ)⁻¹ := fun m _ n _ ↦ by
        have hint0 : IntegrableOn (fun x ↦ σ x m n) E (skMeasure sk) := by
          have h := integrableOn_gramForm_sigma sk hE hσ hσ_mem
            (Finsupp.single m 1) (Finsupp.single n 1)
          simpa [gramForm_single] using h
        have hint : IntegrableOn (fun x ↦ ‖σ x m n‖) E (skMeasure sk) := hint0.norm
        have htend : Tendsto (fun K : ℕ ↦
            ∫ x in ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk)
            atTop (𝓝 (∫ x in E, ‖σ x m n‖ ∂skMeasure sk)) := by
          have hm : ∀ K : ℕ, MeasurableSet (⋃ a ∈ Finset.range K, D a) := fun K ↦
            MeasurableSet.biUnion (Finset.range K).countable_toSet fun a _ ↦ hD a
          have hmono : Monotone (fun K : ℕ ↦ ⋃ a ∈ Finset.range K, D a) :=
            fun K₁ K₂ hle ↦ Set.biUnion_subset_biUnion_left (Finset.range_mono hle)
          have hintU : IntegrableOn (fun x ↦ ‖σ x m n‖)
              (⋃ K : ℕ, ⋃ a ∈ Finset.range K, D a) (skMeasure sk) := by
            rw [hD_range_iUnion]; exact hint
          have ht := tendsto_setIntegral_of_monotone hm hmono hintU
          simpa only [hD_range_iUnion] using ht
        have htend_diff : Tendsto (fun K : ℕ ↦
            ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk)
            atTop (𝓝 0) := by
          have heq : ∀ K : ℕ,
              ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk =
                (∫ x in E, ‖σ x m n‖ ∂skMeasure sk) -
                  (∫ x in ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk) := by
            intro K
            have hsub : ⋃ a ∈ Finset.range K, D a ⊆ E := by
              rw [← hD_iUnion]
              exact Set.iUnion₂_subset fun a _ ↦ Set.subset_iUnion D a
            have hU_meas : MeasurableSet (⋃ a ∈ Finset.range K, D a) :=
              MeasurableSet.biUnion (Finset.range K).countable_toSet fun a _ ↦ hD a
            have hunion :
                (∫ x in E, ‖σ x m n‖ ∂skMeasure sk) =
                  (∫ x in ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk) +
                    ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk := by
              conv_lhs => rw [← Set.union_sdiff_cancel hsub]
              exact setIntegral_union disjoint_sdiff_self_right (hE.diff hU_meas)
                (hint.mono_set hsub) (hint.mono_set Set.sdiff_subset)
            linarith
          simp_rw [heq]
          simpa [sub_self] using (tendsto_const_nhds (x :=
            ∫ x in E, ‖σ x m n‖ ∂skMeasure sk)).sub htend
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_diff (k + 1 : ℝ)⁻¹ (by positivity)
        have hK0 := hK K le_rfl
        have hnn : 0 ≤
            ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk :=
          setIntegral_nonneg (hE.diff (MeasurableSet.biUnion (Finset.range K).countable_toSet
            fun a _ ↦ hD a)) fun _ _ ↦ norm_nonneg _
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hK0
        exact ⟨K, hK0⟩
      have hK_all : ∃ K : ℕ, ∀ m < k, ∀ n < k,
          ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk <
            (k + 1 : ℝ)⁻¹ := by
        choose Kf hKf using fun p : Fin k × Fin k ↦ h_tail p.1.1 p.1.2 p.2.1 p.2.2
        let K := (Finset.univ : Finset (Fin k × Fin k)).sup Kf
        refine ⟨K, fun m hm n hn ↦ ?_⟩
        have hle : Kf ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ≤ K := Finset.le_sup (Finset.mem_univ _)
        have hsub : E \ ⋃ a ∈ Finset.range K, D a ⊆
            E \ ⋃ a ∈ Finset.range (Kf ⟨⟨m, hm⟩, ⟨n, hn⟩⟩), D a :=
          Set.sdiff_subset_sdiff_right (Set.biUnion_subset_biUnion_left (Finset.range_mono hle))
        have hint0 : IntegrableOn (fun x ↦ σ x m n) E (skMeasure sk) := by
          have h := integrableOn_gramForm_sigma sk hE hσ hσ_mem
            (Finsupp.single m 1) (Finsupp.single n 1)
          simpa [gramForm_single] using h
        have hint : IntegrableOn (fun x ↦ ‖σ x m n‖)
            (E \ ⋃ a ∈ Finset.range (Kf ⟨⟨m, hm⟩, ⟨n, hn⟩⟩), D a)
            (skMeasure sk) := (hint0.mono_set Set.sdiff_subset).norm
        calc ∫ x in E \ ⋃ a ∈ Finset.range K, D a, ‖σ x m n‖ ∂skMeasure sk
            ≤ ∫ x in E \ ⋃ a ∈ Finset.range (Kf ⟨⟨m, hm⟩, ⟨n, hn⟩⟩), D a,
                ‖σ x m n‖ ∂skMeasure sk :=
              setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ norm_nonneg _)
                (Eventually.of_forall hsub)
          _ < (k + 1 : ℝ)⁻¹ := hKf ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      obtain ⟨K, hK⟩ := hK_all
      let T : H →L[ℂ] H := ∑ a ∈ Finset.range K, cantorProj sk (hD a) * sk.a₀ a
      refine ⟨T, Subalgebra.sum_mem _ fun a _ ↦
        Subalgebra.mul_mem _ (cantorProj_mem sk (hD a)) (sk.ha₀_mem a),
        norm_sum_cantorProj_a0_le sk hE hσ k r K, fun m hm n hn ↦ ?_⟩
      have hT_inner : ⟪T (sk.v₀ m), sk.v₀ n⟫_ℂ =
          ∑ a ∈ Finset.range K,
            ∫ x in D a, fiberKernel sk x (sk.actIdx a m) n ∂skMeasure sk := by
        dsimp only [T]
        rw [FunLike.coe_sum, Finset.sum_apply, sum_inner]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        change ⟪cantorProj sk (hD a) (sk.a₀ a (sk.v₀ m)), sk.v₀ n⟫_ℂ = _
        rw [← sk.hactIdx, inner_cantorProj_eq sk (hD a)]
        have hae := fiberDensity_skSpanVec sk
          (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single n 1)
        simp only [skSpanVec_single, gramForm_single] at hae
        exact setIntegral_congr_ae (hD a) (hae.mono fun _ hx _ ↦ hx)
      have hP_inner : ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ =
          (∑ a ∈ Finset.range K, ∫ x in D a, σ x m n ∂skMeasure sk) +
            ∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk := by
        rw [inner_globalCentralOp_v0]
        have hint : IntegrableOn (fun x ↦ σ x m n) E (skMeasure sk) := by
          have h := integrableOn_gramForm_sigma sk hE hσ hσ_mem
            (Finsupp.single m 1) (Finsupp.single n 1)
          simpa [gramForm_single] using h
        have hbi : ∑ a ∈ Finset.range K, ∫ x in D a, σ x m n ∂skMeasure sk =
            ∫ x in ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk := by
          symm
          exact integral_biUnion_finset (Finset.range K) (fun i _ ↦ hD i)
            (fun i _ j _ hij ↦ hD_disj hij)
            (fun i _ ↦ hint.mono_set (by
              rw [← hD_iUnion]; exact Set.subset_iUnion D i))
        have hsub_U : ⋃ a ∈ Finset.range K, D a ⊆ E := by
          rw [← hD_iUnion]; exact Set.iUnion₂_subset fun a _ ↦ Set.subset_iUnion D a
        have hU_meas : MeasurableSet (⋃ a ∈ Finset.range K, D a) :=
          MeasurableSet.biUnion (Finset.range K).countable_toSet fun a _ ↦ hD a
        rw [hbi]
        conv_lhs => rw [← Set.union_sdiff_cancel hsub_U]
        exact setIntegral_union disjoint_sdiff_self_right (hE.diff hU_meas)
          (hint.mono_set hsub_U) (hint.mono_set Set.sdiff_subset)
      have hdiff_eq : ⟪T (sk.v₀ m), sk.v₀ n⟫_ℂ - ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ =
          (∑ a ∈ Finset.range K,
            ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk) -
            ∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk := by
        rw [hT_inner, hP_inner]
        have hsum_sub :
            (∑ a ∈ Finset.range K,
              ∫ x in D a, fiberKernel sk x (sk.actIdx a m) n ∂skMeasure sk) -
              (∑ a ∈ Finset.range K, ∫ x in D a, σ x m n ∂skMeasure sk) =
            ∑ a ∈ Finset.range K,
              ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hsub_D : D a ⊆ E := by rw [← hD_iUnion]; exact Set.subset_iUnion D a
          have hk_int : IntegrableOn (fun x ↦ fiberKernel sk x (sk.actIdx a m) n)
              (D a) (skMeasure sk) := by
            have h := integrable_gramForm_fiberKernel sk
              (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single n 1)
            simpa [gramForm_single] using h.integrableOn
          have hs_int : IntegrableOn (fun x ↦ σ x m n) (D a) (skMeasure sk) := by
            have h := integrableOn_gramForm_sigma sk hE hσ hσ_mem
              (Finsupp.single m 1) (Finsupp.single n 1)
            simpa [gramForm_single] using h.mono_set hsub_D
          exact (integral_sub hk_int hs_int).symm
        calc (∑ a ∈ Finset.range K,
                ∫ x in D a, fiberKernel sk x (sk.actIdx a m) n ∂skMeasure sk) -
              ((∑ a ∈ Finset.range K, ∫ x in D a, σ x m n ∂skMeasure sk) +
                ∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk)
            = ((∑ a ∈ Finset.range K,
                  ∫ x in D a, fiberKernel sk x (sk.actIdx a m) n ∂skMeasure sk) -
                (∑ a ∈ Finset.range K, ∫ x in D a, σ x m n ∂skMeasure sk)) -
                ∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk := by ring
          _ = _ := by rw [hsum_sub]
      have hre_int : Integrable (fun x ↦ (fiberKernel sk x n n).re) (skMeasure sk) := by
        have h := (integrable_gramForm_fiberKernel sk
          (Finsupp.single n 1) (Finsupp.single n 1)).re
        simpa [gramForm_single] using h
      have hdom_int : Integrable (fun x ↦ 1 + (fiberKernel sk x n n).re) (skMeasure sk) := by
        have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
        exact (integrable_const (1 : ℝ)).add hre_int
      have hrt_int :
          Integrable (fun x ↦ Real.sqrt ((fiberKernel sk x n n).re)) (skMeasure sk) := by
        have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
        have hm : Measurable (fun x ↦ Real.sqrt ((fiberKernel sk x n n).re)) :=
          (Complex.continuous_re.measurable.comp (measurable_fiberKernel sk n n)).sqrt
        refine Integrable.mono' ((integrable_const (1 : ℝ)).add hre_int.norm)
          hm.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
        have hsq_le : Real.sqrt ((fiberKernel sk x n n).re) ≤
            1 + Real.sqrt ((fiberKernel sk x n n).re) ^ 2 := by
          nlinarith [sq_nonneg (Real.sqrt ((fiberKernel sk x n n).re) - 1)]
        by_cases hnn : 0 ≤ (fiberKernel sk x n n).re
        · rw [Real.sq_sqrt hnn] at hsq_le
          linarith [le_abs_self ((fiberKernel sk x n n).re)]
        · push Not at hnn
          rw [Real.sqrt_eq_zero_of_nonpos hnn.le]
          linarith [abs_nonneg ((fiberKernel sk x n n).re)]
      have hterm_bd : ∀ a ∈ Finset.range K,
          ‖∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk‖ ≤
            ∫ x in D a, Real.sqrt (r + 1 : ℝ)⁻¹ *
              Real.sqrt ((fiberKernel sk x n n).re) ∂skMeasure sk := by
        intro a _
        have hsub_D : D a ⊆ E := by rw [← hD_iUnion]; exact Set.subset_iUnion D a
        have hk_int : IntegrableOn (fun x ↦ fiberKernel sk x (sk.actIdx a m) n)
            (D a) (skMeasure sk) := by
          have h := integrable_gramForm_fiberKernel sk
            (Finsupp.single (sk.actIdx a m) 1) (Finsupp.single n 1)
          simpa [gramForm_single] using h.integrableOn
        have hs_int : IntegrableOn (fun x ↦ σ x m n) (D a) (skMeasure sk) := by
          have h := integrableOn_gramForm_sigma sk hE hσ hσ_mem
            (Finsupp.single m 1) (Finsupp.single n 1)
          simpa [gramForm_single] using h.mono_set hsub_D
        have hint_diff : IntegrableOn
            (fun x ↦ fiberKernel sk x (sk.actIdx a m) n - σ x m n) (D a) (skMeasure sk) :=
          hk_int.sub hs_int
        have hpt : ∀ᵐ x ∂(skMeasure sk).restrict (D a),
            ‖fiberKernel sk x (sk.actIdx a m) n - σ x m n‖ ≤
              Real.sqrt (r + 1 : ℝ)⁻¹ * Real.sqrt ((fiberKernel sk x n n).re) := by
          rw [ae_restrict_iff' (hD a)]
          filter_upwards [ae_goodFiber sk] with x hgood hxD
          have hxE : x ∈ E := hsub_D hxD
          let Q := fiberCentralOp hgood (hσ_mem x hxE)
          let vm := fiberSpanVec sk x (Finsupp.single m 1)
          let vn := fiberSpanVec sk x (Finsupp.single n 1)
          have hk_eq : fiberKernel sk x (sk.actIdx a m) n =
              ⟪fiberOp sk x hgood a vm, vn⟫_ℂ := by
            dsimp only [vm, vn]
            rw [fiberOp_apply_single hgood a m, inner_fiberSpanVec_eq_kernel hgood]
          have hs_eq : σ x m n = ⟪Q vm, vn⟫_ℂ :=
            (inner_fiberCentralOp_single hgood (hσ_mem x hxE) m n).symm
          have h5b : ‖fiberOp sk x hgood a vm - Q vm‖ ^ 2 < (r + 1 : ℝ)⁻¹ := by
            rw [cond5b_fiber_dist_sq hgood (hσ_mem x hxE) a m]
            exact hxD.1.2.2 m hm
          have hrt : ‖fiberOp sk x hgood a vm - Q vm‖ ≤ Real.sqrt (r + 1 : ℝ)⁻¹ :=
            Real.le_sqrt_of_sq_le h5b.le
          have hvn : ‖vn‖ = Real.sqrt ((fiberKernel sk x n n).re) := by
            have hsq : ‖vn‖ ^ 2 = (fiberKernel sk x n n).re := by
              rw [show ‖vn‖ = ‖fiberSpanMap sk x (Finsupp.single n 1)‖ from rfl]
              simpa [gramForm_single] using norm_sq_fiberSpanMap hgood (Finsupp.single n 1)
            rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
          calc ‖fiberKernel sk x (sk.actIdx a m) n - σ x m n‖
              = ‖⟪fiberOp sk x hgood a vm - Q vm, vn⟫_ℂ‖ := by
                rw [hk_eq, hs_eq, ← inner_sub_left]
            _ ≤ ‖fiberOp sk x hgood a vm - Q vm‖ * ‖vn‖ := norm_inner_le_norm _ _
            _ ≤ Real.sqrt (r + 1 : ℝ)⁻¹ * Real.sqrt ((fiberKernel sk x n n).re) := by
                rw [hvn]; exact mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
        calc ‖∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk‖
            ≤ ∫ x in D a, ‖fiberKernel sk x (sk.actIdx a m) n - σ x m n‖ ∂skMeasure sk :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x in D a, Real.sqrt (r + 1 : ℝ)⁻¹ *
                Real.sqrt ((fiberKernel sk x n n).re) ∂skMeasure sk :=
              integral_mono_ae hint_diff.norm (hrt_int.const_mul _).integrableOn hpt
      have hsum_bd :
          ‖∑ a ∈ Finset.range K,
            ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk‖ ≤
          Real.sqrt (r + 1 : ℝ)⁻¹ *
            ((skMeasure sk Set.univ).toReal + ‖sk.v₀ n‖ ^ 2) := by
        calc ‖∑ a ∈ Finset.range K,
                ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk‖
            ≤ ∑ a ∈ Finset.range K,
                ‖∫ x in D a,
                  (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk‖ :=
              norm_sum_le _ _
          _ ≤ ∑ a ∈ Finset.range K,
                ∫ x in D a, Real.sqrt (r + 1 : ℝ)⁻¹ *
                  Real.sqrt ((fiberKernel sk x n n).re) ∂skMeasure sk :=
              Finset.sum_le_sum hterm_bd
          _ = ∫ x in ⋃ a ∈ Finset.range K, D a, Real.sqrt (r + 1 : ℝ)⁻¹ *
                Real.sqrt ((fiberKernel sk x n n).re) ∂skMeasure sk := by
              symm
              exact integral_biUnion_finset (Finset.range K) (fun i _ ↦ hD i)
                (fun i _ j _ hij ↦ hD_disj hij)
                (fun i _ ↦ (hrt_int.const_mul _).integrableOn)
          _ ≤ ∫ x, Real.sqrt (r + 1 : ℝ)⁻¹ *
                Real.sqrt ((fiberKernel sk x n n).re) ∂skMeasure sk :=
              setIntegral_le_integral (hrt_int.const_mul _)
                (Eventually.of_forall fun _ ↦
                  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          _ = Real.sqrt (r + 1 : ℝ)⁻¹ *
                ∫ x, Real.sqrt ((fiberKernel sk x n n).re) ∂skMeasure sk :=
              integral_const_mul _ _
          _ ≤ Real.sqrt (r + 1 : ℝ)⁻¹ *
                ∫ x, (1 + (fiberKernel sk x n n).re) ∂skMeasure sk := by
              refine mul_le_mul_of_nonneg_left (integral_mono_ae hrt_int hdom_int ?_)
                (Real.sqrt_nonneg _)
              filter_upwards [ae_goodFiber sk] with x hgood
              have hnn : 0 ≤ (fiberKernel sk x n n).re := by
                have h := hgood.psd (Finsupp.single n 1)
                simpa [gramForm_single] using h
              have hsq_le : Real.sqrt ((fiberKernel sk x n n).re) ≤
                  1 + Real.sqrt ((fiberKernel sk x n n).re) ^ 2 := by
                nlinarith [sq_nonneg (Real.sqrt ((fiberKernel sk x n n).re) - 1)]
              rwa [Real.sq_sqrt hnn] at hsq_le
          _ = Real.sqrt (r + 1 : ℝ)⁻¹ *
                ((skMeasure sk Set.univ).toReal + ‖sk.v₀ n‖ ^ 2) := by
              congr 1
              have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
              rw [integral_add (integrable_const (1 : ℝ)) hre_int, integral_const, smul_eq_mul,
                mul_one, measureReal_def]
              have heq_n :
                  ∫ x, (fiberKernel sk x n n).re ∂skMeasure sk = ‖sk.v₀ n‖ ^ 2 := by
                have h := integral_gramForm_fiberKernel_eq sk (Finsupp.single n 1)
                simpa [skSpanVec_single, gramForm_single] using h
              rw [heq_n]
      have hrt_bd : Real.sqrt (r + 1 : ℝ)⁻¹ *
          ((skMeasure sk Set.univ).toReal + ‖sk.v₀ n‖ ^ 2) < (k + 1 : ℝ)⁻¹ := by
        have hCn : (skMeasure sk Set.univ).toReal + ‖sk.v₀ n‖ ^ 2 ≤
            (skMeasure sk Set.univ).toReal + Ck ^ 2 := by
          have hle_n : ‖sk.v₀ n‖ ≤ Ck := by
            have h1 : ‖sk.v₀ n‖ ≤
                (Finset.range k).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0)⟩
                  (fun i ↦ ‖sk.v₀ i‖) :=
              Finset.le_sup' (fun i ↦ ‖sk.v₀ i‖) (Finset.mem_range.mpr hn)
            dsimp only [Ck]; linarith
          gcongr
        have hr1 : ((skMeasure sk Set.univ).toReal + Ck ^ 2 + 1) * (k + 1 : ℝ) <
            Real.sqrt (r + 1 : ℝ) := by
          have hr_lt : (((skMeasure sk Set.univ).toReal + Ck ^ 2 + 1) * (k + 1 : ℝ)) ^ 2 <
              (r + 1 : ℝ) := by
            change ((μU + Ck ^ 2 + 1) * (k + 1 : ℝ)) ^ 2 < (r : ℝ) + 1
            linarith [hr]
          exact (Real.lt_sqrt (by positivity)).mpr hr_lt
        have hpos_r : 0 < Real.sqrt (r + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hrt_eq : Real.sqrt (r + 1 : ℝ)⁻¹ = (Real.sqrt (r + 1 : ℝ))⁻¹ :=
          Real.sqrt_inv (r + 1 : ℝ)
        rw [hrt_eq]
        calc (Real.sqrt (r + 1 : ℝ))⁻¹ * ((skMeasure sk Set.univ).toReal + ‖sk.v₀ n‖ ^ 2)
            ≤ (Real.sqrt (r + 1 : ℝ))⁻¹ * ((skMeasure sk Set.univ).toReal + Ck ^ 2) := by
              gcongr
          _ < (Real.sqrt (r + 1 : ℝ))⁻¹ * ((skMeasure sk Set.univ).toReal + Ck ^ 2 + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr hpos_r)
          _ < (k + 1 : ℝ)⁻¹ := by
              rw [inv_mul_lt_iff₀ hpos_r, lt_mul_inv_iff₀ (by positivity)]
              exact hr1
      have htail_bd :
          ‖∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk‖ <
            (k + 1 : ℝ)⁻¹ :=
        (norm_integral_le_integral_norm _).trans_lt (hK m hm n hn)
      rw [hdiff_eq]
      calc ‖(∑ a ∈ Finset.range K,
              ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk) -
            ∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk‖
          ≤ ‖∑ a ∈ Finset.range K,
                ∫ x in D a, (fiberKernel sk x (sk.actIdx a m) n - σ x m n) ∂skMeasure sk‖ +
              ‖∫ x in E \ ⋃ a ∈ Finset.range K, D a, σ x m n ∂skMeasure sk‖ :=
            norm_sub_le _ _
        _ ≤ Real.sqrt (r + 1 : ℝ)⁻¹ *
              ((skMeasure sk Set.univ).toReal + ‖sk.v₀ n‖ ^ 2) + (k + 1 : ℝ)⁻¹ :=
            add_le_add hsum_bd htail_bd.le
        _ ≤ (k + 1 : ℝ)⁻¹ + (k + 1 : ℝ)⁻¹ := add_le_add hrt_bd.le le_rfl
        _ = 2 * (k + 1 : ℝ)⁻¹ := by ring
  choose T hTN hT_norm hT_inner using approx
  have htend_v0 : ∀ m n : ℕ,
      Tendsto (fun k ↦ ⟪T k (sk.v₀ m), sk.v₀ n⟫_ℂ) atTop
        (𝓝 ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ) :=
    fun m n ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt (half_pos hε)
    let K := max (max m n + 1) (K0 + 1)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hm : m < k := lt_of_le_of_lt (le_max_left m n)
      (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hk))
    have hn : n < k := lt_of_le_of_lt (le_max_right m n)
      (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans hk))
    have hk0 : K0 + 1 ≤ k := (le_max_right _ _).trans hk
    have h1 : 2 * (k + 1 : ℝ)⁻¹ ≤ 2 * (K0 + 1 : ℝ)⁻¹ := by
      gcongr
      exact_mod_cast (by omega : K0 ≤ k)
    rw [dist_eq_norm]
    calc ‖⟪T k (sk.v₀ m), sk.v₀ n⟫_ℂ - ⟪P (sk.v₀ m), sk.v₀ n⟫_ℂ‖
        ≤ 2 * (k + 1 : ℝ)⁻¹ := hT_inner k m hm n hn
      _ ≤ 2 * (K0 + 1 : ℝ)⁻¹ := h1
      _ < 2 * (ε / 2) := by gcongr; simpa [one_div] using hK0
      _ = ε := by ring
  have htend_span : ∀ f g : ℕ →₀ ℂ,
      Tendsto (fun k ↦ ⟪T k (skSpanVec sk f), skSpanVec sk g⟫_ℂ) atTop
        (𝓝 ⟪P (skSpanVec sk f), skSpanVec sk g⟫_ℂ) := fun f g ↦ by
    simp only [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
    simp_rw [map_sum, sum_inner, map_smul, inner_smul_left, inner_sum, Finset.mul_sum,
      inner_smul_right]
    refine tendsto_finset_sum' f.support fun i _ ↦
      tendsto_finset_sum' g.support fun j _ ↦ ?_
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (htend_v0 i j))
  have htend_all : ∀ u v : H,
      Tendsto (fun k ↦ ⟪v, T k u⟫_ℂ) atTop (𝓝 ⟪v, P u⟫_ℂ) := fun u v ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := ‖u‖ + ‖v‖ + 2
    have hB_pos : 0 < B := by positivity
    let η : ℝ := min 1 (ε / (12 * B))
    have hη_pos : 0 < η := by positivity
    have hdu : u ∈ closure (Set.range (Submodule.span ℂ (Set.range sk.v₀)).subtypeL) :=
      (denseRange_skSpanSubmodule sk).closure_range ▸ Set.mem_univ u
    have hdv : v ∈ closure (Set.range (Submodule.span ℂ (Set.range sk.v₀)).subtypeL) :=
      (denseRange_skSpanSubmodule sk).closure_range ▸ Set.mem_univ v
    obtain ⟨u', ⟨u_sub, rfl⟩, hu'⟩ := Metric.mem_closure_iff.mp hdu η hη_pos
    obtain ⟨v', ⟨v_sub, rfl⟩, hv'⟩ := Metric.mem_closure_iff.mp hdv η hη_pos
    let f := skSpanWitness sk u_sub
    let g := skSpanWitness sk v_sub
    have hf_eq : (u_sub : H) = skSpanVec sk f := (skSpanVec_witness sk u_sub).symm
    have hg_eq : (v_sub : H) = skSpanVec sk g := (skSpanVec_witness sk v_sub).symm
    have hu_d : ‖u - skSpanVec sk f‖ < η := by
      rw [← hf_eq, ← dist_eq_norm]; exact hu'
    have hv_d : ‖v - skSpanVec sk g‖ < η := by
      rw [← hg_eq, ← dist_eq_norm]; exact hv'
    have hv'_norm : ‖skSpanVec sk g‖ ≤ B := by
      have h1 : ‖skSpanVec sk g‖ ≤ ‖v‖ + ‖v - skSpanVec sk g‖ := by
        have := norm_le_norm_add_norm_sub v (skSpanVec sk g)
        linarith [norm_sub_rev v (skSpanVec sk g)]
      have h2 : ‖v - skSpanVec sk g‖ ≤ 1 := hv_d.le.trans (min_le_left _ _)
      dsimp only [B]; linarith [norm_nonneg u]
    have hu_norm : ‖u‖ ≤ B := by dsimp only [B]; linarith [norm_nonneg v]
    have ht_fg := (continuous_star.tendsto _).comp (htend_span f g)
    have ht_fg' : Tendsto (fun k ↦ ⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ) atTop
        (𝓝 ⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ) := by
      have h0 : star ⟪P (skSpanVec sk f), skSpanVec sk g⟫_ℂ =
          ⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ := inner_conj_symm _ _
      rw [show (fun k ↦ ⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ) =
          fun k ↦ star ⟪T k (skSpanVec sk f), skSpanVec sk g⟫_ℂ from
            funext fun k ↦ (inner_conj_symm _ _).symm, ← h0]
      exact ht_fg
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ht_fg' (ε / 3) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have hP_norm : ‖P‖ ≤ 1 := norm_globalCentralOp_le sk hE hσ hσ_mem
    have h1 : ‖⟪v, T k u⟫_ℂ - ⟪skSpanVec sk g, T k u⟫_ℂ‖ < ε / 6 := by
      rw [← inner_sub_left]
      calc ‖⟪v - skSpanVec sk g, T k u⟫_ℂ‖
          ≤ ‖v - skSpanVec sk g‖ * ‖T k u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v - skSpanVec sk g‖ * (2 * ‖u‖) :=
            mul_le_mul_of_nonneg_left
              ((T k).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right (hT_norm k) (norm_nonneg _)))
              (norm_nonneg _)
        _ ≤ ‖v - skSpanVec sk g‖ * (2 * B) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm (by norm_num))
              (norm_nonneg _)
        _ < η * (2 * B) := mul_lt_mul_of_pos_right hv_d (by positivity)
        _ ≤ (ε / (12 * B)) * (2 * B) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = ε / 6 := by field_simp [hB_pos.ne']; norm_num
    have h2 : ‖⟪skSpanVec sk g, T k u⟫_ℂ -
        ⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ‖ < ε / 6 := by
      rw [← inner_sub_right, ← map_sub]
      calc ‖⟪skSpanVec sk g, T k (u - skSpanVec sk f)⟫_ℂ‖
          ≤ ‖skSpanVec sk g‖ * ‖T k (u - skSpanVec sk f)‖ := norm_inner_le_norm _ _
        _ ≤ B * (2 * ‖u - skSpanVec sk f‖) :=
            mul_le_mul hv'_norm ((T k).le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right (hT_norm k) (norm_nonneg _)))
              (norm_nonneg _) (hB_pos.le)
        _ < B * (2 * η) := by gcongr
        _ ≤ B * (2 * (ε / (12 * B))) := by gcongr; exact min_le_right _ _
        _ = ε / 6 := by field_simp [hB_pos.ne']; norm_num
    have h3 : ‖⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ -
        ⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ‖ < ε / 3 := by
      simpa [dist_eq_norm] using hK k hk
    have h4 : ‖⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ -
        ⟪skSpanVec sk g, P u⟫_ℂ‖ < ε / 6 := by
      rw [← inner_sub_right, ← map_sub]
      calc ‖⟪skSpanVec sk g, P (skSpanVec sk f - u)⟫_ℂ‖
          ≤ ‖skSpanVec sk g‖ * ‖P (skSpanVec sk f - u)‖ := norm_inner_le_norm _ _
        _ ≤ B * (1 * ‖skSpanVec sk f - u‖) :=
            mul_le_mul hv'_norm (P.le_opNorm _ |>.trans
              (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)))
              (norm_nonneg _) (hB_pos.le)
        _ = B * ‖u - skSpanVec sk f‖ := by rw [one_mul, norm_sub_rev]
        _ < B * η := by gcongr
        _ ≤ B * (ε / (12 * B)) := by gcongr; exact min_le_right _ _
        _ < ε / 6 := by
            have : B * (ε / (12 * B)) = ε / 12 := by field_simp [hB_pos.ne']
            linarith
    have h5 : ‖⟪skSpanVec sk g, P u⟫_ℂ - ⟪v, P u⟫_ℂ‖ < ε / 6 := by
      rw [← inner_sub_left]
      calc ‖⟪skSpanVec sk g - v, P u⟫_ℂ‖
          ≤ ‖skSpanVec sk g - v‖ * ‖P u‖ := norm_inner_le_norm _ _
        _ ≤ ‖v - skSpanVec sk g‖ * (1 * ‖u‖) := by
            rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left
              (P.le_opNorm u |>.trans (mul_le_mul_of_nonneg_right hP_norm (norm_nonneg _)))
              (norm_nonneg _)
        _ ≤ ‖v - skSpanVec sk g‖ * B := by rw [one_mul]; gcongr
        _ < η * B := mul_lt_mul_of_pos_right hv_d hB_pos
        _ ≤ (ε / (12 * B)) * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB_pos.le
        _ < ε / 6 := by
            have : (ε / (12 * B)) * B = ε / 12 := by field_simp [hB_pos.ne']
            linarith
    rw [dist_eq_norm]
    have hdecomp : ⟪v, T k u⟫_ℂ - ⟪v, P u⟫_ℂ =
        (⟪v, T k u⟫_ℂ - ⟪skSpanVec sk g, T k u⟫_ℂ) +
        (⟪skSpanVec sk g, T k u⟫_ℂ - ⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ) +
        (⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ -
          ⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ) +
        (⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ - ⟪skSpanVec sk g, P u⟫_ℂ) +
        (⟪skSpanVec sk g, P u⟫_ℂ - ⟪v, P u⟫_ℂ) := by ring
    rw [hdecomp]
    calc ‖_‖ ≤ ‖⟪v, T k u⟫_ℂ - ⟪skSpanVec sk g, T k u⟫_ℂ‖ +
            ‖⟪skSpanVec sk g, T k u⟫_ℂ - ⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ‖ +
            ‖⟪skSpanVec sk g, T k (skSpanVec sk f)⟫_ℂ -
              ⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ‖ +
            ‖⟪skSpanVec sk g, P (skSpanVec sk f)⟫_ℂ - ⟪skSpanVec sk g, P u⟫_ℂ‖ +
            ‖⟪skSpanVec sk g, P u⟫_ℂ - ⟪v, P u⟫_ℂ‖ := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
          refine add_le_add ((norm_add_le _ _).trans ?_) le_rfl
          exact add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 6 + ε / 6 + ε / 3 + ε / 6 + ε / 6 := by linarith
      _ = ε := by ring
  have htend_wot : Tendsto (fun k ↦ ContinuousLinearMapWOT.ofCLM (T k)) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM P)) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr htend_all
  have hmem_im : ContinuousLinearMapWOT.ofCLM P ∈
      ContinuousLinearMapWOT.ofCLM '' (N : Set (H →L[ℂ] H)) :=
    N.isClosed_image_ofCLM.mem_of_tendsto htend_wot
      (Eventually.of_forall fun k ↦ ⟨T k, hTN k, rfl⟩)
  obtain ⟨Q, hQN, hQeq⟩ := hmem_im
  change P ∈ N
  rw [← ContinuousLinearMapWOT.ofCLM_injective hQeq]
  exact hQN

/-- Every central star projection in `N` is of the form `cantorProj sk hF` for a measurable
set `F ⊆ CantorSpace`. -/
lemma central_proj_eq_cantorProj (sk : CountableSkeleton H N) (p : H →L[ℂ] H)
    (hp_mem : p ∈ N) (hp_proj : IsStarProjection p) (hp_cent : ∀ a ∈ N, p * a = a * p) :
    ∃ (F : Set CantorSpace) (hF : MeasurableSet F), p = cantorProj sk hF := by
  obtain ⟨nk, hnk⟩ := sk.hz_dense p hp_mem hp_proj hp_cent
  obtain ⟨F, hF, hdens⟩ := fiberDensity_centralProj (_N := N)
    sk.z sk.hz_proj sk.hz_comm p hp_proj nk hnk
  refine ⟨F, hF, ?_⟩
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
    (cantorCyl_zero Fin.elim0).symm
  have hp_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (p u)
  have hu_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) :=
    isFiniteMeasure_skMeasure sk
  have hI_l : ∫ x, fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (p u) v x
      ∂skMeasure sk = ⟪p u, v⟫_ℂ := by
    rw [← setIntegral_univ, huniv]
    change ∫ x in cantorCyl 0 Fin.elim0,
      fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) (p u) v x
      ∂domMeasure sk.z sk.hz_proj sk.hz_comm = _
    rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm hp_ac hv_ac 0 Fin.elim0,
      cylProj_zero]
    rfl
  have hI_r : ∫ x, Set.indicator F (fun _ ↦ (1 : ℂ)) x *
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x ∂skMeasure sk =
      ⟪cantorProj sk hF u, v⟫_ℂ := by
    rw [inner_cantorProj_eq sk hF, ← integral_indicator hF]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ F <;> simp [hx]
  rw [← hI_l, ← hI_r]
  exact integral_congr_ae (hdens u v)

end FiberFactorMain

end VonNeumannAlgebra
