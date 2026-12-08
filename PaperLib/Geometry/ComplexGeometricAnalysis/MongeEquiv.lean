/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeLinear
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeSchauder

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Convolution.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Linearized Monge–Ampère Banach Space Isomorphism `linearizedMAEquiv`

This module proves surjectivity of `linearizedMAOp` and packages the Banach space isomorphism
`linearizedMAEquiv : AtlasHolder2 A α ≃L[ℝ] AtlasHolder0 A α`:
1. Smooth partition-of-unity + bump-convolution approximation (`exists_smooth_approx_atlasHolder0`)
   with uniform `AtlasHolder0` bounds and pointwise convergence on `M`.
2. Surjectivity via `existsUnique_smooth_linearized_mongeAmpere`, the global Schauder estimate
   `exists_schauder_bound_linearizedMAOp`, and Arzelà–Ascoli compactness
   (`surjective_linearizedMAOp`), yielding `linearizedMAEquiv`.
-/

public section
noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped BoundedContinuousFunction ComplexConjugate ComplexOrder ContDiff Convolution
  Manifold MatrixOrder NNReal RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti.MongeAmpere

section EquivSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Section 1: Smooth Partition-of-Unity Hölder Approximation -/

private theorem contMDiff_finset_sum_aux {ι : Type*}
    (s : Finset ι) {f : ι → M → ℝ}
    (hf : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q : M ↦ ∑ i ∈ s, f i q) := by
  induction s using Finset.cons_induction_on with
  | empty => simpa using (contMDiff_const (c := (0 : ℝ)))
  | cons a t ha ih =>
    have heq : (fun q : M ↦ ∑ i ∈ Finset.cons a t ha, f i q) =
        fun q ↦ f a q + ∑ i ∈ t, f i q := by
      funext q; rw [Finset.sum_cons]
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

private theorem tendsto_finset_sum_aux {ι : Type*}
    (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    have heq :
        (fun k ↦ ∑ i ∈ Finset.cons a t ha, f i k) = fun k ↦ f a k + ∑ i ∈ t, f i k := by
      funext k; rw [Finset.sum_cons]
    rw [heq, Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

/-- Pushforward of a smooth compactly supported chart function to a smooth function on `M`. -/
private def pushChartFunFun {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    (g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ) (q : M) : ℝ :=
  @ite _ (q ∈ (chartAt E (A.p a)).source) (Classical.propDecidable _) (g (chartInv A a q)) 0

private theorem contMDiff_pushChartFunFun [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 4) * A.r a)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (pushChartFunFun A a g) := by
  intro q
  let K : Set (EuclideanSpace ℝ (Fin (2 * n))) := closedBall 0 ((5 / 4) * A.r a)
  have hK_sub : K ⊆ closedBall 0 (4 * A.r a) :=
    closedBall_subset_closedBall (by linarith [A.hr a])
  have hKM_comp : IsCompact (chartMap A a '' K) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((continuousOn_chartMap A a).mono hK_sub)
  have hKM_closed : IsClosed (chartMap A a '' K) := hKM_comp.isClosed
  by_cases hq : q ∈ (chartAt E (A.p a)).source
  · have hopen : (chartAt E (A.p a)).source ∈ 𝓝 q :=
      (chartAt E (A.p a)).open_source.mem_nhds hq
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E (A.p a)) q := by
      simpa [extChartAt] using contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) hq
    have hlin : ContDiff ℝ ∞ (fun z : E ↦
        realifyComplex n (A.b.equivFun (z - chartAt E (A.p a) (A.p a)))) :=
      (realifyComplex n).contDiff.comp
        ((A.b.equivFun.toContinuousLinearEquiv.contDiff.restrict_scalars ℝ).comp
          (contDiff_id.sub contDiff_const))
    have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z ↦ g (chartInv A a z)) q :=
      (hg.comp hlin).contMDiff.contMDiffAt.comp q h1
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    simp only [pushChartFunFun, hz, ↓reduceIte]
  · have hq_notKM : q ∉ chartMap A a '' K := by
      rintro ⟨x, hx, rfl⟩
      change chartPoint A.b (A.p a) ((realifyComplex n).symm x) ∉ (chartAt E (A.p a)).source at hq
      rw [chartPoint_def] at hq
      exact hq ((chartAt E (A.p a)).map_target (A.hmem a x (hK_sub hx)))
    have hopen : (chartMap A a '' K)ᶜ ∈ 𝓝 q := hKM_closed.isOpen_compl.mem_nhds hq_notKM
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    simp only [pushChartFunFun]
    split_ifs with hz_src
    · by_contra hne
      have hmem : chartInv A a z ∈ K := hsupp hne
      exact hz ⟨chartInv A a z, hmem, chartMap_chartInv A a hz_src⟩
    · rfl

private def pushChartFun [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 4) * A.r a)) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨pushChartFunFun A a g, contMDiff_pushChartFunFun A a hg hsupp⟩

private theorem pushChartFun_apply_chartMap [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 4) * A.r a))
    {x : EuclideanSpace ℝ (Fin (2 * n))} (hx : x ∈ closedBall 0 (4 * A.r a)) :
    pushChartFun A a hg hsupp (chartMap A a x) = g x := by
  have hsrc : chartMap A a x ∈ (chartAt E (A.p a)).source := by
    change chartPoint A.b (A.p a) ((realifyComplex n).symm x) ∈ (chartAt E (A.p a)).source
    rw [chartPoint_def]
    exact (chartAt E (A.p a)).map_target (A.hmem a x hx)
  change pushChartFunFun A a g (chartMap A a x) = g x
  simp only [pushChartFunFun, hsrc, ↓reduceIte, chartInv_chartMap A a hx]

private theorem pushChartFun_apply_of_not_mem [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {n : ℕ} (A : AyHolAtlas E M n) (a : Fin A.N)
    {g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hsupp : Function.support g ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 4) * A.r a))
    {K : Set (EuclideanSpace ℝ (Fin (2 * n)))} (hKg : Function.support g ⊆ K)
    {q : M} (hq : q ∉ chartMap A a '' K) :
    pushChartFun A a hg hsupp q = 0 := by
  change pushChartFunFun A a g q = 0
  simp only [pushChartFunFun]
  split_ifs with hsrc
  · by_contra hne
    exact hq ⟨chartInv A a q, hKg hne, chartMap_chartInv A a hsrc⟩
  · rfl

/-- Uniform `AtlasHolder0` norm bound for pushforwards of functions supported in
`closedBall 0 ((17 / 16) * A.r a)` with uniform `C⁰` and `α`-Hölder bounds. -/
private theorem exists_pushChartFun_atlasHolder0_bound [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] {n : ℕ}
    (A : AyHolAtlas E M n) {α : ℝ≥0} (hα1 : α ≤ 1) (a : Fin A.N)
    {M_a : ℝ} (hMa0 : 0 ≤ M_a) {H_a : ℝ≥0} :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ {g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hg : ContDiff ℝ ∞ g)
        (hsupp : Function.support g ⊆
          closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((17 / 16) * A.r a))
        (_hM : ∀ x, |g x| ≤ M_a) (_hH : HolderWith H_a α g),
        ‖ofSmooth0 A hα1 (pushChartFun A a hg
          (hsupp.trans (closedBall_subset_closedBall (by linarith [A.hr a]))))‖ ≤ B := by
  let K_a : Set (EuclideanSpace ℝ (Fin (2 * n))) := closedBall 0 ((17 / 16) * A.r a)
  let W_a : Set (EuclideanSpace ℝ (Fin (2 * n))) := ball 0 ((5 / 4) * A.r a)
  have hKa_sub : K_a ⊆ closedBall 0 (4 * A.r a) :=
    closedBall_subset_closedBall (by linarith [A.hr a])
  have hWa_sub : W_a ⊆ closedBall 0 (4 * A.r a) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [A.hr a]))
  have hKa_Wa : K_a ⊆ W_a := closedBall_subset_ball (by linarith [A.hr a])
  have hKM_closed : IsClosed (chartMap A a '' K_a) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_chartMap A a).mono hKa_sub)).isClosed
  -- For each target chart `b`, build a `g`-independent Hölder constant on `chartBall A b`.
  have hper_b (b : Fin A.N) :
      ∃ C_b : ℝ≥0,
        ∀ {g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ} (hg : ContDiff ℝ ∞ g)
          (hsupp : Function.support g ⊆ K_a)
          (_hM : ∀ x, |g x| ≤ M_a) (_hH : HolderWith H_a α g),
          HolderOnWith C_b α
            ((pushChartFun A a hg
              (hsupp.trans (closedBall_subset_closedBall (by linarith [A.hr a])))) ∘
              chartMap A b)
            (chartBall A b) := by
    let S_b : Set (EuclideanSpace ℝ (Fin (2 * n))) :=
      chartBall A b ∩ chartMap A b ⁻¹' (chartMap A a '' K_a)
    by_cases hSb_ne : S_b.Nonempty
    · have hSb_comp : IsCompact S_b := by
        have hcl : IsClosed (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * A.r b) ∩
            chartMap A b ⁻¹' (chartMap A a '' K_a)) :=
          (continuousOn_chartMap A b).preimage_isClosed_of_isClosed isClosed_closedBall hKM_closed
        have heq : S_b = (closedBall 0 (4 * A.r b) ∩
            chartMap A b ⁻¹' (chartMap A a '' K_a)) ∩ chartBall A b := by
          ext x; simp only [S_b, mem_inter_iff]
          exact ⟨fun ⟨hx1, hx2⟩ ↦
            ⟨⟨ball_subset_closedBall (chartBall_subset_bigBall A b hx1), hx2⟩, hx1⟩,
            fun ⟨⟨_, hx2⟩, hx1⟩ ↦ ⟨hx1, hx2⟩⟩
        refine (isCompact_closedBall _ _).of_isClosed_subset ?_ inter_subset_left
        rw [heq]; exact hcl.inter isClosed_closedBall
      have hloc (x : EuclideanSpace ℝ (Fin (2 * n))) (hx : x ∈ S_b) :
          ∃ (δ : ℝ) (L : ℝ≥0), 0 < δ ∧
            (∀ y ∈ ball x (2 * δ), chartMap A b y ∈ (chartAt E (A.p a)).source) ∧
            LipschitzOnWith L (chartTrans A b a) (ball x (2 * δ)) := by
        have hx_big : x ∈ chartBigBall A b := chartBall_subset_bigBall A b hx.1
        have hq_W : chartMap A b x ∈ chartMap A a '' W_a := (image_mono hKa_Wa) hx.2
        have hq_src : chartMap A b x ∈ (chartAt E (A.p a)).source := by
          obtain ⟨z, hz, hz_eq⟩ := hq_W
          rw [← hz_eq]
          change chartPoint A.b (A.p a) ((realifyComplex n).symm z) ∈ (chartAt E (A.p a)).source
          rw [chartPoint_def]
          exact (chartAt E (A.p a)).map_target (A.hmem a z (hWa_sub hz))
        have htr_cd : ContDiffAt ℝ 1 (chartTrans A b a) x :=
          (contDiffAt_chartTrans A b a hx_big hq_src).of_le (by simp)
        have hcm_cont : ContinuousAt (chartMap A b) x :=
          (continuousOn_chartMap A b).continuousAt
            (Filter.mem_of_superset (isOpen_ball.mem_nhds hx_big) ball_subset_closedBall)
        have hopen_src : chartMap A b ⁻¹' (chartAt E (A.p a)).source ∈ 𝓝 x :=
          hcm_cont.preimage_mem_nhds ((chartAt E (A.p a)).open_source.mem_nhds hq_src)
        obtain ⟨U₀, hU₀_mem, hU₀_cd⟩ := htr_cd.contDiffOn le_rfl (by simp)
        obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem hopen_src (Filter.inter_mem hU₀_mem (isOpen_ball.mem_nhds hx_big)))
        have hcd_ball : ContDiffOn ℝ 1 (chartTrans A b a) (ball x ρ) :=
          hU₀_cd.mono fun y hy ↦ (hρ_sub hy).2.1
        obtain ⟨M, hM⟩ := (isCompact_closedBall x (ρ / 2)).exists_bound_of_continuousOn
          ((hcd_ball.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono
            (closedBall_subset_ball (by linarith)))
        let L : ℝ≥0 := (max M 0).toNNReal
        have hlip : LipschitzOnWith L (chartTrans A b a) (closedBall x (ρ / 2)) :=
          (convex_closedBall x (ρ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le
            (fun y hy ↦ (hcd_ball.contDiffAt (isOpen_ball.mem_nhds
              (closedBall_subset_ball (by linarith) hy))).differentiableAt (by norm_num))
            (fun y hy ↦ by
              rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right _ _)]
              exact (hM y hy).trans (le_max_left _ _))
        refine ⟨ρ / 4, L, by positivity,
          fun y hy ↦ (hρ_sub (ball_subset_ball (by linarith) hy)).1,
          hlip.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))⟩
      choose δ L hδ_pos hδ_src hδ_lip using fun x : S_b ↦ hloc x.1 x.2
      obtain ⟨s, hs⟩ := hSb_comp.elim_finite_subcover
        (fun x : S_b ↦ ball x.1 (δ x)) (fun _ ↦ isOpen_ball)
        (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_pos ⟨x, hx⟩)⟩)
      have hs_ne : s.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        obtain ⟨x₀, hx₀⟩ := hSb_ne
        have hmem := hs hx₀
        simp [h] at hmem
      let δmin : ℝ := s.inf' hs_ne fun x ↦ δ x
      have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hδ_pos x
      let Lmax : ℝ≥0 := s.sup' hs_ne fun x ↦ L x
      let C_b : ℝ≥0 :=
        H_a * Lmax ^ (α : ℝ) + 2 * M_a.toNNReal * (δmin ^ (-(α : ℝ))).toNNReal
      refine ⟨C_b, fun {g} hg hsupp hM hH ↦ holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
      let ψ := pushChartFun A a hg
        (hsupp.trans (closedBall_subset_closedBall (by linarith [A.hr a])))
      have hψ_bd (q : M) : |ψ q| ≤ M_a := by
        change |pushChartFunFun A a g q| ≤ M_a
        simp only [pushChartFunFun]
        split_ifs
        · exact hM _
        · simpa using hMa0
      by_cases hxy : dist x y < δmin
      · by_cases hxS : x ∈ S_b
        · have hx_cov := hs hxS
          simp only [Set.mem_iUnion, exists_prop] at hx_cov
          obtain ⟨xc, hxc_mem, hx_ball⟩ := hx_cov
          have hδ_le : δmin ≤ δ xc := Finset.inf'_le (fun z ↦ δ z) hxc_mem
          have hx2 : x ∈ ball xc.1 (2 * δ xc) :=
            ball_subset_ball (by linarith [hδ_pos xc]) hx_ball
          have hy2 : y ∈ ball xc.1 (2 * δ xc) := by
            rw [Metric.mem_ball] at hx_ball ⊢
            calc dist y xc.1 ≤ dist y x + dist x xc.1 := dist_triangle _ _ _
              _ = dist x y + dist x xc.1 := by rw [dist_comm]
              _ < δmin + δ xc := add_lt_add hxy hx_ball
              _ ≤ 2 * δ xc := by linarith
          have hsrc_x := hδ_src xc x hx2
          have hsrc_y := hδ_src xc y hy2
          have heq_x : ψ (chartMap A b x) = g (chartTrans A b a x) := by
            change pushChartFunFun A a g (chartMap A b x) = _
            simp only [pushChartFunFun, hsrc_x, ↓reduceIte, chartTrans_def]
          have heq_y : ψ (chartMap A b y) = g (chartTrans A b a y) := by
            change pushChartFunFun A a g (chartMap A b y) = _
            simp only [pushChartFunFun, hsrc_y, ↓reduceIte, chartTrans_def]
          dsimp only [Function.comp_apply]
          rw [heq_x, heq_y]
          have h1 := hH.dist_le (chartTrans A b a x) (chartTrans A b a y)
          have h2 := (hδ_lip xc).dist_le_mul x hx2 y hy2
          have hL_le : (L xc : ℝ) ≤ Lmax := Finset.le_sup' (f := fun z ↦ L z) hxc_mem
          have hC_ge : (H_a : ℝ) * (Lmax : ℝ) ^ (α : ℝ) ≤ (C_b : ℝ) := by
            dsimp only [C_b]; push_cast
            exact le_add_of_nonneg_right (by positivity)
          calc dist (g (chartTrans A b a x)) (g (chartTrans A b a y))
              ≤ (H_a : ℝ) *
                  dist (chartTrans A b a x) (chartTrans A b a y) ^ (α : ℝ) := h1
            _ ≤ (H_a : ℝ) * ((L xc : ℝ) * dist x y) ^ (α : ℝ) := by gcongr
            _ = (H_a : ℝ) * (L xc : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
                  rw [Real.mul_rpow (NNReal.coe_nonneg _) dist_nonneg]; ring
            _ ≤ (H_a : ℝ) * (Lmax : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by gcongr
            _ ≤ (C_b : ℝ) * dist x y ^ (α : ℝ) := by gcongr
        · by_cases hyS : y ∈ S_b
          · have hy_cov := hs hyS
            simp only [Set.mem_iUnion, exists_prop] at hy_cov
            obtain ⟨xc, hxc_mem, hy_ball⟩ := hy_cov
            have hδ_le : δmin ≤ δ xc := Finset.inf'_le (fun z ↦ δ z) hxc_mem
            have hy2 : y ∈ ball xc.1 (2 * δ xc) :=
              ball_subset_ball (by linarith [hδ_pos xc]) hy_ball
            have hx2 : x ∈ ball xc.1 (2 * δ xc) := by
              rw [Metric.mem_ball] at hy_ball ⊢
              calc dist x xc.1 ≤ dist x y + dist y xc.1 := dist_triangle _ _ _
                _ < δmin + δ xc := add_lt_add hxy hy_ball
                _ ≤ 2 * δ xc := by linarith
            have hsrc_x := hδ_src xc x hx2
            have hsrc_y := hδ_src xc y hy2
            have heq_x : ψ (chartMap A b x) = g (chartTrans A b a x) := by
              change pushChartFunFun A a g (chartMap A b x) = _
              simp only [pushChartFunFun, hsrc_x, ↓reduceIte, chartTrans_def]
            have heq_y : ψ (chartMap A b y) = g (chartTrans A b a y) := by
              change pushChartFunFun A a g (chartMap A b y) = _
              simp only [pushChartFunFun, hsrc_y, ↓reduceIte, chartTrans_def]
            dsimp only [Function.comp_apply]
            rw [heq_x, heq_y]
            have h1 := hH.dist_le (chartTrans A b a x) (chartTrans A b a y)
            have h2 := (hδ_lip xc).dist_le_mul x hx2 y hy2
            have hL_le : (L xc : ℝ) ≤ Lmax := Finset.le_sup' (f := fun z ↦ L z) hxc_mem
            have hC_ge : (H_a : ℝ) * (Lmax : ℝ) ^ (α : ℝ) ≤ (C_b : ℝ) := by
              dsimp only [C_b]; push_cast
              exact le_add_of_nonneg_right (by positivity)
            calc dist (g (chartTrans A b a x)) (g (chartTrans A b a y))
                ≤ (H_a : ℝ) *
                    dist (chartTrans A b a x) (chartTrans A b a y) ^ (α : ℝ) := h1
              _ ≤ (H_a : ℝ) * ((L xc : ℝ) * dist x y) ^ (α : ℝ) := by gcongr
              _ = (H_a : ℝ) * (L xc : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
                    rw [Real.mul_rpow (NNReal.coe_nonneg _) dist_nonneg]; ring
              _ ≤ (H_a : ℝ) * (Lmax : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by gcongr
              _ ≤ (C_b : ℝ) * dist x y ^ (α : ℝ) := by gcongr
          · have hnotx : chartMap A b x ∉ chartMap A a '' K_a := fun h ↦ hxS ⟨hx, h⟩
            have hnoty : chartMap A b y ∉ chartMap A a '' K_a := fun h ↦ hyS ⟨hy, h⟩
            dsimp only [Function.comp_apply]
            rw [pushChartFun_apply_of_not_mem A a hg _ hsupp hnotx,
              pushChartFun_apply_of_not_mem A a hg _ hsupp hnoty, dist_self]
            positivity
      · have hxy' : δmin ≤ dist x y := not_lt.mp hxy
        dsimp only [Function.comp_apply]
        rw [Real.dist_eq]
        have h1_le : (1 : ℝ) ≤ δmin ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
          calc (1 : ℝ) = δmin ^ (-(α : ℝ)) * δmin ^ (α : ℝ) := by
                  rw [← Real.rpow_add hδmin_pos, neg_add_cancel, Real.rpow_zero]
            _ ≤ δmin ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr
        have hC_ge : 2 * M_a * δmin ^ (-(α : ℝ)) ≤ (C_b : ℝ) := by
          dsimp only [C_b]; push_cast
          rw [Real.coe_toNNReal _ hMa0, Real.coe_toNNReal _ (by positivity)]
          exact le_add_of_nonneg_left (by positivity)
        calc |ψ (chartMap A b x) - ψ (chartMap A b y)|
            ≤ |ψ (chartMap A b x)| + |ψ (chartMap A b y)| := abs_sub _ _
          _ ≤ M_a + M_a := add_le_add (hψ_bd _) (hψ_bd _)
          _ = 2 * M_a * 1 := by ring
          _ ≤ 2 * M_a * (δmin ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
          _ = (2 * M_a * δmin ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) := by ring
          _ ≤ (C_b : ℝ) * dist x y ^ (α : ℝ) := by gcongr
    · refine ⟨0, fun {g} hg hsupp _ _ ↦ holderOnWith_iff_dist_le.mpr fun x hx y hy ↦ ?_⟩
      have hnotx : chartMap A b x ∉ chartMap A a '' K_a := fun h ↦ hSb_ne ⟨x, hx, h⟩
      have hnoty : chartMap A b y ∉ chartMap A a '' K_a := fun h ↦ hSb_ne ⟨y, hy, h⟩
      dsimp only [Function.comp_apply]
      rw [pushChartFun_apply_of_not_mem A a hg _ hsupp hnotx,
        pushChartFun_apply_of_not_mem A a hg _ hsupp hnoty, dist_self]
      positivity
  choose C_b hC_b using hper_b
  let B : ℝ := M_a + ∑ b : Fin A.N, (C_b b : ℝ)
  refine ⟨B, by dsimp only [B]; positivity, fun {g} hg hsupp hM hH ↦ ?_⟩
  let ψ := pushChartFun A a hg
    (hsupp.trans (closedBall_subset_closedBall (by linarith [A.hr a])))
  rw [← Submodule.norm_coe, pi_norm_le_iff_of_nonneg (by dsimp only [B]; positivity)]
  intro b
  have hψ_bd (q : M) : |ψ q| ≤ M_a := by
    change |pushChartFunFun A a g q| ≤ M_a
    simp only [pushChartFunFun]
    split_ifs
    · exact hM _
    · simpa using hMa0
  have hnorm := HolderSpace.norm_le_of_norm_le_of_holderWith (f := (ofSmooth0 A hα1 ψ).1 b) hMa0
    (fun x ↦ by
      rw [ofSmooth0_apply, Real.norm_eq_abs]; exact hψ_bd _)
    (holderOnWith_univ.mp <| holderOnWith_iff_dist_le.mpr fun x _ y _ ↦ by
      rw [ofSmooth0_apply, ofSmooth0_apply]
      exact (holderOnWith_iff_dist_le.mp (hC_b b hg hsupp hM hH)) x.1 x.2 y.1 y.2)
  have hCb_le : (C_b b : ℝ) ≤ ∑ c : Fin A.N, (C_b c : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ NNReal.coe_nonneg _) (Finset.mem_univ b)
  dsimp only [B]
  linarith

/-- **Smooth Hölder approximation on `M`**: every `f : AtlasHolder0 A α` is the pointwise limit of
a sequence of smooth functions `fSeq k` with uniformly bounded `AtlasHolder0 A α` norm. -/
theorem exists_smooth_approx_atlasHolder0 [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] {n : ℕ} (A : AyHolAtlas E M n) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) (f : AtlasHolder0 A α) :
    ∃ (fSeq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (B : ℝ), 0 ≤ B ∧
      (∀ k, ‖ofSmooth0 A hα1 (fSeq k)‖ ≤ B) ∧
      (∀ q : M, Tendsto (fun k ↦ fSeq k q) atTop (𝓝 (evalM0 f q))) := by
  -- Step 1: Smooth partition of unity subordinate to `closedBall 0 ((33 / 32) * A.r a)`.
  let bump (a : Fin A.N) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (2 * n))) :=
    { rIn := A.r a
      rOut := (33 / 32) * A.r a
      rIn_pos := A.hr a
      rIn_lt_rOut := by linarith [A.hr a] }
  have hbump_supp (a : Fin A.N) :
      Function.support (bump a) ⊆ closedBall 0 ((33 / 32) * A.r a) := by
    intro x hx
    rw [Metric.mem_closedBall]
    by_contra hlt
    exact hx ((bump a).zero_of_le_dist (le_of_lt (not_le.mp hlt)))
  let η (a : Fin A.N) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    pushChartFun A a (bump a).contDiff
      ((hbump_supp a).trans (closedBall_subset_closedBall (by linarith [A.hr a])))
  have hη_nn (a : Fin A.N) (q : M) : 0 ≤ η a q := by
    change 0 ≤ pushChartFunFun A a (bump a) q
    simp only [pushChartFunFun]
    split_ifs
    · exact (bump a).nonneg
    · exact le_rfl
  have hsum_ge1 (q : M) : 1 ≤ ∑ a : Fin A.N, η a q := by
    obtain ⟨a₀, y, hy, rfl⟩ := A.hcov q
    have hy4 : y ∈ closedBall 0 (4 * A.r a₀) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [A.hr a₀])) hy
    have h1 : η a₀ (chartMap A a₀ y) = 1 := by
      dsimp only [η]
      rw [pushChartFun_apply_chartMap A a₀ _ _ hy4]
      exact (bump a₀).one_of_mem_closedBall (ball_subset_closedBall hy)
    calc (1 : ℝ) = η a₀ (chartMap A a₀ y) := h1.symm
      _ ≤ ∑ a : Fin A.N, η a (chartMap A a₀ y) :=
          Finset.single_le_sum (fun b _ ↦ hη_nn b _) (Finset.mem_univ a₀)
  have hsum_cd :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q : M ↦ ∑ a : Fin A.N, η a q) :=
    contMDiff_finset_sum_aux Finset.univ fun a _ ↦ (η a).contMDiff
  have hinv_cd :
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q : M ↦ (∑ b : Fin A.N, η b q)⁻¹) :=
    fun q ↦ (contMDiffAt_inv₀ (I := 𝓘(ℝ, ℝ))
      (lt_of_lt_of_le zero_lt_one (hsum_ge1 q)).ne').comp q (hsum_cd q)
  let χ (a : Fin A.N) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun q ↦ η a q * (∑ b : Fin A.N, η b q)⁻¹, (η a).contMDiff.mul hinv_cd⟩
  have hχ_sum (q : M) : ∑ a : Fin A.N, χ a q = 1 := by
    change ∑ a : Fin A.N, η a q * (∑ b : Fin A.N, η b q)⁻¹ = 1
    rw [← Finset.sum_mul, mul_inv_cancel₀ (lt_of_lt_of_le zero_lt_one (hsum_ge1 q)).ne']
  have hχ_zero (a : Fin A.N) {q : M}
      (hq : q ∉ chartMap A a '' closedBall 0 ((33 / 32) * A.r a)) : χ a q = 0 := by
    change η a q * (∑ b : Fin A.N, η b q)⁻¹ = 0
    rw [pushChartFun_apply_of_not_mem A a _ _ (hbump_supp a) hq, zero_mul]
  -- Step 2: Mollify each localized piece `g_a` in chart `a` and push forward.
  have hpiece (a : Fin A.N) :
      ∃ (ψSeq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (B_a : ℝ),
        0 ≤ B_a ∧
        (∀ k, ‖ofSmooth0 A hα1 (ψSeq k)‖ ≤ B_a) ∧
        (∀ q : M, Tendsto (fun k ↦ ψSeq k q) atTop (𝓝 (χ a q * evalM0 f q))) := by
    let g_a : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun x ↦
      @ite _ (x ∈ chartBall A a) (Classical.propDecidable _)
        (χ a (chartMap A a x) * evalM0 f (chartMap A a x)) 0
    have hga_zero {x : EuclideanSpace ℝ (Fin (2 * n))}
        (hx : x ∉ closedBall 0 ((33 / 32) * A.r a)) : g_a x = 0 := by
      dsimp only [g_a]
      split_ifs with hx_cb
      · have hnot : chartMap A a x ∉ chartMap A a '' closedBall 0 ((33 / 32) * A.r a) := by
          rintro ⟨y, hy, hy_eq⟩
          have h4x : x ∈ closedBall 0 (4 * A.r a) :=
            ball_subset_closedBall (chartBall_subset_bigBall A a hx_cb)
          have h4y : y ∈ closedBall 0 (4 * A.r a) :=
            closedBall_subset_closedBall (by linarith [A.hr a]) hy
          have hxy : y = x := by
            have h := congrArg (chartInv A a) hy_eq
            rwa [chartInv_chartMap A a h4y, chartInv_chartMap A a h4x] at h
          exact hx (hxy ▸ hy)
        rw [hχ_zero a hnot, zero_mul]
      · rfl
    have hga_supp : Function.support g_a ⊆ closedBall 0 ((33 / 32) * A.r a) := by
      intro x hx
      by_contra hnot
      exact hx (hga_zero hnot)
    let prodH : HolderSpace α (chartBall A a) ℝ := (ofSmooth0 A hα1 (χ a)).1 a * f.1 a
    have hprod_eq (x : chartBall A a) : g_a x.1 = prodH x := by
      simp only [g_a, x.2, ↓reduceIte, prodH, HolderSpace.mul_apply, ofSmooth0_apply,
        evalM0_chartMap]
    let M_a : ℝ := ‖prodH‖
    have hMa0 : 0 ≤ M_a := norm_nonneg _
    have hga_bd (x : EuclideanSpace ℝ (Fin (2 * n))) : |g_a x| ≤ M_a := by
      by_cases hx : x ∈ chartBall A a
      · rw [hprod_eq ⟨x, hx⟩, ← Real.norm_eq_abs]; exact prodH.norm_apply_le _
      · simp only [g_a, hx, ↓reduceIte, abs_zero]; exact hMa0
    let δ_gap : ℝ := (3 / 32) * A.r a
    have hδ_gap : 0 < δ_gap := by dsimp only [δ_gap]; linarith [A.hr a]
    let H_a : ℝ≥0 := ‖prodH‖₊ + M_a.toNNReal * (δ_gap ^ (-(α : ℝ))).toNNReal
    have hga_hol : HolderWith H_a α g_a := by
      rw [← holderOnWith_univ, holderOnWith_iff_dist_le]
      intro x _ y _
      by_cases hx : x ∈ chartBall A a
      · by_cases hy : y ∈ chartBall A a
        · rw [hprod_eq ⟨x, hx⟩, hprod_eq ⟨y, hy⟩]
          have h1 := prodH.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
          have hle : (‖prodH‖₊ : ℝ) ≤ (H_a : ℝ) := by
            dsimp only [H_a]; push_cast; exact le_add_of_nonneg_right (by positivity)
          calc dist (prodH ⟨x, hx⟩) (prodH ⟨y, hy⟩)
              ≤ (‖prodH‖₊ : ℝ) * dist x y ^ (α : ℝ) := by
                  simpa [Subtype.dist_eq] using h1
            _ ≤ (H_a : ℝ) * dist x y ^ (α : ℝ) := by gcongr
        · by_cases hx33 : x ∈ closedBall 0 ((33 / 32) * A.r a)
          · have hdist : δ_gap ≤ dist x y := by
              have hnx : ‖x‖ ≤ (33 / 32) * A.r a := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hx33
              have hny : (9 / 8) * A.r a < ‖y‖ := by
                simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
              have htri : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
                simpa [sub_add_cancel] using norm_add_le (y - x) x
              rw [dist_comm, dist_eq_norm]
              dsimp only [δ_gap]; linarith
            have h1_le : (1 : ℝ) ≤ δ_gap ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
              calc (1 : ℝ) = δ_gap ^ (-(α : ℝ)) * δ_gap ^ (α : ℝ) := by
                      rw [← Real.rpow_add hδ_gap, neg_add_cancel, Real.rpow_zero]
                _ ≤ δ_gap ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr
            have hgy0 : g_a y = 0 := by simp only [g_a, hy, ↓reduceIte]
            have hH_ge : M_a * δ_gap ^ (-(α : ℝ)) ≤ (H_a : ℝ) := by
              dsimp only [H_a]; push_cast
              rw [Real.coe_toNNReal _ hMa0, Real.coe_toNNReal _ (by positivity)]
              exact le_add_of_nonneg_left (by positivity)
            rw [hgy0, Real.dist_eq, sub_zero]
            calc |g_a x| ≤ M_a := hga_bd x
              _ = M_a * 1 := (mul_one _).symm
              _ ≤ M_a * (δ_gap ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
              _ = (M_a * δ_gap ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) := by ring
              _ ≤ (H_a : ℝ) * dist x y ^ (α : ℝ) := by gcongr
          · have hgy0 : g_a y = 0 := by simp only [g_a, hy, ↓reduceIte]
            rw [hga_zero hx33, hgy0, dist_self]; positivity
      · by_cases hy33 : y ∈ closedBall 0 ((33 / 32) * A.r a)
        · have hdist : δ_gap ≤ dist x y := by
            have hny : ‖y‖ ≤ (33 / 32) * A.r a := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hy33
            have hnx : (9 / 8) * A.r a < ‖x‖ := by
              simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hx
            have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - y) y
            rw [dist_eq_norm]
            dsimp only [δ_gap]; linarith
          have h1_le : (1 : ℝ) ≤ δ_gap ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
            calc (1 : ℝ) = δ_gap ^ (-(α : ℝ)) * δ_gap ^ (α : ℝ) := by
                    rw [← Real.rpow_add hδ_gap, neg_add_cancel, Real.rpow_zero]
              _ ≤ δ_gap ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by gcongr
          have hgx0 : g_a x = 0 := by simp only [g_a, hx, ↓reduceIte]
          have hH_ge : M_a * δ_gap ^ (-(α : ℝ)) ≤ (H_a : ℝ) := by
            dsimp only [H_a]; push_cast
            rw [Real.coe_toNNReal _ hMa0, Real.coe_toNNReal _ (by positivity)]
            exact le_add_of_nonneg_left (by positivity)
          rw [hgx0, Real.dist_eq, zero_sub, abs_neg]
          calc |g_a y| ≤ M_a := hga_bd y
            _ = M_a * 1 := (mul_one _).symm
            _ ≤ M_a * (δ_gap ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
            _ = (M_a * δ_gap ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) := by ring
            _ ≤ (H_a : ℝ) * dist x y ^ (α : ℝ) := by gcongr
        · have hgx0 : g_a x = 0 := by simp only [g_a, hx, ↓reduceIte]
          rw [hgx0, hga_zero hy33, dist_self]; positivity
    let δ_conv : ℝ := (1 / 32) * A.r a
    have hδ_conv : 0 < δ_conv := by dsimp only [δ_conv]; linarith [A.hr a]
    let ρ (k : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (2 * n))) :=
      ContDiffBump.shrinking hδ_conv k
    let h_a (k : ℕ) : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := (ρ k).normed volume ⋆ g_a
    have h_cd (k : ℕ) : ContDiff ℝ ∞ (h_a k) :=
      (ρ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (ρ k).contDiff_normed (hga_hol.continuous hα).locallyIntegrable
    have h_supp (k : ℕ) : Function.support (h_a k) ⊆ closedBall 0 ((17 / 16) * A.r a) := by
      have hts : tsupport g_a ⊆ closedBall 0 ((33 / 32) * A.r a) :=
        closure_minimal hga_supp isClosed_closedBall
      have hρ_le : (ρ k).rOut ≤ δ_conv := by
        rw [ContDiffBump.rOut_shrinking]
        exact div_le_self hδ_conv.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
      intro x hx
      rcases (ρ k).tsupport_normed_convolution_subset (μ := volume) (subset_tsupport _ hx) with
        ⟨u, hu, v, hv, rfl⟩
      rw [Metric.mem_closedBall] at hu ⊢
      have hhv := Metric.mem_closedBall.mp (hts hv)
      calc dist (u + v) 0 = dist (u + v) (0 + 0) := by rw [zero_add]
        _ ≤ dist u 0 + dist v 0 := dist_add_add_le _ _ _ _
        _ ≤ δ_conv + (33 / 32) * A.r a := add_le_add (hu.trans hρ_le) hhv
        _ = (17 / 16) * A.r a := by dsimp only [δ_conv]; ring
    have h_hol (k : ℕ) : HolderWith H_a α (h_a k) := by
      have hInt : ∫ z, ‖(ρ k).normed volume z‖ = 1 := by
        have heq : (fun z ↦ ‖(ρ k).normed volume z‖) = (ρ k).normed volume := by
          funext z; exact Real.norm_of_nonneg ((ρ k).nonneg_normed z)
        rw [heq]; exact (ρ k).integral_normed
      have h1 := holderWith_integral_kernel_smul_sub (μ := volume)
        (ρ k).integrable_normed hα hga_hol
      have heq : h_a k = fun w ↦ ∫ z, (ρ k).normed volume z • g_a (w - z) := by
        funext w; dsimp only [h_a]; rw [convolution_def]; rfl
      rw [heq]
      simpa only [hInt, Real.toNNReal_one, one_mul] using h1
    have h_bd (k : ℕ) (x : EuclideanSpace ℝ (Fin (2 * n))) : |h_a k x| ≤ M_a := by
      rw [← Real.norm_eq_abs]
      exact (ρ k).norm_normed_convolution_le (fun z ↦ by rw [Real.norm_eq_abs]; exact hga_bd z) x
    have h_tend : TendstoUniformly h_a g_a atTop :=
      ContDiffBump.tendstoUniformly_normed_convolution
        (ContDiffBump.tendsto_rOut_shrinking hδ_conv) (hga_hol.uniformContinuous hα)
    obtain ⟨B_a, hBa0, hBa⟩ :=
      exists_pushChartFun_atlasHolder0_bound A hα1 a hMa0 (H_a := H_a)
    let ψSeq (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      pushChartFun A a (h_cd k)
        ((h_supp k).trans (closedBall_subset_closedBall (by linarith [A.hr a])))
    refine ⟨ψSeq, B_a, hBa0,
      fun k ↦ hBa (h_cd k) (h_supp k) (h_bd k) (h_hol k), fun q ↦ ?_⟩
    by_cases hq : q ∈ chartMap A a '' closedBall 0 (4 * A.r a)
    · obtain ⟨x, hx, rfl⟩ := hq
      have heq (k : ℕ) : ψSeq k (chartMap A a x) = h_a k x :=
        pushChartFun_apply_chartMap A a (h_cd k) _ hx
      have hga_eq : g_a x = χ a (chartMap A a x) * evalM0 f (chartMap A a x) := by
        dsimp only [g_a]
        split_ifs with hxcb
        · rfl
        · have hnot : chartMap A a x ∉ chartMap A a '' closedBall 0 ((33 / 32) * A.r a) := by
            rintro ⟨y, hy, hy_eq⟩
            have h4y : y ∈ closedBall 0 (4 * A.r a) :=
              closedBall_subset_closedBall (by linarith [A.hr a]) hy
            have hxy : y = x := by
              have h := congrArg (chartInv A a) hy_eq
              rwa [chartInv_chartMap A a h4y, chartInv_chartMap A a hx] at h
            exact hxcb (closedBall_subset_closedBall (by linarith [A.hr a]) (hxy ▸ hy))
          rw [hχ_zero a hnot, zero_mul]
      rw [← hga_eq]
      simpa only [heq] using h_tend.tendsto_at x
    · have hnot17 : q ∉ chartMap A a '' closedBall 0 ((17 / 16) * A.r a) :=
        fun h ↦ hq ((image_mono (closedBall_subset_closedBall (by linarith [A.hr a]))) h)
      have hnot33 : q ∉ chartMap A a '' closedBall 0 ((33 / 32) * A.r a) :=
        fun h ↦ hq ((image_mono (closedBall_subset_closedBall (by linarith [A.hr a]))) h)
      have h0 (k : ℕ) : ψSeq k q = 0 :=
        pushChartFun_apply_of_not_mem A a (h_cd k) _ (h_supp k) hnot17
      rw [hχ_zero a hnot33, zero_mul]
      simpa only [h0] using tendsto_const_nhds
  choose ψSeq B_a hBa0 hBa_bd hBa_tend using hpiece
  let fSeq (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun q ↦ ∑ a : Fin A.N, ψSeq a k q,
      contMDiff_finset_sum_aux Finset.univ fun a _ ↦ (ψSeq a k).contMDiff⟩
  refine ⟨fSeq, ∑ a : Fin A.N, B_a a, Finset.sum_nonneg fun a _ ↦ hBa0 a,
    fun k ↦ ?_, fun q ↦ ?_⟩
  · have hsum_eq : ofSmooth0 A hα1 (fSeq k) = ∑ a : Fin A.N, ofSmooth0 A hα1 (ψSeq a k) := by
      refine ext_evalM0 fun q ↦ ?_
      rw [evalM0_ofSmooth0]
      change ∑ a : Fin A.N, ψSeq a k q = _
      obtain ⟨b, y, hy, rfl⟩ := A.hcov q
      have hy' : y ∈ chartBall A b :=
        ball_subset_closedBall (ball_subset_ball (by linarith [A.hr b]) hy)
      rw [evalM0_chartMap _ b ⟨y, hy'⟩]
      have h1 : (∑ a : Fin A.N, ofSmooth0 A hα1 (ψSeq a k)).1 b ⟨y, hy'⟩ =
          ∑ a : Fin A.N, (ofSmooth0 A hα1 (ψSeq a k)).1 b ⟨y, hy'⟩ := by
        let ev : AtlasHolder0 A α →L[ℝ] ℝ :=
          (HolderSpace.evalCLM ⟨y, hy'⟩).comp
            ((ContinuousLinearMap.proj (R := ℝ) b).comp (atlasHolder0Submodule A α).subtypeL)
        have hm := map_sum ev (fun a ↦ ofSmooth0 A hα1 (ψSeq a k)) Finset.univ
        simpa only [ev, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, proj_apply,
          HolderSpace.evalCLM_apply] using hm
      rw [h1]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (ofSmooth0_apply A hα1 (ψSeq a k) b ⟨y, hy'⟩).symm
    rw [hsum_eq]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ hBa_bd a k)
  · have hsum_f : evalM0 f q = ∑ a : Fin A.N, χ a q * evalM0 f q := by
      rw [← Finset.sum_mul, hχ_sum q, one_mul]
    rw [hsum_f]
    exact tendsto_finset_sum_aux Finset.univ fun a _ ↦ hBa_tend a q

/-! ### Section 2: Surjectivity and Banach Isomorphism `linearizedMAEquiv` -/

/-- Helper: passing a `HolderOnWith` bound through a pointwise limit. -/
private theorem holderOnWith_of_tendsto_pointwise {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {α C : ℝ≥0} {s : Set X} {gSeq : ℕ → X → Y} {g₀ : X → Y}
    (hhol : ∀ k, HolderOnWith C α (gSeq k) s)
    (htend : ∀ x ∈ s, Tendsto (fun k ↦ gSeq k x) atTop (𝓝 (g₀ x))) :
    HolderOnWith C α g₀ s := by
  rw [holderOnWith_iff_dist_le]
  intro x hx y hy
  exact le_of_tendsto ((htend x hx).dist (htend y hy))
    (Filter.Eventually.of_forall fun k ↦ (holderOnWith_iff_dist_le.mp (hhol k)) x hx y hy)

/-- Helper: passing a segment-integral FTC identity through uniform convergence on `closedBall`. -/
private theorem segment_integral_of_tendstoUniformlyOn {V₀ Y : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R M : ℝ} {fSeq : ℕ → V₀ → Y} {gSeq : ℕ → V₀ → V₀ →L[ℝ] Y}
    {f₀ : V₀ → Y} {g₀ : V₀ → V₀ →L[ℝ] Y}
    (hf : TendstoUniformlyOn fSeq f₀ atTop (closedBall 0 R))
    (hg : TendstoUniformlyOn gSeq g₀ atTop (closedBall 0 R))
    (hg_cont : ∀ k, ContinuousOn (gSeq k) (closedBall 0 R))
    (hg_bd : ∀ k, ∀ z ∈ closedBall (0 : V₀) R, ‖gSeq k z‖ ≤ M)
    (hseg : ∀ k (x y : closedBall (0 : V₀) R),
      fSeq k y.1 - fSeq k x.1 = ∫ t in (0 : ℝ)..1, gSeq k (segPt x y t).1 (y.1 - x.1))
    (x y : closedBall (0 : V₀) R) :
    f₀ y.1 - f₀ x.1 = ∫ t in (0 : ℝ)..1, g₀ (segPt x y t).1 (y.1 - x.1) := by
  have hL : Tendsto (fun k ↦ fSeq k y.1 - fSeq k x.1) atTop (𝓝 (f₀ y.1 - f₀ x.1)) :=
    (hf.tendsto_at y.2).sub (hf.tendsto_at x.2)
  have hR : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, gSeq k (segPt x y t).1 (y.1 - x.1))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, g₀ (segPt x y t).1 (y.1 - x.1))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M * ‖y.1 - x.1‖) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall fun k ↦
        ((ContinuousLinearMap.apply ℝ Y (y.1 - x.1)).continuous.comp
          ((hg_cont k).comp_continuous (continuous_subtype_val.comp (continuous_segPt x y))
            fun t ↦ (segPt x y t).2)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun k ↦ ae_of_all _ fun t _ ↦
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hg_bd k _ (segPt x y t).2) (norm_nonneg _))
    · exact ae_of_all _ fun t _ ↦
        ((ContinuousLinearMap.apply ℝ Y (y.1 - x.1)).continuous.tendsto _).comp
          (hg.tendsto_at (segPt x y t).2)
  have hEq : (fun k ↦ fSeq k y.1 - fSeq k x.1) =
      fun k ↦ ∫ t in (0 : ℝ)..1, gSeq k (segPt x y t).1 (y.1 - x.1) :=
    funext fun k ↦ hseg k x y
  rw [hEq] at hL
  exact tendsto_nhds_unique hL hR

/-- Arzelà–Ascoli compactness in `AtlasHolder2 A α`: any sequence of smooth functions with
uniformly bounded `AtlasHolder2 A α` norms admits a subsequence converging pointwise in value and
second derivative to an element `u_lim : AtlasHolder2 A α`. -/
private theorem exists_limit_atlasHolder2_of_smooth_seq [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ} (A : AyHolAtlas E M n)
    {α : ℝ≥0} (hα : 0 < α) (hα_le : α ≤ 1)
    (uSeq : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {M_bd : ℝ} (hM_bd0 : 0 ≤ M_bd)
    (hw_bd : ∀ k : ℕ, ‖ofSmooth2 A hα_le (uSeq k)‖ ≤ M_bd) :
    ∃ (ι : ℕ → ℕ) (u_lim : AtlasHolder2 A α), StrictMono ι ∧
      ∀ (a : Fin A.N) (x : chartBall A a),
        Tendsto (fun k ↦ uSeq (ι k) (chartMap A a x.1)) atTop (𝓝 ((u_lim.1 a).1 x)) ∧
        Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (fun y ↦ uSeq (ι k) (chartMap A a y))) x.1) atTop
          (𝓝 ((u_lim.1 a).2.2 x)) := by
  let H_bd : ℝ≥0 := M_bd.toNNReal
  let uChart : ℕ → Fin A.N → EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    fun k a x ↦ uSeq k (chartMap A a x)
  have huChart_eq (k : ℕ) (a : Fin A.N) :
      uChart k a = evalM2 (ofSmooth2 A hα_le (uSeq k)) ∘ chartMap A a := by
    funext x; simp [uChart]
  have hjet_bd (k : ℕ) (a : Fin A.N) :
      ‖((ofSmooth2 A hα_le (uSeq k)).1 a).1‖ ≤ M_bd ∧
      ‖((ofSmooth2 A hα_le (uSeq k)).1 a).2.1‖ ≤ M_bd ∧
      ‖((ofSmooth2 A hα_le (uSeq k)).1 a).2.2‖ ≤ M_bd := by
    have hpi : ‖(ofSmooth2 A hα_le (uSeq k)).1 a‖ ≤ M_bd :=
      (norm_le_pi_norm _ a).trans ((Submodule.norm_coe _).le.trans (hw_bd k))
    exact ⟨(_root_.norm_fst_le _).trans hpi,
      (_root_.norm_fst_le _).trans ((_root_.norm_snd_le _).trans hpi),
      (_root_.norm_snd_le _).trans ((_root_.norm_snd_le _).trans hpi)⟩
  have hhol0_k (k : ℕ) (a : Fin A.N) : HolderOnWith H_bd α (uChart k a) (chartBall A a) := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have h1 :=
      ((ofSmooth2 A hα_le (uSeq k)).1 a).1.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    have h2 : ‖((ofSmooth2 A hα_le (uSeq k)).1 a).1‖ ≤ (H_bd : ℝ) := by
      rw [Real.coe_toNNReal _ hM_bd0]; exact (hjet_bd k a).1
    have h3 : uChart k a x = ((ofSmooth2 A hα_le (uSeq k)).1 a).1 ⟨x, hx⟩ :=
      (ofSmooth2_apply_fst A hα_le (uSeq k) a ⟨x, hx⟩).symm
    have h4 : uChart k a y = ((ofSmooth2 A hα_le (uSeq k)).1 a).1 ⟨y, hy⟩ :=
      (ofSmooth2_apply_fst A hα_le (uSeq k) a ⟨y, hy⟩).symm
    rw [h3, h4]
    exact (by simpa [Subtype.dist_eq] using h1 : dist _ _ ≤ _).trans (by gcongr)
  have hhol1_k (k : ℕ) (a : Fin A.N) :
      HolderOnWith H_bd α (fderiv ℝ (uChart k a)) (chartBall A a) := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have h1 :=
      ((ofSmooth2 A hα_le (uSeq k)).1 a).2.1.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    have h2 : ‖((ofSmooth2 A hα_le (uSeq k)).1 a).2.1‖ ≤ (H_bd : ℝ) := by
      rw [Real.coe_toNNReal _ hM_bd0]; exact (hjet_bd k a).2.1
    rw [huChart_eq k a, ← (deriv_and_hess_eq_on_chartBall _ a ⟨x, hx⟩).1,
      ← (deriv_and_hess_eq_on_chartBall _ a ⟨y, hy⟩).1]
    exact (by simpa [Subtype.dist_eq] using h1 : dist _ _ ≤ _).trans (by gcongr)
  have hhol2_k (k : ℕ) (a : Fin A.N) :
      HolderOnWith H_bd α (fderiv ℝ (fderiv ℝ (uChart k a))) (chartBall A a) := by
    rw [holderOnWith_iff_dist_le]
    intro x hx y hy
    have h1 :=
      ((ofSmooth2 A hα_le (uSeq k)).1 a).2.2.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    have h2 : ‖((ofSmooth2 A hα_le (uSeq k)).1 a).2.2‖ ≤ (H_bd : ℝ) := by
      rw [Real.coe_toNNReal _ hM_bd0]; exact (hjet_bd k a).2.2
    rw [huChart_eq k a, ← (deriv_and_hess_eq_on_chartBall _ a ⟨x, hx⟩).2,
      ← (deriv_and_hess_eq_on_chartBall _ a ⟨y, hy⟩).2]
    exact (by simpa [Subtype.dist_eq] using h1 : dist _ _ ≤ _).trans (by gcongr)
  obtain ⟨ι, u₀, v₀, w₀, hι, hlim⟩ := exists_subseq_c2_tendsto_fin_of_c2alpha_bound A.N
    (U := fun a ↦ chartBigBall A a) (fun _ ↦ isOpen_ball)
    (x₀ := fun _ ↦ 0) (R := fun a ↦ (9 / 8) * A.r a) (fun a ↦ by linarith [A.hr a])
    (fun a ↦ chartBall_subset_bigBall A a) hα hα_le hM_bd0 (H := H_bd) (u := uChart)
    (fun k a ↦ by rw [huChart_eq k a]; exact contDiffOn_bigBall_evalM2 _ a)
    (fun k a x hx ↦ by
      rw [huChart_eq k a]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [Function.comp_apply]
        rw [← Real.norm_eq_abs, evalM2_chartMap _ a ⟨x, hx⟩]
        exact (((ofSmooth2 A hα_le (uSeq k)).1 a).1.norm_apply_le _).trans (hjet_bd k a).1
      · rw [← (deriv_and_hess_eq_on_chartBall _ a ⟨x, hx⟩).1]
        exact (((ofSmooth2 A hα_le (uSeq k)).1 a).2.1.norm_apply_le _).trans (hjet_bd k a).2.1
      · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
          ← (deriv_and_hess_eq_on_chartBall _ a ⟨x, hx⟩).2]
        exact (((ofSmooth2 A hα_le (uSeq k)).1 a).2.2.norm_apply_le _).trans (hjet_bd k a).2.2)
    (fun k a ↦ (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two _).mp (hhol2_k k a))
  have hu₀_hol (a : Fin A.N) : HolderOnWith H_bd α (u₀ a) (chartBall A a) :=
    holderOnWith_of_tendsto_pointwise (fun k ↦ hhol0_k (ι k) a)
      (fun x hx ↦ (hlim a).1.tendsto_at hx)
  have hv₀_hol (a : Fin A.N) : HolderOnWith H_bd α (v₀ a) (chartBall A a) :=
    holderOnWith_of_tendsto_pointwise (fun k ↦ hhol1_k (ι k) a)
      (fun x hx ↦ (hlim a).2.1.tendsto_at hx)
  have hw₀_hol (a : Fin A.N) : HolderOnWith H_bd α (w₀ a) (chartBall A a) :=
    holderOnWith_of_tendsto_pointwise (fun k ↦ hhol2_k (ι k) a)
      (fun x hx ↦ (hlim a).2.2.1.tendsto_at hx)
  have hu_lim_mem :
      (fun a : Fin A.N ↦
        (holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
            ((hu₀_hol a).continuousOn hα) (hu₀_hol a),
         holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
            ((hv₀_hol a).continuousOn hα) (hv₀_hol a),
         holderSpaceOfHolderOnWith (isCompact_closedBall _ _)
            ((hw₀_hol a).continuousOn hα) (hw₀_hol a))) ∈ atlasHolder2Submodule A α := by
    rw [mem_atlasHolder2Submodule_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ a₂ x₁ x₂ hov
      simp only [holderSpaceOfHolderOnWith_apply]
      have h1 := (hlim a₁).1.tendsto_at x₁.2
      have h2 := (hlim a₂).1.tendsto_at x₂.2
      have heq : (fun k ↦ uChart (ι k) a₁ x₁.1) = fun k ↦ uChart (ι k) a₂ x₂.1 :=
        funext fun k ↦ by simp only [uChart, hov]
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    · intro a x y
      rw [segmentIntegralCLM_apply]
      simp only [holderSpaceOfHolderOnWith_apply]
      exact segment_integral_of_tendstoUniformlyOn (M := M_bd) (hlim a).1 (hlim a).2.1
        (fun k ↦ (((contDiffOn_bigBall_evalM2
            (ofSmooth2 A hα_le (uSeq (ι k))) a).fderiv_of_isOpen (m := 1)
          isOpen_ball (by norm_num)).continuousOn.mono (chartBall_subset_bigBall A a)).congr
          fun z _ ↦ by rw [huChart_eq (ι k) a])
        (fun k z hz ↦ by
          rw [huChart_eq (ι k) a, ← (deriv_and_hess_eq_on_chartBall _ a ⟨z, hz⟩).1]
          exact (((ofSmooth2 A hα_le (uSeq (ι k))).1 a).2.1.norm_apply_le _).trans
            (hjet_bd (ι k) a).2.1)
        (fun k p q ↦ by
          have hseg := ((mem_atlasHolder2Submodule_iff A α _).mp
            (ofSmooth2 A hα_le (uSeq (ι k))).2).2.1 a p q
          rw [segmentIntegralCLM_apply] at hseg
          rw [huChart_eq (ι k) a]
          simp only [Function.comp_apply, evalM2_chartMap _ a p, evalM2_chartMap _ a q]
          rw [hseg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [← (deriv_and_hess_eq_on_chartBall _ a (segPt p q t)).1])
        x y
    · intro a x y
      rw [segmentIntegralCLM_apply]
      simp only [holderSpaceOfHolderOnWith_apply]
      exact segment_integral_of_tendstoUniformlyOn (M := M_bd) (hlim a).2.1 (hlim a).2.2.1
        (fun k ↦
          ((((contDiffOn_bigBall_evalM2 (ofSmooth2 A hα_le (uSeq (ι k))) a).fderiv_of_isOpen
            (m := 1) isOpen_ball (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball
            le_rfl).mono (chartBall_subset_bigBall A a)).congr
            fun z _ ↦ by rw [huChart_eq (ι k) a])
        (fun k z hz ↦ by
          rw [huChart_eq (ι k) a, ← (deriv_and_hess_eq_on_chartBall _ a ⟨z, hz⟩).2]
          exact (((ofSmooth2 A hα_le (uSeq (ι k))).1 a).2.2.norm_apply_le _).trans
            (hjet_bd (ι k) a).2.2)
        (fun k p q ↦ by
          have hseg := ((mem_atlasHolder2Submodule_iff A α _).mp
            (ofSmooth2 A hα_le (uSeq (ι k))).2).2.2 a p q
          rw [segmentIntegralCLM_apply] at hseg
          rw [huChart_eq (ι k) a, ← (deriv_and_hess_eq_on_chartBall _ a p).1,
            ← (deriv_and_hess_eq_on_chartBall _ a q).1, hseg]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [← (deriv_and_hess_eq_on_chartBall _ a (segPt p q t)).2])
        x y
  refine ⟨ι, ⟨_, hu_lim_mem⟩, hι, fun a x ↦ ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [holderSpaceOfHolderOnWith_apply] using (hlim a).1.tendsto_at x.2
  · simpa only [holderSpaceOfHolderOnWith_apply] using (hlim a).2.2.1.tendsto_at x.2

/-- **Surjectivity of `linearizedMAOp`** onto `AtlasHolder0 A α` for `0 < α < 1`, `lam > 0`,
`n ≥ 1`, whenever `A.b` is the canonical basis `Module.finBasisOfFinrankEq ℂ E hn`. -/
theorem surjective_linearizedMAOp [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective (linearizedMAOp A hσ hφ hα hα1.le lam) := by
  intro f
  have hα_le : α ≤ 1 := hα1.le
  obtain ⟨fSeq, B, hB0, hfSeq_bd, hfSeq_tend⟩ :=
    exists_smooth_approx_atlasHolder0 A hα hα_le f
  have hsolve (k : ℕ) : ∃ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      linearizedMAOp A hσ hφ hα hα_le lam (ofSmooth2 A hα_le ψ) =
        ofSmooth0 A hα_le (fSeq k) := by
    obtain ⟨ψ, hψ, -⟩ := existsUnique_smooth_linearized_mongeAmpere hσ hn hlam hφ (fSeq k)
    refine ⟨ψ, ext_evalM0 fun q ↦ ?_⟩
    rw [evalM0_linearizedMAOp_ofSmooth2, evalM0_ofSmooth0, hb]
    exact hψ q
  choose uSeq huSeq using hsolve
  obtain ⟨C_S, hC_S0, hSch⟩ :=
    exists_schauder_bound_linearizedMAOp hn1 A hσ hφ hα hα1 hlam
  have hw_bd (k : ℕ) : ‖ofSmooth2 A hα_le (uSeq k)‖ ≤ C_S * B := by
    calc ‖ofSmooth2 A hα_le (uSeq k)‖
        ≤ C_S * ‖linearizedMAOp A hσ hφ hα hα_le lam (ofSmooth2 A hα_le (uSeq k))‖ :=
            hSch (ofSmooth2 A hα_le (uSeq k))
      _ = C_S * ‖ofSmooth0 A hα_le (fSeq k)‖ := by rw [huSeq k]
      _ ≤ C_S * B := mul_le_mul_of_nonneg_left (hfSeq_bd k) hC_S0
  obtain ⟨ι, u_lim, hι, hlim⟩ :=
    exists_limit_atlasHolder2_of_smooth_seq A hα hα_le uSeq (mul_nonneg hC_S0 hB0) hw_bd
  refine ⟨u_lim, ext_evalM0 fun q ↦ ?_⟩
  obtain ⟨a, y, hy, rfl⟩ := A.hcov q
  have hy' : y ∈ chartBall A a :=
    ball_subset_closedBall (ball_subset_ball (by linarith [A.hr a]) hy)
  change evalM0 (linearizedMAOp A hσ hφ hα hα_le lam u_lim)
      (chartMap A a (⟨y, hy'⟩ : chartBall A a).1) =
    evalM0 f (chartMap A a (⟨y, hy'⟩ : chartBall A a).1)
  rw [evalM0_chartMap _ a ⟨y, hy'⟩, linearizedMAOp_apply, linearizedChartCLM_eval]
  have hlevi_eq (w : AtlasHolder2 A α) (r p : Fin n) :
      leviEntryCLM A α a r p w ⟨y, hy'⟩ = leviEntryMap r p ((w.1 a).2.2 ⟨y, hy'⟩) := by
    rw [leviEntryCLM_apply, ← leviEntryMap_fderiv_fderiv
      ((contDiffOn_bigBall_evalM2 w a).contDiffAt
        (isOpen_ball.mem_nhds (chartBall_subset_bigBall A a hy'))),
      ← (deriv_and_hess_eq_on_chartBall w a ⟨y, hy'⟩).2]
  simp_rw [hlevi_eq]
  have htend_L : Tendsto (fun k ↦
      (∑ p : Fin n, ∑ r : Fin n,
        (chartMetricInvHolder A hσ hφ hα hα_le a p r ⟨y, hy'⟩ *
          ((2 : ℝ) • leviEntryMap r p
            (fderiv ℝ (fderiv ℝ (fun z ↦ uSeq (ι k) (chartMap A a z))) y))).re) -
      lam * uSeq (ι k) (chartMap A a y)) atTop
      (𝓝 ((∑ p : Fin n, ∑ r : Fin n,
        (chartMetricInvHolder A hσ hφ hα hα_le a p r ⟨y, hy'⟩ *
          ((2 : ℝ) • leviEntryMap r p ((u_lim.1 a).2.2 ⟨y, hy'⟩))).re) -
      lam * (u_lim.1 a).1 ⟨y, hy'⟩)) := by
    refine (tendsto_finset_sum_aux Finset.univ fun p _ ↦
      tendsto_finset_sum_aux Finset.univ fun r _ ↦ ?_).sub
        (tendsto_const_nhds.mul (hlim a ⟨y, hy'⟩).1)
    have h2 := ((leviEntryMap r p).continuous.tendsto _).comp (hlim a ⟨y, hy'⟩).2
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.smul h2))
  have hterm_eq (k : ℕ) :
      (∑ p : Fin n, ∑ r : Fin n,
        (chartMetricInvHolder A hσ hφ hα hα_le a p r ⟨y, hy'⟩ *
          ((2 : ℝ) • leviEntryMap r p
            (fderiv ℝ (fderiv ℝ (fun z ↦ uSeq (ι k) (chartMap A a z))) y))).re) -
      lam * uSeq (ι k) (chartMap A a y) = fSeq (ι k) (chartMap A a y) := by
    have h1 := linearizedChartCLM_eval A hσ hφ hα hα_le lam a
      (ofSmooth2 A hα_le (uSeq (ι k))) ⟨y, hy'⟩
    simp_rw [hlevi_eq] at h1
    have h2 : linearizedChartCLM A hσ hφ hα hα_le lam a (ofSmooth2 A hα_le (uSeq (ι k)))
        ⟨y, hy'⟩ = fSeq (ι k) (chartMap A a y) := by
      rw [← linearizedMAOp_apply, huSeq (ι k), ofSmooth0_apply]
    rw [h2] at h1
    have hfn : (fun z ↦ uSeq (ι k) (chartMap A a z)) =
        evalM2 (ofSmooth2 A hα_le (uSeq (ι k))) ∘ chartMap A a := by
      funext z; simp
    rw [hfn, ← (deriv_and_hess_eq_on_chartBall _ a ⟨y, hy'⟩).2,
      ← ofSmooth2_apply_fst A hα_le (uSeq (ι k)) a ⟨y, hy'⟩]
    exact h1.symm
  simp_rw [hterm_eq] at htend_L
  exact tendsto_nhds_unique htend_L ((hfSeq_tend (chartMap A a y)).comp hι.tendsto_atTop)

/-- Bijectivity of `linearizedMAOp` on `AtlasHolder2 A α → AtlasHolder0 A α`. -/
private theorem bijective_linearizedMAOp [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) :
    Function.Bijective (linearizedMAOp A hσ hφ hα hα1.le lam) := by
  refine ⟨fun u v huv ↦ ?_, surjective_linearizedMAOp hn hn1 A hb hσ hφ hα hα1 hlam⟩
  obtain ⟨C, _, hC⟩ := exists_schauder_bound_linearizedMAOp hn1 A hσ hφ hα hα1 hlam
  have hdiff : linearizedMAOp A hσ hφ hα hα1.le lam (u - v) = 0 := by
    rw [map_sub, huv, sub_self]
  have hnorm : ‖u - v‖ ≤ 0 := by
    have h1 := hC (u - v)
    rw [hdiff, norm_zero, mul_zero] at h1
    exact h1
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

/-- **Banach-space isomorphism** `linearizedMAEquiv : AtlasHolder2 A α ≃L[ℝ] AtlasHolder0 A α`
for the linearized complex Monge–Ampère operator at a smooth Kähler potential `φ`. -/
def linearizedMAEquiv [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam) :
    AtlasHolder2 A α ≃L[ℝ] AtlasHolder0 A α :=
  let L := linearizedMAOp A hσ hφ hα hα1.le lam
  let hSch := exists_schauder_bound_linearizedMAOp hn1 A hσ hφ hα hα1 hlam
  let e : AtlasHolder2 A α ≃ₗ[ℝ] AtlasHolder0 A α :=
    LinearEquiv.ofBijective L.toLinearMap
      (bijective_linearizedMAOp hn hn1 A hb hσ hφ hα hα1 hlam)
  ContinuousLinearEquiv.equivOfInverse L
    (LinearMap.mkContinuous e.symm.toLinearMap hSch.choose fun f ↦ by
      have h1 : L (e.symm f) = f := e.apply_symm_apply f
      have h2 := hSch.choose_spec.2 (e.symm f)
      rw [h1] at h2
      exact h2)
    (fun u ↦ e.symm_apply_apply u)
    (fun f ↦ e.apply_symm_apply f)

@[simp]
theorem linearizedMAEquiv_apply [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    (A : AyHolAtlas E M n) (hb : A.b = Module.finBasisOfFinrankEq ℂ E hn)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam : ℝ} (hlam : 0 < lam)
    (u : AtlasHolder2 A α) :
    linearizedMAEquiv hn hn1 A hb hσ hφ hα hα1 hlam u =
      linearizedMAOp A hσ hφ hα hα1.le lam u := by
  dsimp only [linearizedMAEquiv]
  exact ContinuousLinearEquiv.equivOfInverse_apply _ _ _ _ u

end EquivSection

end TauCeti.MongeAmpere
