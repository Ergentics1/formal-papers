/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.YauChartHessian

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Openness of the Continuity Path for the Complex Monge–Ampère Equation

This module establishes the openness half of the continuity method for Yau's solution of the
Calabi conjecture on a compact connected Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`:

1. **Autonomous Nemytskii `HasStrictFDerivAt` on `HolderSpace`** (`holderComp`,
   `hasStrictFDerivAt_holderComp`): composing a `C²` map `g : E → ℝ` with a `HolderSpace` map on
   a small ball around `0` is strictly Fréchet differentiable at `0` with derivative
   `HolderSpace.compLeftL L`.
2. **Openness of the continuity set** (`mongeAmpereContinuitySet`,
   `isOpen_mongeAmpereContinuitySet`): applies the Banach-space Inverse Function Theorem to the
   global Monge–Ampère operator centered at a solution `(φ₀, c₀)` using `laplaceAddAvgCLE`
   and upgrades the resulting `C^{2,α}` perturbation to a smooth Kähler potential via
   `contMDiff_of_mongeAmpere_holder`.
-/

public section
noncomputable section

open Bundle ContinuousLinearMap FiberBundle Filter Finset Matrix Metric Set TopologicalSpace
  Topology
open scoped ComplexOrder ContDiff Manifold Matrix Matrix.Norms.Elementwise NNReal
  TauCeti.ComplexManifold

namespace TauCeti

/-- The continuity-path parameter set of `t : ℝ` for which `(σ + i∂∂̄ φ)^n = e^{t F + c} σ^n`
admits a smooth Kähler potential `φ` and real constant `c`. -/
def mongeAmpereContinuitySet {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (n : ℕ) (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Set ℝ :=
  {t : ℝ | ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
    (σ.perturbedForm φ).IsKahlerForm E ∧
    ∀ x : M, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (t * F x + c) • (σ.wedgePow n).1 x}

@[simp]
theorem mem_mongeAmpereContinuitySet {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {n : ℕ} {F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} {t : ℝ} :
    t ∈ mongeAmpereContinuitySet σ n F ↔
      ∃ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ),
        (σ.perturbedForm φ).IsKahlerForm E ∧
        ∀ x : M, ((σ.perturbedForm φ).wedgePow n).1 x =
          Real.exp (t * F x + c) • (σ.wedgePow n).1 x :=
  Iff.rfl

/-! ### Part 1: Autonomous Nemytskii `HasStrictFDerivAt` on `HolderSpace` -/

section HolderNemytskii

private lemma exists_bound_and_lipschitz_of_contDiffOn_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiffOn ℝ 2 g (ball 0 R)) :
    ∃ (M₀ : ℝ) (M₁ : ℝ≥0), 0 ≤ M₀ ∧
      (∀ z ∈ closedBall (0 : E) (R / 2), ‖g z‖ ≤ M₀) ∧
      (∀ a ∈ closedBall (0 : E) (R / 2), ∀ b ∈ closedBall (0 : E) (R / 2),
        ‖g a - g b‖ ≤ (M₁ : ℝ) * ‖a - b‖) := by
  have hK_sub : closedBall (0 : E) (R / 2) ⊆ ball (0 : E) R :=
    closedBall_subset_ball (by linarith)
  have hK_comp : IsCompact (closedBall (0 : E) (R / 2)) := isCompact_closedBall 0 (R / 2)
  have hg_cont : ContinuousOn (fun z ↦ ‖g z‖) (closedBall (0 : E) (R / 2)) :=
    (hg.continuousOn.mono hK_sub).norm
  obtain ⟨B₀, hB₀⟩ := (hK_comp.image_of_continuousOn hg_cont).bddAbove
  have hdg_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ g z‖) (closedBall (0 : E) (R / 2)) := by
    have h1 : ContinuousOn (fderivWithin ℝ g (ball 0 R)) (ball 0 R) :=
      (hg.fderivWithin isOpen_ball.uniqueDiffOn (m := 1)
        (by simp [one_add_one_eq_two])).continuousOn
    exact ((h1.mono hK_sub).congr fun z hz ↦
      (fderivWithin_of_isOpen isOpen_ball (hK_sub hz)).symm).norm
  obtain ⟨B₁, hB₁⟩ := (hK_comp.image_of_continuousOn hdg_cont).bddAbove
  let M₀ : ℝ := max 0 B₀
  let M₁ : ℝ≥0 := (max 0 B₁).toNNReal
  refine ⟨M₀, M₁, le_max_left _ _, fun z hz ↦ (hB₀ ⟨z, hz, rfl⟩).trans (le_max_right _ _),
    fun a ha b hb ↦ ?_⟩
  have hdiff : ∀ z ∈ closedBall (0 : E) (R / 2),
      HasFDerivWithinAt g (fderiv ℝ g z) (closedBall 0 (R / 2)) z := fun z hz ↦
    ((hg.contDiffAt (isOpen_ball.mem_nhds (hK_sub hz))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ z ∈ closedBall (0 : E) (R / 2), ‖fderiv ℝ g z‖ ≤ (M₁ : ℝ) := fun z hz ↦ by
    rw [Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hB₁ ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  simpa [norm_sub_rev] using
    (convex_closedBall (0 : E) (R / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd hb ha

/-- Autonomous Nemytskii composition on the open ball of radius `R / 2` in `HolderSpace`, extended
by `0` outside the ball. -/
private def holderComp {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] {α : ℝ≥0}
    (g : E → ℝ) {R : ℝ} (hR : 0 < R) (hg : ContDiffOn ℝ 2 g (ball 0 R))
    (u : HolderSpace α X E) : HolderSpace α X ℝ := by
  classical
  by_cases hu : ‖u‖ < R / 2
  · have hbd := exists_bound_and_lipschitz_of_contDiffOn_ball hR hg
    let M₀ : ℝ := Classical.choose hbd
    let M₁ : ℝ≥0 := Classical.choose (Classical.choose_spec hbd)
    have hM₀ : ∀ z ∈ closedBall (0 : E) (R / 2), ‖g z‖ ≤ M₀ :=
      (Classical.choose_spec (Classical.choose_spec hbd)).2.1
    have hM₁ : ∀ a ∈ closedBall (0 : E) (R / 2), ∀ b ∈ closedBall (0 : E) (R / 2),
        ‖g a - g b‖ ≤ (M₁ : ℝ) * ‖a - b‖ :=
      (Classical.choose_spec (Classical.choose_spec hbd)).2.2
    have hu_mem : ∀ x : X, u x ∈ closedBall (0 : E) (R / 2) := fun x ↦ by
      rw [mem_closedBall_zero_iff]
      exact (u.norm_apply_le x).trans hu.le
    have hH : HolderWith (M₁ * nnHolderNorm α (u : X → E)) α (fun x ↦ g (u x)) := by
      intro x y
      rw [edist_dist, dist_eq_norm, ENNReal.coe_mul]
      calc ENNReal.ofReal ‖g (u x) - g (u y)‖
          ≤ ENNReal.ofReal ((M₁ : ℝ) * ‖u x - u y‖) :=
            ENNReal.ofReal_le_ofReal (hM₁ (u x) (hu_mem x) (u y) (hu_mem y))
        _ = (M₁ : ENNReal) * edist (u x) (u y) := by
            rw [ENNReal.ofReal_mul M₁.coe_nonneg, ENNReal.ofReal_coe_nnreal,
              ← dist_eq_norm, ← edist_dist]
        _ ≤ (M₁ : ENNReal) * ((nnHolderNorm α (u : X → E) : ENNReal) * edist x y ^ (α : ℝ)) :=
            mul_le_mul_right (u.holderWith x y) _
        _ = (M₁ : ENNReal) * (nnHolderNorm α (u : X → E) : ENNReal) * edist x y ^ (α : ℝ) := by
            ring
    have hcont : Continuous (fun x : X ↦ g (u x)) :=
      (hg.continuousOn.mono (closedBall_subset_ball (by linarith))).comp_continuous
        u.continuous hu_mem
    let bcf : BoundedContinuousFunction X ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ g (u x)) hcont M₀
        fun x ↦ hM₀ (u x) (hu_mem x)
    have hmem : MemHolder α (bcf : X → ℝ) := ⟨M₁ * nnHolderNorm α (u : X → E), hH⟩
    exact HolderSpace.ofBoundedContinuousFunction bcf hmem
  · exact 0

private lemma holderComp_apply {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace X] {α : ℝ≥0}
    (g : E → ℝ) {R : ℝ} (hR : 0 < R) (hg : ContDiffOn ℝ 2 g (ball 0 R))
    {u : HolderSpace α X E} (hu : ‖u‖ < R / 2) (x : X) :
    holderComp g hR hg u x = g (u x) := by
  classical
  dsimp only [holderComp]
  simp only [hu, ↓reduceDIte]
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ x

/-- Strict Fréchet differentiability of the autonomous Nemytskii map `u ↦ g ∘ u` at `0` in
`HolderSpace α X`. -/
private theorem hasStrictFDerivAt_holderComp {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace X] {α : ℝ≥0}
    {g : E → ℝ} {L : E →L[ℝ] ℝ} {R : ℝ} (hR : 0 < R)
    (hg : ContDiffOn ℝ 2 g (ball 0 R)) (hg_deriv : HasFDerivAt g L 0) :
    HasStrictFDerivAt (holderComp (X := X) (α := α) g hR hg) (HolderSpace.compLeftL L) 0 := by
  let r : E → ℝ := fun v ↦ g v - L v
  have hr_cd : ContDiffOn ℝ 2 r (ball 0 R) := hg.sub L.contDiff.contDiffOn
  have hr_d0 : fderiv ℝ r 0 = 0 := by
    have h1 : HasFDerivAt r (L - L) 0 := hg_deriv.sub L.hasFDerivAt
    rw [sub_self] at h1
    exact h1.fderiv
  have hK_sub : closedBall (0 : E) (R / 2) ⊆ ball (0 : E) R :=
    closedBall_subset_ball (by linarith)
  have hK_comp : IsCompact (closedBall (0 : E) (R / 2)) := isCompact_closedBall 0 (R / 2)
  have hdr_cd : ContDiffOn ℝ 1 (fderiv ℝ r) (ball 0 R) :=
    (hr_cd.fderivWithin isOpen_ball.uniqueDiffOn (m := 1)
      (by simp [one_add_one_eq_two])).congr fun z hz ↦
      (fderivWithin_of_isOpen isOpen_ball hz).symm
  have hd2r_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ (fderiv ℝ r) z‖) (closedBall 0 (R / 2)) := by
    have h1 : ContinuousOn (fderivWithin ℝ (fderiv ℝ r) (ball 0 R)) (ball 0 R) :=
      (hdr_cd.fderivWithin isOpen_ball.uniqueDiffOn (m := 0) (by simp)).continuousOn
    exact ((h1.mono hK_sub).congr fun z hz ↦
      (fderivWithin_of_isOpen isOpen_ball (hK_sub hz)).symm).norm
  obtain ⟨B₂, hB₂⟩ := (hK_comp.image_of_continuousOn hd2r_cont).bddAbove
  let M₂ : ℝ := max 0 B₂
  have hM₂_nn : 0 ≤ M₂ := le_max_left _ _
  have hdr_lip : ∀ a ∈ closedBall (0 : E) (R / 2), ∀ b ∈ closedBall (0 : E) (R / 2),
      ‖fderiv ℝ r a - fderiv ℝ r b‖ ≤ M₂ * ‖a - b‖ := fun a ha b hb ↦ by
    have hdiff : ∀ z ∈ closedBall (0 : E) (R / 2),
        HasFDerivWithinAt (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) z) (closedBall 0 (R / 2)) z :=
      fun z hz ↦ ((hdr_cd.contDiffAt (isOpen_ball.mem_nhds (hK_sub hz))).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ z ∈ closedBall (0 : E) (R / 2), ‖fderiv ℝ (fderiv ℝ r) z‖ ≤ M₂ := fun z hz ↦
      (hB₂ ⟨z, hz, rfl⟩).trans (le_max_right _ _)
    simpa [norm_sub_rev] using
      (convex_closedBall (0 : E) (R / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hbd hb
        ha
  have hdr_le : ∀ a ∈ closedBall (0 : E) (R / 2), ‖fderiv ℝ r a‖ ≤ M₂ * ‖a‖ := fun a ha ↦ by
    have h0 : (0 : E) ∈ closedBall (0 : E) (R / 2) := mem_closedBall_self (by positivity)
    simpa [hr_d0] using hdr_lip a ha 0 h0
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let ρ : ℝ := min (R / 4) (c / (3 * M₂ + 1))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (div_pos hc (by positivity))
  have hρ_lt : ρ < R / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hρ_c : 3 * M₂ * ρ ≤ c := by
    have hle : ρ ≤ c / (3 * M₂ + 1) := min_le_right _ _
    have hpos : 0 < 3 * M₂ + 1 := by positivity
    calc 3 * M₂ * ρ ≤ (3 * M₂ + 1) * ρ := by nlinarith
      _ ≤ (3 * M₂ + 1) * (c / (3 * M₂ + 1)) := mul_le_mul_of_nonneg_left hle hpos.le
      _ = c := mul_div_cancel₀ c hpos.ne'
  have hnhds : {p : HolderSpace α X E × HolderSpace α X E | ‖p.1‖ < ρ ∧ ‖p.2‖ < ρ} ∈
      𝓝 ((0 : HolderSpace α X E), (0 : HolderSpace α X E)) := by
    have hopen : IsOpen {p : HolderSpace α X E × HolderSpace α X E | ‖p.1‖ < ρ ∧ ‖p.2‖ < ρ} :=
      (isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    exact hopen.mem_nhds ⟨by simpa using hρ_pos, by simpa using hρ_pos⟩
  filter_upwards [hnhds] with p hp
  rcases p with ⟨U, V⟩
  rcases hp with ⟨hU_lt, hV_lt⟩
  have hU_R : ‖U‖ < R / 2 := hU_lt.trans hρ_lt
  have hV_R : ‖V‖ < R / 2 := hV_lt.trans hρ_lt
  let W : HolderSpace α X ℝ :=
    holderComp g hR hg U - holderComp g hR hg V - HolderSpace.compLeftL L (U - V)
  have hW_apply (x : X) : W x = r (U x) - r (V x) := by
    dsimp only [W, r]
    rw [HolderSpace.sub_apply, HolderSpace.sub_apply, holderComp_apply g hR hg hU_R,
      holderComp_apply g hR hg hV_R, HolderSpace.compLeftL_apply, HolderSpace.sub_apply, map_sub]
    ring
  have hseg_mem (x : X) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      V x + t • (U x - V x) ∈ closedBall (0 : E) ρ := by
    rw [mem_closedBall_zero_iff]
    have hrew : V x + t • (U x - V x) = (1 - t) • V x + t • U x := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hrew]
    calc ‖(1 - t) • V x + t • U x‖
        ≤ ‖(1 - t) • V x‖ + ‖t • U x‖ := norm_add_le _ _
      _ = (1 - t) * ‖V x‖ + t * ‖U x‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * ρ + t * ρ := by
          gcongr
          · exact (V.norm_apply_le x).trans hV_lt.le
          · exact (U.norm_apply_le x).trans hU_lt.le
      _ = ρ := by ring
  have hW_sup (x : X) : ‖W x‖ ≤ (M₂ * ρ) * ‖U - V‖ := by
    rw [hW_apply x]
    have hdiff : ∀ z ∈ closedBall (0 : E) ρ,
        HasFDerivWithinAt r (fderiv ℝ r z) (closedBall 0 ρ) z := fun z hz ↦
      ((hr_cd.contDiffAt (isOpen_ball.mem_nhds (hK_sub (closedBall_subset_closedBall hρ_lt.le hz)))
        ).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ z ∈ closedBall (0 : E) ρ, ‖fderiv ℝ r z‖ ≤ M₂ * ρ := fun z hz ↦
      (hdr_le z (closedBall_subset_closedBall hρ_lt.le hz)).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hM₂_nn)
    have hsub := (convex_closedBall (0 : E) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
      hbd (mem_closedBall_zero_iff.mpr ((V.norm_apply_le x).trans hV_lt.le))
      (mem_closedBall_zero_iff.mpr ((U.norm_apply_le x).trans hU_lt.le))
    have hUV : ‖U x - V x‖ ≤ ‖U - V‖ := by
      simpa [HolderSpace.sub_apply] using (U - V).norm_apply_le x
    exact hsub.trans (mul_le_mul_of_nonneg_left hUV (by positivity))
  have hint_f (z : X) :
      IntervalIntegrable (fun t : ℝ ↦ fderiv ℝ r (V z + t • (U z - V z)) (U z - V z))
        MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (ContinuousLinearMap.apply ℝ ℝ (U z - V z)).continuous.comp_continuousOn
      (hdr_cd.continuousOn.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ hK_sub (closedBall_subset_closedBall hρ_lt.le (hseg_mem z ht.1 ht.2)))
  have hftc (x : X) : r (U x) - r (V x) =
      ∫ t in (0 : ℝ)..1, fderiv ℝ r (V x + t • (U x - V x)) (U x - V x) := by
    let γ : ℝ → E := fun t ↦ V x + t • (U x - V x)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (r ∘ γ) (fderiv ℝ r (γ t) (U x - V x)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hmem : γ t ∈ ball (0 : E) R :=
        hK_sub (closedBall_subset_closedBall hρ_lt.le (hseg_mem x ht.1 ht.2))
      have hr_at : HasFDerivAt r (fderiv ℝ r (γ t)) (γ t) :=
        ((hr_cd.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
      have hγ : HasDerivAt γ (U x - V x) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (U x - V x)).const_add (V x)
      exact hr_at.comp_hasDerivAt t hγ
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_f x)
    simpa [γ] using heq.symm
  let Knn : ℝ≥0 := ⟨2 * M₂ * ρ * ‖U - V‖, by positivity⟩
  have hW_holder : HolderWith Knn α (W : X → ℝ) := by
    intro x y
    rw [edist_dist, edist_dist]
    have hdist_le : dist (W x) (W y) ≤ (2 * M₂ * ρ * ‖U - V‖) * dist x y ^ (α : ℝ) := by
      rw [dist_eq_norm, hW_apply x, hW_apply y, hftc x, hftc y]
      let γx : ℝ → E := fun t ↦ V x + t • (U x - V x)
      let γy : ℝ → E := fun t ↦ V y + t • (U y - V y)
      rw [← intervalIntegral.integral_sub (hint_f x) (hint_f y)]
      have hbd_int : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
          ‖fderiv ℝ r (γx t) (U x - V x) - fderiv ℝ r (γy t) (U y - V y)‖ ≤
            (2 * M₂ * ρ * ‖U - V‖) * dist x y ^ (α : ℝ) := fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht0 : 0 ≤ t := ht.1.le
        have ht1 : t ≤ 1 := ht.2
        have hsplit : fderiv ℝ r (γx t) (U x - V x) - fderiv ℝ r (γy t) (U y - V y) =
            fderiv ℝ r (γx t) ((U - V) x - (U - V) y) +
              (fderiv ℝ r (γx t) - fderiv ℝ r (γy t)) ((U - V) y) := by
          simp only [HolderSpace.sub_apply, sub_apply, map_sub]
          ring
        rw [hsplit]
        have hx_mem : γx t ∈ closedBall (0 : E) ρ := hseg_mem x ht0 ht1
        have hy_mem : γy t ∈ closedBall (0 : E) ρ := hseg_mem y ht0 ht1
        have h1 : ‖fderiv ℝ r (γx t) ((U - V) x - (U - V) y)‖ ≤
            (M₂ * ρ) * ‖U - V‖ * dist x y ^ (α : ℝ) := by
          have hdr := (hdr_le (γx t) (closedBall_subset_closedBall hρ_lt.le hx_mem)).trans
            (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx_mem) hM₂_nn)
          have hdiff_UV : ‖(U - V) x - (U - V) y‖ ≤ ‖U - V‖ * dist x y ^ (α : ℝ) := by
            rw [← dist_eq_norm]
            exact (U - V).holderWith_nnnorm.dist_le x y
          calc ‖fderiv ℝ r (γx t) ((U - V) x - (U - V) y)‖
              ≤ ‖fderiv ℝ r (γx t)‖ * ‖(U - V) x - (U - V) y‖ :=
                (fderiv ℝ r (γx t)).le_opNorm _
            _ ≤ (M₂ * ρ) * (‖U - V‖ * dist x y ^ (α : ℝ)) :=
                mul_le_mul hdr hdiff_UV (norm_nonneg _) (by positivity)
            _ = (M₂ * ρ) * ‖U - V‖ * dist x y ^ (α : ℝ) := by ring
        have h2 : ‖(fderiv ℝ r (γx t) - fderiv ℝ r (γy t)) ((U - V) y)‖ ≤
            (M₂ * ρ) * ‖U - V‖ * dist x y ^ (α : ℝ) := by
          have hγ_diff : ‖γx t - γy t‖ ≤ ρ * dist x y ^ (α : ℝ) := by
            have hrew : γx t - γy t = (1 - t) • (V x - V y) + t • (U x - U y) := by
              dsimp only [γx, γy]; module
            rw [hrew]
            have hVd : ‖V x - V y‖ ≤ ρ * dist x y ^ (α : ℝ) := by
              rw [← dist_eq_norm]
              exact (V.holderWith_nnnorm.dist_le x y).trans
                (mul_le_mul_of_nonneg_right hV_lt.le (by positivity))
            have hUd : ‖U x - U y‖ ≤ ρ * dist x y ^ (α : ℝ) := by
              rw [← dist_eq_norm]
              exact (U.holderWith_nnnorm.dist_le x y).trans
                (mul_le_mul_of_nonneg_right hU_lt.le (by positivity))
            calc ‖(1 - t) • (V x - V y) + t • (U x - U y)‖
                ≤ ‖(1 - t) • (V x - V y)‖ + ‖t • (U x - U y)‖ := norm_add_le _ _
              _ = (1 - t) * ‖V x - V y‖ + t * ‖U x - U y‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                    Real.norm_of_nonneg ht0]
              _ ≤ (1 - t) * (ρ * dist x y ^ (α : ℝ)) + t * (ρ * dist x y ^ (α : ℝ)) := by gcongr
              _ = ρ * dist x y ^ (α : ℝ) := by ring
          calc ‖(fderiv ℝ r (γx t) - fderiv ℝ r (γy t)) ((U - V) y)‖
              ≤ ‖fderiv ℝ r (γx t) - fderiv ℝ r (γy t)‖ * ‖(U - V) y‖ :=
                (fderiv ℝ r (γx t) - fderiv ℝ r (γy t)).le_opNorm _
            _ ≤ (M₂ * ‖γx t - γy t‖) * ‖U - V‖ :=
                mul_le_mul (hdr_lip _ (closedBall_subset_closedBall hρ_lt.le hx_mem) _
                  (closedBall_subset_closedBall hρ_lt.le hy_mem))
                  ((U - V).norm_apply_le y) (norm_nonneg _) (by positivity)
            _ ≤ (M₂ * (ρ * dist x y ^ (α : ℝ))) * ‖U - V‖ := by gcongr
            _ = (M₂ * ρ) * ‖U - V‖ * dist x y ^ (α : ℝ) := by ring
        calc ‖fderiv ℝ r (γx t) ((U - V) x - (U - V) y) +
                (fderiv ℝ r (γx t) - fderiv ℝ r (γy t)) ((U - V) y)‖
            ≤ ‖fderiv ℝ r (γx t) ((U - V) x - (U - V) y)‖ +
                ‖(fderiv ℝ r (γx t) - fderiv ℝ r (γy t)) ((U - V) y)‖ := norm_add_le _ _
          _ ≤ (M₂ * ρ) * ‖U - V‖ * dist x y ^ (α : ℝ) +
                (M₂ * ρ) * ‖U - V‖ * dist x y ^ (α : ℝ) := add_le_add h1 h2
          _ = (2 * M₂ * ρ * ‖U - V‖) * dist x y ^ (α : ℝ) := by ring
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd_int
      simpa [sub_zero, abs_one, mul_one] using hint_le
    calc ENNReal.ofReal (dist (W x) (W y))
        ≤ ENNReal.ofReal ((2 * M₂ * ρ * ‖U - V‖) * dist x y ^ (α : ℝ)) :=
          ENNReal.ofReal_le_ofReal hdist_le
      _ = ENNReal.ofReal (2 * M₂ * ρ * ‖U - V‖) * ENNReal.ofReal (dist x y ^ (α : ℝ)) :=
          ENNReal.ofReal_mul (by positivity)
      _ = (Knn : ENNReal) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_coe_nnreal]
          rfl
  have hW_norm := HolderSpace.norm_le_of_norm_le_of_holderWith (f := W)
    (M := (M₂ * ρ) * ‖U - V‖) (K := Knn) (by positivity) hW_sup hW_holder
  change ‖W‖ ≤ c * ‖U - V‖
  have hsum : (M₂ * ρ) * ‖U - V‖ + (2 * M₂ * ρ * ‖U - V‖) = (3 * M₂ * ρ) * ‖U - V‖ := by ring
  calc ‖W‖ ≤ (M₂ * ρ) * ‖U - V‖ + (2 * M₂ * ρ * ‖U - V‖) := hW_norm
    _ = (3 * M₂ * ρ) * ‖U - V‖ := hsum
    _ ≤ c * ‖U - V‖ := mul_le_mul_of_nonneg_right hρ_c (norm_nonneg _)

end HolderNemytskii

/-! ### Part 2: Holomorphic Atlas Transitions and Chart Invariance -/


section ContinuityOpenness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M]

omit [T2Space M] in
/-- Uniform positive-definiteness perturbation margin for `H_σ` over the compact chart support
`A.chartSupport j`. -/
private lemma exists_chartSupport_posDef_margin {n : ℕ}
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (j : Fin A.count) :
    ∃ η : ℝ, 0 < η ∧ ∀ (y : A.chartSupport j) (W : Matrix (Fin n) (Fin n) ℂ),
      W.IsHermitian → ‖W‖ < η →
      (hermMat (atlasPullbackForm A hn σ j)
        ⟨(atlasHoloEquiv E hn).symm y.1, by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
          exact A.chartBall_subset_chartBall2 j
            (A.chartSupport_subset_chartBall j y.2)⟩ + W).PosDef := by
  let H : A.chartSupport j → Matrix (Fin n) (Fin n) ℂ := fun y ↦
    hermMat (atlasPullbackForm A hn σ j)
      ⟨(atlasHoloEquiv E hn).symm y.1, by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)⟩
  have hσj := hσ.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn j)
  have hH_cont : Continuous H := by
    rw [continuous_matrix_iff]; intro a b
    rw [continuous_iff_continuousAt]
    intro y
    have hz : (atlasHoloEquiv E hn).symm y.1 ∈ atlasHoloDom A hn j := by
      rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
      exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j y.2)
    have h1 :=
      (contDiffAt_extZero_hermMat_entry (atlasPullbackForm A hn σ j) ⟨_, hz⟩ a b).continuousAt
    have h2 : ContinuousAt (fun w : A.chartSupport j ↦
        extZero (hermMat (atlasPullbackForm A hn σ j)) ((atlasHoloEquiv E hn).symm w.1) a b) y :=
      ContinuousAt.comp
        (g := fun w : Fin n → ℂ ↦ extZero (hermMat (atlasPullbackForm A hn σ j)) w a b)
        (f := fun w : A.chartSupport j ↦ (atlasHoloEquiv E hn).symm w.1)
        h1 ((atlasHoloEquiv E hn).symm.continuous.comp continuous_subtype_val).continuousAt
    exact h2.congr (Filter.Eventually.of_forall fun w ↦ by
      dsimp only [H]
      have hw : (atlasHoloEquiv E hn).symm w.1 ∈ atlasHoloDom A hn j := by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j w.2)
      rw [extZero_of_mem _ hw])
  have hloc (y : A.chartSupport j) : ∃ ε : ℝ, 0 < ε ∧
      ∀ B : Matrix (Fin n) (Fin n) ℂ, B.IsHermitian → ‖B - H y‖ < ε → B.PosDef :=
    exists_posDef_of_norm_sub_lt (hermMat_posDef hσj _)
  choose ε hε_pos hε_pd using hloc
  let U (y : A.chartSupport j) : Set (A.chartSupport j) := {w | ‖H w - H y‖ < ε y / 2}
  have hU_open (y : A.chartSupport j) : IsOpen (U y) :=
    isOpen_lt (hH_cont.sub continuous_const).norm continuous_const
  have hcov : (univ : Set (A.chartSupport j)) ⊆ ⋃ y : A.chartSupport j, U y := fun y _ ↦
    mem_iUnion.mpr ⟨y, by
      change ‖H y - H y‖ < ε y / 2; rw [sub_self, norm_zero]; linarith [hε_pos y]⟩
  obtain ⟨s, hs⟩ :=
    (isCompact_iff_isCompact_univ.mp (A.isCompact_chartSupport j)).elim_finite_subcover
    U hU_open hcov
  by_cases hne : s.Nonempty
  · let η : ℝ := s.inf' hne fun y ↦ ε y / 2
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr fun y _ ↦ by linarith [hε_pos y]
    refine ⟨η, hη_pos, fun y W hW hW_lt ↦ ?_⟩
    obtain ⟨y₀, hy₀s, hyU⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    have hη_le : η ≤ ε y₀ / 2 := Finset.inf'_le _ hy₀s
    have hB_herm : (H y + W).IsHermitian := (hermMat_isHermitian hσj.invariant _).add hW
    have hdist : ‖(H y + W) - H y₀‖ < ε y₀ := by
      have hrew : H y + W - H y₀ = (H y - H y₀) + W := by abel
      rw [hrew]
      calc ‖(H y - H y₀) + W‖ ≤ ‖H y - H y₀‖ + ‖W‖ := norm_add_le _ _
        _ < ε y₀ / 2 + η := add_lt_add hyU hW_lt
        _ ≤ ε y₀ / 2 + ε y₀ / 2 := by linarith
        _ = ε y₀ := add_halves _
    exact hε_pd y₀ (H y + W) hB_herm hdist
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun y _ _ _ ↦ ?_⟩
    exfalso
    have := hs (mem_univ y)
    simp [hne] at this

/-- Each partition-of-unity function `A.partitionChart j` as an element of
`supportedHolderSubmodule α (A.chartSupport j)`. -/
private def partitionChartSupported (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count) :
    supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j) := by
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hH_ex : ∃ H : ℝ≥0, HolderWith H α (A.partitionChart j) := by
    obtain ⟨N, hN⟩ := A.exists_bound_iteratedFDeriv_partitionChart j 1
    have hcd1 : ContDiffOn ℝ (1 : ℕ) (A.partitionChart j) univ :=
      (A.contDiff_partitionChart j).contDiffOn.of_le (by simp)
    have hlow := hcd1.holderOnWith_iteratedFDeriv_of_lt
      (k := 1) isOpen_univ convex_univ Nat.zero_lt_one hα1
      (fun x _ ↦ hN 0 (Nat.zero_le 1) x) (fun x _ ↦ hN 1 le_rfl x)
    refine ⟨N + 2 * N, fun x y ↦ ?_⟩
    have h1 := hlow x (mem_univ x) y (mem_univ y)
    have h2 : edist (A.partitionChart j x) (A.partitionChart j y) =
        edist (iteratedFDeriv ℝ 0 (A.partitionChart j) x)
          (iteratedFDeriv ℝ 0 (A.partitionChart j) y) := by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      congr 1
      have hsub : iteratedFDeriv ℝ 0 (A.partitionChart j) x -
          iteratedFDeriv ℝ 0 (A.partitionChart j) y =
          ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E_d)
            (A.partitionChart j x - A.partitionChart j y) := by
        ext v; simp [iteratedFDeriv_zero_apply]
      rw [hsub, ContinuousMultilinearMap.norm_constOfIsEmpty]
    rw [h2]
    exact h1
  let bcf : BoundedContinuousFunction E_d ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (A.partitionChart j)
      (A.contDiff_partitionChart j).continuous 1 fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (A.partitionChart_nonneg j y)]
        exact A.partitionChart_le_one j y
  have hmem : MemHolder α (bcf : E_d → ℝ) :=
    ⟨Classical.choose hH_ex, Classical.choose_spec hH_ex⟩
  let f : HolderSpace α E_d ℝ := HolderSpace.ofBoundedContinuousFunction bcf hmem
  refine ⟨f, mem_supportedHolderSubmodule_iff.mpr fun y hy ↦ ?_⟩
  exact (HolderSpace.ofBoundedContinuousFunction_apply _ _ y).trans
    (A.partitionChart_eq_zero_of_notMem j hy)

omit [FiniteDimensional ℂ E] [T2Space M] in
private lemma partitionChartSupported_apply (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα1 : α ≤ 1) (j : Fin A.count)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    (partitionChartSupported A hα1 j : HolderSpace α _ ℝ) y = A.partitionChart j y := by
  dsimp only [partitionChartSupported]
  exact HolderSpace.ofBoundedContinuousFunction_apply _ _ y

/-- Multiply a Hölder function on `A.chartSupport j` by `A.partitionChart j` and extend by `0`
outside `A.chartSupport j`, yielding a continuous linear map into `supportedHolderSubmodule`. -/
private def partitionMulExtendCLM (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (j : Fin A.count) :
    HolderSpace α (A.chartSupport j) ℝ →L[ℝ]
      supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j) := by
  classical
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let p : HolderSpace α E_d ℝ := partitionChartSupported A hα1 j
  have hp_val : ∀ y : E_d, p y = A.partitionChart j y := partitionChartSupported_apply A hα1 j
  have hp_zero : ∀ y ∉ A.chartSupport j, p y = 0 := fun y hy ↦ by
    rw [hp_val y]; exact A.partitionChart_eq_zero_of_notMem j hy
  have hp_le1 : ∀ y : E_d, ‖p y‖ ≤ 1 := fun y ↦ by
    rw [hp_val y, Real.norm_eq_abs, abs_of_nonneg (A.partitionChart_nonneg j y)]
    exact A.partitionChart_le_one j y
  have hH_fun : ∀ f : HolderSpace α (A.chartSupport j) ℝ,
      HolderWith ((‖p‖₊ + 1) * ‖f‖₊) α
        (fun y : E_d ↦
          if hy : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, hy⟩ else 0) :=
    fun f x y ↦ by
      rw [edist_dist, edist_dist]
      have hdist : dist
          (if hx : x ∈ A.chartSupport j then A.partitionChart j x * f ⟨x, hx⟩ else 0)
          (if hy : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, hy⟩ else 0) ≤
          (((‖p‖₊ + 1) * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm, coe_nnNorm]
        have hp_d : ‖p x - p y‖ ≤ ‖p‖ * dist x y ^ (α : ℝ) := by
          rw [← dist_eq_norm]; exact p.holderWith_nnnorm.dist_le x y
        by_cases hx : x ∈ A.chartSupport j <;> by_cases hy : y ∈ A.chartSupport j
        · simp only [hx, hy, ↓reduceDIte]
          rw [← hp_val x, ← hp_val y]
          have hsplit : p x * f ⟨x, hx⟩ - p y * f ⟨y, hy⟩ =
              (p x - p y) * f ⟨x, hx⟩ + p y * (f ⟨x, hx⟩ - f ⟨y, hy⟩) := by ring
          rw [hsplit]
          have hf_d : ‖f ⟨x, hx⟩ - f ⟨y, hy⟩‖ ≤ ‖f‖ * dist x y ^ (α : ℝ) := by
            rw [← dist_eq_norm]
            simpa only [Subtype.dist_eq, coe_nnNorm] using
              f.holderWith_nnnorm.dist_le ⟨x, hx⟩ ⟨y, hy⟩
          calc ‖(p x - p y) * f ⟨x, hx⟩ + p y * (f ⟨x, hx⟩ - f ⟨y, hy⟩)‖
              ≤ ‖(p x - p y) * f ⟨x, hx⟩‖ + ‖p y * (f ⟨x, hx⟩ - f ⟨y, hy⟩)‖ := norm_add_le _ _
            _ = ‖p x - p y‖ * ‖f ⟨x, hx⟩‖ + ‖p y‖ * ‖f ⟨x, hx⟩ - f ⟨y, hy⟩‖ := by
                rw [norm_mul, norm_mul]
            _ ≤ (‖p‖ * dist x y ^ (α : ℝ)) * ‖f‖ + 1 * (‖f‖ * dist x y ^ (α : ℝ)) :=
                add_le_add
                  (mul_le_mul hp_d (f.norm_apply_le _) (norm_nonneg _) (by positivity))
                  (mul_le_mul (hp_le1 y) hf_d (norm_nonneg _) zero_le_one)
            _ = (‖p‖ + 1) * ‖f‖ * dist x y ^ (α : ℝ) := by ring
        · simp only [hx, hy, ↓reduceDIte]
          rw [sub_zero, ← hp_val x]
          have hsub : p x = p x - p y := by rw [hp_zero y hy, sub_zero]
          rw [hsub, norm_mul]
          calc ‖p x - p y‖ * ‖f ⟨x, hx⟩‖
              ≤ (‖p‖ * dist x y ^ (α : ℝ)) * ‖f‖ :=
                mul_le_mul hp_d (f.norm_apply_le _) (norm_nonneg _) (by positivity)
            _ ≤ (‖p‖ + 1) * ‖f‖ * dist x y ^ (α : ℝ) := by
                have : 0 ≤ ‖f‖ * dist x y ^ (α : ℝ) := by positivity
                nlinarith
        · simp only [hx, hy, ↓reduceDIte]
          rw [zero_sub, norm_neg, ← hp_val y]
          have hsub : p y = p y - p x := by rw [hp_zero x hx, sub_zero]
          rw [hsub, norm_mul, norm_sub_rev]
          calc ‖p x - p y‖ * ‖f ⟨y, hy⟩‖
              ≤ (‖p‖ * dist x y ^ (α : ℝ)) * ‖f‖ :=
                mul_le_mul hp_d (f.norm_apply_le _) (norm_nonneg _) (by positivity)
            _ ≤ (‖p‖ + 1) * ‖f‖ * dist x y ^ (α : ℝ) := by
                have : 0 ≤ ‖f‖ * dist x y ^ (α : ℝ) := by positivity
                nlinarith
        · simp only [hx, hy, ↓reduceDIte, sub_self, norm_zero]
          positivity
      calc ENNReal.ofReal (dist _ _)
          ≤ ENNReal.ofReal ((((‖p‖₊ + 1) * ‖f‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) :=
            ENNReal.ofReal_le_ofReal hdist
        _ = ((‖p‖₊ + 1) * ‖f‖₊ : ENNReal) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
            rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
              ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one]
  have hbd_fun : ∀ (f : HolderSpace α (A.chartSupport j) ℝ) (y : E_d),
      ‖if hy : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, hy⟩ else 0‖ ≤ ‖f‖ :=
    fun f y ↦ by
      split_ifs with hy
      · rw [norm_mul, ← hp_val y]
        calc ‖p y‖ * ‖f ⟨y, hy⟩‖ ≤ 1 * ‖f‖ :=
              mul_le_mul (hp_le1 y) (f.norm_apply_le _) (norm_nonneg _) zero_le_one
          _ = ‖f‖ := one_mul _
      · simp
  let mkBcf (f : HolderSpace α (A.chartSupport j) ℝ) : BoundedContinuousFunction E_d ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : E_d ↦ if hy : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, hy⟩ else 0)
      ((hH_fun f).continuous hα) ‖f‖ (hbd_fun f)
  have hmem_fun (f : HolderSpace α (A.chartSupport j) ℝ) : MemHolder α (mkBcf f : E_d → ℝ) :=
    ⟨(‖p‖₊ + 1) * ‖f‖₊, hH_fun f⟩
  let mkFun (f : HolderSpace α (A.chartSupport j) ℝ) :
      supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j) :=
    ⟨HolderSpace.ofBoundedContinuousFunction (mkBcf f) (hmem_fun f),
      mem_supportedHolderSubmodule_iff.mpr fun y hy ↦ by
        refine (HolderSpace.ofBoundedContinuousFunction_apply (mkBcf f) (hmem_fun f) y).trans ?_
        change (if h : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, h⟩ else 0) = 0
        simp only [hy, ↓reduceDIte]⟩
  have hmk_apply (f : HolderSpace α (A.chartSupport j) ℝ) (y : E_d) :
      (mkFun f : HolderSpace α E_d ℝ) y =
        if hy : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, hy⟩ else 0 :=
    HolderSpace.ofBoundedContinuousFunction_apply (mkBcf f) (hmem_fun f) y
  exact LinearMap.mkContinuous
    { toFun := mkFun
      map_add' := fun f₁ f₂ ↦ by
        apply Subtype.ext; ext y
        simp only [Submodule.coe_add, HolderSpace.add_apply, hmk_apply]
        split_ifs with hy
        · exact mul_add ..
        · rw [add_zero]
      map_smul' := fun c f ↦ by
        apply Subtype.ext; ext y
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, HolderSpace.smul_apply,
          smul_eq_mul, hmk_apply]
        split_ifs with hy
        · ring
        · rw [mul_zero] }
    (‖p‖ + 2) fun f ↦ by
      change ‖(mkFun f : HolderSpace α E_d ℝ)‖ ≤ (‖p‖ + 2) * ‖f‖
      have h1 := HolderSpace.norm_le_of_norm_le_of_holderWith
        (f := (mkFun f : HolderSpace α E_d ℝ))
        (M := ‖f‖) (K := (‖p‖₊ + 1) * ‖f‖₊) (norm_nonneg _)
        (fun y ↦ by rw [hmk_apply]; exact hbd_fun f y)
        (by intro x y; simpa only [hmk_apply] using hH_fun f x y)
      calc ‖(mkFun f : HolderSpace α E_d ℝ)‖
          ≤ ‖f‖ + (((‖p‖₊ + 1) * ‖f‖₊ : ℝ≥0) : ℝ) := h1
        _ = (‖p‖ + 2) * ‖f‖ := by
            rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm, coe_nnNorm]; ring

omit [FiniteDimensional ℂ E] [T2Space M] in
private lemma partitionMulExtendCLM_apply_of_mem (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (j : Fin A.count)
    (f : HolderSpace α (A.chartSupport j) ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∈ A.chartSupport j) :
    (partitionMulExtendCLM A hα hα1 j f : HolderSpace α _ ℝ) y =
      A.partitionChart j y * f ⟨y, hy⟩ := by
  classical
  dsimp only [partitionMulExtendCLM]
  refine (HolderSpace.ofBoundedContinuousFunction_apply _ _ y).trans ?_
  change (if h : y ∈ A.chartSupport j then A.partitionChart j y * f ⟨y, h⟩ else 0) = _
  simp only [hy, ↓reduceDIte]

omit [FiniteDimensional ℂ E] [T2Space M] in
private lemma partitionMulExtendCLM_apply_of_notMem (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1) (j : Fin A.count)
    (f : HolderSpace α (A.chartSupport j) ℝ)
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hy : y ∉ A.chartSupport j) :
    (partitionMulExtendCLM A hα hα1 j f : HolderSpace α _ ℝ) y = 0 :=
  mem_supportedHolderSubmodule_iff.mp (partitionMulExtendCLM A hα hα1 j f).2 y hy

/-- Auxiliary lemma for `log det (1 + X)`: on a small ball around `0` in `Matrix (Fin n) (Fin n) ℂ`,
`X ↦ Real.log ((1 + X).det.re)` is `C²` and has derivative `traceReCLM n` at `0`. -/
private lemma exists_logDetOneAdd_ball (n : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      (∀ X ∈ ball (0 : Matrix (Fin n) (Fin n) ℂ) R, 0 < (1 + X).det.re) ∧
      ContDiffOn ℝ 2 (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Real.log ((1 + X).det.re)) (ball 0 R) := by
  have hcont : Continuous (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det.re) :=
    Complex.reCLM.continuous.comp ((contDiff_matrix_det n).continuous.comp
      (continuous_const.add continuous_id))
  have hopen : IsOpen {X : Matrix (Fin n) (Fin n) ℂ | 0 < (1 + X).det.re} :=
    isOpen_lt continuous_const hcont
  have h0 : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ {X | 0 < (1 + X).det.re} := by
    change 0 < (1 + (0 : Matrix (Fin n) (Fin n) ℂ)).det.re
    simp
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨R, hR_pos, fun X hX ↦ hR_sub hX, fun X hX ↦ ?_⟩
  have hdet_cd : ContDiffAt ℝ 2 (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ (1 + Y).det.re) X :=
    (Complex.reCLM.contDiff.comp ((contDiff_matrix_det n).comp
      (contDiff_const.add contDiff_id))).contDiffAt.of_le (by simp)
  exact ((Real.contDiffAt_log.mpr (hR_sub hX).ne').comp X hdet_cd).contDiffWithinAt

/-- For every `C²` function `u` in `ManifoldCkHolder 2 A α`, the real trace of
`H_σ⁻¹ * wirtHess u` at `z : atlasHoloDom A hn j` equals `(1 / 2) * Δ_σ u` at
`atlasHoloChart A hn j z`. -/
theorem traceReCLM_chartRelHess_eq_half_laplaceBeltrami {n : ℕ}
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) (hn : Module.finrank ℂ E = n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {α : ℝ≥0}
    (u : TauCeti.Manifold.ManifoldCkHolder 2 A α) (j : Fin A.count) (z : atlasHoloDom A hn j) :
    let _ := kahlerRiemannianBundle hσ
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    traceReCLM n ((hermMat (atlasPullbackForm A hn σ j) z)⁻¹ *
        wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j w)))
          z.1) =
      (1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u : M → ℝ)
        (atlasHoloChart A hn j z) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  dsimp only
  let E_d := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let y₀ : E_d := atlasHoloEquiv E hn z.1
  have hy₀ : y₀ ∈ A.chartBall2 j := (mem_atlasHoloDom A hn j z.1).mp z.2
  let f : E_d → ℝ := fun y ↦ u (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)
  have hf_cdOn : ContDiffOn ℝ 2 f (A.chartBall2 j) :=
    ((u.contMDiff).comp_contMDiffOn
      ((TauCeti.Manifold.contMDiffOn_chartInv (A.mapsTo_chartBall2 j)).of_le (by simp))).contDiffOn
  have hf_cd : ContDiffAt ℝ 2 f y₀ := hf_cdOn.contDiffAt ((A.isOpen_chartBall2 j).mem_nhds hy₀)
  let L₁ : E_d →L[ℝ] ℝ := fderiv ℝ f y₀
  let B₂ : E_d →L[ℝ] E_d →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) y₀
  have hB₂_symm : ∀ v w : E_d, B₂ v w = B₂ w v := fun v w ↦ hf_cd.isSymmSndFDerivAt (by simp) v w
  let P : E_d → ℝ := fun y ↦ f y₀ + L₁ (y - y₀) + (2⁻¹ : ℝ) * B₂ (y - y₀) (y - y₀)
  have hP_cd : ContDiff ℝ ∞ P := by
    have hsub : ContDiff ℝ ∞ (fun y : E_d ↦ y - y₀) := contDiff_id.sub contDiff_const
    have hq : ContDiff ℝ ∞ (fun y : E_d ↦ B₂ (y - y₀) (y - y₀)) :=
      (B₂.contDiff.comp hsub).clm_apply hsub
    exact (contDiff_const.add (L₁.contDiff.comp hsub)).add (contDiff_const.mul hq)
  have hP_d1 (y : E_d) : HasFDerivAt P (L₁ + B₂ (y - y₀)) y := by
    have hsub : HasFDerivAt (fun w : E_d ↦ w - y₀) (ContinuousLinearMap.id ℝ E_d) y :=
      (hasFDerivAt_id y).sub_const y₀
    have hlin : HasFDerivAt (fun w : E_d ↦ f y₀ + L₁ (w - y₀)) L₁ y := by
      simpa using (L₁.hasFDerivAt.comp y hsub).const_add (f y₀)
    have hquad_raw : HasFDerivAt (fun w : E_d ↦ B₂ (w - y₀) (w - y₀))
        ((2 : ℝ) • B₂ (y - y₀)) y := by
      have h1 : HasFDerivAt (fun w : E_d ↦ B₂ (w - y₀)) B₂ y := by
        have h := B₂.hasFDerivAt.comp y hsub
        rw [ContinuousLinearMap.comp_id] at h
        exact h
      have h2 := h1.clm_apply hsub
      convert h2 using 1
      ext v
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
      rw [hB₂_symm v (y - y₀)]; ring
    have hquad : HasFDerivAt (fun w : E_d ↦ (2⁻¹ : ℝ) * B₂ (w - y₀) (w - y₀)) (B₂ (y - y₀)) y := by
      simpa [smul_smul] using hquad_raw.const_mul (2⁻¹ : ℝ)
    exact hlin.add hquad
  have hP_fderiv : fderiv ℝ P = fun y ↦ L₁ + B₂ (y - y₀) := funext fun y ↦ (hP_d1 y).fderiv
  have hP_d1_y₀ : fderiv ℝ P y₀ = fderiv ℝ f y₀ := by
    rw [hP_fderiv]; dsimp only; rw [sub_self, map_zero, add_zero]
  have hP_d2_y₀ : fderiv ℝ (fderiv ℝ P) y₀ = fderiv ℝ (fderiv ℝ f) y₀ := by
    rw [hP_fderiv]
    have h1 : HasFDerivAt (fun y : E_d ↦ B₂ (y - y₀)) B₂ y₀ := by
      have h := B₂.hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).sub_const y₀)
      rw [ContinuousLinearMap.comp_id] at h
      exact h
    exact (h1.const_add L₁).fderiv
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (A.isOpen_chartBall2 j) y₀ hy₀
  let b : ContDiffBump y₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hcb_sub : closedBall y₀ (ε / 2) ⊆ A.chartBall2 j :=
    (closedBall_subset_ball (by linarith)).trans hball
  let g : E_d → ℝ := fun y ↦ b y * P y
  have hg_cd : ContDiff ℝ ∞ g := b.contDiff.mul hP_cd
  have hg_zero : ∀ y ∉ closedBall y₀ (ε / 2), g y = 0 := fun y hy ↦ by
    dsimp only [g]
    have hge : b.rOut ≤ dist y y₀ := le_of_not_ge fun hlt ↦ hy (mem_closedBall.mpr hlt)
    rw [b.zero_of_le_dist hge, zero_mul]
  have hφ_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (A.pushforward j g) :=
    A.pushforward_contMDiff le_rfl j (isCompact_closedBall y₀ (ε / 2))
      (hcb_sub.trans (A.chartBall2_subset_chartBall3 j)) hg_cd hg_zero
  let φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨A.pushforward j g, hφ_cd⟩
  have hφ_chart_ev :
      (fun y ↦ φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)) =ᶠ[𝓝 y₀] P := by
    filter_upwards [(A.isOpen_chartBall2 j).mem_nhds hy₀, b.eventuallyEq_one] with y hy hb1
    have hmem3 : y ∈ A.chartClosedBall3 j :=
      A.chartBall3_subset_chartClosedBall3 j (A.chartBall2_subset_chartBall3 j hy)
    have hx3 : TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y ∈ A.chartOpen3 j := by
      rw [A.chartOpen3_eq_inter j]
      refine ⟨A.chartInv_mem_source_of_mem j hmem3, ?_⟩
      change A.chartCoord j (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y) ∈
        A.chartBall3 j
      rw [A.chartCoord_chartInv j hmem3]
      exact A.chartBall2_subset_chartBall3 j hy
    change A.pushforward j g (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y) = P y
    rw [A.pushforward_of_mem j g hx3, A.chartCoord_chartInv j hmem3]
    dsimp only [g]
    rw [hb1, Pi.one_apply, one_mul]
  have hφ_d1 : fderiv ℝ (fun y ↦ φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)) y₀ =
      fderiv ℝ f y₀ := hφ_chart_ev.fderiv_eq.trans hP_d1_y₀
  have hφ_d2 :
      fderiv ℝ (fderiv ℝ (fun y ↦ φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y))) y₀ =
        fderiv ℝ (fderiv ℝ f) y₀ := by
    have hev1 : fderiv ℝ (fun y ↦
        φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)) =ᶠ[𝓝 y₀]
        fderiv ℝ P := hφ_chart_ev.eventuallyEq_nhds.mono fun y hy ↦ hy.fderiv_eq
    exact hev1.fderiv_eq.trans hP_d2_y₀
  have hlap_eq :
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u : M → ℝ) (atlasHoloChart A hn j z) =
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ (atlasHoloChart A hn j z) := by
    rw [atlasHoloChart_apply]
    rw [TauCeti.Manifold.laplaceBeltrami_comp_chartInv (A.center j) (A.isOpen_chartBall2 j)
        (A.mapsTo_chartBall2 j) u.contMDiff hy₀,
      TauCeti.Manifold.laplaceBeltrami_comp_chartInv (A.center j) (A.isOpen_chartBall2 j)
        (A.mapsTo_chartBall2 j) (φ.contMDiff.of_le (by simp)) hy₀]
    change _ = ∑ k, ∑ l, _ * fderiv ℝ (fderiv ℝ (fun y ↦ φ (TauCeti.Manifold.chartInv
        (I := 𝓘(ℝ, E)) (A.center j) y))) y₀ _ _ +
      fderiv ℝ (fun y ↦ φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)) y₀ _
    rw [hφ_d1, hφ_d2]; rfl
  have hwirt_eq :
      wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ u (atlasHoloChart A hn j w))) z.1 =
        wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
          φ (atlasHoloChart A hn j w))) z.1 := by
    have hev_u : extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
        u (atlasHoloChart A hn j w)) =ᶠ[𝓝 z.1]
        (f ∘ atlasHoloEquiv E hn) := by
      filter_upwards [(atlasHoloDom A hn j).isOpen.mem_nhds z.2] with w hw
      rw [extZero_of_mem _ hw, atlasHoloChart_apply]; rfl
    have hev_φ : extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
        φ (atlasHoloChart A hn j w)) =ᶠ[𝓝 z.1]
        ((fun y ↦ φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)) ∘
          atlasHoloEquiv E hn) := by
      filter_upwards [(atlasHoloDom A hn j).isOpen.mem_nhds z.2] with w hw
      rw [extZero_of_mem _ hw, atlasHoloChart_apply]; rfl
    have hφ_cd2 : ContDiffAt ℝ 2
        (fun y ↦ φ (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)) y₀ :=
      hP_cd.contDiffAt.of_le (by simp) |>.congr_of_eventuallyEq hφ_chart_ev
    have hz_symm : (atlasHoloEquiv E hn).symm y₀ = z.1 :=
      ContinuousLinearEquiv.symm_apply_apply _ z.1
    rw [wirtHess_congr_of_eventuallyEq hev_u, wirtHess_congr_of_eventuallyEq hev_φ, ← hz_symm]
    exact wirtHess_comp_atlasHoloEquiv_eq_of_sndFDeriv_eq hn hf_cd hφ_cd2 hφ_d2.symm
  rw [hwirt_eq, hlap_eq]
  have hψ := atlasHoloChart_isLocalDiffeomorph A hn j
  have hσj : (atlasPullbackForm A hn σ j).IsKahlerForm (Fin n → ℂ) :=
    hσ.mpullback_of_isLocalDiffeomorph hψ
  let φj : C^∞⟮𝓘(ℝ, Fin n → ℂ), atlasHoloDom A hn j; 𝓘(ℝ, ℝ), ℝ⟯ :=
    φ.comp ⟨atlasHoloChart A hn j, (hψ.restrictScalars ℝ).contMDiff⟩
  have hddbar_form : atlasPullbackForm A hn (realIDelDelBar E φ) j =
      realIDelDelBar (Fin n → ℂ) φj :=
    mpullback_realIDelDelBar hψ.contMDiff φ
  have hddbar : wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
        φ (atlasHoloChart A hn j w))) z.1 =
      hermMat (atlasPullbackForm A hn (realIDelDelBar E φ) j) z := by
    change wirtHess (extZero (F := ℝ) (φj : atlasHoloDom A hn j → ℝ)) z.1 = _
    rw [wirtHess_eq_hermMat_realIDelDelBar φj z, hddbar_form]
  rw [hddbar, traceReCLM_apply]
  have hinv_j : (atlasPullbackForm A hn (realIDelDelBar E φ) j).Invariant
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (atlasHoloDom A hn j)) := by
    rw [hddbar_form]
    exact invariant_realIDelDelBar φj
  have htr := kahlerTrace_eq_trace_inv_hermMat_mul hσj hinv_j z
  have htr_re : ((hermMat (atlasPullbackForm A hn σ j) z)⁻¹ *
      hermMat (atlasPullbackForm A hn (realIDelDelBar E φ) j) z).trace.re =
      kahlerTrace hσj (atlasPullbackForm A hn (realIDelDelBar E φ) j) z := by
    have h1 := congrArg Complex.re htr.symm
    simpa only [Complex.ofReal_re] using h1
  rw [htr_re]
  have hmp : kahlerTrace hσj (atlasPullbackForm A hn (realIDelDelBar E φ) j) z =
      kahlerTrace hσ (realIDelDelBar E φ) (atlasHoloChart A hn j z) :=
    kahlerTrace_mpullback_holo hσ (invariant_realIDelDelBar φ) hψ z
  rw [hmp, kahlerTrace_realIDelDelBar hσ φ (atlasHoloChart A hn j z)]
  ring

/-- **Openness of the continuity path**: on a compact connected Hausdorff complex manifold `M` of
complex dimension `n ≥ 1`, `mongeAmpereContinuitySet σ n F` is open in `ℝ`. -/
theorem isOpen_mongeAmpereContinuitySet [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsOpen (mongeAmpereContinuitySet σ n F) := by
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  rw [Metric.isOpen_iff]
  intro t₀ ht₀
  rcases ht₀ with ⟨φ₀, c₀, hσ₀, hvol₀⟩
  let σ₀ : SmoothTwoForm 𝓘(ℝ, E) M := σ.perturbedForm φ₀
  let _ := kahlerRiemannianBundle hσ₀
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ₀.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  obtain ⟨A⟩ := TauCeti.Manifold.exists_manifoldAtlas (I := 𝓘(ℝ, E)) (M := M)
  let α : ℝ≥0 := ⟨2⁻¹, by positivity⟩
  have hα : (0 : ℝ≥0) < α := by change (0 : ℝ) < 2⁻¹; positivity
  have hα1 : α < 1 := by change (2⁻¹ : ℝ) < 1; norm_num
  obtain ⟨R_log, hR_pos, hR_det, hcd_log⟩ := exists_logDetOneAdd_ball n
  let g_log : Matrix (Fin n) (Fin n) ℂ → ℝ := fun X ↦ Real.log ((1 + X).det.re)
  let toSupp (j : Fin A.count) :
      HolderSpace α (A.chartSupport j) ℝ →L[ℝ]
        supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j) :=
    partitionMulExtendCLM A hα hα1.le j
  let assemble :
      (∀ j : Fin A.count, supportedHolderSubmodule (Y := ℝ) α (A.chartSupport j)) →L[ℝ]
        TauCeti.Manifold.ManifoldCkHolder 0 A α :=
    TauCeti.Manifold.ManifoldCkHolder.ofSupportedPieces A A.chartSupport A.isCompact_chartSupport
      (fun j ↦ (A.chartSupport_subset_chartBall j).trans
        ((A.chartBall_subset_chartBall2 j).trans (A.chartBall2_subset_chartBall3 j)))
      α hα1.le
  let Φ : TauCeti.Manifold.ManifoldCkHolder 2 A α → TauCeti.Manifold.ManifoldCkHolder 0 A α :=
    fun u ↦
      assemble (fun j ↦ toSupp j
        (holderComp g_log hR_pos hcd_log (chartRelHessCLM A hn hσ₀ hα1.le j u))) -
      TauCeti.Manifold.ManifoldCkHolder.constCLM 0 A α hα1.le (TauCeti.Manifold.avgCLM 2 A α u)
  have hΦ0 : Φ 0 = 0 := by
    ext x
    dsimp only [Φ]
    rw [TauCeti.Manifold.ManifoldCkHolder.sub_apply, map_zero, map_zero,
      TauCeti.Manifold.ManifoldCkHolder.zero_apply, sub_zero]
    rw [TauCeti.Manifold.ManifoldCkHolder.ofSupportedPieces_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hx3 : x ∈ A.chartOpen3 j
    · rw [A.pushforward_of_mem j _ hx3]
      by_cases hys : A.chartCoord j x ∈ A.chartSupport j
      · dsimp only [toSupp]
        rw [partitionMulExtendCLM_apply_of_mem _ _ _ _ _ hys, map_zero,
          holderComp_apply g_log hR_pos hcd_log (by rw [norm_zero]; positivity)]
        dsimp only [g_log]
        simp [HolderSpace.zero_apply]
      · exact partitionMulExtendCLM_apply_of_notMem _ _ _ _ _ hys
    · exact A.pushforward_of_notMem j _ hx3
  have hcomp_deriv (j : Fin A.count) :
      HasStrictFDerivAt
        (fun u : TauCeti.Manifold.ManifoldCkHolder 2 A α ↦
          toSupp j (holderComp g_log hR_pos hcd_log (chartRelHessCLM A hn hσ₀ hα1.le j u)))
        ((toSupp j).comp ((HolderSpace.compLeftL (traceReCLM n)).comp
          (chartRelHessCLM A hn hσ₀ hα1.le j))) 0 := by
    have h1 : HasStrictFDerivAt (chartRelHessCLM A hn hσ₀ hα1.le j)
        (chartRelHessCLM A hn hσ₀ hα1.le j) 0 :=
      (chartRelHessCLM A hn hσ₀ hα1.le j).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt
        (holderComp (X := A.chartSupport j) (α := α) g_log hR_pos hcd_log)
        (HolderSpace.compLeftL (traceReCLM n))
        (chartRelHessCLM A hn hσ₀ hα1.le j 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_holderComp hR_pos hcd_log (hasFDerivAt_log_det_re_one n)
    have h3 : HasStrictFDerivAt
        (fun u ↦ holderComp g_log hR_pos hcd_log (chartRelHessCLM A hn hσ₀ hα1.le j u))
        ((HolderSpace.compLeftL (traceReCLM n)).comp (chartRelHessCLM A hn hσ₀ hα1.le j)) 0 :=
      h2.comp 0 h1
    exact (toSupp j).hasStrictFDerivAt.comp 0 h3
  let CLE := PaperLib.Geometry.ComplexGeometricAnalysis.laplaceAddAvgCLE A hα hα1
    (1 / 2) (-1) (by norm_num) (by norm_num)
  have hΦ_deriv : HasStrictFDerivAt Φ (CLE : _ →L[ℝ] _) 0 := by
    have hpi : HasStrictFDerivAt
        (fun u : TauCeti.Manifold.ManifoldCkHolder 2 A α ↦ fun j : Fin A.count ↦
          toSupp j (holderComp g_log hR_pos hcd_log (chartRelHessCLM A hn hσ₀ hα1.le j u)))
        (ContinuousLinearMap.pi fun j ↦ (toSupp j).comp
          ((HolderSpace.compLeftL (traceReCLM n)).comp (chartRelHessCLM A hn hσ₀ hα1.le j))) 0 :=
      hasStrictFDerivAt_pi.mpr fun j ↦ hcomp_deriv j
    have hmain := (assemble.hasStrictFDerivAt.comp 0 hpi).sub
      ((TauCeti.Manifold.ManifoldCkHolder.constCLM 0 A α hα1.le).comp
        (TauCeti.Manifold.avgCLM 2 A α)).hasStrictFDerivAt
    suffices hL :
        assemble.comp (ContinuousLinearMap.pi fun j ↦ (toSupp j).comp
            ((HolderSpace.compLeftL (traceReCLM n)).comp (chartRelHessCLM A hn hσ₀ hα1.le j))) -
          (TauCeti.Manifold.ManifoldCkHolder.constCLM 0 A α hα1.le).comp
            (TauCeti.Manifold.avgCLM 2 A α) = (CLE : _ →L[ℝ] _) by
      rwa [hL] at hmain
    ext u x
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      TauCeti.Manifold.ManifoldCkHolder.sub_apply,
      TauCeti.Manifold.ManifoldCkHolder.constCLM_apply, ContinuousLinearEquiv.coe_coe]
    rw [PaperLib.Geometry.ComplexGeometricAnalysis.laplaceAddAvgCLE_apply, neg_one_mul,
      ← sub_eq_add_neg]
    congr 1
    dsimp only [assemble]
    rw [TauCeti.Manifold.ManifoldCkHolder.ofSupportedPieces_apply]
    have hterm (j : Fin A.count) :
        A.pushforward j (toSupp j (HolderSpace.compLeftL (traceReCLM n)
            (chartRelHessCLM A hn hσ₀ hα1.le j u)) : HolderSpace α _ ℝ) x =
          A.partition j x *
            ((1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u : M → ℝ) x) := by
      by_cases hpart : A.partition j x = 0
      · rw [hpart, zero_mul]
        by_cases hx3 : x ∈ A.chartOpen3 j
        · rw [A.pushforward_of_mem j _ hx3]
          by_cases hys : A.chartCoord j x ∈ A.chartSupport j
          · dsimp only [toSupp]
            rw [partitionMulExtendCLM_apply_of_mem _ _ _ _ _ hys,
              A.partitionChart_of_mem j (A.chartSupport_subset_chartBall j hys),
              A.chartInv_chartCoord j hx3, hpart, zero_mul]
          · exact partitionMulExtendCLM_apply_of_notMem _ _ _ _ _ hys
        · exact A.pushforward_of_notMem j _ hx3
      · obtain ⟨hx_open, hys⟩ := mem_chartOpen_and_chartSupport_of_partition_ne_zero A hpart
        have hx3 : x ∈ A.chartOpen3 j := A.chartOpen2_subset_chartOpen3 j
          (A.chartOpen_subset_chartOpen2 j hx_open)
        rw [A.pushforward_of_mem j _ hx3]
        dsimp only [toSupp]
        have htr_apply : HolderSpace.compLeftL (traceReCLM n)
            (chartRelHessCLM A hn hσ₀ hα1.le j u) ⟨A.chartCoord j x, hys⟩ =
            traceReCLM n (chartRelHessCLM A hn hσ₀ hα1.le j u ⟨A.chartCoord j x, hys⟩) :=
          HolderSpace.compLeftL_apply ..
        rw [partitionMulExtendCLM_apply_of_mem _ _ _ _ _ hys,
          A.partitionChart_of_mem j (A.chartSupport_subset_chartBall j hys),
          A.chartInv_chartCoord j hx3, htr_apply, chartRelHessCLM_apply]
        let z₀ : atlasHoloDom A hn j :=
          ⟨(atlasHoloEquiv E hn).symm (A.chartCoord j x), by
            rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
            exact A.chartBall_subset_chartBall2 j (A.chartSupport_subset_chartBall j hys)⟩
        have hz₀_chart : atlasHoloChart A hn j z₀ = x := by
          dsimp only [z₀]
          rw [atlasHoloChart_apply, ContinuousLinearEquiv.apply_symm_apply,
            A.chartInv_chartCoord j hx3]
        have htr := traceReCLM_chartRelHess_eq_half_laplaceBeltrami A hn hσ₀ u j z₀
        rw [hz₀_chart] at htr
        rw [htr]
    refine (Finset.sum_congr
      (g := fun j ↦ A.partition j x *
        ((1 / 2 : ℝ) * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (u : M → ℝ) x))
      rfl fun j _ ↦ ?_).trans ?_
    · exact hterm j
    · rw [← Finset.sum_mul, A.partition_sum_eq_one x, one_mul]
  -- Choose a smallness radius `δ_u > 0` in `ManifoldCkHolder 2 A α` ensuring both the `R_log / 2`
  -- domain bound and `PosDef` on every chart support.
  have hmargin (j : Fin A.count) := exists_chartSupport_posDef_margin A hn hσ₀ j
  choose η hη_pos hη_pd using hmargin
  have hδ_ex : ∃ δ_u : ℝ, 0 < δ_u ∧
      ∀ u : TauCeti.Manifold.ManifoldCkHolder 2 A α, ‖u‖ < δ_u →
        ∀ j : Fin A.count,
          ‖chartRelHessCLM A hn hσ₀ hα1.le j u‖ < R_log / 2 ∧
          ‖chartWirtHessCLM A hn hα1.le j u‖ < η j := by
    let C_rel : ℝ := 1 + ∑ j : Fin A.count, ‖chartRelHessCLM A hn hσ₀ hα1.le j‖
    let C_wirt : ℝ := 1 + ∑ j : Fin A.count, ‖chartWirtHessCLM A hn hα1.le j‖
    have hη_min_ex : ∃ η_min : ℝ, 0 < η_min ∧ ∀ j : Fin A.count, η_min ≤ η j := by
      by_cases hne : (Finset.univ : Finset (Fin A.count)).Nonempty
      · exact ⟨Finset.univ.inf' hne η, (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hη_pos j,
          fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)⟩
      · refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
        exfalso; exact hne ⟨j, Finset.mem_univ j⟩
    obtain ⟨η_min, hη_min_pos, hη_min_le⟩ := hη_min_ex
    let δ_u : ℝ := min ((R_log / 2) / C_rel) (η_min / C_wirt)
    have hC_rel_pos : 0 < C_rel := by
      have : 0 ≤ ∑ j : Fin A.count, ‖chartRelHessCLM A hn hσ₀ hα1.le j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hC_wirt_pos : 0 < C_wirt := by
      have : 0 ≤ ∑ j : Fin A.count, ‖chartWirtHessCLM A hn hα1.le j‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    have hδ_pos : 0 < δ_u := lt_min (div_pos (by positivity) hC_rel_pos)
      (div_pos hη_min_pos hC_wirt_pos)
    refine ⟨δ_u, hδ_pos, fun u hu j ↦ ⟨?_, ?_⟩⟩
    · have hle : ‖chartRelHessCLM A hn hσ₀ hα1.le j‖ ≤ C_rel := by
        have h1 : ‖chartRelHessCLM A hn hσ₀ hα1.le j‖ ≤
            ∑ k : Fin A.count, ‖chartRelHessCLM A hn hσ₀ hα1.le k‖ :=
          Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ j)
        linarith
      have hδ_le : δ_u ≤ (R_log / 2) / C_rel := min_le_left _ _
      calc ‖chartRelHessCLM A hn hσ₀ hα1.le j u‖
          ≤ ‖chartRelHessCLM A hn hσ₀ hα1.le j‖ * ‖u‖ :=
            (chartRelHessCLM A hn hσ₀ hα1.le j).le_opNorm u
        _ ≤ C_rel * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < C_rel * δ_u := mul_lt_mul_of_pos_left hu hC_rel_pos
        _ ≤ C_rel * ((R_log / 2) / C_rel) := mul_le_mul_of_nonneg_left hδ_le hC_rel_pos.le
        _ = R_log / 2 := mul_div_cancel₀ _ hC_rel_pos.ne'
    · have hle : ‖chartWirtHessCLM A hn hα1.le j‖ ≤ C_wirt := by
        have h1 : ‖chartWirtHessCLM A hn hα1.le j‖ ≤
            ∑ k : Fin A.count, ‖chartWirtHessCLM A hn hα1.le k‖ :=
          Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ j)
        linarith
      have hδ_le : δ_u ≤ η_min / C_wirt := min_le_right _ _
      calc ‖chartWirtHessCLM A hn hα1.le j u‖
          ≤ ‖chartWirtHessCLM A hn hα1.le j‖ * ‖u‖ :=
            (chartWirtHessCLM A hn hα1.le j).le_opNorm u
        _ ≤ C_wirt * ‖u‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        _ < C_wirt * δ_u := mul_lt_mul_of_pos_left hu hC_wirt_pos
        _ ≤ C_wirt * (η_min / C_wirt) := mul_le_mul_of_nonneg_left hδ_le hC_wirt_pos.le
        _ = η_min := mul_div_cancel₀ _ hC_wirt_pos.ne'
        _ ≤ η j := hη_min_le j
  obtain ⟨δ_u, hδ_u_pos, hδ_u⟩ := hδ_ex
  -- Apply the Banach-space Inverse Function Theorem at `0`.
  have hinv_mem : ∀ᶠ h in 𝓝 (0 : TauCeti.Manifold.ManifoldCkHolder 0 A α),
      Φ (hΦ_deriv.localInverse Φ CLE 0 h) = h ∧ ‖hΦ_deriv.localInverse Φ CLE 0 h‖ < δ_u := by
    have h1 := hΦ_deriv.eventually_right_inverse
    rw [hΦ0] at h1
    have h2 : ∀ᶠ h in 𝓝 (0 : TauCeti.Manifold.ManifoldCkHolder 0 A α),
        ‖hΦ_deriv.localInverse Φ CLE 0 h‖ < δ_u := by
      have ht := hΦ_deriv.localInverse_tendsto
      rw [hΦ0] at ht
      exact ht.eventually ((isOpen_lt continuous_norm continuous_const).mem_nhds
        (by simpa using hδ_u_pos))
    exact h1.and h2
  obtain ⟨ε_h, hε_h_pos, hε_h⟩ := Metric.eventually_nhds_iff.mp hinv_mem
  let F_holder : TauCeti.Manifold.ManifoldCkHolder 0 A α :=
    TauCeti.Manifold.ManifoldCkHolder.ofSmooth A hα1.le F
  let ε_t : ℝ := ε_h / (‖F_holder‖ + 1)
  have hε_t_pos : 0 < ε_t := div_pos hε_h_pos (by positivity)
  refine ⟨ε_t, hε_t_pos, fun t ht ↦ ?_⟩
  let h : TauCeti.Manifold.ManifoldCkHolder 0 A α := (t - t₀) • F_holder
  have hh_dist : dist h 0 < ε_h := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h1 : |t - t₀| < ε_t := by simpa [Real.dist_eq] using ht
    calc |t - t₀| * ‖F_holder‖ ≤ |t - t₀| * (‖F_holder‖ + 1) := by gcongr; linarith
      _ < ε_t * (‖F_holder‖ + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = ε_h := div_mul_cancel₀ ε_h (by positivity)
  obtain ⟨hΦv_eq, hv_small⟩ := hε_h hh_dist
  let v : TauCeti.Manifold.ManifoldCkHolder 2 A α := hΦ_deriv.localInverse Φ CLE 0 h
  let c₁ : ℝ := TauCeti.Manifold.avgCLM 2 A α v
  have hv_pos_supp : ∀ (k : Fin A.count) (y : A.chartSupport k),
      (hermMat (atlasPullbackForm A hn σ₀ k)
        ⟨(atlasHoloEquiv E hn).symm y.1, by
          rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
          exact A.chartBall_subset_chartBall2 k (A.chartSupport_subset_chartBall k y.2)⟩ +
      wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn k ↦ v (atlasHoloChart A hn k w)))
        ((atlasHoloEquiv E hn).symm y.1)).PosDef := fun k y ↦ by
    have hW_lt : ‖wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn k ↦
          v (atlasHoloChart A hn k w))) ((atlasHoloEquiv E hn).symm y.1)‖ < η k := by
      rw [← chartWirtHessCLM_apply A hn hα1.le k v y]
      exact ((chartWirtHessCLM A hn hα1.le k v).norm_apply_le y).trans_lt (hδ_u v hv_small k).2
    have hW_herm : (wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn k ↦
        v (atlasHoloChart A hn k w))) ((atlasHoloEquiv E hn).symm y.1)).IsHermitian := by
      have hz : (atlasHoloEquiv E hn).symm y.1 ∈ atlasHoloDom A hn k := by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartBall_subset_chartBall2 k (A.chartSupport_subset_chartBall k y.2)
      exact wirtHess_isHermitian (contDiffAt_extZero_of_contMDiffAt (z := ⟨_, hz⟩)
        (v.contMDiff.comp
          (((atlasHoloChart_isLocalDiffeomorph A hn k).restrictScalars ℝ).contMDiff.of_le
            (by simp))).contMDiffAt)
    exact hη_pd k y _ hW_herm hW_lt
  have hv_pos : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      (hermMat (atlasPullbackForm A hn σ₀ j) z +
        wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ v (atlasHoloChart A hn j w)))
          z.1).PosDef := fun j z ↦ by
    obtain ⟨k, hk_ne⟩ : ∃ k : Fin A.count, A.partition k (atlasHoloChart A hn j z) ≠ 0 := by
      by_contra hall; push Not at hall
      have hsum := A.partition_sum_eq_one (atlasHoloChart A hn j z)
      have h0 : ∑ k : Fin A.count, A.partition k (atlasHoloChart A hn j z) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ hall k
      linarith
    obtain ⟨hx_open, hys⟩ := mem_chartOpen_and_chartSupport_of_partition_ne_zero A hk_ne
    let w : atlasHoloDom A hn k :=
      ⟨(atlasHoloEquiv E hn).symm (A.chartCoord k (atlasHoloChart A hn j z)), by
        rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
        exact A.chartBall_subset_chartBall2 k (A.chartSupport_subset_chartBall k hys)⟩
    have hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w := by
      symm
      calc atlasHoloChart A hn k w
          = TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center k)
              (A.chartCoord k (atlasHoloChart A hn j z)) := by
              rw [atlasHoloChart_apply]
              dsimp only [w]
              rw [ContinuousLinearEquiv.apply_symm_apply]
        _ = atlasHoloChart A hn j z :=
              A.chartInv_chartCoord k (A.chartOpen2_subset_chartOpen3 k
                (A.chartOpen_subset_chartOpen2 k hx_open))
    exact (atlasHolo_posDef_and_logDet_invariant A hn hσ₀ v.contMDiff hzw).1.mpr
      (hv_pos_supp k ⟨A.chartCoord k (atlasHoloChart A hn j z), hys⟩)
  let g_rhs : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ (t - t₀) * F x + c₁,
      (contMDiff_const.mul F.contMDiff).add contMDiff_const⟩
  have hv_pde : ∀ (j : Fin A.count) (z : atlasHoloDom A hn j),
      Real.log (hermMat (atlasPullbackForm A hn σ₀ j) z +
          wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦ v (atlasHoloChart A hn j w)))
            z.1).det.re -
        Real.log (hermMat (atlasPullbackForm A hn σ₀ j) z).det.re =
        g_rhs (atlasHoloChart A hn j z) := fun j z ↦ by
    let x := atlasHoloChart A hn j z
    let Hj := hermMat (atlasPullbackForm A hn σ₀ j) z
    let Wj := wirtHess (extZero (F := ℝ) (fun w : atlasHoloDom A hn j ↦
      v (atlasHoloChart A hn j w))) z.1
    have hσ₀j := hσ₀.mpullback_of_isLocalDiffeomorph (atlasHoloChart_isLocalDiffeomorph A hn j)
    have hHj_pos : Hj.PosDef := hermMat_posDef hσ₀j z
    have hHj_unit : IsUnit Hj.det := isUnit_iff_ne_zero.mpr hHj_pos.det_pos.ne'
    have hHj_det_pos : 0 < Hj.det.re := (RCLike.pos_iff.mp hHj_pos.det_pos).1
    have hHj_det_im : Hj.det.im = 0 := (RCLike.pos_iff.mp hHj_pos.det_pos).2
    have hHW_pos : (Hj + Wj).PosDef := hv_pos j z
    have hHW_det_pos : 0 < (Hj + Wj).det.re := (RCLike.pos_iff.mp hHW_pos.det_pos).1
    have hdet_fac : (Hj + Wj).det.re = Hj.det.re * (1 + Hj⁻¹ * Wj).det.re := by
      have hmat : Hj + Wj = Hj * (1 + Hj⁻¹ * Wj) := by
        rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv Hj hHj_unit, Matrix.one_mul]
      have hdet : (Hj + Wj).det = Hj.det * (1 + Hj⁻¹ * Wj).det := by
        rw [hmat, Matrix.det_mul]
      have hre := congrArg Complex.re hdet
      rw [Complex.mul_re, hHj_det_im] at hre
      linarith
    have hlog_eq : Real.log (Hj + Wj).det.re - Real.log Hj.det.re =
        Real.log (1 + Hj⁻¹ * Wj).det.re := by
      have hpos1 : 0 < (1 + Hj⁻¹ * Wj).det.re := by nlinarith
      rw [hdet_fac, Real.log_mul hHj_det_pos.ne' hpos1.ne']
      ring
    rw [hlog_eq]
    have hΦx := congrArg (fun u : TauCeti.Manifold.ManifoldCkHolder 0 A α ↦ u x) hΦv_eq
    have hhx : h x = (t - t₀) * F x := by
      dsimp only [h, F_holder]
      rw [TauCeti.Manifold.ManifoldCkHolder.smul_apply,
        TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply]
    rw [hhx] at hΦx
    have hΦx_val : Φ v x = Real.log (1 + Hj⁻¹ * Wj).det.re - c₁ := by
      dsimp only [Φ, c₁, assemble]
      rw [TauCeti.Manifold.ManifoldCkHolder.sub_apply,
        TauCeti.Manifold.ManifoldCkHolder.ofSupportedPieces_apply,
        TauCeti.Manifold.ManifoldCkHolder.constCLM_apply]
      congr 1
      have hterm (k : Fin A.count) :
          A.pushforward k (toSupp k (holderComp g_log hR_pos hcd_log
            (chartRelHessCLM A hn hσ₀ hα1.le k v)) : HolderSpace α _ ℝ) x =
            A.partition k x * Real.log (1 + Hj⁻¹ * Wj).det.re := by
        by_cases hpart : A.partition k x = 0
        · rw [hpart, zero_mul]
          by_cases hx3 : x ∈ A.chartOpen3 k
          · rw [A.pushforward_of_mem k _ hx3]
            by_cases hys : A.chartCoord k x ∈ A.chartSupport k
            · dsimp only [toSupp]
              rw [partitionMulExtendCLM_apply_of_mem _ _ _ _ _ hys,
                A.partitionChart_of_mem k (A.chartSupport_subset_chartBall k hys),
                A.chartInv_chartCoord k hx3, hpart, zero_mul]
            · exact partitionMulExtendCLM_apply_of_notMem _ _ _ _ _ hys
          · exact A.pushforward_of_notMem k _ hx3
        · obtain ⟨hx_open, hys⟩ := mem_chartOpen_and_chartSupport_of_partition_ne_zero A hpart
          have hx3 : x ∈ A.chartOpen3 k := A.chartOpen2_subset_chartOpen3 k
            (A.chartOpen_subset_chartOpen2 k hx_open)
          rw [A.pushforward_of_mem k _ hx3]
          dsimp only [toSupp]
          rw [partitionMulExtendCLM_apply_of_mem _ _ _ _ _ hys,
            A.partitionChart_of_mem k (A.chartSupport_subset_chartBall k hys),
            A.chartInv_chartCoord k hx3,
            holderComp_apply g_log hR_pos hcd_log (hδ_u v hv_small k).1,
            chartRelHessCLM_apply]
          let w : atlasHoloDom A hn k :=
            ⟨(atlasHoloEquiv E hn).symm (A.chartCoord k x), by
              rw [mem_atlasHoloDom, ContinuousLinearEquiv.apply_symm_apply]
              exact A.chartBall_subset_chartBall2 k (A.chartSupport_subset_chartBall k hys)⟩
          have hzw : atlasHoloChart A hn j z = atlasHoloChart A hn k w := by
            symm
            calc atlasHoloChart A hn k w
                = TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center k)
                    (A.chartCoord k x) := by
                    rw [atlasHoloChart_apply]
                    dsimp only [w]
                    rw [ContinuousLinearEquiv.apply_symm_apply]
              _ = x := A.chartInv_chartCoord k hx3
          have hdet_inv := (atlasHolo_posDef_and_logDet_invariant A hn hσ₀ v.contMDiff hzw).2
          dsimp only [g_log]
          rw [← hdet_inv]
      simp_rw [hterm, ← Finset.sum_mul, A.partition_sum_eq_one x, one_mul]
    rw [hΦx_val] at hΦx
    change Real.log (1 + Hj⁻¹ * Wj).det.re = (t - t₀) * F x + c₁
    linarith
  obtain ⟨hv_smooth, hτ_kahler, hvol₁⟩ :=
    contMDiff_of_mongeAmpere_holder hn_pos hn A hα hα1 hσ₀ g_rhs v hv_pos hv_pde
  let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨(v : M → ℝ), hv_smooth⟩
  have hpert_add : σ₀.perturbedForm ψ = σ.perturbedForm (φ₀ + ψ) :=
    (SmoothTwoForm.perturbedForm_add σ φ₀ ψ).symm
  refine ⟨φ₀ + ψ, c₀ + c₁, hpert_add ▸ hτ_kahler, fun x ↦ ?_⟩
  rw [← hpert_add, hvol₁ x, hvol₀ x, smul_smul, ← Real.exp_add]
  have hexp : g_rhs x + (t₀ * F x + c₀) = t * F x + (c₀ + c₁) := by
    change (t - t₀) * F x + c₁ + (t₀ * F x + c₀) = _; ring
  rw [hexp]

end ContinuityOpenness

end TauCeti

end
