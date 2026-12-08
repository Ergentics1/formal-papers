/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled

/-!
# Local $C^{k,\alpha}$ Calculus and Linear Elliptic Interior Schauder Bootstrap

Foundations (under standard Lean axioms) for higher-order interior Schauder regularity on Euclidean
domains:

1. **Local $C^{k,\alpha}$ calculus** (`TauCeti.IsCkAlphaLoc`): restriction, locality, congruence,
   compact patching, `C^{k+1} → C^{k,α}`, linear operations, linear-equivalence pullback,
   partial-derivative characterization, pointwise `ℝ`/`ℂ` products, and nonvanishing inversion.
2. **Cauchy-interpolation limit & core difference-quotient Schauder step**
   (`TauCeti.core_diffQuot_schauder_step`).
3. **Linear elliptic interior Schauder bootstrap** (`TauCeti.linearElliptic_isCkAlphaLoc`).
-/

@[expose] public section
noncomputable section

open Metric Set Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace TauCeti

/-! ### Part 1: Local $C^{k,\alpha}$ regularity (`IsCkAlphaLoc`) and its calculus -/

section IsCkAlphaLocSec

/-- Local $C^{k,\alpha}$ regularity on a set `U`: `f` is `C^k` on `U` and around every point of
`U` there is a closed ball inside `U` on which `iteratedFDeriv ℝ k f` is `α`-Hölder. -/
def IsCkAlphaLoc {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (f : E → F) (U : Set E) : Prop :=
  ContDiffOn ℝ k f U ∧
    ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U ∧
      ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ k f) (closedBall x r)

section GeneralNormed

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Restricting `IsCkAlphaLoc` to an open subset. -/
theorem IsCkAlphaLoc.mono {k : ℕ} {α : ℝ≥0} {f : E → F} {U V : Set E}
    (hf : IsCkAlphaLoc k α f U) (hV : IsOpen V) (hVU : V ⊆ U) : IsCkAlphaLoc k α f V := by
  refine ⟨hf.1.mono hVU, fun x hx ↦ ?_⟩
  obtain ⟨r₁, hr₁, _, H₀, hH₀⟩ := hf.2 x (hVU hx)
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp hV x hx
  exact ⟨min r₁ (r₂ / 2), lt_min hr₁ (half_pos hr₂),
    (closedBall_subset_ball (by linarith [min_le_right r₁ (r₂ / 2)])).trans hsub₂,
    H₀, hH₀.mono (closedBall_subset_closedBall (min_le_left _ _))⟩

/-- `IsCkAlphaLoc` is local on open sets. -/
theorem isCkAlphaLoc_of_locally {k : ℕ} {α : ℝ≥0} {f : E → F} {U : Set E}
    (h : ∀ x ∈ U, ∃ r > 0, closedBall x r ⊆ U ∧ IsCkAlphaLoc k α f (ball x r)) :
    IsCkAlphaLoc k α f U :=
  ⟨fun x hx ↦ let ⟨_, hr, _, hl⟩ := h x hx
      (hl.1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffWithinAt,
    fun x hx ↦ let ⟨_, hr, hsub, hl⟩ := h x hx
      let ⟨ρ, hρ, hρsub, H₀, hH₀⟩ := hl.2 x (mem_ball_self hr)
      ⟨ρ, hρ, hρsub.trans (ball_subset_closedBall.trans hsub), H₀, hH₀⟩⟩

/-- Congruence of `IsCkAlphaLoc` on an open set. -/
theorem IsCkAlphaLoc.congr {k : ℕ} {α : ℝ≥0} {f g : E → F} {U : Set E}
    (hU : IsOpen U) (hf : IsCkAlphaLoc k α f U) (hfg : EqOn f g U) :
    IsCkAlphaLoc k α g U := by
  refine ⟨hf.1.congr (fun x hx ↦ (hfg hx).symm), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub, H₀, hH₀⟩ := hf.2 x hx
  refine ⟨r, hr, hsub, H₀, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have heq (w : E) (hw : w ∈ closedBall x r) :
      iteratedFDeriv ℝ k g w = iteratedFDeriv ℝ k f w := by
    have hev : g =ᶠ[𝓝 w] f :=
      Filter.eventually_of_mem (hU.mem_nhds (hsub hw)) fun u hu ↦ (hfg hu).symm
    exact (hev.iteratedFDeriv ℝ k).eq_of_nhds
  rw [heq y hy, heq z hz]; exact hH₀.dist_le hy hz

/-- Patching local Hölder bounds from `IsCkAlphaLoc` onto any compact subset `K ⊆ U`. -/
theorem IsCkAlphaLoc.holderOnWith_compact {k : ℕ} {α : ℝ≥0} {f : E → F} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : IsCkAlphaLoc k α f U) :
    ∃ H : ℝ≥0, HolderOnWith H α (iteratedFDeriv ℝ k f) K := by
  classical
  set g := iteratedFDeriv ℝ k f
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (f := fun x ↦ ‖g x‖) fun x hx ↦
    ((hf.1.contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv le_rfl
      ).norm.continuousWithinAt
  set N' : ℝ≥0 := N.toNNReal
  have hN' (x : E) (hx : x ∈ K) : ‖g x‖ ≤ N' := by
    have h := hN x hx; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (Real.le_coe_toNNReal N)
  choose! r hr _ Hloc hHloc using fun x (hx : x ∈ K) ↦ hf.2 x (hKU hx)
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x / 2))
    fun x hx ↦ ball_mem_nhds x (half_pos (hr x hx))
  obtain ⟨δ, hδ, hδK⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : t ↦ ball (z : E) (r z / 2)) (fun _ ↦ isOpen_ball) fun y hy ↦ by
      obtain ⟨z, hzt, hyz⟩ := mem_iUnion₂.mp (hcov hy)
      exact mem_iUnion.mpr ⟨⟨z, hzt⟩, hyz⟩
  refine ⟨(∑ z ∈ t, Hloc z) + (2 * (N' : ℝ) / δ ^ (α : ℝ)).toNNReal,
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  by_cases hlt : dist x y < δ
  · obtain ⟨⟨z, hzt⟩, hz⟩ := hδK x hx; have hzK := htK z hzt
    have hsub_cb : ball z (r z / 2) ⊆ closedBall z (r z) :=
      (ball_subset_ball (half_le_self (hr z hzK).le)).trans ball_subset_closedBall
    have hloc := (hHloc z hzK).dist_le (hsub_cb (hz (mem_ball_self hδ)))
      (hsub_cb (hz (mem_ball.mpr (by rw [dist_comm]; exact hlt))))
    have hle : (Hloc z : ℝ) ≤ ∑ w ∈ t, (Hloc w : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun w ↦ Hloc w) (fun _ _ ↦ zero_le) hzt
    refine hloc.trans ?_
    push_cast
    nlinarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ),
      NNReal.coe_nonneg ((2 * (N' : ℝ) / δ ^ (α : ℝ)).toNNReal)]
  · push Not at hlt
    have hδα : 0 < δ ^ (α : ℝ) := Real.rpow_pos_of_pos hδ _
    have hpow : δ ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow hδ.le hlt α.coe_nonneg
    have hbd : dist (g x) (g y) ≤ 2 * (N' : ℝ) :=
      (dist_le_norm_add_norm _ _).trans (by linarith [hN' x hx, hN' y hy])
    have h2 : 2 * (N' : ℝ) ≤ (2 * (N' : ℝ) / δ ^ (α : ℝ)) * dist x y ^ (α : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδα]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : 2 * (N' : ℝ) / δ ^ (α : ℝ) ≤ ((2 * (N' : ℝ) / δ ^ (α : ℝ)).toNNReal : ℝ) :=
      Real.le_coe_toNNReal _
    have h4 := hbd.trans (h2.trans (mul_le_mul_of_nonneg_right h3
      (Real.rpow_nonneg dist_nonneg _)))
    have hsum_nn : 0 ≤ ∑ z ∈ t, (Hloc z : ℝ) :=
      Finset.sum_nonneg fun z _ ↦ (Hloc z).coe_nonneg
    push_cast
    nlinarith [Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)]

/-- Every `C^{k+1}` function on an open set `U` is locally `C^{k,α}` for all `α ≤ 1`. -/
theorem isCkAlphaLoc_of_contDiffOn_succ {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (k + 1 : ℕ) f U) : IsCkAlphaLoc k α f U := by
  refine ⟨hf.of_le (by norm_cast; omega), fun x hx ↦ ?_⟩
  have hf' : ContDiffOn ℝ 1 (iteratedFDeriv ℝ k f) U := fun y hy ↦
    ((hf.contDiffAt (hU.mem_nhds hy)).iteratedFDeriv_right (m := 1)
      (by norm_cast; omega)).contDiffWithinAt
  have hcont : ContinuousAt (fun y ↦ ‖fderiv ℝ (iteratedFDeriv ℝ k f) y‖) x :=
    ((hf'.fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.continuousAt
      (hU.mem_nhds hx)).norm
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨r₂, hr₂, hbd⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set r := min (r₁ / 2) (r₂ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hr₂)
  have hcb_sub : closedBall x r ⊆ U :=
    (closedBall_subset_ball (by dsimp [r]; linarith [min_le_left (r₁ / 2) (r₂ / 2)])).trans hsub₁
  set M : ℝ := ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖ + 1
  have hbd_cb : ∀ y ∈ closedBall x r, ‖fderiv ℝ (iteratedFDeriv ℝ k f) y‖ ≤ M := fun y hy ↦ by
    have hd := hbd ((mem_closedBall.mp hy).trans_lt
      (by dsimp [r]; linarith [min_le_right (r₁ / 2) (r₂ / 2)]))
    rw [Real.dist_eq] at hd; dsimp [M]; linarith [(abs_lt.mp hd).2]
  refine ⟨r, hr, hcb_sub, (M * (2 * r) ^ (1 - (α : ℝ))).toNNReal,
    HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have hlip : dist (iteratedFDeriv ℝ k f y) (iteratedFDeriv ℝ k f z) ≤ M * dist y z := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw ↦ (hf'.differentiableOn one_ne_zero w (hcb_sub hw)).differentiableAt
        (hU.mem_nhds (hcb_sub hw))) hbd_cb hz hy
  have hdiam : dist y z ≤ 2 * r := by
    linarith [dist_triangle y x z, dist_comm x z, mem_closedBall.mp hy, mem_closedBall.mp hz]
  have h1α : 0 ≤ 1 - (α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hα1)
  have hrpow : dist y z ≤ (2 * r) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
    by_cases h0 : dist y z = 0
    · rw [h0]; positivity
    · have hp : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      calc dist y z = dist y z ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by
            rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
        _ ≤ (2 * r) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ) := by gcongr
  calc dist (iteratedFDeriv ℝ k f y) (iteratedFDeriv ℝ k f z)
      ≤ M * ((2 * r) ^ (1 - (α : ℝ)) * dist y z ^ (α : ℝ)) :=
        hlip.trans (mul_le_mul_of_nonneg_left hrpow (by dsimp [M]; positivity))
    _ ≤ ((M * (2 * r) ^ (1 - (α : ℝ))).toNNReal : ℝ) * dist y z ^ (α : ℝ) := by
        rw [← mul_assoc]; gcongr; exact Real.le_coe_toNNReal _

/-- Every smooth function on an open set `U` is `IsCkAlphaLoc k α` for all `k` and `α ≤ 1`. -/
theorem isCkAlphaLoc_of_contDiffOn_infty {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) : IsCkAlphaLoc k α f U :=
  isCkAlphaLoc_of_contDiffOn_succ hα1 hU (hf.of_le (by simp))

/-- Dropping regularity order by one in `IsCkAlphaLoc`. -/
theorem IsCkAlphaLoc.of_succ {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F} {U : Set E}
    (hU : IsOpen U) (hf : IsCkAlphaLoc (k + 1) α f U) : IsCkAlphaLoc k α f U :=
  isCkAlphaLoc_of_contDiffOn_succ hα1 hU hf.1

/-- Dropping regularity order arbitrarily in `IsCkAlphaLoc`. -/
theorem IsCkAlphaLoc.of_le {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {α : ℝ≥0} (hα1 : α ≤ 1) {f : E → F}
    {U : Set E} (hU : IsOpen U) (hf : IsCkAlphaLoc k₂ α f U) : IsCkAlphaLoc k₁ α f U := by
  induction hk with | refl => exact hf | step _ ih => exact ih (hf.of_succ hα1 hU)

/-- Compact `α`-Hölder bound on `f` itself from `IsCkAlphaLoc 0 α f U`. -/
theorem IsCkAlphaLoc.holderOnWith_compact_zero {α : ℝ≥0} {f : E → F} {U K : Set E}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hf : IsCkAlphaLoc 0 α f U) :
    ∃ H : ℝ≥0, HolderOnWith H α f K := by
  obtain ⟨H, hH⟩ := hf.holderOnWith_compact hU hK hKU
  exact ⟨H, HolderOnWith.of_dist_le fun y hy z hz ↦ by
    simpa only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using hH.dist_le hy hz⟩

/-- Constant functions are `IsCkAlphaLoc`. -/
theorem isCkAlphaLoc_const {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {U : Set E} (hU : IsOpen U) (c : F) :
    IsCkAlphaLoc k α (fun _ : E ↦ c) U :=
  isCkAlphaLoc_of_contDiffOn_infty hα1 hU contDiffOn_const

/-- Addition preserves `IsCkAlphaLoc` on an open set. -/
theorem IsCkAlphaLoc.add {k : ℕ} {α : ℝ≥0} {f g : E → F} {U : Set E}
    (hU : IsOpen U) (hf : IsCkAlphaLoc k α f U) (hg : IsCkAlphaLoc k α g U) :
    IsCkAlphaLoc k α (fun x ↦ f x + g x) U := by
  refine ⟨hf.1.add hg.1, fun x hx ↦ ?_⟩
  obtain ⟨r₁, hr₁, hsub₁, H₁, hH₁⟩ := hf.2 x hx
  obtain ⟨r₂, hr₂, _, H₂, hH₂⟩ := hg.2 x hx
  set r := min r₁ r₂
  have hcb : closedBall x r ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁
  refine ⟨r, lt_min hr₁ hr₂, hcb, H₁ + H₂, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  change dist (iteratedFDeriv ℝ k (f + g) y) (iteratedFDeriv ℝ k (f + g) z) ≤ _
  rw [iteratedFDeriv_add_apply (hf.1.contDiffAt (hU.mem_nhds (hcb hy)))
      (hg.1.contDiffAt (hU.mem_nhds (hcb hy))),
    iteratedFDeriv_add_apply (hf.1.contDiffAt (hU.mem_nhds (hcb hz)))
      (hg.1.contDiffAt (hU.mem_nhds (hcb hz)))]
  exact ((hH₁.mono (closedBall_subset_closedBall (min_le_left _ _))).add
    (hH₂.mono (closedBall_subset_closedBall (min_le_right _ _)))).dist_le hy hz

/-- Constant scalar multiplication preserves `IsCkAlphaLoc` on an open set. -/
theorem IsCkAlphaLoc.const_smul {k : ℕ} {α : ℝ≥0} {f : E → F} {U : Set E}
    (hU : IsOpen U) (c : ℝ) (hf : IsCkAlphaLoc k α f U) :
    IsCkAlphaLoc k α (fun x ↦ c • f x) U := by
  refine ⟨hf.1.const_smul c, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub, H₀, hH₀⟩ := hf.2 x hx
  refine ⟨r, hr, hsub, ‖c‖₊ * H₀, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  change dist (iteratedFDeriv ℝ k (c • f) y) (iteratedFDeriv ℝ k (c • f) z) ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.1.contDiffAt (hU.mem_nhds (hsub hy))),
    iteratedFDeriv_const_smul_apply (hf.1.contDiffAt (hU.mem_nhds (hsub hz))),
    dist_eq_norm, ← smul_sub, norm_smul, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (hH₀.dist_le hy hz) (norm_nonneg c)).trans_eq
    (by push_cast; ring)

/-- Subtraction preserves `IsCkAlphaLoc` on an open set. -/
theorem IsCkAlphaLoc.sub {k : ℕ} {α : ℝ≥0} {f g : E → F} {U : Set E}
    (hU : IsOpen U) (hf : IsCkAlphaLoc k α f U) (hg : IsCkAlphaLoc k α g U) :
    IsCkAlphaLoc k α (fun x ↦ f x - g x) U := by
  simpa only [sub_eq_add_neg, neg_one_smul] using hf.add hU (hg.const_smul hU (-1))

/-- Finite sums preserve `IsCkAlphaLoc` on an open set. -/
theorem IsCkAlphaLoc.sum {ι : Type*} {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1) {s : Finset ι}
    {f : ι → E → F} {U : Set E} (hU : IsOpen U) (hf : ∀ i ∈ s, IsCkAlphaLoc k α (f i) U) :
    IsCkAlphaLoc k α (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCkAlphaLoc_const hα1 hU (0 : F)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hU
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Post-composition with a continuous linear map preserves `IsCkAlphaLoc`. -/
theorem IsCkAlphaLoc.comp_clm_left {k : ℕ} {α : ℝ≥0} {f : E → F} {U : Set E}
    (hU : IsOpen U) (L : F →L[ℝ] G) (hf : IsCkAlphaLoc k α f U) :
    IsCkAlphaLoc k α (fun x ↦ L (f x)) U := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub, H₀, hH₀⟩ := hf.2 x hx
  refine ⟨r, hr, hsub, ‖L‖₊ * H₀, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  have h1 := L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hU.mem_nhds (hsub hy))) le_rfl
  have h2 := L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hU.mem_nhds (hsub hz))) le_rfl
  have hsub_eq : L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f z) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z) := by
    ext m; simp
  change dist (iteratedFDeriv ℝ k (L ∘ f) y) (iteratedFDeriv ℝ k (L ∘ f) z) ≤ _
  rw [dist_eq_norm, h1, h2, hsub_eq]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z)‖
      ≤ ‖L‖ * ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ :=
        L.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖L‖ * ((H₀ : ℝ) * dist y z ^ (α : ℝ)) :=
        mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hH₀.dist_le hy hz) (norm_nonneg L)
    _ = ((‖L‖₊ * H₀ : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring

/-- Pre-composition with a continuous linear equivalence preserves `IsCkAlphaLoc`. -/
theorem IsCkAlphaLoc.comp_cle_right {k : ℕ} {α : ℝ≥0} {f : E → F} {U : Set E}
    (e : G ≃L[ℝ] E) (hf : IsCkAlphaLoc k α f U) : IsCkAlphaLoc k α (f ∘ e) (e ⁻¹' U) := by
  refine ⟨hf.1.comp e.contDiff.contDiffOn (mapsTo_preimage _ _), fun x hx ↦ ?_⟩
  obtain ⟨r, hr, hsub, H₀, hH₀⟩ := hf.2 (e x) hx
  set M : ℝ := max ‖(e : G →L[ℝ] E)‖ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hmaps : MapsTo e (closedBall x (r / M)) (closedBall (e x) r) := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm, ← map_sub]
    calc ‖e (y - x)‖ ≤ M * ‖y - x‖ := ((e : G →L[ℝ] E).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      _ ≤ M * (r / M) := mul_le_mul_of_nonneg_left
          (by simpa [dist_eq_norm] using mem_closedBall.mp hy) hM.le
      _ = r := mul_div_cancel₀ r hM.ne'
  refine ⟨r / M, div_pos hr hM, hmaps.mono_right hsub,
    ‖(e : G →L[ℝ] E)‖₊ ^ k * H₀ * ‖(e : G →L[ℝ] E)‖₊ ^ (α : ℝ),
    HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  rw [dist_eq_norm, e.iteratedFDeriv_comp_right f y k, e.iteratedFDeriv_comp_right f z k]
  set Lm := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    fun _ : Fin k ↦ (e : G →L[ℝ] E)
  have hLm : ‖Lm‖ ≤ ‖(e : G →L[ℝ] E)‖ ^ k := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun T ↦ by
      rw [mul_comm]
      simpa [Lm] using T.norm_compContinuousLinearMap_le (fun _ : Fin k ↦ (e : G →L[ℝ] E))
  have he_dist : dist (e y) (e z) ≤ ‖(e : G →L[ℝ] E)‖ * dist y z := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact (e : G →L[ℝ] E).le_opNorm (y - z)
  change ‖Lm (iteratedFDeriv ℝ k f (e y)) - Lm (iteratedFDeriv ℝ k f (e z))‖ ≤ _
  rw [← map_sub Lm]
  calc ‖Lm (iteratedFDeriv ℝ k f (e y) - iteratedFDeriv ℝ k f (e z))‖
      ≤ ‖(e : G →L[ℝ] E)‖ ^ k * ((H₀ : ℝ) * dist (e y) (e z) ^ (α : ℝ)) :=
        (Lm.le_opNorm _).trans (mul_le_mul hLm
          (by rw [← dist_eq_norm]; exact hH₀.dist_le (hmaps hy) (hmaps hz))
          (norm_nonneg _) (by positivity))
    _ ≤ ‖(e : G →L[ℝ] E)‖ ^ k * ((H₀ : ℝ) * (‖(e : G →L[ℝ] E)‖ * dist y z) ^ (α : ℝ)) := by
        gcongr
    _ = ((‖(e : G →L[ℝ] E)‖₊ ^ k * H₀ * ‖(e : G →L[ℝ] E)‖₊ ^ (α : ℝ) : ℝ≥0) : ℝ) *
          dist y z ^ (α : ℝ) := by
        rw [Real.mul_rpow (norm_nonneg _) dist_nonneg]; push_cast; ring

/-- `IsCkAlphaLoc (k + 1) α f U` is equivalent to `DifferentiableOn ℝ f U` and
`IsCkAlphaLoc k α (fderiv ℝ f) U`. -/
theorem isCkAlphaLoc_succ_iff_fderiv {k : ℕ} {α : ℝ≥0} {f : E → F} {U : Set E} (hU : IsOpen U) :
    IsCkAlphaLoc (k + 1) α f U ↔ DifferentiableOn ℝ f U ∧ IsCkAlphaLoc k α (fderiv ℝ f) U := by
  have hcd : ContDiffOn ℝ (k + 1 : ℕ) f U ↔
      DifferentiableOn ℝ f U ∧ ContDiffOn ℝ k (fderiv ℝ f) U := by
    simpa using contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (n := (k : WithTop ℕ∞)) (f := f) hU
  have hhol (s : Set E) (H₀ : ℝ≥0) :
      HolderOnWith H₀ α (iteratedFDeriv ℝ (k + 1) f) s ↔
        HolderOnWith H₀ α (iteratedFDeriv ℝ k (fderiv ℝ f)) s := by
    simp only [HolderOnWith]; refine forall₄_congr fun y _ z _ ↦ ?_
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      Function.comp_apply, LinearIsometryEquiv.edist_map]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hcd.mp h1).1, (hcd.mp h1).2, fun x hx ↦
      let ⟨r, hr, hs, H₀, hH⟩ := h2 x hx; ⟨r, hr, hs, H₀, (hhol _ H₀).mp hH⟩⟩,
    fun ⟨hd, h1, h2⟩ ↦ ⟨hcd.mpr ⟨hd, h1⟩, fun x hx ↦
      let ⟨r, hr, hs, H₀, hH⟩ := h2 x hx; ⟨r, hr, hs, H₀, (hhol _ H₀).mpr hH⟩⟩⟩

/-- `IsCkAlphaLoc` for a tuple of functions into a finite Pi type. -/
theorem isCkAlphaLoc_pi_iff {ι : Type*} [Fintype ι] {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : E → ι → F} {U : Set E} (hU : IsOpen U) :
    IsCkAlphaLoc k α f U ↔ ∀ i : ι, IsCkAlphaLoc k α (fun x ↦ f x i) U := by
  classical
  refine ⟨fun hf i ↦ hf.comp_clm_left hU (ContinuousLinearMap.proj i), fun hf ↦ ?_⟩
  rw [show f = fun x ↦ ∑ i : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ F) i (f x i) by
    ext x j; simp [Finset.sum_apply, Pi.single_apply]]
  exact IsCkAlphaLoc.sum hα1 hU fun i _ ↦
    (hf i).comp_clm_left hU (ContinuousLinearMap.single ℝ (fun _ : ι ↦ F) i)

end GeneralNormed

section EuclideanCkAlpha

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def reconstructCLM (d : ℕ) : (Fin d → F) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ∑ l : Fin d, (EuclideanSpace.proj l).smulRight (c l)
      map_add' := fun c₁ c₂ ↦ by ext v; simp [Finset.sum_add_distrib, smul_add]
      map_smul' := fun r c ↦ by ext v; simp [Finset.smul_sum, smul_comm r] }
    (d : ℝ) fun c ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply]
      calc ‖∑ l : Fin d, (EuclideanSpace.proj l v) • c l‖
          ≤ ∑ l : Fin d, ‖(EuclideanSpace.proj l v) • c l‖ := norm_sum_le _ _
        _ ≤ ∑ _l : Fin d, ‖c‖ * ‖v‖ := Finset.sum_le_sum fun l _ ↦ by
            rw [norm_smul, mul_comm]
            exact mul_le_mul (norm_le_pi_norm c l)
              (by simpa [EuclideanSpace.proj] using PiLp.norm_apply_le v l)
              (norm_nonneg _) (norm_nonneg _)
        _ = (d : ℝ) * ‖c‖ * ‖v‖ := by simp [mul_assoc]

private lemma reconstructCLM_apply_eval (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) :
    reconstructCLM (F := F) d (fun l ↦ L (EuclideanSpace.single l 1)) = L := by
  ext v
  simp only [reconstructCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hv : v = ∑ l : Fin d, v.ofLp l • EuclideanSpace.single l (1 : ℝ) := by
    ext j; simp [PiLp.ofLp_single, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul]; rfl

/-- **Partial-derivative characterization of `IsCkAlphaLoc`** on `EuclideanSpace ℝ (Fin d)`. -/
theorem isCkAlphaLoc_succ_iff_partials {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin d) → F} {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    IsCkAlphaLoc (k + 1) α f U ↔
      DifferentiableOn ℝ f U ∧
        ∀ l : Fin d, IsCkAlphaLoc k α (fun x ↦ fderiv ℝ f x (EuclideanSpace.single l 1)) U := by
  rw [isCkAlphaLoc_succ_iff_fderiv hU]
  refine ⟨fun ⟨hd, hfd⟩ ↦ ⟨hd, fun l ↦
      hfd.comp_clm_left hU (ContinuousLinearMap.apply ℝ F (EuclideanSpace.single l 1))⟩,
    fun ⟨hd, hpart⟩ ↦ ⟨hd, ?_⟩⟩
  have hrec := ((isCkAlphaLoc_pi_iff hα1 hU).mpr hpart).comp_clm_left hU
    (reconstructCLM (F := F) d)
  rwa [show (fun x ↦ reconstructCLM (F := F) d
      (fun l : Fin d ↦ fderiv ℝ f x (EuclideanSpace.single l 1))) = fderiv ℝ f from
    funext fun x ↦ reconstructCLM_apply_eval (fderiv ℝ f x)] at hrec

/-- Second coordinate partial derivatives of a `C^{k+2,α}_{loc}` real function are
`C^{k,α}_{loc}`. -/
theorem IsCkAlphaLoc.fderiv_fderiv_single {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsCkAlphaLoc (k + 2) α w U) (p q : Fin d) :
    IsCkAlphaLoc k α (fun x ↦ fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
      (EuclideanSpace.single q 1)) U := by
  have h2 := ((isCkAlphaLoc_succ_iff_partials hα1 hU).mp
    (((isCkAlphaLoc_succ_iff_partials hα1 hU).mp hw).2 p)).2 q
  refine h2.congr hU fun x hx ↦ ?_
  have hw2 : ContDiffOn ℝ 2 w U := hw.1.of_le (show (2 : WithTop ℕ∞) ≤ ↑(k + 2) by norm_cast; omega)
  have hD1 : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw2.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero x hx
      ).differentiableAt (hU.mem_nhds hx)
  have hpt := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single q 1))
    (hD1.hasFDerivAt.clm_apply (hasFDerivAt_const (EuclideanSpace.single p 1) x)).fderiv
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add] at hpt
  rw [hpt]
  exact (hw2.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _

/-- Pointwise multiplication in `ℝ` or `ℂ` preserves `IsCkAlphaLoc` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem IsCkAlphaLoc.mul {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin d) → 𝕜} (hf : IsCkAlphaLoc k α f U) (hg : IsCkAlphaLoc k α g U) :
    IsCkAlphaLoc k α (fun x ↦ f x * g x) U := by
  induction k generalizing f g with
  | zero =>
    refine ⟨hf.1.mul hg.1, fun x hx ↦ ?_⟩
    obtain ⟨r₁, hr₁, hsub₁, H₁, hH₁⟩ := hf.2 x hx
    obtain ⟨r₂, hr₂, _, H₂, hH₂⟩ := hg.2 x hx
    set r := min r₁ r₂
    have hcb : closedBall x r ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁
    obtain ⟨Mf, hMf⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hf.1.continuousOn.mono hcb)
    obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
      (hg.1.continuousOn.mono hcb)
    set Mf' : ℝ≥0 := Mf.toNNReal; set Mg' : ℝ≥0 := Mg.toNNReal
    refine ⟨r, lt_min hr₁ hr₂, hcb, Mf' * H₂ + H₁ * Mg',
      HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    have hdf : ‖f y - f z‖ ≤ H₁ * dist y z ^ (α : ℝ) := by
      simpa only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using
        hH₁.dist_le (closedBall_subset_closedBall (min_le_left _ _) hy)
          (closedBall_subset_closedBall (min_le_left _ _) hz)
    have hdg : ‖g y - g z‖ ≤ H₂ * dist y z ^ (α : ℝ) := by
      simpa only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using
        hH₂.dist_le (closedBall_subset_closedBall (min_le_right _ _) hy)
          (closedBall_subset_closedBall (min_le_right _ _) hz)
    simp only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    rw [show f y * g y - f z * g z = f y * (g y - g z) + (f y - f z) * g z by ring]
    have hfy : ‖f y‖ ≤ Mf' := (hMf y hy).trans (Real.le_coe_toNNReal _)
    have hgz : ‖g z‖ ≤ Mg' := (hMg z hz).trans (Real.le_coe_toNNReal _)
    calc ‖f y * (g y - g z) + (f y - f z) * g z‖
        ≤ ‖f y‖ * ‖g y - g z‖ + ‖f y - f z‖ * ‖g z‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ Mf' * (H₂ * dist y z ^ (α : ℝ)) + (H₁ * dist y z ^ (α : ℝ)) * Mg' := by gcongr
      _ = ((Mf' * H₂ + H₁ * Mg' : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by push_cast; ring
  | succ k ih =>
    obtain ⟨hf_diff, hf_part⟩ := (isCkAlphaLoc_succ_iff_partials hα1 hU).mp hf
    obtain ⟨hg_diff, hg_part⟩ := (isCkAlphaLoc_succ_iff_partials hα1 hU).mp hg
    refine (isCkAlphaLoc_succ_iff_partials hα1 hU).mpr ⟨hf_diff.mul hg_diff, fun l ↦
      ((ih (hf.of_succ hα1 hU) (hg_part l)).add hU
        (ih (hf_part l) (hg.of_succ hα1 hU))).congr hU fun x hx ↦ by
        rw [fderiv_fun_mul ((hf_diff x hx).differentiableAt (hU.mem_nhds hx))
          ((hg_diff x hx).differentiableAt (hU.mem_nhds hx))]
        simp only [add_apply, smul_apply, smul_eq_mul]; ring⟩

/-- Finite products in `ℝ` or `ℂ` preserve `IsCkAlphaLoc`. -/
theorem IsCkAlphaLoc.prod {ι : Type*} {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin d) → 𝕜} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hf : ∀ i ∈ s, IsCkAlphaLoc k α (f i) U) :
    IsCkAlphaLoc k α (fun x ↦ ∏ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCkAlphaLoc_const hα1 hU (1 : 𝕜)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul hα1 hU
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Pointwise inversion of a nonvanishing `ℝ`- or `ℂ`-valued `IsCkAlphaLoc` function preserves
`IsCkAlphaLoc`. -/
theorem IsCkAlphaLoc.inv {𝕜 : Type*} [RCLike 𝕜] {k : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin d) → 𝕜} (hf : IsCkAlphaLoc k α f U) (hne : ∀ x ∈ U, f x ≠ 0) :
    IsCkAlphaLoc k α (fun x ↦ (f x)⁻¹) U := by
  induction k with
  | zero =>
    refine ⟨hf.1.inv hne, fun x hx ↦ ?_⟩
    obtain ⟨r₁, hr₁, hsub₁, H₁, hH₁⟩ := hf.2 x hx
    have hpos : 0 < ‖f x‖ / 2 := half_pos (norm_pos_iff.mpr (hne x hx))
    obtain ⟨r₂, hr₂, hcl⟩ := Metric.continuousAt_iff.mp
      (hf.1.continuousOn.continuousAt (hU.mem_nhds hx)) (‖f x‖ / 2) hpos
    set r := min r₁ (r₂ / 2)
    have hcb : closedBall x r ⊆ U := (closedBall_subset_closedBall (min_le_left _ _)).trans hsub₁
    have hlo (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ closedBall x r) : ‖f x‖ / 2 ≤ ‖f y‖ := by
      have hd := hcl ((mem_closedBall.mp hy).trans_lt
        (by dsimp [r]; linarith [min_le_right r₁ (r₂ / 2)]))
      rw [dist_eq_norm] at hd; linarith [norm_sub_norm_le (f x) (f y), norm_sub_rev (f x) (f y)]
    refine ⟨r, lt_min hr₁ (half_pos hr₂), hcb, ((‖f x‖ / 2)⁻¹ ^ 2).toNNReal * H₁,
      HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    simp only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    have hinv_sub : (f y)⁻¹ - (f z)⁻¹ = (f z - f y) / (f y * f z) := by
      field_simp [hne y (hcb hy), hne z (hcb hz)]
    have hdf : ‖f y - f z‖ ≤ H₁ * dist y z ^ (α : ℝ) := by
      simpa only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] using
        hH₁.dist_le (closedBall_subset_closedBall (min_le_left _ _) hy)
          (closedBall_subset_closedBall (min_le_left _ _) hz)
    rw [hinv_sub, norm_div, norm_mul, norm_sub_rev, div_eq_inv_mul]
    have hden : (‖f y‖ * ‖f z‖)⁻¹ ≤ (‖f x‖ / 2)⁻¹ ^ 2 :=
      calc (‖f y‖ * ‖f z‖)⁻¹ ≤ ((‖f x‖ / 2) * (‖f x‖ / 2))⁻¹ :=
            inv_anti₀ (by positivity) (by nlinarith [hlo y hy, hlo z hz])
        _ = (‖f x‖ / 2)⁻¹ ^ 2 := by rw [mul_inv, sq]
    calc (‖f y‖ * ‖f z‖)⁻¹ * ‖f y - f z‖
        ≤ (‖f x‖ / 2)⁻¹ ^ 2 * ((H₁ : ℝ) * dist y z ^ (α : ℝ)) :=
          mul_le_mul hden hdf (norm_nonneg _) (by positivity)
      _ = ((((‖f x‖ / 2)⁻¹ ^ 2).toNNReal * H₁ : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]; ring
  | succ k ih =>
    obtain ⟨hf_diff, hf_part⟩ := (isCkAlphaLoc_succ_iff_partials hα1 hU).mp hf
    have hinv_k := ih (hf.of_succ hα1 hU)
    refine (isCkAlphaLoc_succ_iff_partials hα1 hU).mpr
      ⟨fun x hx ↦ ((hf_diff x hx).differentiableAt (hU.mem_nhds hx)).inv (hne x hx)
          |>.differentiableWithinAt,
        fun l ↦ (((hinv_k.mul hα1 hU hinv_k).mul hα1 hU (hf_part l)).const_smul hU (-1 : ℝ)).congr
          hU fun x hx ↦ ?_⟩
    have hdf := ((hf_diff x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have hinv_d := ((hasDerivAt_inv (hne x hx)).hasFDerivAt.restrictScalars ℝ).comp x hdf
    rw [show (fun y ↦ (f y)⁻¹) = (fun y ↦ y⁻¹) ∘ f from rfl, hinv_d.fderiv]
    change (-1 : ℝ) • ((f x)⁻¹ * (f x)⁻¹ * fderiv ℝ f x (EuclideanSpace.single l 1)) =
      (fderiv ℝ f x (EuclideanSpace.single l 1)) • (-(f x ^ 2)⁻¹)
    simp only [smul_eq_mul, neg_one_smul]; ring

end EuclideanCkAlpha
end IsCkAlphaLocSec

/-! ### Part 2: Cauchy-interpolation limit & core difference-quotient Schauder step -/

section CoreSchauderStep

private lemma exists_tendstoUniformlyOn_of_uniformCauchy {X Y : Type*}
    [SeminormedAddCommGroup Y] [CompleteSpace Y] {S : Set X} {f : ℕ → X → Y}
    (hc : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ S, ‖f m x - f n x‖ < ε) :
    ∃ g : X → Y, TendstoUniformlyOn f g atTop S := by
  classical
  have hpt : ∀ x ∈ S, ∃ y : Y, Tendsto (fun n ↦ f n x) atTop (𝓝 y) := fun x hx ↦
    cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := hc ε hε; ⟨N, fun m hm n hn ↦ by rw [dist_eq_norm]; exact hN m hm n hn x hx⟩
  let g : X → Y := fun x ↦ if hx : x ∈ S then (hpt x hx).choose else f 0 x
  have hg_lim : ∀ x ∈ S, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := fun x hx ↦ by
    simp only [g, hx, ↓reduceDIte]; exact (hpt x hx).choose_spec
  refine ⟨g, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
  filter_upwards [Filter.eventually_ge_atTop N] with m hm x hx
  have hle : dist (g x) (f m x) ≤ ε / 2 :=
    le_of_tendsto (hg_lim x hx |>.dist tendsto_const_nhds) <| by
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      rw [dist_eq_norm]; exact (hN n hn m hm x hx).le
  linarith

private lemma uniformCauchy_fderiv_of_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α H : ℝ≥0} (hα : 0 < α) {x₀ : E} {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) {f : ℕ → E → F} {g : E → F}
    (hdiff : ∀ k, DifferentiableOn ℝ (f k) (ball x₀ r₂))
    (hhol : ∀ k, HolderOnWith H α (fderiv ℝ (f k)) (ball x₀ r₂))
    (hlim : TendstoUniformlyOn f g atTop (ball x₀ r₂)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ x ∈ closedBall x₀ r₁,
      ‖fderiv ℝ (f j) x - fderiv ℝ (f k) x‖ < ε := fun ε hε ↦ by
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  set δ := min ((r₂ - r₁) / 2) ((ε / (4 * ((H : ℝ) + 1))) ^ ((α : ℝ)⁻¹))
  have hδ : 0 < δ := lt_min (by linarith) (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
  set η := ε * δ / 16
  obtain ⟨N, hN⟩ :=
    Metric.tendstoUniformlyOn_iff.mp hlim η (by positivity) |> Filter.eventually_atTop.mp
  refine ⟨N, fun j hj k hk x hx ↦ ?_⟩
  have hball : ball x δ ⊆ ball x₀ r₂ := fun y hy ↦ by
    rw [mem_ball] at hy ⊢; rw [mem_closedBall] at hx
    linarith [dist_triangle y x x₀,
      min_le_left ((r₂ - r₁) / 2) ((ε / (4 * ((H : ℝ) + 1))) ^ ((α : ℝ)⁻¹))]
  have hM : ∀ y ∈ ball x δ, ‖f j y - f k y‖ ≤ 2 * η := fun y hy ↦ by
    rw [← dist_eq_norm]
    linarith [dist_triangle (f j y) (g y) (f k y), dist_comm (f j y) (g y),
      hN j hj y (hball hy), hN k hk y (hball hy)]
  have hcmp := HolderOnWith.norm_fderiv_sub_fderiv_le_of_norm_sub_le_ball
    ((hhol j).mono hball) ((hhol k).mono hball) ((hdiff j).mono hball) ((hdiff k).mono hball) hM hδ
  have h1 : 4 * (2 * η) / δ = ε / 2 := by dsimp [η]; field_simp [hδ.ne']; ring
  have hδα : δ ^ (α : ℝ) ≤ ε / (4 * ((H : ℝ) + 1)) :=
    (Real.rpow_le_rpow hδ.le (min_le_right _ _) hα_pos.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one])
  have h2 : ((H : ℝ) + H) * δ ^ (α : ℝ) < ε / 2 :=
    calc ((H : ℝ) + H) * δ ^ (α : ℝ)
        ≤ ((H : ℝ) + H) * (ε / (4 * ((H : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hδα (by positivity)
      _ < (2 * ((H : ℝ) + 1)) * (ε / (4 * ((H : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right (by linarith [H.coe_nonneg]) (div_pos hε (by positivity))
      _ = ε / 2 := by field_simp [show (H : ℝ) + 1 ≠ 0 by positivity]; ring
  linarith

private lemma contDiffOn_two_and_holderOnWith_of_tendstoUniformlyOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α H M : ℝ≥0} (hα : 0 < α) {x₀ : E} {r : ℝ} (hr : 0 < r)
    {w : ℕ → E → ℝ} {w_lim : E → ℝ}
    (hw_c2 : ∀ k, ContDiffOn ℝ 2 (w k) (ball x₀ (2 * r)))
    (hw_bd : ∀ k, ∀ x ∈ ball x₀ (2 * r), |w k x| ≤ M)
    (hw_hol : ∀ k, HolderOnWith H α (iteratedFDeriv ℝ 2 (w k)) (closedBall x₀ r))
    (hw_lim : TendstoUniformlyOn w w_lim atTop (closedBall x₀ r)) :
    ContDiffOn ℝ 2 w_lim (ball x₀ (r / 2)) ∧
      HolderOnWith H α (iteratedFDeriv ℝ 2 w_lim) (closedBall x₀ (r / 4)) := by
  set N₂ : ℝ := 2 * (M : ℝ) / (r / 16) ^ 2 + 3 * (H : ℝ) * (r / 16) ^ (α : ℝ)
  have hD1_lip (k : ℕ) : HolderOnWith N₂.toNNReal 1 (fderiv ℝ (w k)) (ball x₀ (7 * r / 8)) := by
    refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
    rw [NNReal.coe_one, Real.rpow_one, Real.coe_toNNReal _ (by dsimp [N₂]; positivity),
      dist_eq_norm, dist_eq_norm]
    refine (convex_ball x₀ (7 * r / 8)).norm_image_sub_le_of_norm_fderiv_le
      (fun u hu ↦ ((hw_c2 k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
        |>.differentiableOn one_ne_zero u (ball_subset_ball (by linarith) hu)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hu))) (fun u hu ↦ ?_) hz hy
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hw_hol k).norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball (hw_c2 k)
      (closedBall_subset_ball (by linarith))
      (fun v hv ↦ by
        rw [Real.norm_eq_abs]; exact hw_bd k v (closedBall_subset_ball (by linarith) hv))
      (by positivity) fun v hv ↦ by
        rw [mem_closedBall] at hv ⊢; linarith [dist_triangle v u x₀, mem_ball.mp hu]
  obtain ⟨g₁, hg₁⟩ := exists_tendstoUniformlyOn_of_uniformCauchy <|
    uniformCauchy_fderiv_of_holder (α := 1) zero_lt_one (r₁ := 3 * r / 4) (r₂ := 7 * r / 8)
      (by linarith)
      (fun k ↦ ((hw_c2 k).differentiableOn (by norm_num)).mono (ball_subset_ball (by linarith)))
      hD1_lip
      (hw_lim.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
  have hD1_lim : ∀ x ∈ ball x₀ (3 * r / 4), HasFDerivAt w_lim (g₁ x) x := fun x hx ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hg₁.mono ball_subset_closedBall)
      (fun k y hy ↦ (((hw_c2 k).differentiableOn (by norm_num) y
        (ball_subset_ball (by linarith) hy)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))).hasFDerivAt)
      (fun y hy ↦ hw_lim.tendsto_at
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))) hx
  obtain ⟨g₂, hg₂⟩ := exists_tendstoUniformlyOn_of_uniformCauchy <|
    uniformCauchy_fderiv_of_holder hα (r₁ := r / 2) (r₂ := 3 * r / 4) (by linarith)
      (fun k ↦ ((hw_c2 k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero |>.mono (ball_subset_ball (by linarith)))
      (fun k ↦ ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (w k)).mpr (hw_hol k)).mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
      (hg₁.mono ball_subset_closedBall)
  have hD2_lim : ∀ x ∈ ball x₀ (r / 2), HasFDerivAt (fderiv ℝ w_lim) (g₂ x) x := fun x hx ↦
    (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hg₂.mono ball_subset_closedBall)
      (fun k y hy ↦ ((((hw_c2 k).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
        ).differentiableOn one_ne_zero y (ball_subset_ball (by linarith) hy)).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy))).hasFDerivAt)
      (fun y hy ↦ hg₁.tendsto_at
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)))
      hx).congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx)) fun y hy ↦ (hD1_lim y hy).fderiv)
  have hg₂_hol : HolderOnWith H α g₂ (closedBall x₀ (r / 2)) :=
    HolderOnWith.of_dist_le fun x hx y hy ↦
      le_of_tendsto_of_tendsto' ((hg₂.tendsto_at hx).dist (hg₂.tendsto_at hy)) tendsto_const_nhds
        fun k ↦ ((holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (w k)).mpr (hw_hol k)).dist_le
          (closedBall_subset_closedBall (by linarith) hx)
          (closedBall_subset_closedBall (by linarith) hy)
  refine ⟨?_, (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two w_lim).mp <|
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hD1_lim x (ball_subset_ball (by linarith) hx)
        ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_one, show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hD2_lim x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (hg₂_hol.continuousOn hα |>.mono ball_subset_closedBall).congr
      fun x hx ↦ (hD2_lim x hx).fderiv
  · have hx' : x ∈ ball x₀ (r / 2) := closedBall_subset_ball (by linarith) hx
    have hy' : y ∈ ball x₀ (r / 2) := closedBall_subset_ball (by linarith) hy
    rw [(hD2_lim x hx').fderiv, (hD2_lim y hy').fderiv]
    exact hg₂_hol.dist_le (ball_subset_closedBall hx') (ball_subset_closedBall hy')

/-- Second Fréchet derivative of a difference quotient. -/
theorem fderiv_fderiv_diffQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {U : Set E} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    {v x : E} {h : ℝ} (hx : x ∈ U) (hxv : x + h • v ∈ U) :
    fderiv ℝ (fderiv ℝ (fun y ↦ (u (y + h • v) - u y) / h)) x =
      h⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + h • v) - fderiv ℝ (fderiv ℝ u) x) := by
  rw [show (fun y ↦ (u (y + h • v) - u y) / h) = h⁻¹ • ((fun y ↦ u (y + h • v)) - u) by
    ext y; simp [div_eq_inv_mul, smul_eq_mul]]
  have h1 : ContDiffAt ℝ 2 (fun y ↦ u (y + h • v)) x :=
    (hu.contDiffAt (hU.mem_nhds hxv)).comp x (contDiffAt_id.add contDiffAt_const)
  have h2 : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hfd1 : fderiv ℝ (h⁻¹ • ((fun y ↦ u (y + h • v)) - u)) =ᶠ[𝓝 x]
      fun y ↦ h⁻¹ • (fderiv ℝ u (y + h • v) - fderiv ℝ u y) := by
    filter_upwards [h1.eventually (by norm_num), h2.eventually (by norm_num)] with y hy1 hy2
    rw [fderiv_const_smul ((hy1.differentiableAt (by norm_num)).sub
        (hy2.differentiableAt (by norm_num))),
      fderiv_sub (hy1.differentiableAt (by norm_num)) (hy2.differentiableAt (by norm_num)),
      fderiv_comp_add_right]
  rw [hfd1.fderiv_eq]
  have hD1 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u (y + h • v)) x :=
    ((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt (hU.mem_nhds hxv)
      |>.differentiableAt one_ne_zero).comp x (differentiableAt_id.add (differentiableAt_const _))
  have hD2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [fderiv_fun_const_smul (hD1.fun_sub hD2), fderiv_fun_sub hD1 hD2, fderiv_comp_add_right]

/-- **Core difference-quotient Schauder step**: if difference quotients `w_h` of `u ∈ C^{2,α}` in
coordinate direction `l` satisfy uniform interior elliptic Schauder hypotheses with constants
independent of `h ∈ (0, r)`, then `∂_l u` is `C^{2,α}` on `ball x₀ (r / 2)` /
`closedBall x₀ (r / 4)`. -/
theorem core_diffQuot_schauder_step {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r) (l : Fin (m + 1))
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : IsCkAlphaLoc 2 α u (ball x₀ (4 * r)))
    {lam Lam : ℝ} {Ka K : ℝ≥0}
    (hstep : ∀ h : ℝ, 0 < h → h < r →
      ∃ a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
        PDE.UniformlyEllipticOn (ball x₀ (2 * r)) a lam Lam ∧
        (∀ p q, HolderOnWith Ka α (fun x ↦ a x p q) (ball x₀ (2 * r))) ∧
        HolderOnWith K α (fun x ↦ ∑ p, ∑ q, a x p q •
          fderiv ℝ (fderiv ℝ (fun y ↦ (u (y + h • EuclideanSpace.single l 1) - u y) / h)) x
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) (ball x₀ (2 * r))) :
    ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1)) (ball x₀ (r / 2)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1)))
        (closedBall x₀ (r / 4)) := by
  set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have h3r : closedBall x₀ (3 * r) ⊆ ball x₀ (4 * r) := closedBall_subset_ball (by linarith)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ (3 * r)).exists_bound_of_continuousOn
    (((hu.1.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn.mono h3r).norm)
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ (3 * r)).exists_bound_of_continuousOn
    ((((hu.1.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen isOpen_ball
      (m := 0) (by norm_num)).continuousOn.mono h3r).norm)
  set M₁' : ℝ≥0 := M₁.toNNReal; set M₂' : ℝ≥0 := M₂.toNNReal
  have hM₁_bd : ∀ y ∈ closedBall x₀ (3 * r), ‖fderiv ℝ u y‖ ≤ M₁' := fun y hy ↦ by
    have h := hM₁ y hy; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (Real.le_coe_toNNReal _)
  have hM₂_bd : ∀ y ∈ closedBall x₀ (3 * r), ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂' := fun y hy ↦ by
    have h := hM₂ y hy; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (Real.le_coe_toNNReal _)
  obtain ⟨C, _, hSchauder⟩ :=
    PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := m) hα hα1 lam Lam ((Ka : ℝ) * r ^ (α : ℝ)).toNNReal
  set H_unif : ℝ≥0 := (C * (r ^ (-(2 + (α : ℝ))) * M₁' + K)).toNNReal
  let w : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun h x ↦ (u (x + h • e) - u x) / h
  have hw_props (h : ℝ) (hh0 : 0 < h) (hhr : h < r) :
      ContDiffOn ℝ 2 (w h) (ball x₀ (2 * r)) ∧ (∀ x ∈ ball x₀ (2 * r), |w h x| ≤ M₁') ∧
      (∀ x ∈ closedBall x₀ r, |w h x - fderiv ℝ u x e| ≤ (M₂' : ℝ) * h) ∧
      HolderOnWith H_unif α (iteratedFDeriv ℝ 2 (w h)) (closedBall x₀ r) := by
    have hdist_sh (y : EuclideanSpace ℝ (Fin (m + 1))) : dist (y + h • e) y = h := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le, he_norm,
        mul_one]
    have hshift : MapsTo (fun y ↦ y + h • e) (ball x₀ (2 * r)) (ball x₀ (4 * r)) := fun y hy ↦ by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle (y + h • e) y x₀, hdist_sh y]
    have hw_c2 : ContDiffOn ℝ 2 (w h) (ball x₀ (2 * r)) :=
      ((hu.1.comp (contDiffOn_id.add contDiffOn_const) hshift).sub
        (hu.1.mono (ball_subset_ball (by linarith)))).div_const h
    have hseg (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball x₀ (2 * r)) :
        segment ℝ x (x + h • e) ⊆ closedBall x₀ (3 * r) :=
      (convex_closedBall x₀ (3 * r)).segment_subset
        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
        (by
          rw [mem_closedBall]
          linarith [dist_triangle (x + h • e) x x₀, hdist_sh x, mem_ball.mp hx])
    have hw_bd : ∀ x ∈ ball x₀ (2 * r), |w h x| ≤ M₁' := fun x hx ↦ by
      have hmvt := (convex_closedBall x₀ (3 * r)).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ (hu.1.differentiableOn (by norm_num) y (h3r hy)).differentiableAt
          (isOpen_ball.mem_nhds (h3r hy)))
        hM₁_bd (hseg x hx (left_mem_segment _ _ _)) (hseg x hx (right_mem_segment _ _ _))
      rw [Real.norm_eq_abs, ← dist_eq_norm, hdist_sh x] at hmvt
      dsimp only [w]; rwa [abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
    have hw_rate : ∀ x ∈ closedBall x₀ r, |w h x - fderiv ℝ u x e| ≤ (M₂' : ℝ) * h := fun x hx ↦ by
      have hlip_D1 : HolderOnWith M₂' 1 (fderiv ℝ u) (closedBall x₀ (3 * r)) :=
        HolderOnWith.of_dist_le fun y hy z hz ↦ by
          rw [NNReal.coe_one, Real.rpow_one, dist_eq_norm, dist_eq_norm]
          exact (convex_closedBall x₀ (3 * r)).norm_image_sub_le_of_norm_fderiv_le
            (fun y' hy' ↦ ((hu.1.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
              ).differentiableOn one_ne_zero y' (h3r hy')).differentiableAt
              (isOpen_ball.mem_nhds (h3r hy'))) hM₂_bd hz hy
      have hT := hlip_D1.norm_image_sub_sub_le_of_hasFDerivWithinAt
        (fun y hy ↦ ((hu.1.differentiableOn (by norm_num) y (h3r hy)).differentiableAt
          (isOpen_ball.mem_nhds (h3r hy))).hasFDerivAt.hasFDerivWithinAt)
        (hseg x (closedBall_subset_ball (by linarith) hx))
      have hhe : ‖h • e‖ = h := by
        rw [norm_smul, Real.norm_of_nonneg hh0.le, he_norm, mul_one]
      rw [Real.norm_eq_abs, hhe, NNReal.coe_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
        map_smul, smul_eq_mul] at hT
      rw [show w h x - fderiv ℝ u x e = (u (x + h • e) - u x - h * fderiv ℝ u x e) / h by
        dsimp only [w]; field_simp [hh0.ne'], abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
      linarith [show (M₂' : ℝ) * h ^ 2 = (M₂' : ℝ) * h * h by ring]
    obtain ⟨a, ha_ell, ha_hol, hL_hol⟩ := hstep h hh0 hhr
    have hV_qual : ∀ ρ < 2 * r,
        ∃ V : ℝ≥0, HolderOnWith V α (iteratedFDeriv ℝ 2 (w h)) (closedBall x₀ ρ) := fun ρ hρ ↦ by
      set R' := max ρ 0 + h
      obtain ⟨V₀, hV₀⟩ := hu.holderOnWith_compact isOpen_ball (isCompact_closedBall x₀ R')
        (closedBall_subset_ball (by linarith [max_le hρ.le (by linarith : (0 : ℝ) ≤ 2 * r)]))
      refine ⟨(2 * (V₀ : ℝ) / h).toNNReal, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have hD2_w (y' : EuclideanSpace ℝ (Fin (m + 1))) (hy' : y' ∈ closedBall x₀ ρ) :
          iteratedFDeriv ℝ 2 (w h) y' =
            h⁻¹ • (iteratedFDeriv ℝ 2 u (y' + h • e) - iteratedFDeriv ℝ 2 u y') := by
        apply (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).injective
        rw [continuousMultilinearCurryFin2_iteratedFDeriv_two, LinearIsometryEquiv.map_smul,
          LinearIsometryEquiv.map_sub, continuousMultilinearCurryFin2_iteratedFDeriv_two,
          continuousMultilinearCurryFin2_iteratedFDeriv_two]
        exact fderiv_fderiv_diffQuot isOpen_ball hu.1
          (ball_subset_ball (by linarith) (closedBall_subset_ball hρ hy'))
          (hshift (closedBall_subset_ball hρ hy'))
      have hmem (y' : EuclideanSpace ℝ (Fin (m + 1))) (hy' : y' ∈ closedBall x₀ ρ) :
          y' ∈ closedBall x₀ R' ∧ y' + h • e ∈ closedBall x₀ R' :=
        ⟨closedBall_subset_closedBall (by dsimp [R']; linarith [le_max_left ρ 0]) hy', by
          rw [mem_closedBall] at hy' ⊢; dsimp [R']
          linarith [dist_triangle (y' + h • e) y' x₀, hdist_sh y', le_max_left ρ 0]⟩
      rw [hD2_w y hy, hD2_w z hz, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hh0.le)]
      have htri : ‖(iteratedFDeriv ℝ 2 u (y + h • e) - iteratedFDeriv ℝ 2 u y) -
          (iteratedFDeriv ℝ 2 u (z + h • e) - iteratedFDeriv ℝ 2 u z)‖ ≤
          dist (iteratedFDeriv ℝ 2 u (y + h • e)) (iteratedFDeriv ℝ 2 u (z + h • e)) +
            dist (iteratedFDeriv ℝ 2 u y) (iteratedFDeriv ℝ 2 u z) := by
        rw [dist_eq_norm, dist_eq_norm]
        simpa only [sub_sub_sub_comm] using norm_sub_le
          (iteratedFDeriv ℝ 2 u (y + h • e) - iteratedFDeriv ℝ 2 u (z + h • e))
          (iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u z)
      have h1 := hV₀.dist_le (hmem y hy).2 (hmem z hz).2; simp only [dist_add_right] at h1
      calc h⁻¹ * _
          ≤ h⁻¹ * ((V₀ : ℝ) * dist y z ^ (α : ℝ) + (V₀ : ℝ) * dist y z ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (htri.trans (add_le_add h1 (hV₀.dist_le (hmem y hy).1 (hmem z hz).1)))
              (inv_nonneg.mpr hh0.le)
        _ = (2 * (V₀ : ℝ) / h) * dist y z ^ (α : ℝ) := by ring
        _ ≤ ((2 * (V₀ : ℝ) / h).toNNReal : ℝ) * dist y z ^ (α : ℝ) := by
            gcongr; exact Real.le_coe_toNNReal _
    exact ⟨hw_c2, hw_bd, hw_rate,
      hSchauder hr ha_ell ha_hol (Real.le_coe_toNNReal _) hw_c2 hw_bd hV_qual hL_hol⟩
  let hseq : ℕ → ℝ := fun k ↦ r / ((k : ℝ) + 2)
  have hh_pos (k : ℕ) : 0 < hseq k := div_pos hr (by positivity)
  have hh_lt (k : ℕ) : hseq k < r :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)).mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) k, hr])
  have hlim : TendstoUniformlyOn (fun k ↦ w (hseq k)) (fun x ↦ fderiv ℝ u x e)
      atTop (closedBall x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((M₂' : ℝ) * r / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with k hk x hx
    rw [dist_comm, Real.dist_eq]
    refine ((hw_props (hseq k) (hh_pos k) (hh_lt k)).2.2.1 x hx).trans_lt ?_
    dsimp [hseq]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have h1 : (M₂' : ℝ) * r / ε < (k : ℝ) + 2 :=
      hN.trans_le (by exact_mod_cast le_trans hk (Nat.le_add_right k 2))
    rw [div_lt_iff₀ hε] at h1; linarith
  obtain ⟨hcd, hhol⟩ := contDiffOn_two_and_holderOnWith_of_tendstoUniformlyOn hα hr
    (fun k ↦ (hw_props (hseq k) (hh_pos k) (hh_lt k)).1)
    (fun k ↦ (hw_props (hseq k) (hh_pos k) (hh_lt k)).2.1)
    (fun k ↦ (hw_props (hseq k) (hh_pos k) (hh_lt k)).2.2.2) hlim
  exact ⟨hcd, H_unif, hhol⟩

end CoreSchauderStep

/-! ### Part 3: Linear elliptic interior Schauder bootstrap -/

end TauCeti

namespace PaperLib.Geometry.ComplexGeometricAnalysis

/-- Uniform sup and `α`-Hölder bounds on difference quotients of a `C¹` function whose directional
derivative is `α`-Hölder on `closedBall x₀ (3 * r)`. -/
theorem diffQuot_holder_and_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α Hg : ℝ≥0} {Bg : ℝ} {x₀ e : E} (he : ‖e‖ = 1) {r h : ℝ}
    (hh0 : 0 < h) (hhr : h < r) {g : E → ℝ}
    (hg : ContDiffOn ℝ 1 g (ball x₀ (4 * r)))
    (hDg_bd : ∀ y ∈ closedBall x₀ (3 * r), |fderiv ℝ g y e| ≤ Bg)
    (hDg_hol : HolderOnWith Hg α (fun y ↦ fderiv ℝ g y e) (closedBall x₀ (3 * r))) :
    (∀ x ∈ ball x₀ (2 * r), |(g (x + h • e) - g x) / h| ≤ Bg) ∧
      HolderOnWith Hg α (fun x ↦ (g (x + h • e) - g x) / h) (ball x₀ (2 * r)) := by
  have hmem (x : E) (hx : x ∈ ball x₀ (2 * r)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      x + (t * h) • e ∈ closedBall x₀ (3 * r) := by
    rw [mem_closedBall]; rw [mem_ball] at hx
    have hd : dist (x + (t * h) • e) x = t * h := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mul_nonneg ht.1 hh0.le), he, mul_one]
    have hth : t * h ≤ r := by nlinarith [ht.1, ht.2, hh0, hhr]
    linarith [dist_triangle (x + (t * h) • e) x x₀]
  have hcont (x : E) (hx : x ∈ ball x₀ (2 * r)) :
      ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (x + (t * h) • e) e) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (((ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn
      (hg.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn).mono
      (closedBall_subset_ball (by linarith))).comp
      (continuousOn_const.add ((continuousOn_id.mul continuousOn_const).smul continuousOn_const))
      fun t ht ↦ hmem x hx t ht
  have hftc (x : E) (hx : x ∈ ball x₀ (2 * r)) :
      (g (x + h • e) - g x) / h = ∫ t in (0 : ℝ)..1, fderiv ℝ g (x + (t * h) • e) e := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ g (x + (s * h) • e)) (h * fderiv ℝ g (x + (t * h) • e) e) t := by
      intro t ht; rw [uIcc_of_le zero_le_one] at ht
      have hpt : x + (t * h) • e ∈ ball x₀ (4 * r) :=
        closedBall_subset_ball (by linarith) (hmem x hx t ht)
      have hdg := ((hg.differentiableOn one_ne_zero _ hpt).differentiableAt
        (isOpen_ball.mem_nhds hpt)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ x + (s * h) • e) (h • e) t := by
        simpa [one_mul] using (((hasDerivAt_id t).mul_const h).smul_const e).const_add x
      simpa [Function.comp_def, map_smul, smul_eq_mul] using hdg.comp_hasDerivAt t hline
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_const.mul (hcont x hx)).intervalIntegrable)
    rw [intervalIntegral.integral_const_mul, one_mul, zero_mul, zero_smul, add_zero] at hint
    rw [← hint, mul_div_cancel_left₀ _ hh0.ne']
  refine ⟨fun x hx ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [hftc x hx, ← Real.norm_eq_abs]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := Bg)
        fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs]
          exact hDg_bd _ (hmem x hx t ⟨ht.1.le, ht.2⟩)
  · rw [hftc x hx, hftc y hy, Real.dist_eq, ← Real.norm_eq_abs,
      ← intervalIntegral.integral_sub (hcont x hx).intervalIntegrable
        (hcont y hy).intervalIntegrable]
    simpa only [sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (Hg : ℝ) * dist x y ^ (α : ℝ)) fun t ht ↦ by
          rw [uIoc_of_le zero_le_one] at ht; rw [Real.norm_eq_abs, ← Real.dist_eq]
          simpa only [dist_add_right] using
            hDg_hol.dist_le (hmem x hx t ⟨ht.1.le, ht.2⟩) (hmem y hy t ⟨ht.1.le, ht.2⟩)

end PaperLib.Geometry.ComplexGeometricAnalysis

namespace TauCeti

section LinearEllipticBootstrap

/-- Fréchet derivative of a second directional derivative `y ↦ fderiv ℝ (fderiv ℝ w) y u v`. -/
theorem hasFDerivAt_fderiv_fderiv_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 3 w x) (u v : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ w) y u v)
      (((fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x).flip u).flip v) x := by
  have hD2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ w)) x :=
    ((hw.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  simpa [ContinuousLinearMap.comp_zero, add_zero] using
    (hD2.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const v x)

/-- Third-order Clairaut symmetry: `∂_z (∂_u ∂_v w)(x) = ∂_u ∂_v (∂_z w)(x)` for `C³` `w`. -/
theorem fderiv_fderiv_fderiv_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E → ℝ} {x : E} (hw : ContDiffAt ℝ 3 w x) (u v z : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y u v) x z =
      fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y z)) x u v := by
  have hlhs : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y u v) x z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x z u v := by
    rw [(hasFDerivAt_fderiv_fderiv_eval hw u v).fderiv]; rfl
  have hrhs : fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y z)) x u v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u v z := by
    have hD1_z : ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ w y z) x :=
      (hw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y z)) x :=
      (hD1_z.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hpt := congrArg (fun L : E →L[ℝ] ℝ ↦ L u)
      (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv
    simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add] at hpt
    have hev : (fun y ↦ fderiv ℝ (fun y' ↦ fderiv ℝ w y' z) y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ w) y v z := by
      filter_upwards [(hw.fderiv_right (m := 2) (by norm_num)).eventually (by norm_num)] with y hy
      have h := congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        ((hy.differentiableAt (by norm_num)).hasFDerivAt.clm_apply
          (hasFDerivAt_const z y)).fderiv
      simpa only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
        zero_apply, map_zero, zero_add] using h
    rw [← hpt, hev.fderiv_eq, (hasFDerivAt_fderiv_fderiv_eval hw v z).fderiv]; rfl
  have hswap1 : fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x z u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u z :=
    (hw.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num) z u
  have hswap2 : fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u z v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u v z := by
    have hev : (fun y ↦ fderiv ℝ (fderiv ℝ w) y z v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ w) y v z := by
      filter_upwards [hw.eventually (by norm_num)] with y hy
      exact (hy.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num)).isSymmSndFDerivAt (by norm_num) z v
    have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y z v) x u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u z v := by
      rw [(hasFDerivAt_fderiv_fderiv_eval hw z v).fderiv]; rfl
    have h2 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y v z) x u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x u v z := by
      rw [(hasFDerivAt_fderiv_fderiv_eval hw v z).fderiv]; rfl
    rw [← h1, ← h2, hev.fderiv_eq]
  rw [hlhs, hrhs, hswap1, hswap2]

/-- **Linear elliptic interior Schauder bootstrap**: if `w ∈ C^{2,α}_{loc}(U)` solves a locally
uniformly elliptic second-order linear PDE `∑_{p,q} a_{pq} ∂_p ∂_q w = f` on open `U` with
`a_{pq}, f ∈ C^{k,α}_{loc}(U)`, then `w ∈ C^{k+2,α}_{loc}(U)`. -/
theorem linearElliptic_isCkAlphaLoc {m : ℕ} {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (ha_ell : ∀ x ∈ U, ∃ r > 0, ∃ lam Lam, closedBall x r ⊆ U ∧
      PDE.UniformlyEllipticOn (ball x r) a lam Lam)
    {k : ℕ} (ha_reg : ∀ p q, IsCkAlphaLoc k α (fun x ↦ a x p q) U)
    {f w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf : IsCkAlphaLoc k α f U) (hw : IsCkAlphaLoc 2 α w U)
    (hpde : ∀ x ∈ U, ∑ p, ∑ q, a x p q •
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = f x) :
    IsCkAlphaLoc (k + 2) α w U := by
  induction k generalizing f w with
  | zero => exact hw
  | succ k ih =>
    have hw_k2 : IsCkAlphaLoc (k + 2) α w U :=
      ih (fun p q ↦ (ha_reg p q).of_succ hα1.le hU) (hf.of_succ hα1.le hU) hw hpde
    have hv2 (l : Fin (m + 1)) :
        IsCkAlphaLoc 2 α (fun x ↦ fderiv ℝ w x (EuclideanSpace.single l 1)) U := by
      refine isCkAlphaLoc_of_locally fun x₀ hx₀ ↦ ?_
      obtain ⟨r₀, hr₀, lam, Lam, hcb₀, hell₀⟩ := ha_ell x₀ hx₀
      set r := r₀ / 4; have hr : 0 < r := by positivity
      have h4r : ball x₀ (4 * r) ⊆ ball x₀ r₀ := ball_subset_ball (by dsimp [r]; linarith)
      have h4rU : ball x₀ (4 * r) ⊆ U := h4r.trans (ball_subset_closedBall.trans hcb₀)
      have h3rU : closedBall x₀ (3 * r) ⊆ U := (closedBall_subset_ball (by linarith)).trans h4rU
      have hK := isCompact_closedBall x₀ (3 * r)
      set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l (1 : ℝ)
      have he : ‖e‖ = 1 := by simp [e]
      choose Ha hHa using fun p q ↦
        ((ha_reg p q).of_le (Nat.zero_le _) hα1.le hU).holderOnWith_compact_zero hU hK h3rU
      have hDa_reg (p q : Fin (m + 1)) :
          IsCkAlphaLoc 0 α (fun x ↦ fderiv ℝ (fun y ↦ a y p q) x e) U :=
        (((isCkAlphaLoc_succ_iff_partials hα1.le hU).mp (ha_reg p q)).2 l).of_le
          (Nat.zero_le _) hα1.le hU
      choose Hda hHda using fun p q ↦ (hDa_reg p q).holderOnWith_compact_zero hU hK h3rU
      have hDa_bd (p q : Fin (m + 1)) :
          ∃ B : ℝ≥0, ∀ y ∈ closedBall x₀ (3 * r), |fderiv ℝ (fun z ↦ a z p q) y e| ≤ B := by
        obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn ((hDa_reg p q).1.continuousOn.mono h3rU)
        exact ⟨B.toNNReal, fun y hy ↦ by
          have h := hB y hy; rw [Real.norm_eq_abs] at h; exact h.trans (Real.le_coe_toNNReal _)⟩
      choose Bda hBda using hDa_bd
      have hDf_reg : IsCkAlphaLoc 0 α (fun x ↦ fderiv ℝ f x e) U :=
        (((isCkAlphaLoc_succ_iff_partials hα1.le hU).mp hf).2 l).of_le (Nat.zero_le _) hα1.le hU
      obtain ⟨Hdf, hHdf⟩ := hDf_reg.holderOnWith_compact_zero hU hK h3rU
      obtain ⟨Bdf0, hBdf0⟩ := hK.exists_bound_of_continuousOn (hDf_reg.1.continuousOn.mono h3rU)
      set Bdf : ℝ≥0 := Bdf0.toNNReal
      have hBdf : ∀ y ∈ closedBall x₀ (3 * r), |fderiv ℝ f y e| ≤ Bdf := fun y hy ↦ by
        have h := hBdf0 y hy; rw [Real.norm_eq_abs] at h; exact h.trans (Real.le_coe_toNNReal _)
      obtain ⟨Hw2, hHw2⟩ := hw.holderOnWith_compact hU hK h3rU
      obtain ⟨Bw20, hBw20⟩ := hK.exists_bound_of_continuousOn
        (((hw.1.fderiv_of_isOpen hU (m := 1) (by norm_num)).fderiv_of_isOpen hU (m := 0)
          (by norm_num)).continuousOn.mono h3rU |>.norm)
      set Bw2 : ℝ≥0 := Bw20.toNNReal
      have hBw2 (p q : Fin (m + 1)) (y : EuclideanSpace ℝ (Fin (m + 1)))
          (hy : y ∈ closedBall x₀ (3 * r)) :
          |fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
            Bw2 := by
        have h1 := (fderiv ℝ (fderiv ℝ w) y).le_opNorm₂
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
        simp only [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h1
        have h2 := hBw20 y hy; rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h2
        exact h1.trans (h2.trans (Real.le_coe_toNNReal _))
      have hHw2_pq (p q : Fin (m + 1)) :
          HolderOnWith Hw2 α (fun y ↦ fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1)) (closedBall x₀ (3 * r)) :=
        HolderOnWith.of_dist_le fun y hy z hz ↦ by
          rw [Real.dist_eq, ← Real.norm_eq_abs]
          have h1 := (fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) z).le_opNorm₂
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
          simp only [PiLp.norm_single, norm_one, mul_one] at h1
          have h2 : ‖fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) z‖ =
              dist (iteratedFDeriv ℝ 2 w y) (iteratedFDeriv ℝ 2 w z) := by
            rw [dist_eq_norm,
              ← (continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).norm_map,
              LinearIsometryEquiv.map_sub, continuousMultilinearCurryFin2_iteratedFDeriv_two,
              continuousMultilinearCurryFin2_iteratedFDeriv_two]
          exact h1.trans (h2 ▸ hHw2.dist_le hy hz)
      set Ka : ℝ≥0 := ∑ p, ∑ q, Ha p q
      set K : ℝ≥0 := Hdf + ∑ p, ∑ q, (Bda p q * Hw2 + Hda p q * Bw2)
      obtain ⟨hcd_v, Hv, hHv⟩ := core_diffQuot_schauder_step hα hα1 hr l (hw.mono isOpen_ball h4rU)
        (lam := lam) (Lam := Lam) (Ka := Ka) (K := K) fun h hh0 hhr ↦ by
          have hshift : MapsTo (fun y ↦ y + h • e) (ball x₀ (2 * r)) (closedBall x₀ (3 * r)) := by
            intro y hy; rw [mem_closedBall]; rw [mem_ball] at hy
            have hd : dist (y + h • e) y = h := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le,
                he, mul_one]
            linarith [dist_triangle (y + h • e) y x₀]
          refine ⟨fun x ↦ a (x + h • e),
            PDE.uniformlyEllipticOn_iff.mpr ⟨(PDE.uniformlyEllipticOn_iff.mp hell₀).1,
              (PDE.uniformlyEllipticOn_iff.mp hell₀).2.1,
              fun x hx ↦ (PDE.uniformlyEllipticOn_iff.mp hell₀).2.2
                (h4r (closedBall_subset_ball (by linarith) (hshift hx)))⟩,
            fun p q ↦ HolderOnWith.of_dist_le fun y hy z hz ↦ ?_, ?_⟩
          · have h1 := (hHa p q).dist_le (hshift hy) (hshift hz); simp only [dist_add_right] at h1
            refine h1.trans ?_; gcongr
            exact_mod_cast (Finset.single_le_sum (f := fun q' ↦ Ha p q') (fun _ _ ↦ zero_le)
              (Finset.mem_univ q)).trans (Finset.single_le_sum (f := fun p' ↦ ∑ q', Ha p' q')
                (fun _ _ ↦ zero_le) (Finset.mem_univ p))
          · have hfq :=
              PaperLib.Geometry.ComplexGeometricAnalysis.diffQuot_holder_and_bound he hh0 hhr
                ((hf.1.of_le (by norm_cast; omega)).mono h4rU) hBdf hHdf
            have haq (p q : Fin (m + 1)) :=
              PaperLib.Geometry.ComplexGeometricAnalysis.diffQuot_holder_and_bound he hh0 hhr
                (((ha_reg p q).1.of_le (by norm_cast; omega)).mono h4rU) (hBda p q) (hHda p q)
            have hid (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball x₀ (2 * r)) :
                ∑ p, ∑ q, a (x + h • e) p q •
                    fderiv ℝ (fderiv ℝ (fun y ↦ (w (y + h • e) - w y) / h)) x
                      (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
                  (f (x + h • e) - f x) / h - ∑ p, ∑ q, ((a (x + h • e) p q - a x p q) / h) *
                    fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
                      (EuclideanSpace.single q 1) := by
              have hD2 := fderiv_fderiv_diffQuot hU hw.1
                (h4rU (ball_subset_ball (by linarith) hx)) (h3rU (hshift hx))
              have hs1 : ∑ p, ∑ q, a (x + h • e) p q * fderiv ℝ (fderiv ℝ w) (x + h • e)
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = f (x + h • e) := by
                simpa [smul_eq_mul] using hpde (x + h • e) (h3rU (hshift hx))
              have hs2 : ∑ p, ∑ q, a x p q * fderiv ℝ (fderiv ℝ w) x
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) = f x := by
                simpa [smul_eq_mul] using hpde x (h4rU (ball_subset_ball (by linarith) hx))
              simp_rw [hD2, smul_apply, sub_apply, smul_eq_mul]
              have hlin : ∑ p, ∑ q, a (x + h • e) p q * (h⁻¹ *
                    (fderiv ℝ (fderiv ℝ w) (x + h • e) (EuclideanSpace.single p 1)
                        (EuclideanSpace.single q 1) -
                      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
                        (EuclideanSpace.single q 1))) +
                  ∑ p, ∑ q, ((a (x + h • e) p q - a x p q) / h) *
                    fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
                      (EuclideanSpace.single q 1) = (f (x + h • e) - f x) / h := by
                rw [← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
                have ht (p q : Fin (m + 1)) : a (x + h • e) p q * (h⁻¹ *
                      (fderiv ℝ (fderiv ℝ w) (x + h • e) (EuclideanSpace.single p 1)
                          (EuclideanSpace.single q 1) -
                        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
                          (EuclideanSpace.single q 1))) +
                    ((a (x + h • e) p q - a x p q) / h) *
                      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
                        (EuclideanSpace.single q 1) =
                    h⁻¹ * (a (x + h • e) p q * fderiv ℝ (fderiv ℝ w) (x + h • e)
                        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) -
                      a x p q * fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1)
                        (EuclideanSpace.single q 1)) := by rw [div_eq_inv_mul]; ring
                simp_rw [ht, ← Finset.mul_sum, Finset.sum_sub_distrib, hs1, hs2, div_eq_inv_mul]
              linarith
            refine HolderOnWith.of_dist_le fun y hy z hz ↦ ?_
            rw [hid y hy, hid z hz, Real.dist_eq]
            have h1 := hfq.2.dist_le hy hz; rw [Real.dist_eq] at h1
            have hsum_le : |∑ p, ∑ q, ((a (y + h • e) p q - a y p q) / h) *
                  fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) -
                ∑ p, ∑ q, ((a (z + h • e) p q - a z p q) / h) *
                  fderiv ℝ (fderiv ℝ w) z (EuclideanSpace.single p 1)
                    (EuclideanSpace.single q 1)| ≤
                (∑ p, ∑ q, ((Bda p q * Hw2 + Hda p q * Bw2 : ℝ≥0) : ℝ)) * dist y z ^ (α : ℝ) := by
              rw [← Finset.sum_sub_distrib, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
              rw [← Finset.sum_sub_distrib, Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
              have hsplit (a₁ a₂ b₁ b₂ : ℝ) :
                  |a₁ * b₁ - a₂ * b₂| ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := by
                have := abs_add_le (a₁ * (b₁ - b₂)) ((a₁ - a₂) * b₂)
                rw [abs_mul, abs_mul] at this
                simpa [show a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ = a₁ * b₁ - a₂ * b₂ by ring] using this
              have ha_h := (haq p q).2.dist_le hy hz; rw [Real.dist_eq] at ha_h
              have hw_h := (hHw2_pq p q).dist_le
                (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy))
                (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
              rw [Real.dist_eq] at hw_h
              calc _ ≤ (Bda p q : ℝ) * ((Hw2 : ℝ) * dist y z ^ (α : ℝ)) +
                    ((Hda p q : ℝ) * dist y z ^ (α : ℝ)) * (Bw2 : ℝ) :=
                  (hsplit _ _ _ _).trans (add_le_add
                    (mul_le_mul ((haq p q).1 y hy) hw_h (abs_nonneg _) (Bda p q).coe_nonneg)
                    (mul_le_mul ha_h
                      (hBw2 p q z
                        (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz)))
                      (abs_nonneg _) (by positivity)))
                _ = ((Bda p q * Hw2 + Hda p q * Bw2 : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) := by
                  push_cast; ring
            have hdiff_tri (a₁ a₂ b₁ b₂ : ℝ) : |(a₁ - b₁) - (a₂ - b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
              rw [show (a₁ - b₁) - (a₂ - b₂) = (a₁ - a₂) - (b₁ - b₂) by ring]; exact abs_sub _ _
            refine (hdiff_tri _ _ _ _).trans ((add_le_add h1 hsum_le).trans_eq ?_)
            dsimp [K]; push_cast; ring
      refine ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans h4rU,
        hcd_v.mono (ball_subset_ball (by linarith)), fun x hx ↦ ?_⟩
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
      exact ⟨ρ / 2, half_pos hρ, (closedBall_subset_ball (half_lt_self hρ)).trans hρsub, Hv,
        hHv.mono (((closedBall_subset_ball (half_lt_self hρ)).trans hρsub).trans
          ball_subset_closedBall)⟩
    have hw3 : ContDiffOn ℝ 3 w U :=
      ((isCkAlphaLoc_succ_iff_partials hα1.le hU).mpr ⟨hw.1.differentiableOn (by norm_num), hv2⟩).1
    refine (isCkAlphaLoc_succ_iff_partials hα1.le hU).mpr
      ⟨hw.1.differentiableOn (by norm_num), fun l ↦ ?_⟩
    set e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l (1 : ℝ)
    let f₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
      fderiv ℝ f x e - ∑ p, ∑ q, fderiv ℝ (fun y ↦ a y p q) x e *
        fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
    have hf₁_reg : IsCkAlphaLoc k α f₁ U :=
      (((isCkAlphaLoc_succ_iff_partials hα1.le hU).mp hf).2 l).sub hU
        (IsCkAlphaLoc.sum hα1.le hU fun p _ ↦ IsCkAlphaLoc.sum hα1.le hU fun q _ ↦
          (((isCkAlphaLoc_succ_iff_partials hα1.le hU).mp (ha_reg p q)).2 l).mul hα1.le hU
            (hw_k2.fderiv_fderiv_single hα1.le hU p q))
    refine ih (fun p q ↦ (ha_reg p q).of_succ hα1.le hU) hf₁_reg (hv2 l) fun x hx ↦ ?_
    have hev : (fun y ↦ ∑ p, ∑ q, a y p q *
        fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =ᶠ[𝓝 x]
        f :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by simpa [smul_eq_mul] using hpde y hy
    have hdiff_a (p q : Fin (m + 1)) : DifferentiableAt ℝ (fun y ↦ a y p q) x :=
      (((ha_reg p q).1.of_le (by norm_cast; omega)).differentiableOn one_ne_zero x hx
        ).differentiableAt (hU.mem_nhds hx)
    have hdiff_w (p q : Fin (m + 1)) :
        DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single p 1)
          (EuclideanSpace.single q 1)) x :=
      (hasFDerivAt_fderiv_fderiv_eval (hw3.contDiffAt (hU.mem_nhds hx)) _ _).differentiableAt
    have hfd_sum := congrArg (fun L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ L e) hev.fderiv_eq
    rw [fderiv_fun_sum fun p _ ↦
      DifferentiableAt.fun_sum fun q _ ↦ (hdiff_a p q).fun_mul (hdiff_w p q)] at hfd_sum
    simp only [sum_apply] at hfd_sum
    have hterm (p : Fin (m + 1)) :
        fderiv ℝ (fun y ↦ ∑ q, a y p q * fderiv ℝ (fderiv ℝ w) y (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1)) x e =
        ∑ q, (a x p q * fderiv ℝ (fderiv ℝ (fun y ↦ fderiv ℝ w y e)) x
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
          fderiv ℝ (fun y ↦ a y p q) x e * fderiv ℝ (fderiv ℝ w) x
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
      rw [fderiv_fun_sum fun q _ ↦ (hdiff_a p q).fun_mul (hdiff_w p q), sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [fderiv_fun_mul (hdiff_a p q) (hdiff_w p q)]
      simp only [add_apply, smul_apply, smul_eq_mul,
        fderiv_fderiv_fderiv_swap (hw3.contDiffAt (hU.mem_nhds hx))]; ring
    simp_rw [hterm, Finset.sum_add_distrib] at hfd_sum; simp only [smul_eq_mul, f₁]; linarith

end LinearEllipticBootstrap

end TauCeti
end
