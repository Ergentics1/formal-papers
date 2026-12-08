/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejAtlas

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.UniformLimitsDeriv
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.Holder.MeanValue

/-!
# Global Hölder Banach Spaces on Compact Complex Manifolds

This module constructs global Banach spaces `ManifoldC0Alpha` ($C^{0,\alpha}(M)$),
`ManifoldC2Alpha` ($C^{2,\alpha}(M)$), and `ManifoldC2AlphaZero` ($C^{2,\alpha}_0(M)$) on a
compact complex manifold `M` equipped with a `HolomorphicAtlas`.
-/

public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold NNReal Topology BoundedContinuousFunction Convolution
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 3: Shared chart-submodule helpers and global `C^{0,α}(M)` Banach space -/
section SharedChartHelpers
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
    [ChartedSpace E M]

/-- Coordinate evaluation of a global function `f : M → ℝ` in chart `i`, extended by `0` outside
the target. -/
@[expose] def chartEval (A : HolomorphicAtlas E M) (i : Fin A.nCharts) (f : M → ℝ) (z : E) : ℝ := by
  classical exact if z ∈ (A.chart i).target then f ((A.chart i).symm z) else 0

private def chartSum (A : HolomorphicAtlas E M) (u : Fin A.nCharts → E → ℝ) (x : M) : ℝ :=
  ∑ j : Fin A.nCharts, by classical exact if x ∈ (A.chart j).source then u j (A.chart j x) else 0

private theorem chartSum_eq {A : HolomorphicAtlas E M} {u : Fin A.nCharts → E → ℝ} {f : M → ℝ}
    (hf : ∀ i z, u i z = A.ρChart i z * chartEval A i f z) (x : M) : chartSum A u x = f x := by
  have h1 (j : Fin A.nCharts) :
    (by classical exact if x ∈ (A.chart j).source then u j (A.chart j x) else 0) = A.ρ j x * f x :=
      by
    classical split_ifs with hxj
    · have hjt := (A.chart j).map_source hxj
      rw [hf j, chartEval, ite_eq_left hjt, (A.chart j).left_inv hxj]
      simp [HolomorphicAtlas.ρChart_apply, hjt, (A.chart j).left_inv hxj]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hxj (A.ρ_supp j h).1, zero_mul]
  simp only [chartSum, h1, ← Finset.sum_mul, A.ρ_sum x, one_mul]

private theorem chartSum_val_eq {A : HolomorphicAtlas E M} {u : Fin A.nCharts → E → ℝ}
    (hu : ∃ f : M → ℝ, ∀ i z, u i z = A.ρChart i z * chartEval A i f z) (i : Fin A.nCharts)
    (z : E) :
    u i z = A.ρChart i z * chartEval A i (chartSum A u) z := by
  obtain ⟨f, hf⟩ := hu
  rw [hf i z]
  classical simp only [chartEval]
  split_ifs with hzt
  { rw [chartSum_eq hf] }
  { rfl }

private theorem chartSum_binop {A : HolomorphicAtlas E M} {u v w : Fin A.nCharts → E → ℝ}
    {op : ℝ → ℝ → ℝ} (h0 : op 0 0 = 0) (hop : ∀ j z, w j z = op (u j z) (v j z))
    (hsum : ∀ a b : Fin A.nCharts → ℝ, ∑ j : Fin A.nCharts,
      op (a j) (b j) = op (∑ j : Fin A.nCharts, a j) (∑ j : Fin A.nCharts, b j)) (x : M) :
    chartSum A w x = op (chartSum A u x) (chartSum A v x) := by
  simp only [chartSum, ← hsum]; exact Finset.sum_congr rfl fun j _ ↦ by
    classical split_ifs <;> simp [hop, h0]

private theorem isClosed_chartSubmodule {F : Type*} [NormedAddCommGroup F]
    (ev : F → E → ℝ) (hev : ∀ z, Continuous fun f : F ↦ ev f z) (A : HolomorphicAtlas E M) :
    IsClosed { u : Fin A.nCharts → F | ∃ f : M → ℝ, ∀ i z,
      ev (u i) z = A.ρChart i z * chartEval A i f z } := by
  rw [← isSeqClosed_iff_isClosed]; intro u v hu hv
  have heval (i : Fin A.nCharts) (z : E) : Tendsto (fun n ↦ ev (u n i) z) atTop (𝓝 (ev (v i) z)) :=
    (((hev z).comp (continuous_apply i : Continuous fun w : Fin A.nCharts → F ↦ w i)).tendsto
      v).comp hv
  refine ⟨chartSum A (fun j ↦ ev (v j)), fun i z ↦ ?_⟩
  have hsum_c (x : M) : Continuous (fun w : Fin A.nCharts → F ↦ chartSum A (fun j ↦ ev (w j)) x) :=
    continuous_finsetSum fun j _ ↦ by
      classical split_ifs
      · exact (hev _).comp (continuous_apply j)
      · exact continuous_const
  have hrhs : Tendsto (fun n ↦ A.ρChart i z * chartEval A i (chartSum A fun j ↦ ev (u n j)) z)
    atTop (𝓝 (A.ρChart i z * chartEval A i (chartSum A fun j ↦ ev (v j)) z)) := by
    classical simp only [chartEval]
    split_ifs with hzt
    · exact tendsto_const_nhds.mul (((hsum_c _).tendsto v).comp hv)
    · exact tendsto_const_nhds
  exact tendsto_nhds_unique (heval i z)
    (by simpa only [← fun n ↦ chartSum_val_eq (hu n) i z] using hrhs)

private theorem continuous_chartSum {A : HolomorphicAtlas E M} {u : Fin A.nCharts → E → ℝ}
    (hc : ∀ j, Continuous (u j)) (hval : ∀ j z,
    u j z = A.ρChart j z * chartEval A j (chartSum A u) z) : Continuous (chartSum A u) :=
  continuous_finsetSum fun j _ ↦ continuous_iff_continuousAt.2 fun x ↦ by
    by_cases hx : x ∈ (A.chart j).source
    · have hnhds := (A.chart j).open_source.mem_nhds hx
      exact ((hc j).continuousAt.comp ((A.chart j).continuousOn.continuousAt hnhds)).congr
        (Filter.eventually_of_mem hnhds fun y hy ↦
        by classical change _ = if y ∈ (A.chart j).source then _ else 0; simp [hy])
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (A.ρ_supp j h).1] with y hy
      by_cases hyj : y ∈ (A.chart j).source
      · simp only [hyj, ↓reduceIte]
        rw [hval j (A.chart j y)]
        simp [HolomorphicAtlas.ρChart_apply, (A.chart j).map_source hyj, (A.chart j).left_inv hyj,
          hy]
      · simp [hyj]

private theorem abs_chartSum_le {F : Type*} [NormedAddCommGroup F] {A : HolomorphicAtlas E M}
    {ev : F → E → ℝ} (hev : ∀ g z, |ev g z| ≤ ‖g‖) (u : Fin A.nCharts → F) (x : M) : |chartSum A
    (fun j ↦ ev (u j)) x| ≤ A.nCharts * ‖u‖ :=
  ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum
    fun j _ ↦ by
      classical split_ifs with hx
      · exact hev (u j) (A.chart j x)
      · simp [norm_nonneg])).trans
    ((Finset.sum_le_sum fun j _ ↦ norm_le_pi_norm u j).trans (by simp))

private theorem localize_sum_eq [FiniteDimensional ℂ E] {A : HolomorphicAtlas E M}
    (i : Fin A.nCharts) {η : E → ℝ} {u : Fin A.nCharts → E → ℝ}
    (hzero : ∀ j z, z ∉ tsupport (A.ρChart j) → u j z = 0)
      (hψ : ∀ j, ∀ z ∈ tsupport (A.ρChart j), A.ψChart j z = 1) (z : E) :
    (∑ j : Fin A.nCharts,
      (by classical exact if z ∈ A.transOpen i j then η z * A.ψChart j (A.transMap i j z) else 0) *
      u j (A.transMap i j z)) = η z * chartEval A i (chartSum A u) z := by
  by_cases hzt : z ∈ (A.chart i).target
  · classical simp only [chartEval, hzt, ↓reduceIte, chartSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hxj : (A.chart i).symm z ∈ (A.chart j).source
    · have htr : z ∈ A.transOpen i j := ⟨hzt, hxj⟩
      simp only [htr, hxj, ↓reduceIte, mul_assoc]
      congr 1
      by_cases hs : A.transMap i j z ∈ tsupport (A.ρChart j)
      { rw [hψ j _ hs, one_mul] }
      { rw [hzero j _ hs, mul_zero] }
    · simp [show z ∉ A.transOpen i j from fun h ↦ hxj h.2, hxj]
  · classical simp only [chartEval, hzt, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by
      have : z ∉ A.transOpen i j := fun h ↦ hzt h.1; simp [this]

private theorem ofSmooth_chart_props [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
    (A : HolomorphicAtlas E M) (i : Fin A.nCharts) (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContDiff ℝ ∞ (fun z ↦ A.ρChart i z * chartEval A i f z) ∧ HasCompactSupport
      (fun z ↦ A.ρChart i z * chartEval A i f z) :=
  ⟨contDiff_iff_contDiffAt.2 fun z ↦ by
      by_cases hzt : z ∈ (A.chart i).target
      · refine ((A.contDiff_ρChart i).contDiffAt.mul
          (((f.contMDiff.comp_contMDiffOn
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)))).contDiffOn).contDiffAt
          ((A.chart i).open_target.mem_nhds hzt))).congr_of_eventuallyEq ?_
        filter_upwards [(A.chart i).open_target.mem_nhds hzt] with y hy
        classical simp [chartEval, hy]
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          ((notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hzt
          (A.ball₁_subset_target i (A.tsupport_ρChart_subset i h))).mono fun y hy ↦ by simp [hy]),
    HasCompactSupport.of_support_subset_isCompact (A.hasCompactSupport_ρChart i) fun z hz ↦ by
      by_contra hnot; exact hz (by simp [image_eq_zero_of_notMem_tsupport hnot])⟩

/-- Closed submodule of `Fin A.nCharts → HolderSpace α E ℝ` of partition-of-unity decompositions
of global functions. -/
@[expose] def c0AlphaSubmodule (A : HolomorphicAtlas E M) (α : ℝ≥0) : Submodule ℝ
    (Fin A.nCharts → HolderSpace α E ℝ) where
  carrier := { u | ∃ f : M → ℝ, ∀ i z, u i z = A.ρChart i z * chartEval A i f z }
  zero_mem' := ⟨0, fun i z ↦ by simp [chartEval]⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g,
      fun i z ↦ by
        simp only [Pi.add_apply, HolderSpace.add_apply, hf, hg, chartEval]
        classical split_ifs <;> simp [mul_add]⟩
  smul_mem' := by
    rintro c u ⟨f, hf⟩
    exact ⟨c • f,
      fun i z ↦ by
        simp only [Pi.smul_apply, HolderSpace.smul_apply, smul_eq_mul, hf, chartEval]
        classical split_ifs <;> simp [mul_left_comm]⟩

/-- The Banach space $C^{0,\alpha}(M)$ of globally defined $\alpha$-Hölder functions on `M`. -/
abbrev ManifoldC0Alpha (A : HolomorphicAtlas E M) (α : ℝ≥0) := c0AlphaSubmodule A α

namespace ManifoldC0Alpha
variable {A : HolomorphicAtlas E M} {α : ℝ≥0}

/-- Underlying global function `M → ℝ` recovered by summing partition-of-unity pieces. -/
def toFun (u : ManifoldC0Alpha A α) : M → ℝ := chartSum A (fun j ↦ u.1 j)

instance instCoeFun : CoeFun (ManifoldC0Alpha A α) (fun _ ↦ M → ℝ) := ⟨toFun⟩

/-- `c0AlphaSubmodule A α` is a closed subspace of `Fin A.nCharts → HolderSpace α E ℝ`. -/
theorem isClosed_c0AlphaSubmodule (A : HolomorphicAtlas E M) (α : ℝ≥0) : IsClosed
    (c0AlphaSubmodule A α : Set (Fin A.nCharts → HolderSpace α E ℝ)) :=
  isClosed_chartSubmodule (fun (g : HolderSpace α E ℝ) z ↦ g z) (fun z ↦ continuous_holderEval z) A

instance instCompleteSpace : CompleteSpace (ManifoldC0Alpha A α) :=
  (isClosed_c0AlphaSubmodule A α).completeSpace_coe

/-- Each chart component of `u : ManifoldC0Alpha A α` equals `A.ρChart i * chartEval A i u`. -/
theorem val_eq (u : ManifoldC0Alpha A α) (i : Fin A.nCharts)
    (z : E) : u.1 i z = A.ρChart i z * chartEval A i u z := chartSum_val_eq u.2 i z

/-- Each chart component of `u : ManifoldC0Alpha A α` vanishes outside `tsupport (A.ρChart i)`. -/
theorem val_eq_zero_of_notMem_tsupport (u : ManifoldC0Alpha A α) (i : Fin A.nCharts) {z : E}
    (hz : z ∉ tsupport (A.ρChart i)) : u.1 i z = 0 := by
  rw [val_eq u i z, image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- Extensionality for `ManifoldC0Alpha A α` via global evaluation on `M`. -/
theorem ext {u v : ManifoldC0Alpha A α} (h : ∀ x, u x = v x) : u = v :=
  Subtype.ext <| funext fun i ↦ HolderSpace.ext fun z ↦ by
  rw [val_eq u i z, val_eq v i z, show chartEval A i u z = chartEval A i v z
    by classical simp [chartEval, h]]

/-- Pointwise evaluation of `0 : ManifoldC0Alpha A α`. -/
@[simp] theorem zero_apply (x : M) : ((0 : ManifoldC0Alpha A α) : M → ℝ) x = 0 := by
  simp [toFun, chartSum]

/-- Pointwise evaluation of `u + v` in `ManifoldC0Alpha A α`. -/
@[simp] theorem add_apply (u v : ManifoldC0Alpha A α) (x : M) : (u + v) x = u x + v x :=
  chartSum_binop (add_zero 0) (fun j z ↦ HolderSpace.add_apply (u.1 j) (v.1 j) z)
    (fun _ _ ↦ Finset.sum_add_distrib) x

/-- Pointwise evaluation of `u - v` in `ManifoldC0Alpha A α`. -/
@[simp] theorem sub_apply (u v : ManifoldC0Alpha A α) (x : M) : (u - v) x = u x - v x :=
  chartSum_binop (sub_self 0) (fun j z ↦ HolderSpace.sub_apply (u.1 j) (v.1 j) z)
    (fun a b ↦ Finset.sum_sub_distrib a b) x

/-- Pointwise evaluation of `c • u` in `ManifoldC0Alpha A α`. -/
@[simp] theorem smul_apply (c : ℝ) (u : ManifoldC0Alpha A α) (x : M) : (c • u) x = c * u x := by
  simp only [toFun, chartSum, Submodule.coe_smul, Pi.smul_apply, HolderSpace.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    classical split_ifs <;> simp

/-- Sup-norm bound `|u x| ≤ A.nCharts * ‖u‖` for `u : ManifoldC0Alpha A α`. -/
theorem abs_apply_le (u : ManifoldC0Alpha A α) (x : M) : |u x| ≤ A.nCharts * ‖u‖ := by
  simpa only [toFun, Submodule.norm_coe] using abs_chartSum_le
    (ev := fun (g : HolderSpace α E ℝ) z ↦ g z)
    (fun g z ↦ by simpa [Real.norm_eq_abs] using g.norm_apply_le z) u.1 x

/-- Every element of `ManifoldC0Alpha A α` is continuous on `M`. -/
theorem continuous (u : ManifoldC0Alpha A α) : Continuous u :=
  continuous_chartSum (fun j ↦ (u.1 j).continuous) (val_eq u)

/-- Construct an element of `ManifoldC0Alpha A α` from components matching `ρChart i * f ∘
chart_i⁻¹`. -/
def ofComponents (g : Fin A.nCharts → HolderSpace α E ℝ) (f : M → ℝ)
    (hg : ∀ i z, g i z = A.ρChart i z * chartEval A i f z) : ManifoldC0Alpha A α := ⟨g, ⟨f, hg⟩⟩

/-- Evaluation formula for `ManifoldC0Alpha.ofComponents`. -/
theorem ofComponents_apply (g : Fin A.nCharts → HolderSpace α E ℝ) (f : M → ℝ)
    (hg : ∀ i z, g i z = A.ρChart i z * chartEval A i f z) (x : M) : ofComponents g f hg x = f x :=
      chartSum_eq hg x

private theorem exists_pos_lower_bound [CompactSpace M] (u : ManifoldC0Alpha A α)
    (hu : ∀ x, 0 < u x) : ∃ c > 0, ∀ x : M, c ≤ u x := by
  by_cases hne : Nonempty M
  · obtain ⟨x₀, _, hx₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous u).continuousOn
    exact ⟨u x₀, hu x₀, fun x ↦ hx₀ (mem_univ x)⟩
  · exact ⟨1, one_pos, fun x ↦ False.elim (hne ⟨x⟩)⟩

private theorem contMDiffMap_sum_apply {ι : Type*} (s : Finset ι)
    (g : ι → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : (∑ j ∈ s, g j) x = ∑ j ∈ s, g j x := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih => simp
    [Finset.sum_insert ha, ih]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
/-- Embed any smooth function `f ∈ C^∞(M, ℝ)` into `ManifoldC0Alpha A α`. -/
def ofSmooth (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ManifoldC0Alpha A α :=
  ofComponents (fun i ↦ contDiffCompactToHolder hα (ofSmooth_chart_props A i f).1
    (ofSmooth_chart_props A i f).2) f fun _ z ↦ contDiffCompactToHolder_apply hα _ _ z

/-- Evaluation formula for `ManifoldC0Alpha.ofSmooth`. -/
theorem ofSmooth_apply (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : ofSmooth A hα f x = f x :=
      ofComponents_apply _ _ _ x
variable [T2Space M]
/-- Continuous linear chart-localization operator multiplying `u ∘ (A.chart i).symm` by a smooth
cutoff `η`. -/
def localizeCLM (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ (A.chart i).target) :
    ManifoldC0Alpha A α →L[ℝ] HolderSpace α E ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (∑ j : Fin A.nCharts,
    let hφ := A.transCutoffGen_props i j hη hη_supp hη_sub (A.ψChart_spec j).1
      (A.ψChart_spec j).2.1 ((A.ψChart_spec j).2.2.1.trans (A.ball₁_subset_target j))
    (compCutoffHolderCLM hα (A.isOpen_transOpen i j)
      (A.contDiffOn_transMap i j) hφ.1 hφ.2.1 hφ.2.2).comp (ContinuousLinearMap.proj j)).comp
      (Submodule.subtypeL _)

/-- Evaluation formula for `ManifoldC0Alpha.localizeCLM`. -/
theorem localizeCLM_apply (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ (A.chart i).target)
    (u : ManifoldC0Alpha A α) (z : E) : localizeCLM A hα i hη hη_supp hη_sub u z = η z * chartEval
      A i u z := by
  simp only [localizeCLM, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    HolderSpace.sum_apply, ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, compCutoffHolderCLM_apply]
  exact localize_sum_eq i (fun j _ hz ↦ val_eq_zero_of_notMem_tsupport u j hz)
    (fun j ↦ (A.ψChart_spec j).2.2.2.1) z

/-- Continuous bilinear pointwise multiplication on `ManifoldC0Alpha A α`. -/
def mulCLM (A : HolomorphicAtlas E M) {α : ℝ≥0}
    (hα : α ≤ 1) : ManifoldC0Alpha A α →L[ℝ] ManifoldC0Alpha A α →L[ℝ] ManifoldC0Alpha A α := by
  let loc (i : Fin A.nCharts) :=
    localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
      ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i))
  let B : ℝ := ∑ i : Fin A.nCharts, ‖loc i‖
  let hmk (u v : ManifoldC0Alpha A α) : ManifoldC0Alpha A α :=
    ofComponents (fun i ↦ holderMulCLM (u.1 i) (loc i v)) (fun x ↦ u x * v x) fun i z ↦ by
    rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply', val_eq u i z,
      localizeCLM_apply]
    by_cases hzt : z ∈ (A.chart i).target
    · classical simp only [chartEval, hzt, ↓reduceIte]
      by_cases hz : z ∈ tsupport (A.ρChart i)
      { rw [(A.bump_spec i).2.2.2.1 z (ball_subset_closedBall (A.tsupport_ρChart_subset i hz)),
        one_mul]; ring }
      { rw [image_eq_zero_of_notMem_tsupport hz]; ring }
    · classical simp [chartEval, hzt]
  refine LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ hmk
    (fun _ _ _ ↦ ext fun x ↦ by simp only [add_apply, hmk, ofComponents_apply]; ring)
      (fun _ _ _ ↦ ext fun x ↦ by simp only [smul_apply, hmk, ofComponents_apply]; ring)
    (fun _ _ _ ↦ ext fun x ↦ by simp only [add_apply, hmk, ofComponents_apply]; ring)
      (fun _ _ _ ↦ ext fun x ↦ by simp only [smul_apply, hmk, ofComponents_apply]; ring)) B
      fun u v ↦ ?_
  rw [LinearMap.mk₂_apply]
  change ‖(hmk u v).1‖ ≤ B * ‖u‖ * ‖v‖
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h2 : ‖loc i‖ ≤ B :=
    Finset.single_le_sum (f := fun j ↦ ‖loc j‖) (fun j _ ↦ norm_nonneg (loc j)) (Finset.mem_univ i)
  calc ‖holderMulCLM (u.1 i) (loc i v)‖ ≤ ‖u‖ * (‖loc i‖ * ‖v‖) :=
        (norm_holderMulCLM_le (u.1 i) (loc i v)).trans
          (mul_le_mul (norm_le_pi_norm u.1 i) ((loc i).le_opNorm v) (norm_nonneg _) (norm_nonneg u))
    _ ≤ ‖u‖ * (B * ‖v‖) := by gcongr
    _ = B * ‖u‖ * ‖v‖ := by ring

/-- Pointwise evaluation formula for `ManifoldC0Alpha.mulCLM`. -/
theorem mulCLM_apply (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (u v : ManifoldC0Alpha A α)
    (x : M) : mulCLM A hα u v x = u x * v x := by
  simp only [mulCLM, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, ofComponents_apply]

private def shiftPos (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts)
    (u : ManifoldC0Alpha A α) : HolderSpace α E ℝ :=
  localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
    ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i)) u +
    (HolderSpace.const 1 - contDiffCompactToHolder hα (A.bump_spec i).1 (A.bump_spec i).2.1)

private theorem shiftPos_ge {hα : α ≤ 1} {c : ℝ} (u : ManifoldC0Alpha A α) (hu : ∀ x, c ≤ u x)
    (i : Fin A.nCharts) (z : E) : min c 1 ≤ shiftPos A hα i u z := by
  simp only [shiftPos, HolderSpace.add_apply, HolderSpace.sub_apply, HolderSpace.const_apply,
    contDiffCompactToHolder_apply, localizeCLM_apply]
  have hb := (A.bump_spec i).2.2.2.2 z
  by_cases hzt : z ∈ (A.chart i).target
  · classical simp only [chartEval, hzt, ↓reduceIte]
    nlinarith [hb.1, hb.2, (min_le_left c 1).trans (hu ((A.chart i).symm z)), min_le_right c 1]
  · have hb0 : A.bump i z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hzt
        (A.ball₂_subset_target i ((A.bump_spec i).2.2.1 h))
    classical simp [chartEval, hzt, hb0]

private theorem shiftPos_eq_of_mem_tsupport {hα : α ≤ 1} (u : ManifoldC0Alpha A α)
    (i : Fin A.nCharts) {z : E} (hz : z ∈ tsupport (A.ρChart i)) : shiftPos A hα i u z = u
    ((A.chart i).symm z) := by
  classical simp [shiftPos, localizeCLM_apply, contDiffCompactToHolder_apply, chartEval,
    A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz),
    (A.bump_spec i).2.2.2.1 z (ball_subset_closedBall (A.tsupport_ρChart_subset i hz))]

/-- Pointwise reciprocal of a strictly positive function in `ManifoldC0Alpha A α`. -/
def invOfPos [CompactSpace M] (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC0Alpha A α) (hu : ∀ x, 0 < u x) : ManifoldC0Alpha A α :=
  let hc := exists_pos_lower_bound u hu
  let ρH (i : Fin A.nCharts) :=
    contDiffCompactToHolder hα (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i)
  let invH (i : Fin A.nCharts) :=
    exists_holderInv (shiftPos A hα i u) (lt_min hc.choose_spec.1 one_pos)
      (shiftPos_ge u hc.choose_spec.2 i)
  ofComponents (fun i ↦ holderMulCLM (ρH i) (invH i).choose) (fun x ↦ (u x)⁻¹) fun i z ↦ by
    rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
      contDiffCompactToHolder_apply, (invH i).choose_spec.1]
    by_cases hz : z ∈ tsupport (A.ρChart i)
    { classical simp [shiftPos_eq_of_mem_tsupport u i hz, chartEval,
      A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz)] }
    { rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul] }

/-- Pointwise evaluation formula for `ManifoldC0Alpha.invOfPos`. -/
theorem invOfPos_apply [CompactSpace M] (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC0Alpha A α) (hu : ∀ x, 0 < u x) (x : M) : invOfPos A hα u hu x = (u x)⁻¹ := by
  simp only [invOfPos, ofComponents_apply]

/-- Pointwise logarithm on `ManifoldC0Alpha A α` (equals `Real.log (u x)` when `∀ x, 0 < u x`). -/
def logMap [CompactSpace M] (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC0Alpha A α) : ManifoldC0Alpha A α := by
  classical by_cases hu : ∀ x, 0 < u x
  · have hc := exists_pos_lower_bound u hu
    exact ofComponents (fun i ↦ holderMulCLM
      (contDiffCompactToHolder hα (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i))
      (holderLog (shiftPos A hα i u))) (fun x ↦ Real.log (u x)) fun i z ↦ by
      rw [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.mul_apply',
        contDiffCompactToHolder_apply, holderLog_apply
        ⟨min hc.choose 1, lt_min hc.choose_spec.1 one_pos, shiftPos_ge u hc.choose_spec.2 i⟩ z]
      by_cases hz : z ∈ tsupport (A.ρChart i)
      { simp [shiftPos_eq_of_mem_tsupport u i hz, chartEval,
        A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz)] }
      { rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul] }
  · exact 0

/-- Pointwise evaluation formula for `ManifoldC0Alpha.logMap` at strictly positive functions. -/
theorem logMap_apply [CompactSpace M] (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    {u : ManifoldC0Alpha A α} (hu : ∀ x, 0 < u x) (x : M) : logMap A hα u x = Real.log (u x) := by
  classical simp only [logMap]; split_ifs; exact ofComponents_apply _ _ _ x

/-- **Strict Fréchet differentiability of `logMap`** at every strictly positive `u ∈
ManifoldC0Alpha A α` (`0 < α ≤ 1`). -/
theorem hasStrictFDerivAt_logMap [CompactSpace M] (A : HolomorphicAtlas E M) {α : ℝ≥0}
    (hα0 : 0 < α) (hα : α ≤ 1) {u : ManifoldC0Alpha A α} (hu : ∀ x, 0 < u x) :
    HasStrictFDerivAt (logMap A hα) (mulCLM A hα (invOfPos A hα u hu)) u := by
  obtain ⟨c, hc, huc⟩ := exists_pos_lower_bound u hu
  let loc (i : Fin A.nCharts) :=
    localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
      ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i))
  let ρH (i : Fin A.nCharts) :=
    contDiffCompactToHolder hα (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i)
  have hcoord (i : Fin A.nCharts) : HasStrictFDerivAt
    (fun v : ManifoldC0Alpha A α ↦ (logMap A hα v).1 i)
    ((ContinuousLinearMap.proj i).comp ((Submodule.subtypeL _).comp
    (mulCLM A hα (invOfPos A hα u hu)))) u := by
    obtain ⟨ginv, hginv_eq, hlog_d⟩ :=
      hasStrictFDerivAt_holderLog hα0 (lt_min hc one_pos) (shiftPos_ge u huc i)
    have hev : (fun v ↦ (logMap A hα v).1 i) =ᶠ[𝓝 u] fun v ↦ holderMulCLM (ρH i)
      (holderLog (shiftPos A hα i v)) := by
      filter_upwards [Metric.ball_mem_nhds u (show 0 < c / (2 * (A.nCharts + 1)) by positivity)]
        with v hv
      have hv_pos (x : M) : c / 2 ≤ v x := by
        have h1 := abs_apply_le (v - u) x
        rw [sub_apply] at h1
        have h2 : ‖v - u‖ < c / (2 * (A.nCharts + 1)) := by
          simpa [Metric.mem_ball, dist_eq_norm] using hv
        have h3 : (A.nCharts : ℝ) * ‖v - u‖ ≤ c / 2 :=
          calc (A.nCharts : ℝ) * ‖v - u‖
            _ ≤ (A.nCharts + 1 : ℝ) * (c / (2 * (A.nCharts + 1))) := by gcongr; linarith
            _ = c / 2 := by field_simp
        linarith [(abs_sub_le_iff.mp (h1.trans h3)).2, huc x]
      ext z
      rw [val_eq (logMap A hα v) i z, ContinuousLinearMap.compHolder₂_apply,
        ContinuousLinearMap.mul_apply', contDiffCompactToHolder_apply,
        holderLog_apply ⟨min (c / 2) 1, lt_min (half_pos hc) one_pos, shiftPos_ge v hv_pos i⟩ z]
      by_cases hz : z ∈ tsupport (A.ρChart i)
      · classical simp [shiftPos_eq_of_mem_tsupport v i hz, chartEval,
          A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz),
          logMap_apply A hα fun x ↦ (half_pos hc).trans_le (hv_pos x)]
      · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
    refine (((holderMulCLM (ρH i)).hasStrictFDerivAt.comp u
      (hlog_d.comp u ((loc i).hasStrictFDerivAt.add_const _))).congr_of_eventuallyEq
      hev.symm).congr_fderiv ?_
    ext h z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.mul_apply', hginv_eq]
    rw [val_eq (mulCLM A hα (invOfPos A hα u hu) h) i z, contDiffCompactToHolder_apply]
    by_cases hz : z ∈ tsupport (A.ρChart i)
    · classical simp [shiftPos_eq_of_mem_tsupport u i hz, loc, localizeCLM_apply, chartEval,
        A.ball₁_subset_target i (A.tsupport_ρChart_subset i hz),
        (A.bump_spec i).2.2.2.1 z (ball_subset_closedBall (A.tsupport_ρChart_subset i hz)),
        mulCLM_apply, invOfPos_apply]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  have hpi := (hasStrictFDerivAt_pi.mpr hcoord).congr_fderiv
    (by ext h i z; simp : _ = (Submodule.subtypeL _).comp (mulCLM A hα (invOfPos A hα u hu)))
  rw [hasStrictFDerivAt_iff_isLittleO] at hpi ⊢
  simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, ContinuousLinearMap.comp_apply,
    ← Submodule.coe_sub, Asymptotics.isLittleO_iff, Submodule.norm_coe] using hpi

/-- **Uniform smooth mollification** on `ManifoldC0Alpha A α`: every `u ∈ C^{0,α}(M)` is a uniform
limit of smooth functions `f_n ∈ C^∞(M, ℝ)` with `‖ofSmooth (f_n)‖ ≤ C * ‖u‖`. -/
theorem exists_smooth_approx (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC0Alpha A α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ f : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ n, ‖ofSmooth A hα (f n)‖ ≤ C * ‖u‖) ∧ TendstoUniformly (fun n x ↦ f n x) u atTop := by
  by_cases hne : Nonempty (Fin A.nCharts)
  · have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let μ : Measure E := (Module.finBasis ℝ E).addHaar
    choose δv hδv_pos hδv_sub using fun i : Fin A.nCharts ↦
      (A.hasCompactSupport_ρChart i).exists_thickening_subset_open isOpen_ball
      (A.tsupport_ρChart_subset i)
    let δ : ℝ := min 1 (Finset.univ.inf' Finset.univ_nonempty δv) / 2
    have hδ_pos : 0 < δ := half_pos (lt_min one_pos ((Finset.lt_inf'_iff _).2 fun i _ ↦ hδv_pos i))
    have hδ_lt (i : Fin A.nCharts) : δ < δv i := by
      have h1 : min 1 (Finset.univ.inf' Finset.univ_nonempty δv) ≤ δv i :=
        (min_le_right _ _).trans (Finset.inf'_le δv (Finset.mem_univ i))
      dsimp only [δ]
      linarith [hδv_pos i]
    have hK'_comp (i : Fin A.nCharts) : IsCompact (cthickening δ (tsupport (A.ρChart i))) := by
      obtain ⟨R, hR⟩ := (A.hasCompactSupport_ρChart i).isBounded.subset_closedBall (0 : E)
      exact (isCompact_closedBall (0 : E) (R + δv i)).of_isClosed_subset isClosed_cthickening
        fun z hz ↦ by
        obtain ⟨w, hw, hzw⟩ :=
          mem_thickening_iff.mp (cthickening_subset_thickening' (hδv_pos i) (hδ_lt i) _ hz)
        rw [mem_closedBall]
        linarith [dist_triangle z w 0, mem_closedBall.mp (hR hw)]
    have hK'_sub (i : Fin A.nCharts) : cthickening δ (tsupport (A.ρChart i)) ⊆ A.ball₁ i :=
      (cthickening_subset_thickening' (hδv_pos i) (hδ_lt i) _).trans (hδv_sub i)
    choose χ hχ_sm hχ_supp hχ_sub hχ_one _ _ using fun i : Fin A.nCharts ↦
      exists_smooth_cutoff_on_open (hK'_comp i) isOpen_ball (hK'_sub i)
    let P' : (Fin A.nCharts → HolderSpace α E ℝ) →L[ℝ] (Fin A.nCharts → HolderSpace α E ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ∑ j : Fin A.nCharts,
      let hφ := A.transCutoffGen_props i j (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i)
        ((A.tsupport_ρChart_subset i).trans (A.ball₁_subset_target i)) (hχ_sm j) (hχ_supp j)
        ((hχ_sub j).trans (A.ball₁_subset_target j))
      (compCutoffHolderCLM hα (A.isOpen_transOpen i j)
        (A.contDiffOn_transMap i j) hφ.1 hφ.2.1 hφ.2.2).comp (ContinuousLinearMap.proj j)
    let b (n : ℕ) := ContDiffBump.shrinking (c := (0 : E)) hδ_pos n
    let v (n : ℕ) (j : Fin A.nCharts) : E → ℝ :=
      (b n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (u.1 j : E → ℝ)
    have hv_sm (n : ℕ) (j : Fin A.nCharts) : ContDiff ℝ ∞ (v n j) :=
      (b n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (b n).contDiff_normed (u.1 j).continuous.locallyIntegrable
    have hv_tsupp (n : ℕ) (j : Fin A.nCharts) : tsupport (v n j) ⊆ cthickening δ
      (tsupport (A.ρChart j)) :=
      ((b n).tsupport_normed_convolution_subset).trans fun z ⟨a, ha, w, hw, hzw⟩ ↦ by
        have hts_u : tsupport (u.1 j : E → ℝ) ⊆ tsupport (A.ρChart j) :=
          closure_minimal
            (fun z hz ↦ by by_contra hnot; exact hz (val_eq_zero_of_notMem_tsupport u j hnot))
            (isClosed_tsupport _)
        rw [← hzw]
        refine mem_cthickening_of_dist_le (a + w) w δ _ (hts_u hw) ?_
        simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp ha).trans
          (by rw [ContDiffBump.rOut_shrinking]; exact div_le_self hδ_pos.le (by simp))
    have hv_supp (n : ℕ) (j : Fin A.nCharts) : HasCompactSupport (v n j) :=
      HasCompactSupport.of_support_subset_isCompact (hK'_comp j)
        ((subset_tsupport _).trans (hv_tsupp n j))
    have hv_norm (n : ℕ) (j : Fin A.nCharts) : ‖contDiffCompactToHolder hα (hv_sm n j)
      (hv_supp n j)‖ ≤ ‖u.1 j‖ := by
      let g := contDiffCompactToHolder hα (hv_sm n j) (hv_supp n j)
      have hsup : ‖g.toBoundedContinuousFunction‖ ≤ ‖(u.1 j).toBoundedContinuousFunction‖ :=
        (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun z ↦ by
        rw [HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply]
        exact (b n).norm_normed_convolution_le
          (fun w ↦
          by
            rw [← HolderSpace.toBoundedContinuousFunction_apply]
            exact (u.1 j).toBoundedContinuousFunction.norm_coe_le_norm w) z
      have hhol : HolderWith (nnHolderNorm α (u.1 j : E → ℝ)) α (v n j) :=
        holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦
        (b n).dist_normed_convolution_le_of_dist_sub_le (u.1 j).continuous fun t ↦ by
          simpa [dist_sub_right] using (u.1 j).holderWith.dist_le (x - t) (y - t)
      rw [HolderSpace.norm_def g, HolderSpace.norm_def (u.1 j),
        show (g.toBoundedContinuousFunction : E → ℝ) = v n j from funext fun z ↦ by
          rw [HolderSpace.toBoundedContinuousFunction_apply, contDiffCompactToHolder_apply],
        show ((u.1 j).toBoundedContinuousFunction : E → ℝ) = (u.1 j : E → ℝ) from funext
          (u.1 j).toBoundedContinuousFunction_apply]
      exact add_le_add hsup (NNReal.coe_le_coe.2 hhol.nnholderNorm_le)
    let f (n : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ∑ j : Fin A.nCharts, A.pushChart j (hv_sm n j) (hv_supp n j)
        ((hv_tsupp n j).trans ((hK'_sub j).trans (A.ball₁_subset_target j)))
    have hfx (n : ℕ) (x : M) : f n x = chartSum A (v n) x := by
      dsimp only [f, chartSum]
      rw [contMDiffMap_sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ A.pushChart_apply j _ _ _ x
    refine ⟨‖P'‖, norm_nonneg P', f, fun n ↦ ?_, ?_⟩
    · let vn (j : Fin A.nCharts) := contDiffCompactToHolder hα (hv_sm n j) (hv_supp n j)
      have heq : (ofSmooth A hα (f n)).1 = P' vn := by
        ext i z; rw [val_eq (ofSmooth A hα (f n)) i z]
        simp only [P', ContinuousLinearMap.pi_apply, FunLike.coe_sum, Finset.sum_apply,
          HolderSpace.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          compCutoffHolderCLM_apply, vn, contDiffCompactToHolder_apply]
        by_cases hzt : z ∈ (A.chart i).target
        · classical simp only [chartEval, hzt, ↓reduceIte, ofSmooth_apply, hfx, chartSum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hxj : (A.chart i).symm z ∈ (A.chart j).source
          · have htr : z ∈ A.transOpen i j := ⟨hzt, hxj⟩
            simp only [htr, hxj, ↓reduceIte, mul_assoc]
            congr 1
            by_cases hs : A.transMap i j z ∈ tsupport (v n j)
            { rw [hχ_one j _ (hv_tsupp n j hs), one_mul] }
            { rw [image_eq_zero_of_notMem_tsupport hs, mul_zero] }
          · simp [show z ∉ A.transOpen i j from fun h ↦ hxj h.2, hxj]
        · classical simp only [chartEval, hzt, ↓reduceIte, mul_zero]
          exact (Finset.sum_eq_zero fun j _ ↦
            by have : z ∉ A.transOpen i j := fun h ↦ hzt h.1; simp [this]).symm
      change ‖(ofSmooth A hα (f n)).1‖ ≤ ‖P'‖ * ‖u‖; rw [heq]
      exact (P'.le_opNorm vn).trans (mul_le_mul_of_nonneg_left
        ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j ↦ (hv_norm n j).trans
        (norm_le_pi_norm u.1 j)) (norm_nonneg P'))
    · rw [Metric.tendstoUniformly_iff]; intro ε hε
      have hcard_pos : (0 : ℝ) < A.nCharts := by
        have := Fintype.card_pos_iff.mpr hne; simp at this; positivity
      have hN (j : Fin A.nCharts) : ∀ᶠ n in atTop, ∀ z, dist (u.1 j z) (v n j z) < ε / A.nCharts :=
        Metric.tendstoUniformly_iff.mp (ContDiffBump.tendstoUniformly_normed_convolution
          (ContDiffBump.tendsto_rOut_shrinking hδ_pos)
          ((HasCompactSupport.of_support_subset_isCompact (A.hasCompactSupport_ρChart j)
            fun z hz ↦ by
              by_contra hnot
              exact hz (val_eq_zero_of_notMem_tsupport u j hnot)).uniformContinuous_of_continuous
                (u.1 j).continuous)) (ε / A.nCharts) (div_pos hε hcard_pos)
      filter_upwards [Filter.eventually_all.mpr hN] with n hn x
      rw [Real.dist_eq, hfx]; simp only [toFun, chartSum, ← Finset.sum_sub_distrib]
      calc |∑ j : Fin A.nCharts, _| ≤ ∑ j : Fin A.nCharts,
          |(by classical exact if x ∈ (A.chart j).source then u.1 j (A.chart j x) else 0) -
          (by classical exact if x ∈ (A.chart j).source then v n j (A.chart j x) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _j : Fin A.nCharts, (ε / A.nCharts) := Finset.sum_lt_sum_of_nonempty
            Finset.univ_nonempty fun j _ ↦ by
            classical split_ifs with hx
            { simpa [Real.dist_eq] using hn j (A.chart j x) }
            { rw [sub_self, abs_zero]; exact div_pos hε hcard_pos }
        _ = ε := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            exact mul_div_cancel₀ ε hcard_pos.ne'
  · refine ⟨0, le_rfl, fun _ ↦ 0, fun n ↦ ?_,
      Metric.tendstoUniformly_iff.2 fun ε _ ↦ Filter.Eventually.of_forall fun n x ↦ False.elim
      (hne ⟨(A.cover x).choose⟩)⟩
    rw [show ofSmooth A hα (0 : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = 0 from ext fun x ↦ False.elim
      (hne ⟨(A.cover x).choose⟩), norm_zero, zero_mul]

end ManifoldC0Alpha

/-! ### Part 4: Global `C^{2,α}(M)` Banach space `ManifoldC2Alpha` -/

/-- Closed submodule of `Fin A.nCharts → C2HolderSpace α E ℝ` of partition-of-unity
decompositions of global `C^{2,α}` functions. -/
@[expose] def c2AlphaSubmodule (A : HolomorphicAtlas E M) (α : ℝ≥0) : Submodule ℝ
    (Fin A.nCharts → C2HolderSpace α E ℝ) where
  carrier := { u | ∃ f : M → ℝ, ∀ i z, u i z = A.ρChart i z * chartEval A i f z }
  zero_mem' := ⟨0, fun i z ↦ by simp [chartEval]⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g,
      fun i z ↦ by
        simp only [Pi.add_apply, C2HolderSpace.add_apply, hf, hg, chartEval]
        classical split_ifs <;> simp [mul_add]⟩
  smul_mem' := by
    rintro c u ⟨f, hf⟩
    exact ⟨c • f,
      fun i z ↦ by
        simp only [Pi.smul_apply, C2HolderSpace.smul_apply, smul_eq_mul, hf, chartEval]
        classical split_ifs <;> simp [mul_left_comm]⟩

/-- The Banach space $C^{2,\alpha}(M)$ of globally defined $C^{2,\alpha}$ functions on `M`. -/
abbrev ManifoldC2Alpha (A : HolomorphicAtlas E M) (α : ℝ≥0) := c2AlphaSubmodule A α

namespace ManifoldC2Alpha
variable {A : HolomorphicAtlas E M} {α : ℝ≥0}

/-- Underlying global function `M → ℝ` recovered by summing partition-of-unity pieces. -/
def toFun (u : ManifoldC2Alpha A α) : M → ℝ := chartSum A (fun j ↦ u.1 j)

instance instCoeFun : CoeFun (ManifoldC2Alpha A α) (fun _ ↦ M → ℝ) := ⟨toFun⟩

/-- `c2AlphaSubmodule A α` is a closed subspace of `Fin A.nCharts → C2HolderSpace α E ℝ`. -/
theorem isClosed_c2AlphaSubmodule (A : HolomorphicAtlas E M) (α : ℝ≥0) : IsClosed
    (c2AlphaSubmodule A α : Set (Fin A.nCharts → C2HolderSpace α E ℝ)) :=
  isClosed_chartSubmodule (fun (g : C2HolderSpace α E ℝ) z ↦ g z) (fun z ↦ continuous_c2Eval z) A

instance instCompleteSpace : CompleteSpace (ManifoldC2Alpha A α) :=
  (isClosed_c2AlphaSubmodule A α).completeSpace_coe

/-- Each chart component of `u : ManifoldC2Alpha A α` equals `A.ρChart i * chartEval A i u`. -/
theorem val_eq (u : ManifoldC2Alpha A α) (i : Fin A.nCharts)
    (z : E) : u.1 i z = A.ρChart i z * chartEval A i u z := chartSum_val_eq u.2 i z

/-- Each chart component of `u : ManifoldC2Alpha A α` vanishes outside `tsupport (A.ρChart i)`. -/
theorem val_eq_zero_of_notMem_tsupport (u : ManifoldC2Alpha A α) (i : Fin A.nCharts) {z : E}
    (hz : z ∉ tsupport (A.ρChart i)) : u.1 i z = 0 := by
  rw [val_eq u i z, image_eq_zero_of_notMem_tsupport hz, zero_mul]

private theorem val_derivs_zero_of_notMem_tsupport (u : ManifoldC2Alpha A α) (i : Fin A.nCharts)
    {z : E} (hnot : z ∉ tsupport (A.ρChart i)) : u.1 i z = 0 ∧ (u.1 i).fderiv z = 0 ∧
    (u.1 i).secondFDeriv z = 0 := by
  have hev0 : (u.1 i : E → ℝ) =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
      fun y hy ↦ val_eq_zero_of_notMem_tsupport u i hy
  have hev1 : fderiv ℝ (u.1 i : E → ℝ) =ᶠ[𝓝 z] 0 :=
    Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun y hy ↦
    (show ((u.1 i : E → ℝ) =ᶠ[𝓝 y] 0) from Filter.eventually_of_mem
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hy)
      fun w hw ↦ val_eq_zero_of_notMem_tsupport u i hw).fderiv_eq.trans (by simp)
  exact ⟨val_eq_zero_of_notMem_tsupport u i hnot,
    by
      rw [← (u.1 i).fderiv_eq z, hev0.fderiv_eq]; simp,
        by rw [← (u.1 i).fderiv_fderiv_eq z, ← (u.1 i).fderiv_eq_fderiv, hev1.fderiv_eq]; simp⟩

/-- Extensionality for `ManifoldC2Alpha A α` via global evaluation on `M`. -/
theorem ext {u v : ManifoldC2Alpha A α} (h : ∀ x, u x = v x) : u = v :=
  Subtype.ext <| funext fun i ↦ C2HolderSpace.ext fun z ↦ by
  rw [val_eq u i z, val_eq v i z, show chartEval A i u z = chartEval A i v z
    by classical simp [chartEval, h]]

/-- Pointwise evaluation of `0 : ManifoldC2Alpha A α`. -/
@[simp] theorem zero_apply (x : M) : ((0 : ManifoldC2Alpha A α) : M → ℝ) x = 0 := by
  simp [toFun, chartSum]

/-- Pointwise evaluation of `u + v` in `ManifoldC2Alpha A α`. -/
@[simp] theorem add_apply (u v : ManifoldC2Alpha A α) (x : M) : (u + v) x = u x + v x :=
  chartSum_binop (add_zero 0) (fun j z ↦ C2HolderSpace.add_apply (u.1 j) (v.1 j) z)
    (fun _ _ ↦ Finset.sum_add_distrib) x

/-- Pointwise evaluation of `u - v` in `ManifoldC2Alpha A α`. -/
@[simp] theorem sub_apply (u v : ManifoldC2Alpha A α) (x : M) : (u - v) x = u x - v x :=
  chartSum_binop (sub_self 0) (fun j z ↦
    by
      rw [Submodule.coe_sub, Pi.sub_apply, ← C2HolderSpace.toBoundedContinuousFunction_apply,
        ← C2HolderSpace.valueL_apply, map_sub, _root_.sub_apply, C2HolderSpace.valueL_apply,
        C2HolderSpace.valueL_apply, C2HolderSpace.toBoundedContinuousFunction_apply,
        C2HolderSpace.toBoundedContinuousFunction_apply]) (fun a b ↦ Finset.sum_sub_distrib a b) x

/-- Pointwise evaluation of `c • u` in `ManifoldC2Alpha A α`. -/
@[simp] theorem smul_apply (c : ℝ) (u : ManifoldC2Alpha A α) (x : M) : (c • u) x = c * u x := by
  simp only [toFun, chartSum, Submodule.coe_smul, Pi.smul_apply, C2HolderSpace.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    classical split_ifs <;> simp

/-- Every element of `ManifoldC2Alpha A α` is continuous on `M`. -/
theorem continuous (u : ManifoldC2Alpha A α) : Continuous u :=
  continuous_chartSum (fun j ↦ (u.1 j).contDiff_two.continuous) (val_eq u)

/-- Sup-norm bound `|u x| ≤ A.nCharts * ‖u‖` for `u : ManifoldC2Alpha A α`. -/
theorem abs_apply_le (u : ManifoldC2Alpha A α) (x : M) : |u x| ≤ A.nCharts * ‖u‖ := by
  simpa only [toFun, Submodule.norm_coe] using abs_chartSum_le
    (ev := fun (g : C2HolderSpace α E ℝ) z ↦ g z)
    (fun g z ↦
    by
      rw [← Real.norm_eq_abs, ← C2HolderSpace.toBoundedContinuousFunction_apply]
      exact (g.toBoundedContinuousFunction.norm_coe_le_norm z).trans
        g.norm_toBoundedContinuousFunction_le) u.1 x

/-- Construct an element of `ManifoldC2Alpha A α` from components matching `ρChart i * f ∘
chart_i⁻¹`. -/
def ofComponents (g : Fin A.nCharts → C2HolderSpace α E ℝ) (f : M → ℝ)
    (hg : ∀ i z, g i z = A.ρChart i z * chartEval A i f z) : ManifoldC2Alpha A α := ⟨g, ⟨f, hg⟩⟩

/-- Evaluation formula for `ManifoldC2Alpha.ofComponents`. -/
theorem ofComponents_apply (g : Fin A.nCharts → C2HolderSpace α E ℝ) (f : M → ℝ)
    (hg : ∀ i z, g i z = A.ρChart i z * chartEval A i f z) (x : M) : ofComponents g f hg x = f x :=
      chartSum_eq hg x

/-- Continuous linear inclusion `ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α`. -/
def toC0AlphaCLM (A : HolomorphicAtlas E M) {α : ℝ≥0}
    (hα : α ≤ 1) : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  let c2ToH (g : C2HolderSpace α E ℝ) : HolderSpace α E ℝ :=
    HolderSpace.ofBoundedContinuousFunction g.toBoundedContinuousFunction
    (memHolder_of_hasFDerivAt_bcf hα g.toBoundedContinuousFunction g.fderiv
      fun x ↦ by
        simpa only [show (g.toBoundedContinuousFunction : E → ℝ) = g from funext
          g.toBoundedContinuousFunction_apply] using g.hasFDerivAt x)
  let L : ManifoldC2Alpha A α →ₗ[ℝ] ManifoldC0Alpha A α :=
    { toFun := fun u ↦ ManifoldC0Alpha.ofComponents (fun i ↦ c2ToH (u.1 i)) u
        fun i z ↦ by
          rw [show c2ToH (u.1 i) z = u.1 i z from by
            rw [HolderSpace.ofBoundedContinuousFunction_apply,
              C2HolderSpace.toBoundedContinuousFunction_apply]]
          exact val_eq u i z
      map_add' := fun _ _ ↦ ManifoldC0Alpha.ext fun x ↦ by simp [ManifoldC0Alpha.ofComponents_apply]
      map_smul' := fun _ _ ↦ ManifoldC0Alpha.ext fun x ↦ by
        simp [ManifoldC0Alpha.ofComponents_apply] }
  ContinuousLinearMap.ofSeqClosedGraph (g := L) fun u v w huv hw ↦ by
    apply Subtype.ext; ext i z
    have h1 : Tendsto (fun n ↦ (L (u n)).1 i z) atTop (𝓝 (w.1 i z)) :=
      ((((continuous_holderEval z).comp (continuous_apply i : Continuous
        fun x : Fin A.nCharts → HolderSpace α E ℝ ↦ x i)).comp
        (Submodule.subtypeL _).continuous).tendsto w).comp hw
    have h2 : Tendsto (fun n ↦ (L (u n)).1 i z) atTop (𝓝 ((L v).1 i z)) := by
      simp_rw [show ∀ x : ManifoldC2Alpha A α,
        (L x).1 i z = x.1 i z from fun x ↦ by simp [L, ManifoldC0Alpha.ofComponents, c2ToH]]
      exact ((((continuous_c2Eval z).comp
        (continuous_apply i : Continuous fun x : Fin A.nCharts → C2HolderSpace α E ℝ ↦ x i)).comp
        (Submodule.subtypeL _).continuous).tendsto v).comp huv
    exact tendsto_nhds_unique h1 h2

/-- Evaluation formula for `ManifoldC2Alpha.toC0AlphaCLM`. -/
theorem toC0AlphaCLM_apply (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC2Alpha A α) (x : M) : toC0AlphaCLM A hα u x = u x := by
  simp [toC0AlphaCLM, ManifoldC0Alpha.ofComponents_apply]

/-- **Global $C^1$/$C^2$ interpolation** on `ManifoldC2Alpha A α` for any scale `0 < ε ≤ 1`. -/
theorem interpolation_fderiv_secondFDeriv (u : ManifoldC2Alpha A α) (i : Fin A.nCharts) {M : ℝ}
    (hM : ∀ y, |u.1 i y| ≤ M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∀ x, ‖(u.1 i).fderiv x‖ ≤ (34 / ε + 32 / ε ^ 2) * M + 2 * ‖u‖ * ε ^ (α : ℝ)) ∧ ∀ x,
      ‖(u.1 i).secondFDeriv x‖ ≤ (34 / ε + 32 / ε ^ 2) * M + 2 * ‖u‖ * ε ^ (α : ℝ) := by
  have hnorm_i : ‖(u.1 i).secondFDeriv‖ ≤ ‖u‖ :=
    (u.1 i).norm_secondFDeriv_le.trans (norm_le_pi_norm u.1 i)
  have hH_it : HolderWith ‖(u.1 i).secondFDeriv‖₊ α (iteratedFDeriv ℝ 2 (u.1 i : E → ℝ)) :=
    holderOnWith_univ.1 <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [← (continuousMultilinearCurryFin2 ℝ E ℝ).isometry.dist_eq,
      continuousMultilinearCurryFin2_iteratedFDeriv_two,
      continuousMultilinearCurryFin2_iteratedFDeriv_two, (u.1 i).fderiv_eq_fderiv,
      (u.1 i).fderiv_fderiv_eq x, (u.1 i).fderiv_fderiv_eq y]
    exact (u.1 i).secondFDeriv.holderWith_nnnorm.dist_le x y
  have hinterp := hH_it.norm_fderiv_le_and_norm_iteratedFDeriv_two_le (u.1 i).contDiff_two
    (fun y ↦ by simpa [Real.norm_eq_abs] using hM y) hε hε1
  refine ⟨fun x ↦
    by
      rw [← (u.1 i).fderiv_eq x]
      exact (hinterp.1 x).trans (by rw [coe_nnNorm]; gcongr), fun x ↦ ?_⟩
  have h2 := hinterp.2 x
  rw [← (continuousMultilinearCurryFin2 ℝ E ℝ).norm_map,
    continuousMultilinearCurryFin2_iteratedFDeriv_two, (u.1 i).fderiv_eq_fderiv,
    (u.1 i).fderiv_fderiv_eq x, coe_nnNorm] at h2
  exact h2.trans (by gcongr)

/-- **Arzelà–Ascoli $C^2$ sequential compactness** on `ManifoldC2Alpha A α` (`0 < α`). -/
theorem exists_subseq_c2_tendsto [FiniteDimensional ℂ E] (A : HolomorphicAtlas E M) {α : ℝ≥0}
    (hα0 : 0 < α) {u : ℕ → ManifoldC2Alpha A α} {R : ℝ} (hR : ∀ n, ‖u n‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (v : ManifoldC2Alpha A α), StrictMono φ ∧ ‖v‖ ≤ R ∧ ∀ i : Fin A.nCharts,
      Tendsto (fun k ↦ ((u (φ k)).1 i).toBoundedContinuousFunction) atTop
        (𝓝 ((v.1 i).toBoundedContinuousFunction)) ∧
      Tendsto (fun k ↦ ((u (φ k)).1 i).fderiv) atTop (𝓝 ((v.1 i).fderiv)) ∧
      Tendsto (fun k ↦ ((u (φ k)).1 i).secondFDeriv.toBoundedContinuousFunction) atTop
        (𝓝 ((v.1 i).secondFDeriv.toBoundedContinuousFunction)) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hR_nn : 0 ≤ R := (norm_nonneg (u 0)).trans (hR 0)
  have hbd_un (n : ℕ) (i : Fin A.nCharts) : ‖(u n).1 i‖ ≤ R :=
    (norm_le_pi_norm (u n).1 i).trans (hR n)
  obtain ⟨lim, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun i ↦ isCompact_c2_triple hα0 (K := A.closedBall₁ i)
      (isCompact_closedBall _ _) hR_nn (u := fun n ↦ (u n).1 i) (fun n ↦ hbd_un n i)).tendsto_subseq
    (x := fun n i ↦ (((u n).1 i).toBoundedContinuousFunction.compContinuous
      ⟨Subtype.val, continuous_subtype_val⟩,
      ((u n).1 i).fderiv.compContinuous ⟨Subtype.val, continuous_subtype_val⟩,
      ((u n).1 i).secondFDeriv.toBoundedContinuousFunction.compContinuous
        ⟨Subtype.val, continuous_subtype_val⟩)) fun n i _ ↦ subset_closure ⟨n, rfl⟩
  have hzero_out (n : ℕ) (i : Fin A.nCharts) {z : E} (hz : z ∉ A.closedBall₁ i) :
    ((u n).1 i).toBoundedContinuousFunction z = 0 ∧ ((u n).1 i).fderiv z = 0 ∧
    ((u n).1 i).secondFDeriv.toBoundedContinuousFunction z = 0 := by
    have h0 := val_derivs_zero_of_notMem_tsupport (u n) i fun h ↦ hz
      (ball_subset_closedBall (A.tsupport_ρChart_subset i h))
    exact ⟨by
        rw [C2HolderSpace.toBoundedContinuousFunction_apply]; exact h0.1, h0.2.1,
        by rw [HolderSpace.toBoundedContinuousFunction_apply]; exact h0.2.2⟩
  choose v0 hv0 using fun i ↦ cauchySeq_tendsto_of_complete <| cauchySeq_of_restrict
    (fun k z hz ↦ (hzero_out (φ k) i hz).1)
    (((continuous_fst.tendsto _).comp ((tendsto_pi_nhds.mp hφ_lim) i)).cauchySeq)
  choose v1 hv1 using fun i ↦ cauchySeq_tendsto_of_complete <| cauchySeq_of_restrict
    (fun k z hz ↦ (hzero_out (φ k) i hz).2.1)
    ((((continuous_fst.comp continuous_snd).tendsto _).comp
    ((tendsto_pi_nhds.mp hφ_lim) i)).cauchySeq)
  choose v2 hv2 using fun i ↦ cauchySeq_tendsto_of_complete <| cauchySeq_of_restrict
    (fun k z hz ↦ (hzero_out (φ k) i hz).2.2)
    ((((continuous_snd.comp continuous_snd).tendsto _).comp
    ((tendsto_pi_nhds.mp hφ_lim) i)).cauchySeq)
  choose w hw_norm hw0 hw1 hw2 using fun i ↦ exists_c2_limit_of_tendsto
    (u := fun k ↦ (u (φ k)).1 i) (fun k ↦ hbd_un (φ k) i) (hv0 i) (hv1 i) (hv2 i)
  have hw_mem : w ∈ c2AlphaSubmodule A α := ⟨chartSum A (fun j ↦ v0 j), fun i z ↦ by
    have hev_i (j : Fin A.nCharts) (x : E) : Tendsto (fun k ↦ (u (φ k)).1 j x) atTop (𝓝 (v0 j x)) :=
      by
      rw [show (fun k ↦ (u (φ k)).1 j x) = ⇑(BoundedContinuousFunction.evalCLM ℝ x) ∘ fun k ↦
        ((u (φ k)).1 j).toBoundedContinuousFunction from funext fun k ↦ by
          simp [C2HolderSpace.toBoundedContinuousFunction_apply]]
      exact ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto (v0 j)).comp (hv0 j)
    have hsum : Tendsto (fun k ↦ A.ρChart i z * chartEval A i (u (φ k)) z) atTop
      (𝓝 (A.ρChart i z * chartEval A i (chartSum A fun j ↦ v0 j) z)) := by
      classical simp only [chartEval]
      split_ifs with hzt
      { exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun j _ ↦ by
          split_ifs with hxj
          · exact hev_i j _
          · exact tendsto_const_nhds) }
      { exact tendsto_const_nhds }
    rw [show w i z = v0 i z from by rw [← C2HolderSpace.toBoundedContinuousFunction_apply, hw0 i]]
    exact tendsto_nhds_unique (hev_i i z) (by simpa only [← val_eq (u (φ _)) i z] using hsum)⟩
  exact ⟨φ, ⟨w, hw_mem⟩, hφ_mono, (pi_norm_le_iff_of_nonneg hR_nn).2 hw_norm,
    fun i ↦ ⟨by rw [hw0 i]; exact hv0 i, by rw [hw1 i]; exact hv1 i, by rw [hw2 i]; exact hv2 i⟩⟩

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Every `u ∈ ManifoldC2Alpha A α` is globally $C^2$ on `M`. -/
theorem contMDiff_two (u : ManifoldC2Alpha A α) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u := fun x ↦ by
  have hterm (j : Fin A.nCharts) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2
    (fun y ↦ by classical exact if y ∈ (A.chart j).source then u.1 j (A.chart j y) else 0) x := by
    by_cases hx : x ∈ (A.chart j).source
    · have hnhds := (A.chart j).open_source.mem_nhds hx
      refine (((u.1 j).contDiff_two.contMDiff.contMDiffAt).comp x
        (((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞) (x := A.center j)).of_le
        (by simp)).contMDiffAt hnhds)).congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with y hy; simp [hy]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (A.ρ_supp j h).1] with y hy
      by_cases hyj : y ∈ (A.chart j).source
      · simp only [hyj, ↓reduceIte]
        rw [val_eq u j (A.chart j y)]
        simp [HolomorphicAtlas.ρChart_apply, (A.chart j).map_source hyj, (A.chart j).left_inv hyj,
          hy]
      · simp [hyj]
  have hsum : ∀ s : Finset (Fin A.nCharts),
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (fun y ↦ ∑ j ∈ s,
    by classical exact if y ∈ (A.chart j).source then u.1 j (A.chart j y) else 0) x := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contMDiffAt_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

private theorem norm_chart_le_of_local_bounds (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (i : Fin A.nCharts)
    (ρ0 : supportedHolderSubmodule α (A.ball₁ i) (Y := ℝ))
      (ρ1 : supportedHolderSubmodule α (A.ball₁ i) (Y := E →L[ℝ] ℝ))
      (ρ2 : supportedHolderSubmodule α (A.ball₁ i) (Y := E →L[ℝ] E →L[ℝ] ℝ))
    (hρ0 : ∀ z, ρ0.1 z = A.ρChart i z) (hρ1 : ∀ z, ρ1.1 z = fderiv ℝ (A.ρChart i) z)
      (hρ2 : ∀ z, ρ2.1 z = fderiv ℝ (fderiv ℝ (A.ρChart i)) z) (u : ManifoldC2Alpha A α)
      (N₀ N₁ N₂ H₂ : ℝ≥0)
    (hloc : (∀ z ∈ A.ball₁ i, |u ((A.chart i).symm z)| ≤ N₀ ∧ ‖fderiv ℝ
      (u ∘ (A.chart i).symm) z‖ ≤ N₁ ∧ ‖fderiv ℝ
      (fderiv ℝ (u ∘ (A.chart i).symm)) z‖ ≤ N₂) ∧ HolderOnWith H₂ α
      (fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm))) (A.ball₁ i)) :
    ‖u.1 i‖ ≤ 4 * (‖ρ0‖ + 2 * ‖ρ1‖ + ‖ρ2‖ + 1) * ((N₀ : ℝ) + N₁ + N₂ + H₂) := by
  let S : ℝ := (N₀ : ℝ) + N₁ + N₂ + H₂; let C : ℝ := 4 * (‖ρ0‖ + 2 * ‖ρ1‖ + ‖ρ2‖ + 1)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let s := A.ball₁ i; let f : E → ℝ := u ∘ (A.chart i).symm
  have hf_c2 : ContDiffOn ℝ 2 f s :=
    ((contMDiff_two u).comp_contMDiffOn (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := ∞)
      (x := A.center i)).mono (A.ball₁_subset_target i)).of_le (by simp))).contDiffOn
  have hf_d1 {z : E} (hz : z ∈ s) : HasFDerivAt f (fderiv ℝ f z) z :=
    (((hf_c2.of_le (by norm_num)).differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hf_d2 {z : E} (hz : z ∈ s) : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((((hf_c2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn one_ne_zero z
      hz).differentiableAt (isOpen_ball.mem_nhds hz))).hasFDerivAt
  have hzero {z : E} (hz : z ∉ s) :=
    val_derivs_zero_of_notMem_tsupport u i fun h ↦ hz (A.tsupport_ρChart_subset i h)
  have hu_on {z : E} (hz : z ∈ s) : u.1 i z = A.ρChart i z * f z := by
    rw [val_eq u i z]; classical simp [chartEval, A.ball₁_subset_target i hz, f]
  have hD1_on {z : E} (hz : z ∈ s) : (u.1 i).fderiv z = f z • fderiv ℝ
    (A.ρChart i) z + A.ρChart i z • fderiv ℝ f z := by
    have hev : (u.1 i : E → ℝ) =ᶠ[𝓝 z] fun y ↦ A.ρChart i y * f y :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ hu_on hy
    rw [← (u.1 i).fderiv_eq z, hev.fderiv_eq]
    change fderiv ℝ (A.ρChart i * f) z = _
    rw [(((A.contDiff_ρChart i).differentiable (by simp) z).hasFDerivAt.mul (hf_d1 hz)).fderiv]
    ext v
    simp [add_comm]
  have hD2_on {z : E} (hz : z ∈ s) : (u.1 i).secondFDeriv z = f z • fderiv ℝ
    (fderiv ℝ (A.ρChart i)) z + (fderiv ℝ (A.ρChart i) z).smulRight (fderiv ℝ f z) +
    (fderiv ℝ f z).smulRight (fderiv ℝ (A.ρChart i) z) + A.ρChart i z • fderiv ℝ (fderiv ℝ f) z :=
      by
    have hev : fderiv ℝ (u.1 i : E → ℝ) =ᶠ[𝓝 z] fun y ↦ f y • fderiv ℝ
      (A.ρChart i) y + A.ρChart i y • fderiv ℝ f y :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ by
      rw [(u.1 i).fderiv_eq y, hD1_on hy]
    rw [← (u.1 i).fderiv_fderiv_eq z, ← (u.1 i).fderiv_eq_fderiv, hev.fderiv_eq]
    change fderiv ℝ (f • fderiv ℝ (A.ρChart i) + A.ρChart i • fderiv ℝ f) z = _
    rw [(((hf_d1 hz).smul (((A.contDiff_ρChart i).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) z).hasFDerivAt).add (((A.contDiff_ρChart i).differentiable
      (by simp) z).hasFDerivAt.smul (hf_d2 hz))).fderiv]
    ext v w
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    ring
  let f0_s := mkHolderOnSub (α := α) (s := s) f hf_c2.continuousOn N₀
    (fun z hz ↦ by simpa [f, Function.comp_apply, Real.norm_eq_abs] using (hloc.1 z hz).1)
    (N₁ + 2 * N₀)
    (holderOnWith_of_convex_fderiv_le hα (convex_ball _ _) (fun z hz ↦ (hf_d1 hz).differentiableAt)
      (fun z hz ↦ by simpa [f, Function.comp_apply, Real.norm_eq_abs] using (hloc.1 z hz).1)
      (fun z hz ↦ (hloc.1 z hz).2.1))
  let f1_s := mkHolderOnSub (α := α) (s := s) (fderiv ℝ f)
    (hf_c2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn N₁
    (fun z hz ↦ (hloc.1 z hz).2.1) (N₂ + 2 * N₁)
    (holderOnWith_of_convex_fderiv_le hα (convex_ball _ _) (fun z hz ↦ (hf_d2 hz).differentiableAt)
      (fun z hz ↦ (hloc.1 z hz).2.1) (fun z hz ↦ (hloc.1 z hz).2.2))
  let f2_s := mkHolderOnSub (α := α) (s := s) (fderiv ℝ (fderiv ℝ f))
    ((hf_c2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen isOpen_ball
    (m := 0) (by norm_num)).continuousOn N₂ (fun z hz ↦ (hloc.1 z hz).2.2) H₂ hloc.2
  have hf0_n : ‖f0_s‖ ≤ 3 * S :=
    (norm_mkHolderOnSub_le _ _ _ N₀.coe_nonneg _ _ _).trans
      (by dsimp [S]; linarith [N₀.coe_nonneg, N₁.coe_nonneg, N₂.coe_nonneg, H₂.coe_nonneg])
  have hf1_n : ‖f1_s‖ ≤ 3 * S :=
    (norm_mkHolderOnSub_le _ _ _ N₁.coe_nonneg _ _ _).trans
      (by dsimp [S]; linarith [N₀.coe_nonneg, N₁.coe_nonneg, N₂.coe_nonneg, H₂.coe_nonneg])
  have hf2_n : ‖f2_s‖ ≤ 3 * S :=
    (norm_mkHolderOnSub_le _ _ _ N₂.coe_nonneg _ _ _).trans
      (by dsimp [S]; linarith [N₀.coe_nonneg, N₁.coe_nonneg, N₂.coe_nonneg, H₂.coe_nonneg])
  obtain ⟨T1, hT1_n, hT1_in, hT1_out⟩ := exists_lsmulExtendByZero ρ2 f0_s
  obtain ⟨T2, hT2_n, hT2_in, hT2_out⟩ := exists_smulRightFlipExtendByZero ρ1 f1_s
  obtain ⟨T3, hT3_n, hT3_in, hT3_out⟩ := exists_smulRightExtendByZero ρ1 f1_s
  obtain ⟨T4, hT4_n, hT4_in, hT4_out⟩ := exists_lsmulFlipExtendByZero ρ0 f2_s
  have h2eq : (u.1 i).secondFDeriv = T1 + T2 + T3 + T4 := by
    ext z v w; by_cases hz : z ∈ s
    · rw [hD2_on hz, HolderSpace.add_apply, HolderSpace.add_apply, HolderSpace.add_apply,
        hT1_in z hz, hT2_in z hz, hT3_in z hz, hT4_in z hz]
      simp only [f0_s, f1_s, f2_s, mkHolderOnSub_apply, hρ0, hρ1, hρ2]
    · rw [(hzero hz).2.2, HolderSpace.add_apply, HolderSpace.add_apply, HolderSpace.add_apply,
        hT1_out z hz, hT2_out z hz, hT3_out z hz, hT4_out z hz]
      simp
  have hρ0_bd (z : E) : |A.ρChart i z| ≤ ‖ρ0‖ := by
    have := ρ0.1.norm_apply_le z; rwa [hρ0 z, Real.norm_eq_abs] at this
  have hρ1_bd (z : E) : ‖fderiv ℝ (A.ρChart i) z‖ ≤ ‖ρ1‖ := by
    have := ρ1.1.norm_apply_le z; rwa [hρ1 z] at this
  have hN0S : (N₀ : ℝ) ≤ S := by dsimp [S]; linarith [N₁.coe_nonneg, N₂.coe_nonneg, H₂.coe_nonneg]
  have hN1S : (N₁ : ℝ) ≤ S := by dsimp [S]; linarith [N₀.coe_nonneg, N₂.coe_nonneg, H₂.coe_nonneg]
  rw [C2HolderSpace.norm_eq_max]
  refine max_le ((BoundedContinuousFunction.norm_le (mul_nonneg hC hS)).2 fun z ↦ by
    rw [C2HolderSpace.toBoundedContinuousFunction_apply]; by_cases hz : z ∈ s
    · rw [hu_on hz, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hρ0_bd z) (hloc.1 z hz).1 (abs_nonneg _) (norm_nonneg _)).trans
        (mul_le_mul (by dsimp [C]; linarith [norm_nonneg ρ0.1, norm_nonneg ρ1.1, norm_nonneg ρ2.1])
        hN0S N₀.coe_nonneg hC)
    · rw [(hzero hz).1, norm_zero]
      exact mul_nonneg hC hS) (max_le ((BoundedContinuousFunction.norm_le (mul_nonneg hC hS)).2
        fun z ↦ by
    by_cases hz : z ∈ s
    · rw [hD1_on hz]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |f z| * ‖fderiv ℝ (A.ρChart i) z‖ + |A.ρChart i z| * ‖fderiv ℝ f z‖
          ≤ N₀ * ‖ρ1‖ + ‖ρ0‖ * N₁ :=
            add_le_add (mul_le_mul (hloc.1 z hz).1 (hρ1_bd z) (norm_nonneg _) N₀.coe_nonneg)
              (mul_le_mul (hρ0_bd z) (hloc.1 z hz).2.1 (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖ρ0‖ + ‖ρ1‖) * S := by nlinarith [hN0S, hN1S, norm_nonneg ρ0, norm_nonneg ρ1]
        _ ≤ C * S := mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [norm_nonneg ρ0.1, norm_nonneg ρ1.1, norm_nonneg ρ2.1]) hS
    · rw [(hzero hz).2.1, norm_zero]; exact mul_nonneg hC hS) ?_)
  rw [h2eq]
  have hT1 := hT1_n.trans (mul_le_mul_of_nonneg_left hf0_n (norm_nonneg _))
  have hT2 := hT2_n.trans (mul_le_mul_of_nonneg_left hf1_n (norm_nonneg _))
  have hT3 := hT3_n.trans (mul_le_mul_of_nonneg_left hf1_n (norm_nonneg _))
  have hT4 := hT4_n.trans (mul_le_mul_of_nonneg_left hf2_n (norm_nonneg _))
  calc ‖T1 + T2 + T3 + T4‖
      ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ := by
        linarith [norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
    _ ≤ (3 * (‖ρ0‖ + 2 * ‖ρ1‖ + ‖ρ2‖)) * S := by linarith
    _ ≤ C * S := mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith [norm_nonneg ρ0.1, norm_nonneg ρ1.1, norm_nonneg ρ2.1]) hS
variable [FiniteDimensional ℂ E]
/-- Embed any smooth function `f ∈ C^∞(M, ℝ)` into `ManifoldC2Alpha A α`. -/
def ofSmooth (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ManifoldC2Alpha A α :=
  ofComponents (fun i ↦ contDiffCompactToC2Holder hα (ofSmooth_chart_props A i f).1
    (ofSmooth_chart_props A i f).2) f fun _ z ↦ contDiffCompactToC2Holder_apply hα _ _ z

/-- Evaluation formula for `ManifoldC2Alpha.ofSmooth`. -/
theorem ofSmooth_apply (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) : ofSmooth A hα f x = f x :=
      ofComponents_apply _ _ _ x

/-- **Local-to-global $C^{2,\alpha}$ norm bound** controlling `‖u‖` by chartwise $C^0, C^1, C^2,
C^{2,\alpha}$ bounds on `A.ball₁ i`. -/
theorem norm_le_of_local_bounds (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ManifoldC2Alpha A α) (N₀ N₁ N₂ H₂ : ℝ≥0),
      (∀ i : Fin A.nCharts, (∀ z ∈ A.ball₁ i,
        |u ((A.chart i).symm z)| ≤ N₀ ∧ ‖fderiv ℝ (u ∘ (A.chart i).symm) z‖ ≤ N₁ ∧ ‖fderiv ℝ
        (fderiv ℝ (u ∘ (A.chart i).symm)) z‖ ≤ N₂) ∧
        HolderOnWith H₂ α (fderiv ℝ (fderiv ℝ (u ∘ (A.chart i).symm))) (A.ball₁ i)) → ‖u‖ ≤ C *
          ((N₀ : ℝ) + N₁ + N₂ + H₂) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let ρ0 (i : Fin A.nCharts) :=
    mkSupportedHolder hα (A.ρChart i) (A.contDiff_ρChart i) (A.hasCompactSupport_ρChart i)
      fun z hz ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hz (A.tsupport_ρChart_subset i h)
  let ρ1 (i : Fin A.nCharts) :=
    mkSupportedHolder hα (fderiv ℝ (A.ρChart i))
      ((A.contDiff_ρChart i).fderiv_right (m := ∞) (by simp))
      ((A.hasCompactSupport_ρChart i).fderiv (𝕜 := ℝ))
    fun z hz ↦ (notMem_tsupport_iff_eventuallyEq (f := A.ρChart i) |>.mp fun h ↦ hz
      (A.tsupport_ρChart_subset i h)).fderiv_eq.trans (by simp)
  let ρ2 (i : Fin A.nCharts) :=
    mkSupportedHolder hα (fderiv ℝ (fderiv ℝ (A.ρChart i)))
      (((A.contDiff_ρChart i).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp))
    (((A.hasCompactSupport_ρChart i).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)) fun z hz ↦
      (show fderiv ℝ (A.ρChart i) =ᶠ[𝓝 z] 0 from Filter.eventually_of_mem
        ((isClosed_tsupport (A.ρChart i)).isOpen_compl.mem_nhds fun h ↦ hz
        (A.tsupport_ρChart_subset i h)) fun y hy ↦
        (notMem_tsupport_iff_eventuallyEq.mp hy).fderiv_eq.trans (by simp)).fderiv_eq.trans
        (by simp)
  let Ci (i : Fin A.nCharts) : ℝ := 4 * (‖ρ0 i‖ + 2 * ‖ρ1 i‖ + ‖ρ2 i‖ + 1)
  refine ⟨∑ i : Fin A.nCharts, Ci i, Finset.sum_nonneg
    fun i _ ↦ by dsimp [Ci]; positivity, fun u N₀ N₁ N₂ H₂ hloc ↦ ?_⟩
  change ‖u.1‖ ≤ _; rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  exact (norm_chart_le_of_local_bounds A hα i (ρ0 i) (ρ1 i) (ρ2 i)
    (fun z ↦ mkSupportedHolder_apply hα _ _ _ _ z) (fun z ↦ mkSupportedHolder_apply hα _ _ _ _ z)
    (fun z ↦ mkSupportedHolder_apply hα _ _ _ _ z) u N₀ N₁ N₂ H₂ (hloc i)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := Ci)
      (fun j _ ↦ by dsimp [Ci]; positivity) (Finset.mem_univ i)) (by positivity))
variable [T2Space M]
/-- Continuous linear chart-localization operator multiplying `u ∘ (A.chart i).symm` by a smooth
cutoff `η`. -/
def localizeCLM (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ (A.chart i).target) :
    ManifoldC2Alpha A α →L[ℝ] C2HolderSpace α E ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  (∑ j : Fin A.nCharts,
    let hφ := A.transCutoffGen_props i j hη hη_supp hη_sub (A.ψChart_spec j).1
      (A.ψChart_spec j).2.1 ((A.ψChart_spec j).2.2.1.trans (A.ball₁_subset_target j))
    (compCutoffC2HolderCLM hα (A.isOpen_transOpen i j)
      (A.contDiffOn_transMap i j) hφ.1 hφ.2.1 hφ.2.2).comp (ContinuousLinearMap.proj j)).comp
      (Submodule.subtypeL _)

/-- Evaluation formula for `ManifoldC2Alpha.localizeCLM`. -/
theorem localizeCLM_apply (A : HolomorphicAtlas E M) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hη_supp : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ (A.chart i).target)
    (u : ManifoldC2Alpha A α) (z : E) : localizeCLM A hα i hη hη_supp hη_sub u z = η z * chartEval
      A i u z := by
  have hsum_c2 (s : Finset (Fin A.nCharts)) (g : Fin A.nCharts → C2HolderSpace α E ℝ) :
    (∑ j ∈ s, g j) z = ∑ j ∈ s, g j z := by
    rw [← C2HolderSpace.toBoundedContinuousFunction_apply, ← C2HolderSpace.valueL_apply, map_sum,
      FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [C2HolderSpace.valueL_apply, C2HolderSpace.toBoundedContinuousFunction_apply]
  simp only [localizeCLM, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply]
  rw [hsum_c2]
  simp only [ContinuousLinearMap.proj_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    compCutoffC2HolderCLM_apply]
  exact localize_sum_eq i (fun j _ hz ↦ val_eq_zero_of_notMem_tsupport u j hz)
    (fun j ↦ (A.ψChart_spec j).2.2.2.1) z

end ManifoldC2Alpha
end SharedChartHelpers

/-! ### Part 5: Zero-mean closed subspace `ManifoldC2AlphaZero` -/
section ManifoldC2AlphaZeroSec
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Continuous linear integration functional `u ↦ ∫ x, u x ∂hσ.kahlerVolMeasure` on
`ManifoldC2Alpha A α`. -/
def integralCLM (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E)
    (α : ℝ≥0) : ManifoldC2Alpha A α →L[ℝ] ℝ :=
  let μ := hσ.kahlerVolMeasure; have : IsFiniteMeasure μ := hσ.isFiniteMeasure_kahlerVolMeasure
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, u x ∂μ
      map_add' := fun u v ↦ by
        simp_rw [ManifoldC2Alpha.add_apply]
        exact integral_add ((ManifoldC2Alpha.continuous u).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
          ((ManifoldC2Alpha.continuous v).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c u ↦ by
        simp_rw [ManifoldC2Alpha.smul_apply, RingHom.id_apply, smul_eq_mul, integral_const_mul] }
    (A.nCharts * μ.real Set.univ) fun u ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∫ x, u x ∂μ| ≤ ∫ x, |u x| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _x, ((A.nCharts : ℝ) * ‖u‖) ∂μ := integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _)
            (ae_of_all _ fun x ↦ ManifoldC2Alpha.abs_apply_le u x)
        _ = (A.nCharts * μ.real Set.univ) * ‖u‖ := by rw [integral_const, smul_eq_mul]; ring

/-- Evaluation formula for `integralCLM`. -/
theorem integralCLM_apply (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E) (α : ℝ≥0)
    (u : ManifoldC2Alpha A α) : integralCLM A hσ α u = ∫ x, u x ∂hσ.kahlerVolMeasure := by
  simp only [integralCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- The closed Banach subspace $C^{2,\alpha}_0(M) = \{u \in C^{2,\alpha}(M) : \int_M u \,
d\mu_\sigma = 0\}$. -/
abbrev ManifoldC2AlphaZero (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E) (α : ℝ≥0) :=
  (integralCLM A hσ α).ker

namespace ManifoldC2AlphaZero

instance instCompleteSpace (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E) (α : ℝ≥0) :
    CompleteSpace (ManifoldC2AlphaZero A hσ α) :=
  (integralCLM A hσ α).isClosed_ker.completeSpace_coe

/-- Membership characterization for `ManifoldC2AlphaZero A hσ α`. -/
theorem mem_iff (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E) (α : ℝ≥0)
    (u : ManifoldC2Alpha A α) : u ∈ ManifoldC2AlphaZero A hσ α ↔ ∫ x,
    u x ∂hσ.kahlerVolMeasure = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, integralCLM_apply]

private def constSmooth (c : ℝ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ c, contMDiff_const⟩

/-- Project `u ∈ ManifoldC2Alpha A α` onto `ManifoldC2AlphaZero A hσ α` by subtracting its mean. -/
def subMean [Nonempty M] (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E) {α : ℝ≥0} (hα : α ≤ 1)
    (u : ManifoldC2Alpha A α) : ManifoldC2AlphaZero A hσ α :=
  let μ := hσ.kahlerVolMeasure
  have : IsFiniteMeasure μ := hσ.isFiniteMeasure_kahlerVolMeasure
  let c : ℝ := (∫ x, u x ∂μ) / μ.real Set.univ
  ⟨u - ManifoldC2Alpha.ofSmooth A hα (constSmooth c), by
    rw [mem_iff]
    have hvol_pos : 0 < μ.real Set.univ :=
      ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
    simp_rw [ManifoldC2Alpha.sub_apply, ManifoldC2Alpha.ofSmooth_apply]
    change ∫ x, (u x - c) ∂μ = 0
    rw [integral_sub ((ManifoldC2Alpha.continuous u).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const c), integral_const, smul_eq_mul]
    dsimp [c]
    field_simp [hvol_pos.ne']
    ring⟩

/-- Evaluation formula for `ManifoldC2AlphaZero.subMean`. -/
theorem subMean_apply [Nonempty M] (A : HolomorphicAtlas E M) (hσ : σ.IsKahlerForm E) {α : ℝ≥0}
    (hα : α ≤ 1) (u : ManifoldC2Alpha A α) (x : M) :
    (subMean A hσ hα u : ManifoldC2Alpha A α) x = u x -
      (∫ y, u y ∂hσ.kahlerVolMeasure) / hσ.kahlerVolMeasure.real Set.univ := by
      dsimp only [subMean]; rw [ManifoldC2Alpha.sub_apply, ManifoldC2Alpha.ofSmooth_apply]; rfl

end ManifoldC2AlphaZero
end ManifoldC2AlphaZeroSec

end TauCeti
end
