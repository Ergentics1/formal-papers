module

public import PaperLib.Topology.Semicontinuity.SetValued.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.Normed.Module.FiniteDimension

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Parametric Quasiconvex Optimization Stability

This module develops strict quasiconvexity and parametric stability of global minimizer
correspondences `argminOn K (g · t)` in finite-dimensional real normed spaces (Bank–Guddat–
Klatte–Kummer–Tammer 1983, Theorem 4.3.3; Klatte 1985, Theorem 1):

- **Strict quasiconvexity**: `StrictQuasiconvexOn`, implication `StrictQuasiconvexOn.quasiconvexOn`,
  convexity of minimizer sets for quasiconvex functions (`convex_argminOn_of_quasiconvexOn`), and
  subsingleton minimizer sets for strictly quasiconvex functions
  (`subsingleton_argminOn_of_strictQuasiconvexOn`).
- **Parametric minimizer stability (Bank et al. Theorem 4.3.3)**: for a nonempty closed convex
  feasible set `K` in a finite-dimensional real normed space `E`, parameter set `T` in a
  topological space `F`, and continuous objective `g : E × F → ℝ` that is quasiconvex in `x` on
  `K` for each `t ∈ T`, if `argminOn K (g · t₀)` is nonempty and bounded at `t₀ ∈ T`, then for
  every bounded open set `V ⊇ argminOn K (g · t₀)` there exists a neighborhood in `𝓝[T] t₀` on
  which `argminOn K (g · t)` is nonempty and contained in `V`
  (`exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn`). Consequently, `argminOn K (g · ·)`
  is locally bounded and upper hemicontinuous at `t₀` within `T`
  (`upperHemicontinuousWithinAt_argminOn_of_quasiconvexOn`), and `t₀` lies in the relative
  interior of the effective domain in `T`.
- **Strict quasiconvexity stability (Klatte Theorem 1)**: when `g (·, t)` is strictly quasiconvex
  on `K` for all `t ∈ T`, the effective domain `SetValued.domOn T (fun t ↦ argminOn K (g · t))`
  is open in the subspace topology on `T`, `argminOn K (g · t)` is single-valued on its domain,
  and every selector on the domain is continuous (`isOpen_domOn_argminOn_of_strictQuasiconvexOn`,
  `continuousOn_selector_argminOn_of_strictQuasiconvexOn`).
- **Sharpness witnesses**: positive quadratic family witness `g (x, t) = t * x ^ 2 - 2 * x` and
  unbounded-solution sharpness witness `g (x, t) = max 0 t * x ^ 2 + min 0 t * x` at `t = 0`.

## Main declarations

- `PaperLib.Optimization.StrictQuasiconvexOn`,
  `PaperLib.Optimization.StrictQuasiconvexOn.quasiconvexOn`,
  `PaperLib.Optimization.argminOn`, `PaperLib.Optimization.convex_argminOn_of_quasiconvexOn`,
  `PaperLib.Optimization.subsingleton_argminOn_of_strictQuasiconvexOn`,
  `PaperLib.Optimization.isClosed_graphOn_argminOn`.
- `PaperLib.Optimization.exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn`,
  `PaperLib.Optimization.isLocallyBoundedWithinAt_argminOn_of_quasiconvexOn`,
  `PaperLib.Optimization.upperHemicontinuousWithinAt_argminOn_of_quasiconvexOn`,
  `PaperLib.Optimization.isOpen_domOn_argminOn_of_strictQuasiconvexOn`,
  `PaperLib.Optimization.continuousOn_selector_argminOn_of_strictQuasiconvexOn`.
- `PaperLib.Optimization.exists_nontrivial_parametric_strictQuasiconvex_stability`,
  `PaperLib.Optimization.exists_unbounded_argminOn_not_open_domOn`.
-/

public section

open Filter PaperLib Set Topology

namespace PaperLib.Optimization

/-! ### Global minimizer sets and strict quasiconvexity -/

section StrictQuasiconvex

/-- The set of global minimizers `{x ∈ K | IsMinOn f K x}` of a scalar function `f` on `K`. -/
@[expose] def argminOn {E α : Type*} [Preorder α] (K : Set E) (f : E → α) : Set E :=
  {x ∈ K | IsMinOn f K x}

/-- Definitional equality for `PaperLib.Optimization.argminOn`. -/
theorem argminOn_def {E α : Type*} [Preorder α] (K : Set E) (f : E → α) :
    argminOn K f = {x ∈ K | IsMinOn f K x} := rfl

@[grind =]
theorem mem_argminOn_iff {E α : Type*} [Preorder α] {K : Set E} {f : E → α} {x : E} :
    x ∈ argminOn K f ↔ x ∈ K ∧ ∀ y ∈ K, f x ≤ f y := Iff.rfl

/-- Every minimizer of `f` on `K` lies in `K`. -/
theorem argminOn_subset {E α : Type*} [Preorder α] (K : Set E) (f : E → α) :
    argminOn K f ⊆ K := fun _ hx ↦ hx.1

/-- Strict quasiconvexity of `f : E → β` on `s : Set E`: `s` is `𝕜`-convex and for all distinct
`x, y ∈ s` and strictly positive `a, b` with `a + b = 1`, `f (a • x + b • y) < max (f x) (f y)`. -/
@[expose] def StrictQuasiconvexOn (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] (s : Set E) (f : E → β) : Prop :=
  Convex 𝕜 s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y →
    ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 → f (a • x + b • y) < max (f x) (f y)

/-- Definitional equality for `PaperLib.Optimization.StrictQuasiconvexOn`. -/
theorem strictQuasiconvexOn_def (𝕜 : Type*) {E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] (s : Set E) (f : E → β) :
    StrictQuasiconvexOn 𝕜 s f = (Convex 𝕜 s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y →
      ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 → f (a • x + b • y) < max (f x) (f y)) := rfl

@[grind =]
theorem strictQuasiconvexOn_iff {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] {s : Set E} {f : E → β} :
    StrictQuasiconvexOn 𝕜 s f ↔ Convex 𝕜 s ∧ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y →
      ∀ ⦃a b : 𝕜⦄, 0 < a → 0 < b → a + b = 1 → f (a • x + b • y) < max (f x) (f y) := Iff.rfl

/-- Every strictly quasiconvex function on `s` is quasiconvex on `s`. -/
theorem StrictQuasiconvexOn.quasiconvexOn {E β : Type*} [AddCommMonoid E] [Module ℝ E]
    [LinearOrder β] {s : Set E} {f : E → β} (hf : StrictQuasiconvexOn ℝ s f) :
    QuasiconvexOn ℝ s f := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [← add_smul, hab, one_smul, max_self]
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add, le_max_right]
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · have ha1 : a = 1 := by linarith
        subst ha1
        simp only [one_smul, zero_smul, add_zero, le_max_left]
      · exact (hf.2 hx hy hxy ha' hb' hab).le

/-- Every strictly convex function is strictly quasiconvex. -/
theorem StrictConvexOn.strictQuasiconvexOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} (hf : StrictConvexOn ℝ s f) :
    StrictQuasiconvexOn ℝ s f := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hf.2 hx hy hxy ha hb hab
  have hle : a * f x + b * f y ≤ max (f x) (f y) := by
    calc a * f x + b * f y
        ≤ a * max (f x) (f y) + b * max (f x) (f y) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
      _ = (a + b) * max (f x) (f y) := by ring
      _ = max (f x) (f y) := by rw [hab, one_mul]
  exact lt_of_lt_of_le (by simpa [smul_eq_mul] using hlt) hle

/-- If `f` is quasiconvex on `K`, then `argminOn K f` is convex. -/
theorem convex_argminOn_of_quasiconvexOn {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] [LinearOrder β] {K : Set E} {f : E → β}
    (hf : QuasiconvexOn 𝕜 K f) :
    Convex 𝕜 (argminOn K f) := by
  intro x hx y hy a b ha hb hab
  have hxy : f x = f y := le_antisymm (hx.2 hy.1) (hy.2 hx.1)
  have hmem : a • x + b • y ∈ {z ∈ K | f z ≤ f x} :=
    hf (f x) ⟨hx.1, le_rfl⟩ ⟨hy.1, hxy.ge⟩ ha hb hab
  exact ⟨hmem.1, fun z hz ↦ hmem.2.trans (hx.2 hz)⟩

/-- If `f` is strictly quasiconvex on `K`, then `argminOn K f` has at most one element. -/
theorem subsingleton_argminOn_of_strictQuasiconvexOn {E β : Type*} [AddCommMonoid E] [Module ℝ E]
    [LinearOrder β] {K : Set E} {f : E → β} (hf : StrictQuasiconvexOn ℝ K f) :
    (argminOn K f).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    hf.1 hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hlt : f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < max (f x) (f y) :=
    hf.2 hx.1 hy.1 hxy (by norm_num) (by norm_num) (by norm_num)
  have hxy_eq : f x = f y := le_antisymm (hx.2 hy.1) (hy.2 hx.1)
  rw [hxy_eq, max_self] at hlt
  exact not_lt_of_ge (hy.2 hmid_mem) hlt

end StrictQuasiconvex

/-! ### Closed graphs and parametric quasiconvex stability -/

section ParametricStability

variable {E F : Type*}

/-- If `K` and `T` are closed and `g : E × F → ℝ` is continuous on `K ×ˢ T`, then the parametric
minimizer correspondence `t ↦ argminOn K (fun x ↦ g (x, t))` has closed graph over `T`. -/
theorem isClosed_graphOn_argminOn [TopologicalSpace E] [TopologicalSpace F]
    {K : Set E} {T : Set F} {g : E × F → ℝ}
    (hK : IsClosed K) (hT : IsClosed T) (hg : ContinuousOn g (K ×ˢ T)) :
    IsClosed (SetValued.graphOn T (fun t ↦ argminOn K (fun x ↦ g (x, t)))) := by
  have heq : SetValued.graphOn T (fun t ↦ argminOn K (fun x ↦ g (x, t))) =
      (T ×ˢ K) ∩ ⋂ y ∈ K, (T ×ˢ K) ∩ {p : F × E | g (p.2, p.1) ≤ g (y, p.1)} := by
    ext ⟨t, x⟩
    simp only [SetValued.mem_graphOn_iff, mem_argminOn_iff, Set.mem_inter_iff, Set.mem_prod,
      Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨ht, hx, hmin⟩ ↦ ⟨⟨ht, hx⟩, fun y hy ↦ ⟨⟨ht, hx⟩, hmin y hy⟩⟩,
      fun ⟨⟨ht, hx⟩, h⟩ ↦ ⟨ht, hx, fun y hy ↦ (h y hy).2⟩⟩
  rw [heq]
  have hTK : IsClosed (T ×ˢ K) := hT.prod hK
  have hswap_maps : Set.MapsTo Prod.swap (T ×ˢ K) (K ×ˢ T) := fun _ hp ↦ ⟨hp.2, hp.1⟩
  have hcont_lhs : ContinuousOn (fun p : F × E ↦ g (p.2, p.1)) (T ×ˢ K) :=
    hg.comp continuous_swap.continuousOn hswap_maps
  refine hTK.inter (isClosed_biInter fun y hy ↦ ?_)
  have hcont_rhs : ContinuousOn (fun p : F × E ↦ g (y, p.1)) (T ×ˢ K) :=
    hg.comp (continuous_const.prodMk continuous_fst).continuousOn (fun _ hp ↦ ⟨hy, hp.1⟩)
  have hcl : IsClosed ((T ×ˢ K) ∩ (fun p : F × E ↦ g (p.2, p.1) - g (y, p.1)) ⁻¹' Set.Iic 0) :=
    (hcont_lhs.sub hcont_rhs).preimage_isClosed_of_isClosed hTK isClosed_Iic
  have hset : (T ×ˢ K) ∩ {p : F × E | g (p.2, p.1) ≤ g (y, p.1)} =
      (T ×ˢ K) ∩ (fun p : F × E ↦ g (p.2, p.1) - g (y, p.1)) ⁻¹' Set.Iic 0 := by
    ext p
    simp
  rwa [hset]

/-- Auxiliary lemma: if `x ∈ V` and `z ∉ V` for an open set `V` in a real normed space, then the
closed segment `[x, z]` meets the frontier `frontier V`. -/
private lemma exists_mem_segment_inter_frontier
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV : IsOpen V) {x z : E} (hx : x ∈ V) (hz : z ∉ V) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, (1 - s) • x + s • z ∈ frontier V := by
  let γ : ℝ → E := fun s ↦ (1 - s) • x + s • z
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let S : Set ℝ := {s ∈ Set.Icc (0 : ℝ) 1 | γ s ∉ V}
  have hS_ne : S.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, by simpa [γ] using hz⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf S
  have hs₀_ge : 0 ≤ s₀ := le_csInf hS_ne fun _ hs ↦ hs.1.1
  have hs₀_le : s₀ ≤ 1 := csInf_le hS_bdd ⟨⟨by norm_num, le_rfl⟩, by simpa [γ] using hz⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (hV.isClosed_compl.preimage hγ_cont)
  have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_ge fun h0 ↦ ?_
    have hmem0 : γ 0 ∉ V := by simpa [s₀, ← h0] using hs₀_mem.2
    exact hmem0 (by simpa [γ] using hx)
  refine ⟨s₀, ⟨hs₀_ge, hs₀_le⟩, ?_, ?_⟩
  · rw [mem_closure_iff_seq_limit]
    let u : ℕ → ℝ := fun n ↦ s₀ - s₀ / (n + 2 : ℝ)
    refine ⟨fun n ↦ γ (u n), fun n ↦ ?_, ?_⟩
    · have hu_pos : 0 < u n := by
        dsimp [u]
        have hdiv : s₀ / (n + 2 : ℝ) < s₀ :=
          div_lt_self hs₀_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2)
        linarith
      have hu_lt : u n < s₀ := by
        dsimp [u]
        have hdiv : 0 < s₀ / (n + 2 : ℝ) := div_pos hs₀_pos (by positivity)
        linarith
      by_contra hnotV
      have hu_mem : u n ∈ S := ⟨⟨hu_pos.le, hu_lt.le.trans hs₀_le⟩, hnotV⟩
      exact not_lt_of_ge (csInf_le hS_bdd hu_mem) hu_lt
    · have hu_lim : Tendsto u atTop (𝓝 s₀) := by
        have hdiv : Tendsto (fun n : ℕ ↦ s₀ / (n + 2 : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [u] using tendsto_const_nhds.sub hdiv
      exact (hγ_cont.tendsto s₀).comp hu_lim
  · rw [hV.interior_eq]
    exact hs₀_mem.2

/-- **Parametric quasiconvex stability (Bank et al., Theorem 4.3.3)**: let `K` be a nonempty closed
convex subset of a finite-dimensional real normed space `E`, `T` a subset of a topological space
`F`, and `g : E × F → ℝ` continuous on `K ×ˢ T` with `g (·, t)` quasiconvex on `K` for all
`t ∈ T`. If `argminOn K (g · t₀)` is nonempty and bounded at `t₀ ∈ T`, then for every bounded open
set `V` containing `argminOn K (g · t₀)`, there exists a neighborhood in `𝓝[T] t₀` on which
`argminOn K (g · t)` is nonempty and contained in `V`. -/
theorem exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F]
    {K : Set E} {T : Set F} {g : E × F → ℝ} {t₀ : F}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_cont : ContinuousOn g (K ×ˢ T))
    (hg_qcx : ∀ t ∈ T, QuasiconvexOn ℝ K (fun x ↦ g (x, t)))
    (ht₀ : t₀ ∈ T)
    (hne : (argminOn K (fun x ↦ g (x, t₀))).Nonempty)
    {V : Set E} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hV_sub : argminOn K (fun x ↦ g (x, t₀)) ⊆ V) :
    ∀ᶠ t in 𝓝[T] t₀, (argminOn K (fun x ↦ g (x, t))).Nonempty ∧
      argminOn K (fun x ↦ g (x, t)) ⊆ V := by
  obtain ⟨x₀, hx₀_K, hx₀_min⟩ := hne
  have hx₀_V : x₀ ∈ V := hV_sub ⟨hx₀_K, hx₀_min⟩
  have hclVK_compact : IsCompact (closure V ∩ K) :=
    hV_bdd.isCompact_closure.inter_right hK_closed
  let B : Set E := frontier V ∩ K
  have hB_compact : IsCompact B :=
    hV_bdd.isCompact_closure.of_isClosed_subset (isClosed_frontier.inter hK_closed)
      (fun _ hy ↦ hy.1.1)
  by_cases hB_empty : B = ∅
  · -- When `frontier V ∩ K = ∅`, convexity of `K` and `x₀ ∈ V ∩ K` force `K ⊆ V`.
    have hK_sub_V : K ⊆ V := by
      intro z hzK
      by_contra hzV
      obtain ⟨s, hs, hfr⟩ := exists_mem_segment_inter_frontier hV_open hx₀_V hzV
      have hsegK : (1 - s) • x₀ + s • z ∈ K :=
        hK_conv hx₀_K hzK (sub_nonneg.mpr hs.2) hs.1 (by ring)
      have : (1 - s) • x₀ + s • z ∈ B := ⟨hfr, hsegK⟩
      rw [hB_empty] at this
      exact this
    have hK_compact : IsCompact K := by
      have : closure V ∩ K = K := Set.inter_eq_right.mpr (hK_sub_V.trans subset_closure)
      rwa [← this]
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hg_t_cont : ContinuousOn (fun x ↦ g (x, t)) K :=
      hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨hx, ht⟩)
    obtain ⟨xt, hxtK, hxt_min⟩ := hK_compact.exists_isMinOn ⟨x₀, hx₀_K⟩ hg_t_cont
    exact ⟨⟨xt, hxtK, hxt_min⟩, fun x hx ↦ hK_sub_V hx.1⟩
  · -- `B = frontier V ∩ K` is nonempty and compact, disjoint from `argminOn K (g · t₀)`.
    have hB_ne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB_empty
    have hg₀_cont : ContinuousOn (fun x ↦ g (x, t₀)) B :=
      hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨hx.2, ht₀⟩)
    obtain ⟨y₀, hy₀B, hy₀_min⟩ := hB_compact.exists_isMinOn hB_ne hg₀_cont
    have hy₀_gt : g (x₀, t₀) < g (y₀, t₀) := by
      refine lt_of_le_of_ne (hx₀_min hy₀B.2) fun heq ↦ ?_
      have hy₀_opt : y₀ ∈ argminOn K (fun x ↦ g (x, t₀)) := by
        refine ⟨hy₀B.2, fun z hz ↦ ?_⟩
        change g (y₀, t₀) ≤ g (z, t₀)
        rw [← heq]
        exact hx₀_min hz
      have hy₀_in_V : y₀ ∈ V := hV_sub hy₀_opt
      exact hy₀B.1.2 (by rwa [hV_open.interior_eq])
    let δ : ℝ := (g (y₀, t₀) - g (x₀, t₀)) / 3
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    -- Continuity at `(x₀, t₀)` within `K ×ˢ T`.
    have hcont_x₀ : ContinuousWithinAt (fun t ↦ g (x₀, t)) T t₀ :=
      (hg_cont (x₀, t₀) ⟨hx₀_K, ht₀⟩).comp
        (continuous_const.prodMk continuous_id).continuousWithinAt
        (fun t ht ↦ ⟨hx₀_K, ht⟩)
    have hev_x₀ : ∀ᶠ t in 𝓝[T] t₀, g (x₀, t) < g (x₀, t₀) + δ :=
      hcont_x₀.eventually (Iio_mem_nhds (by linarith))
    -- Uniform lower bound on `B` near `t₀` via tube lemma on compact `B`.
    have htube : ∀ y : B, ∃ W_y : Set E, ∃ U_y : Set F,
        IsOpen W_y ∧ IsOpen U_y ∧ y.1 ∈ W_y ∧ t₀ ∈ U_y ∧
        ∀ x ∈ W_y ∩ K, ∀ t ∈ U_y ∩ T, g (y₀, t₀) - δ < g (x, t) := by
      intro y
      have hgy : g (y₀, t₀) - δ < g (y.1, t₀) := by
        have hy_le : g (y₀, t₀) ≤ g (y.1, t₀) := hy₀_min y.2
        linarith
      have hev_y := (hg_cont (y.1, t₀) ⟨y.2.2, ht₀⟩).eventually (Ioi_mem_nhds hgy)
      obtain ⟨P, hP_nhds, hP_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev_y
      obtain ⟨W_y, hW_nhds, U_y, hU_nhds, hWU_sub⟩ := mem_nhds_prod_iff.mp hP_nhds
      obtain ⟨W_y', hW'_sub, hW'_open, hyW'⟩ := mem_nhds_iff.mp hW_nhds
      obtain ⟨U_y', hU'_sub, hU'_open, ht₀U'⟩ := mem_nhds_iff.mp hU_nhds
      refine ⟨W_y', U_y', hW'_open, hU'_open, hyW', ht₀U', fun x hx t ht ↦ ?_⟩
      exact hP_sub ⟨hWU_sub ⟨hW'_sub hx.1, hU'_sub ht.1⟩, ⟨hx.2, ht.2⟩⟩
    choose W U hW_open hU_open hyW ht₀U hWU_gt using htube
    obtain ⟨s, hs_cov⟩ := hB_compact.elim_finite_subcover W hW_open
      (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩)
    let U_all : Set F := ⋂ y ∈ s, U y
    have hU_all_open : IsOpen U_all :=
      isOpen_biInter_finset fun y _ ↦ hU_open y
    have ht₀_U_all : t₀ ∈ U_all := by
      simp only [U_all, Set.mem_iInter]
      exact fun y _ ↦ ht₀U y
    have hev_B : ∀ᶠ t in 𝓝[T] t₀, ∀ y ∈ B, g (y₀, t₀) - δ < g (y, t) := by
      have hmem : U_all ∩ T ∈ 𝓝[T] t₀ :=
        Filter.inter_mem (nhdsWithin_le_nhds (hU_all_open.mem_nhds ht₀_U_all)) self_mem_nhdsWithin
      filter_upwards [hmem] with t ⟨htU, htT⟩ y hyB
      obtain ⟨y', hy's, hy'W⟩ := Set.mem_iUnion₂.mp (hs_cov hyB)
      exact hWU_gt y' y ⟨hy'W, hyB.2⟩ t ⟨(Set.mem_iInter₂.mp htU y' hy's), htT⟩
    filter_upwards [self_mem_nhdsWithin, hev_x₀, hev_B] with t htT hx₀_t hB_t
    have hg_t_cont : ContinuousOn (fun x ↦ g (x, t)) (closure V ∩ K) :=
      hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx ↦ ⟨hx.2, htT⟩)
    obtain ⟨xt, hxt_clVK, hxt_min⟩ :=
      hclVK_compact.exists_isMinOn ⟨x₀, subset_closure hx₀_V, hx₀_K⟩ hg_t_cont
    have hxt_lt : g (xt, t) < g (y₀, t₀) - δ := by
      have hle : g (xt, t) ≤ g (x₀, t) := hxt_min ⟨subset_closure hx₀_V, hx₀_K⟩
      dsimp [δ] at hx₀_t ⊢
      linarith
    have hxt_V : xt ∈ V := by
      by_contra hnotV
      have hxt_B : xt ∈ B := ⟨⟨hxt_clVK.1, by rwa [hV_open.interior_eq]⟩, hxt_clVK.2⟩
      exact not_lt_of_ge (hB_t xt hxt_B).le hxt_lt
    -- Any `z ∈ K \ V` strictly exceeds `g (xt, t)` by quasiconvexity.
    have hxt_strict_outside : ∀ z ∈ K, z ∉ V → g (xt, t) < g (z, t) := by
      intro z hzK hzV
      by_contra hle
      push Not at hle
      obtain ⟨r, hr, hfr⟩ := exists_mem_segment_inter_frontier hV_open hxt_V hzV
      have hseg_K : (1 - r) • xt + r • z ∈ K :=
        hK_conv hxt_clVK.2 hzK (sub_nonneg.mpr hr.2) hr.1 (by ring)
      have hseg_B : (1 - r) • xt + r • z ∈ B := ⟨hfr, hseg_K⟩
      have hqcx := (quasiconvexOn_iff_le_max.mp (hg_qcx t htT)).2
        hxt_clVK.2 hzK (sub_nonneg.mpr hr.2) hr.1 (by ring)
      have hmax : max (g (xt, t)) (g (z, t)) = g (xt, t) := max_eq_left hle
      have hseg_le : g ((1 - r) • xt + r • z, t) ≤ g (xt, t) := hmax ▸ hqcx
      have hseg_gt : g (y₀, t₀) - δ < g ((1 - r) • xt + r • z, t) := hB_t _ hseg_B
      linarith
    have hxt_global : xt ∈ argminOn K (fun x ↦ g (x, t)) := by
      refine ⟨hxt_clVK.2, fun z hzK ↦ ?_⟩
      by_cases hzV : z ∈ V
      · exact hxt_min ⟨subset_closure hzV, hzK⟩
      · exact (hxt_strict_outside z hzK hzV).le
    refine ⟨⟨xt, hxt_global⟩, fun z hz ↦ ?_⟩
    by_contra hzV
    exact not_lt_of_ge (hz.2 hxt_clVK.2) (hxt_strict_outside z hz.1 hzV)

/-- Local boundedness of parametric quasiconvex minimizers at points with nonempty bounded
solution sets. -/
theorem isLocallyBoundedWithinAt_argminOn_of_quasiconvexOn
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F]
    {K : Set E} {T : Set F} {g : E × F → ℝ} {t₀ : F}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_cont : ContinuousOn g (K ×ˢ T))
    (hg_qcx : ∀ t ∈ T, QuasiconvexOn ℝ K (fun x ↦ g (x, t)))
    (ht₀ : t₀ ∈ T)
    (hne : (argminOn K (fun x ↦ g (x, t₀))).Nonempty)
    (hbdd : Bornology.IsBounded (argminOn K (fun x ↦ g (x, t₀)))) :
    SetValued.IsLocallyBoundedWithinAt (fun t ↦ argminOn K (fun x ↦ g (x, t))) T t₀ := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : E)
  let V : Set E := Metric.ball (0 : E) (R + 1)
  have hV_sub : argminOn K (fun x ↦ g (x, t₀)) ⊆ V :=
    hR.trans (Metric.ball_subset_ball (by linarith))
  have hev := exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn hK_closed hK_conv hg_cont
    hg_qcx ht₀ hne Metric.isOpen_ball Metric.isBounded_ball hV_sub
  obtain ⟨U, hU_open, ht₀U, hU_sub⟩ := mem_nhdsWithin.mp hev
  refine SetValued.isLocallyBoundedWithinAt_iff.mpr ⟨U, hU_open, ht₀U,
    (Metric.isBounded_ball (x := (0 : E)) (r := R + 1)).subset fun x hx ↦ ?_⟩
  obtain ⟨t, htUT, hxt⟩ := SetValued.mem_imageOn_iff.mp hx
  exact (hU_sub htUT).2 hxt

/-- **Bank–Guddat–Klatte–Kummer–Tammer (1983, Theorem 4.3.3)**: under joint continuity and
quasiconvexity on a closed convex set `K` in finite dimensions, the parametric minimizer
correspondence `t ↦ argminOn K (g · t)` is upper hemicontinuous within `T` at every `t₀ ∈ T`
where `argminOn K (g · t₀)` is nonempty and bounded. -/
theorem upperHemicontinuousWithinAt_argminOn_of_quasiconvexOn
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F]
    {K : Set E} {T : Set F} {g : E × F → ℝ} {t₀ : F}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_cont : ContinuousOn g (K ×ˢ T))
    (hg_qcx : ∀ t ∈ T, QuasiconvexOn ℝ K (fun x ↦ g (x, t)))
    (ht₀ : t₀ ∈ T)
    (hne : (argminOn K (fun x ↦ g (x, t₀))).Nonempty)
    (hbdd : Bornology.IsBounded (argminOn K (fun x ↦ g (x, t₀)))) :
    UpperHemicontinuousWithinAt (fun t ↦ argminOn K (fun x ↦ g (x, t))) T t₀ := by
  rw [upperHemicontinuousWithinAt_iff_forall_isOpen]
  intro W hW_open hW_sub
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : E)
  let V : Set E := W ∩ Metric.ball (0 : E) (R + 1)
  have hV_open : IsOpen V := hW_open.inter Metric.isOpen_ball
  have hV_bdd : Bornology.IsBounded V := Metric.isBounded_ball.subset Set.inter_subset_right
  have hV_sub : argminOn K (fun x ↦ g (x, t₀)) ⊆ V :=
    Set.subset_inter hW_sub (hR.trans (Metric.ball_subset_ball (by linarith)))
  exact (exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn hK_closed hK_conv hg_cont hg_qcx
    ht₀ hne hV_open hV_bdd hV_sub).mono fun _ h ↦ h.2.trans Set.inter_subset_left

/-- **Klatte (1985, Theorem 1), open domain**: if `g (·, t)` is strictly quasiconvex on `K` for
every `t ∈ T`, then the effective domain `SetValued.domOn T (fun t ↦ argminOn K (g · t))` is open
in the subspace topology on `T`. -/
theorem isOpen_domOn_argminOn_of_strictQuasiconvexOn
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F]
    {K : Set E} {T : Set F} {g : E × F → ℝ}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_cont : ContinuousOn g (K ×ˢ T))
    (hg_sqcx : ∀ t ∈ T, StrictQuasiconvexOn ℝ K (fun x ↦ g (x, t))) :
    ∃ U : Set F, IsOpen U ∧
      SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t))) = U ∩ T := by
  let D : Set F := SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t)))
  have hopen_pt : ∀ t₀ ∈ D, ∃ U : Set F, IsOpen U ∧ t₀ ∈ U ∧ U ∩ T ⊆ D := by
    intro t₀ ht₀D
    obtain ⟨ht₀T, hne⟩ := SetValued.mem_domOn_iff.mp ht₀D
    have hsub : (argminOn K (fun x ↦ g (x, t₀))).Subsingleton :=
      subsingleton_argminOn_of_strictQuasiconvexOn (hg_sqcx t₀ ht₀T)
    obtain ⟨x₀, hx₀⟩ := hne
    have hV_sub : argminOn K (fun x ↦ g (x, t₀)) ⊆ Metric.ball x₀ 1 := by
      intro x hx
      rw [hsub hx hx₀]
      exact Metric.mem_ball_self zero_lt_one
    have hev := exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn hK_closed hK_conv hg_cont
      (fun t ht ↦ (hg_sqcx t ht).quasiconvexOn) ht₀T ⟨x₀, hx₀⟩
      Metric.isOpen_ball Metric.isBounded_ball hV_sub
    obtain ⟨U, hU_open, ht₀U, hU_sub⟩ := mem_nhdsWithin.mp hev
    exact ⟨U, hU_open, ht₀U, fun t ht ↦ SetValued.mem_domOn_iff.mpr ⟨ht.2, (hU_sub ht).1⟩⟩
  choose U hU_open htU hU_sub using hopen_pt
  refine ⟨⋃ t : D, U t.1 t.2, isOpen_iUnion fun t ↦ hU_open t.1 t.2, ?_⟩
  ext t
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Subtype.exists]
  constructor
  · intro htD
    exact ⟨⟨t, htD, htU t htD⟩, (SetValued.mem_domOn_iff.mp htD).1⟩
  · rintro ⟨⟨t₀, ht₀D, htU₀⟩, htT⟩
    exact hU_sub t₀ ht₀D ⟨htU₀, htT⟩

/-- **Klatte (1985, Theorem 1), continuity of the unique minimizer**: under strict quasiconvexity,
any selector `θ : F → E` satisfying `θ t ∈ argminOn K (g · t)` on the effective domain is
continuous on that domain. -/
theorem continuousOn_selector_argminOn_of_strictQuasiconvexOn
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace F]
    {K : Set E} {T : Set F} {g : E × F → ℝ} {θ : F → E}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hg_cont : ContinuousOn g (K ×ˢ T))
    (hg_sqcx : ∀ t ∈ T, StrictQuasiconvexOn ℝ K (fun x ↦ g (x, t)))
    (hθ : ∀ t ∈ SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t))),
      θ t ∈ argminOn K (fun x ↦ g (x, t))) :
    ContinuousOn θ (SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t)))) := by
  intro t₀ ht₀D
  obtain ⟨ht₀T, ht₀ne⟩ := SetValued.mem_domOn_iff.mp ht₀D
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hsub : (argminOn K (fun x ↦ g (x, t₀))).Subsingleton :=
    subsingleton_argminOn_of_strictQuasiconvexOn (hg_sqcx t₀ ht₀T)
  have hV_sub : argminOn K (fun x ↦ g (x, t₀)) ⊆ Metric.ball (θ t₀) ε := by
    intro x hx
    rw [hsub hx (hθ t₀ ht₀D)]
    exact Metric.mem_ball_self hε
  have hev := exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn hK_closed hK_conv hg_cont
    (fun t ht ↦ (hg_sqcx t ht).quasiconvexOn) ht₀T ht₀ne
    Metric.isOpen_ball Metric.isBounded_ball hV_sub
  have hev' : ∀ᶠ t in 𝓝[SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t)))] t₀,
      θ t ∈ Metric.ball (θ t₀) ε := by
    have hmono : 𝓝[SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t)))] t₀ ≤ 𝓝[T] t₀ :=
      nhdsWithin_mono t₀ (SetValued.domOn_subset T _)
    filter_upwards [hev.filter_mono hmono, self_mem_nhdsWithin] with t ht htD
    exact ht.2 (hθ t htD)
  exact hev'.mono fun t ht ↦ Metric.mem_ball.mp ht

end ParametricStability

/-! ### Nontrivial separation and sharpness witnesses -/

section Witnesses

/-- Positive witness: `g (x, t) = t * x ^ 2 - 2 * x` on `K = ℝ`, `T = (0, ∞)` is strictly
quasiconvex for every `t > 0` with continuous unique minimizer `θ t = t⁻¹`. -/
theorem exists_nontrivial_parametric_strictQuasiconvex_stability :
    ∃ (K T : Set ℝ) (g : ℝ × ℝ → ℝ) (θ : ℝ → ℝ),
      IsClosed K ∧ Convex ℝ K ∧ ContinuousOn g (K ×ˢ T) ∧
      (∀ t ∈ T, StrictQuasiconvexOn ℝ K (fun x ↦ g (x, t))) ∧
      SetValued.domOn T (fun t ↦ argminOn K (fun x ↦ g (x, t))) = T ∧
      (∀ t ∈ T, argminOn K (fun x ↦ g (x, t)) = {θ t}) ∧
      ContinuousOn θ T := by
  refine ⟨Set.univ, Set.Ioi 0, fun p ↦ p.2 * p.1 ^ 2 - 2 * p.1, fun t ↦ t⁻¹,
    isClosed_univ, convex_univ, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_snd.mul (continuous_fst.pow 2)).sub
      (continuous_const.mul continuous_fst)).continuousOn
  · intro t ht
    have ht_pos : 0 < t := ht
    have hsc : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ t * x ^ 2 - 2 * x) := by
      refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hdiff : a * (t * x ^ 2 - 2 * x) + b * (t * y ^ 2 - 2 * y) -
          (t * (a * x + b * y) ^ 2 - 2 * (a * x + b * y)) =
          t * (a * b * (x - y) ^ 2) := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        ring
      have hpos : 0 < t * (a * b * (x - y) ^ 2) :=
        mul_pos ht_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)))
      linarith
    exact StrictConvexOn.strictQuasiconvexOn hsc
  · ext t
    simp only [SetValued.mem_domOn_iff, Set.mem_Ioi, and_iff_left_iff_imp]
    intro ht
    refine ⟨t⁻¹, Set.mem_univ _, fun y _ ↦ ?_⟩
    change t * (t⁻¹) ^ 2 - 2 * t⁻¹ ≤ t * y ^ 2 - 2 * y
    have hdiff : t * y ^ 2 - 2 * y - (t * (t⁻¹) ^ 2 - 2 * t⁻¹) = t * (y - t⁻¹) ^ 2 := by
      field_simp [ht.ne']
      ring
    nlinarith [sq_nonneg (y - t⁻¹)]
  · intro t ht
    have ht_pos : 0 < t := ht
    ext x
    simp only [mem_argminOn_iff, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · intro hmin
      have hle : t * x ^ 2 - 2 * x ≤ t * (t⁻¹) ^ 2 - 2 * t⁻¹ := hmin t⁻¹ trivial
      have hdiff : t * x ^ 2 - 2 * x - (t * (t⁻¹) ^ 2 - 2 * t⁻¹) = t * (x - t⁻¹) ^ 2 := by
        field_simp [ht_pos.ne']
        ring
      have hsq0 : (x - t⁻¹) ^ 2 ≤ 0 := by nlinarith
      have hx0 : x - t⁻¹ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      linarith
    · rintro rfl y _
      have hdiff : t * y ^ 2 - 2 * y - (t * (t⁻¹) ^ 2 - 2 * t⁻¹) = t * (y - t⁻¹) ^ 2 := by
        field_simp [ht_pos.ne']
        ring
      nlinarith [sq_nonneg (y - t⁻¹)]
  · exact continuousOn_inv₀.mono fun t ht ↦ ne_of_gt ht

/-- Sharpness witness: for `g (x, t) = max 0 t * x ^ 2 + min 0 t * x` on `K = ℝ`, `T = ℝ`, `g` is
continuous and convex (hence quasiconvex) in `x` for every `t ∈ ℝ`, while `argminOn K (g · 0) = ℝ`
is nonempty and unbounded and `domOn ℝ = [0, ∞)` is not open at `0`. Thus boundedness of `argminOn`
at `t₀` is essential in `exists_nhdsWithin_nonempty_and_subset_of_quasiconvexOn`. -/
theorem exists_unbounded_argminOn_not_open_domOn :
    ∃ g : ℝ × ℝ → ℝ,
      Continuous g ∧
      (∀ t : ℝ, QuasiconvexOn ℝ Set.univ (fun x ↦ g (x, t))) ∧
      ¬ Bornology.IsBounded (argminOn Set.univ (fun x ↦ g (x, 0))) ∧
      SetValued.domOn Set.univ (fun t ↦ argminOn Set.univ (fun x ↦ g (x, t))) = Set.Ici 0 := by
  refine ⟨fun p ↦ max 0 p.2 * p.1 ^ 2 + min 0 p.2 * p.1,
    ((continuous_const.max continuous_snd).mul (continuous_fst.pow 2)).add
      ((continuous_const.min continuous_snd).mul continuous_fst), ?_, ?_, ?_⟩
  · intro t
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ max 0 t * x ^ 2 + min 0 t * x) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hdiff :
          a * (max 0 t * x ^ 2 + min 0 t * x) + b * (max 0 t * y ^ 2 + min 0 t * y) -
            (max 0 t * (a * x + b * y) ^ 2 + min 0 t * (a * x + b * y)) =
          max 0 t * (a * b * (x - y) ^ 2) := by
        have hb' : b = 1 - a := by linarith
        subst hb'
        ring
      have hnn : 0 ≤ max 0 t * (a * b * (x - y) ^ 2) :=
        mul_nonneg (le_max_left 0 t) (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      linarith
    exact hconv.quasiconvexOn
  · intro hbdd
    have huniv :
        argminOn Set.univ (fun x : ℝ ↦ max 0 (0 : ℝ) * x ^ 2 + min 0 (0 : ℝ) * x) = Set.univ := by
      ext x; simp [mem_argminOn_iff]
    rw [huniv] at hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℝ)
    have hmem := hR (Set.mem_univ (|R| + 1))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hmem
    linarith [le_abs_self R]
  · ext t
    simp only [SetValued.mem_domOn_iff, Set.mem_univ, true_and, Set.mem_Ici]
    constructor
    · rintro ⟨x, _, hmin⟩
      by_contra hneg
      push Not at hneg
      have hle : max 0 t * x ^ 2 + min 0 t * x ≤
          max 0 t * (x + 1) ^ 2 + min 0 t * (x + 1) := hmin (Set.mem_univ (x + 1))
      rw [max_eq_left hneg.le, min_eq_right hneg.le] at hle
      linarith
    · intro ht
      refine ⟨0, Set.mem_univ _, fun y _ ↦ ?_⟩
      change max 0 t * 0 ^ 2 + min 0 t * 0 ≤ max 0 t * y ^ 2 + min 0 t * y
      rw [max_eq_right ht, min_eq_left ht]
      nlinarith [sq_nonneg y]

end Witnesses

end PaperLib.Optimization
