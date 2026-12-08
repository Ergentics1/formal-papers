/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.BrezisChainRule
public import PaperLib.Analysis.Variational.MoreauDecomposition

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Max-Affine Envelopes, Shape-Constrained Subdifferentials, and Moreau Smoothing

Finite pointwise-maximum and max-affine envelopes on real inner product spaces, Rockafellar's
active-index subdifferential formula, subdifferential characterizations of shape constraints
(monotonicity, box slope bounds, and dual-norm `ℓ_p`/`ℓ_q` Lipschitz continuity) on open convex
domains, and the Beck–Teboulle Moreau smoothing sandwich with epigraph QP equivalence.

## Main declarations

- `TauCeti.finsetSupFun`, `TauCeti.activeMaxSet`: finite pointwise-maximum envelopes and active
  index sets, with convexity, continuity, and Lipschitz preservation.
- `TauCeti.maxAffineFun`, `TauCeti.activeMaxAffineSet`: max-affine envelopes on real inner product
  spaces, convex interpolation recovery (`TauCeti.maxAffineFun_eq_of_forall_add_inner_le`), and
  Rockafellar's active-index subdifferential formula
  (`TauCeti.subdifferential_ite_maxAffineFun_eq_convexHull`,
  `TauCeti.subdifferential_coe_maxAffineFun_eq_convexHull`).
- `TauCeti.lipschitzOn_iff_forall_mem_subdifferential_norm_le`,
  `TauCeti.monotoneOn_coords_iff_forall_mem_subdifferential_ite`,
  `TauCeti.boxBoundsOn_iff_forall_mem_subdifferential_ite`,
  `TauCeti.piLp_lipschitzOn_iff_forall_mem_subdifferential_ite`: subdifferential characterizations
  of Lipschitz, monotonicity (S1), box slope (S2), and dual-norm `ℓ_p`/`ℓ_q` Lipschitz (S3) shape
  constraints on open convex domains and globally.
- `TauCeti.toReal_sub_moreauEnvelope_le_mul_infDist_sq`, `TauCeti.isLeast_moreauEnvelope_inv_coe`,
  `TauCeti.isLeast_epigraph_moreauEnvelope_inv_coe`,
  `TauCeti.isLeast_epigraph_moreauEnvelope_inv_maxAffineFun`,
  `TauCeti.sub_moreauEnvelope_inv_maxAffineFun_sandwich`: Beck–Teboulle Moreau smoothing sandwich
  and epigraph QP equivalence.
- `TauCeti.exists_maxAffineFun_shape_witness_fin2`,
  `TauCeti.exists_shape_constraint_failure_fin2`: domain-authentic positive and negative witnesses
  on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace TauCeti

/-! ### Finite pointwise-maximum envelopes and active index sets -/

section FinsetSupFun

variable {ι α β : Type*}

/-- Pointwise finite maximum `x ↦ sup'_{j ∈ s} f j x` over a nonempty finite set `s : Finset ι`. -/
def finsetSupFun [SemilatticeSup β] (s : Finset ι) (hne : s.Nonempty) (f : ι → α → β) (x : α) : β :=
  s.sup' hne fun j ↦ f j x

theorem finsetSupFun_def [SemilatticeSup β] (s : Finset ι) (hne : s.Nonempty) (f : ι → α → β)
    (x : α) : finsetSupFun s hne f x = s.sup' hne fun j ↦ f j x := by rfl

@[simp, grind =]
theorem finsetSupFun_singleton [SemilatticeSup β] (j : ι) (f : ι → α → β) (x : α) :
    finsetSupFun {j} (Finset.singleton_nonempty j) f x = f j x := by
  rw [finsetSupFun_def]; exact Finset.sup'_singleton (f := fun k ↦ f k x)

theorem le_finsetSupFun [SemilatticeSup β] {s : Finset ι} (hne : s.Nonempty) (f : ι → α → β)
    {j : ι} (hj : j ∈ s) (x : α) : f j x ≤ finsetSupFun s hne f x := by
  rw [finsetSupFun_def]; exact Finset.le_sup' (fun k ↦ f k x) hj

@[simp, grind =]
theorem finsetSupFun_le_iff [SemilatticeSup β] {s : Finset ι} (hne : s.Nonempty) (f : ι → α → β)
    {x : α} {b : β} : finsetSupFun s hne f x ≤ b ↔ ∀ j ∈ s, f j x ≤ b := by
  rw [finsetSupFun_def]; exact Finset.sup'_le_iff hne (fun k ↦ f k x)

theorem exists_mem_finsetSupFun_eq [LinearOrder β] {s : Finset ι} (hne : s.Nonempty)
    (f : ι → α → β) (x : α) : ∃ j ∈ s, f j x = finsetSupFun s hne f x :=
  let ⟨j, hj, h⟩ := Finset.exists_mem_eq_sup' hne fun k ↦ f k x; ⟨j, hj, h.symm⟩

/-- Active index set `{j ∈ s | f j x = finsetSupFun s hne f x}` attaining the finite maximum. -/
def activeMaxSet [SemilatticeSup β] (s : Finset ι) (hne : s.Nonempty) (f : ι → α → β) (x : α) :
    Finset ι := by classical exact s.filter fun j ↦ f j x = finsetSupFun s hne f x

theorem activeMaxSet_def [SemilatticeSup β] (s : Finset ι) (hne : s.Nonempty) (f : ι → α → β)
    (x : α) : activeMaxSet s hne f x =
      @Finset.filter ι (fun j ↦ f j x = finsetSupFun s hne f x) (Classical.decPred _) s := by rfl

@[simp, grind =]
theorem mem_activeMaxSet_iff [SemilatticeSup β] {s : Finset ι} (hne : s.Nonempty) (f : ι → α → β)
    {x : α} {j : ι} : j ∈ activeMaxSet s hne f x ↔ j ∈ s ∧ f j x = finsetSupFun s hne f x := by
  classical simp [activeMaxSet]

theorem activeMaxSet_subset [SemilatticeSup β] {s : Finset ι} (hne : s.Nonempty) (f : ι → α → β)
    (x : α) : activeMaxSet s hne f x ⊆ s := fun _ hj ↦ ((mem_activeMaxSet_iff hne f).1 hj).1

theorem nonempty_activeMaxSet [LinearOrder β] {s : Finset ι} (hne : s.Nonempty) (f : ι → α → β)
    (x : α) : (activeMaxSet s hne f x).Nonempty :=
  let ⟨j, hj, h⟩ := exists_mem_finsetSupFun_eq hne f x; ⟨j, (mem_activeMaxSet_iff hne f).2 ⟨hj, h⟩⟩

theorem lt_finsetSupFun_of_notMem_activeMaxSet [LinearOrder β] {s : Finset ι} (hne : s.Nonempty)
    {f : ι → α → β} {x : α} {j : ι} (hjs : j ∈ s) (hj : j ∉ activeMaxSet s hne f x) :
    f j x < finsetSupFun s hne f x :=
  lt_of_le_of_ne (le_finsetSupFun hne f hjs x) fun heq ↦
    hj ((mem_activeMaxSet_iff hne f).2 ⟨hjs, heq⟩)

/-- A finite pointwise maximum of functions convex on `Ω` is convex on `Ω`. -/
theorem convexOn_finsetSupFun {E : Type*} [AddCommMonoid E] [Module ℝ E] {Ω : Set E}
    {s : Finset ι} (hne : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ j ∈ s, ConvexOn ℝ Ω (f j)) :
    ConvexOn ℝ Ω (finsetSupFun s hne f) := by
  have ⟨j₀, hj₀⟩ := hne
  refine ⟨(hf j₀ hj₀).1, fun x hx y hy a b ha hb hab ↦ (finsetSupFun_le_iff hne f).2 fun j hj ↦ ?_⟩
  have h1 := (hf j hj).2 hx hy ha hb hab; simp only [smul_eq_mul] at h1 ⊢
  nlinarith [le_finsetSupFun hne f hj x, le_finsetSupFun hne f hj y]

/-- A finite pointwise maximum of functions continuous on `Ω` is continuous on `Ω`. -/
theorem continuousOn_finsetSupFun {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {s : Finset ι} (hne : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ j ∈ s, ContinuousOn (f j) Ω) :
    ContinuousOn (finsetSupFun s hne f) Ω := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton j =>
    convert hf j (Finset.mem_singleton_self j); exact funext (finsetSupFun_singleton j f)
  | cons j t hjt ht ih =>
    rw [show finsetSupFun (t.cons j hjt) (Finset.cons_nonempty hjt) f =
        fun x ↦ f j x ⊔ finsetSupFun t ht f x from
      funext fun x ↦ by rw [finsetSupFun_def, finsetSupFun_def, Finset.sup'_cons]]
    exact (hf j (Finset.mem_cons_self j t)).sup (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

theorem continuous_finsetSupFun {X : Type*} [TopologicalSpace X] {s : Finset ι} (hne : s.Nonempty)
    {f : ι → X → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) : Continuous (finsetSupFun s hne f) := by
  rw [← continuousOn_univ]; exact continuousOn_finsetSupFun hne fun j hj ↦ (hf j hj).continuousOn

/-- A finite pointwise maximum of `K`-Lipschitz real-valued functions is `K`-Lipschitz. -/
theorem lipschitzWith_finsetSupFun {X : Type*} [PseudoMetricSpace X] {s : Finset ι}
    (hne : s.Nonempty) {f : ι → X → ℝ} {K : ℝ≥0} (hf : ∀ j ∈ s, LipschitzWith K (f j)) :
    LipschitzWith K (finsetSupFun s hne f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_; rw [Real.dist_eq, abs_sub_le_iff]
  have hle (u v : X) : finsetSupFun s hne f u - finsetSupFun s hne f v ≤ (K : ℝ) * dist u v := by
    obtain ⟨j, hjs, hj⟩ := exists_mem_finsetSupFun_eq hne f u
    have hlip := (hf j hjs).dist_le_mul u v; rw [Real.dist_eq] at hlip
    linarith [le_finsetSupFun hne f hjs v, (abs_le.1 hlip).2]
  exact ⟨hle x y, by simpa only [dist_comm] using hle y x⟩

end FinsetSupFun

/-! ### Max-affine envelopes and Rockafellar's active-index subdifferential formula -/

section MaxAffineFun

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Max-affine envelope `x ↦ max_{j ∈ s} (θ j + ⟪ξ j, x - X j⟫)` on a real inner product space. -/
def maxAffineFun (s : Finset ι) (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) (x : H) : ℝ :=
  finsetSupFun s hne (fun j y ↦ θ j + ⟪ξ j, y - X j⟫) x

theorem maxAffineFun_def (s : Finset ι) (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) (x : H) :
    maxAffineFun s hne θ ξ X x = finsetSupFun s hne (fun j y ↦ θ j + ⟪ξ j, y - X j⟫) x := by rfl

@[simp, grind =]
theorem maxAffineFun_singleton (j : ι) (θ : ι → ℝ) (ξ X : ι → H) (x : H) :
    maxAffineFun {j} (Finset.singleton_nonempty j) θ ξ X x = θ j + ⟪ξ j, x - X j⟫ := by
  rw [maxAffineFun_def]; exact finsetSupFun_singleton j (fun k y ↦ θ k + ⟪ξ k, y - X k⟫) x

theorem le_maxAffineFun {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) {j : ι}
    (hj : j ∈ s) (x : H) : θ j + ⟪ξ j, x - X j⟫ ≤ maxAffineFun s hne θ ξ X x := by
  rw [maxAffineFun_def]; exact le_finsetSupFun hne (fun k y ↦ θ k + ⟪ξ k, y - X k⟫) hj x

@[simp, grind =]
theorem maxAffineFun_le_iff {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) {x : H}
    {b : ℝ} : maxAffineFun s hne θ ξ X x ≤ b ↔ ∀ j ∈ s, θ j + ⟪ξ j, x - X j⟫ ≤ b := by
  rw [maxAffineFun_def]; exact finsetSupFun_le_iff hne (fun k y ↦ θ k + ⟪ξ k, y - X k⟫)

/-- Active index set `{j ∈ s | θ j + ⟪ξ j, x - X j⟫ = maxAffineFun s hne θ ξ X x}`. -/
def activeMaxAffineSet (s : Finset ι) (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) (x : H) :
    Finset ι := activeMaxSet s hne (fun j y ↦ θ j + ⟪ξ j, y - X j⟫) x

theorem activeMaxAffineSet_def (s : Finset ι) (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H)
    (x : H) : activeMaxAffineSet s hne θ ξ X x =
      activeMaxSet s hne (fun j y ↦ θ j + ⟪ξ j, y - X j⟫) x := by rfl

@[simp, grind =]
theorem mem_activeMaxAffineSet_iff {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H)
    {x : H} {j : ι} : j ∈ activeMaxAffineSet s hne θ ξ X x ↔
      j ∈ s ∧ θ j + ⟪ξ j, x - X j⟫ = maxAffineFun s hne θ ξ X x := by
  rw [activeMaxAffineSet_def, maxAffineFun_def]
  exact mem_activeMaxSet_iff hne (fun k y ↦ θ k + ⟪ξ k, y - X k⟫)

theorem activeMaxAffineSet_subset {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H)
    (x : H) : activeMaxAffineSet s hne θ ξ X x ⊆ s := by
  rw [activeMaxAffineSet_def]; exact activeMaxSet_subset hne (fun k y ↦ θ k + ⟪ξ k, y - X k⟫) x

theorem nonempty_activeMaxAffineSet {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H)
    (x : H) : (activeMaxAffineSet s hne θ ξ X x).Nonempty := by
  rw [activeMaxAffineSet_def]; exact nonempty_activeMaxSet hne (fun k y ↦ θ k + ⟪ξ k, y - X k⟫) x

/-- Every max-affine envelope is globally convex on `H`. -/
theorem convexOn_maxAffineFun {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) :
    ConvexOn ℝ Set.univ (maxAffineFun s hne θ ξ X) := by
  refine convexOn_finsetSupFun hne fun j _ ↦ ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : a • x + b • y - X j = a • (x - X j) + b • (y - X j) := by
    calc a • x + b • y - X j = a • x + b • y - (a + b) • X j := by rw [hab, one_smul]
      _ = a • (x - X j) + b • (y - X j) := by module
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [show θ j = a * θ j + b * θ j by rw [← add_mul, hab, one_mul]]

theorem continuous_maxAffineFun {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) :
    Continuous (maxAffineFun s hne θ ξ X) :=
  continuous_finsetSupFun hne fun _ _ ↦
    continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))

/-- If `∀ j ∈ s, ‖ξ j‖ ≤ L`, then `maxAffineFun s hne θ ξ X` is `L`-Lipschitz on `H`. -/
theorem lipschitzWith_maxAffineFun {s : Finset ι} (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H)
    {L : ℝ≥0} (hL : ∀ j ∈ s, ‖ξ j‖ ≤ L) : LipschitzWith L (maxAffineFun s hne θ ξ X) := by
  refine lipschitzWith_finsetSupFun hne fun j hj ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub, ← inner_sub_right,
    sub_sub_sub_cancel_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hL j hj) (norm_nonneg _))

/-- **Convex interpolation recovery identity.** -/
theorem maxAffineFun_eq_of_forall_add_inner_le {s : Finset ι} (hne : s.Nonempty) {θ : ι → ℝ}
    {ξ X : ι → H} (hfeas : ∀ i ∈ s, ∀ j ∈ s, θ j + ⟪ξ j, X i - X j⟫ ≤ θ i) {i : ι}
    (hi : i ∈ s) : maxAffineFun s hne θ ξ X (X i) = θ i :=
  le_antisymm ((maxAffineFun_le_iff hne θ ξ X).2 fun j hj ↦ hfeas i hi j hj)
    (by simpa only [sub_self, inner_zero_right, add_zero] using le_maxAffineFun hne θ ξ X hi (X i))

theorem mem_subdifferential_maxAffineFun_of_mem_activeMaxAffineSet {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ X : ι → H) {x : H} {j : ι} (hj : j ∈ activeMaxAffineSet s hne θ ξ X x) :
    ξ j ∈ subdifferential (innerₗ H) (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) x := by
  obtain ⟨hjs, hact⟩ := (mem_activeMaxAffineSet_iff hne θ ξ X).1 hj
  rw [mem_subdifferential_coe_iff]; intro y
  rw [innerₗ_apply_apply, real_inner_comm, ← hact, add_assoc (θ j), ← inner_add_right,
    show x - X j + (y - x) = y - X j by abel]
  exact le_maxAffineFun hne θ ξ X hjs y

theorem convexHull_activeMaxAffineSet_subset_subdifferential_coe {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ X : ι → H) (x : H) :
    convexHull ℝ (ξ '' (activeMaxAffineSet s hne θ ξ X x : Set ι)) ⊆
      subdifferential (innerₗ H) (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) x :=
  convexHull_min (fun _ ⟨_, hj, h⟩ ↦
      h ▸ mem_subdifferential_maxAffineFun_of_mem_activeMaxAffineSet hne θ ξ X hj)
    (convex_subdifferential (innerₗ H) _ x)

private lemma exists_strict_sep_of_notMem_compact_convex {K : Set H} (hK_ne : K.Nonempty)
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {g : H} (hg : g ∉ K) :
    ∃ v : H, ∀ y ∈ K, ⟪y, v⟫ < ⟪g, v⟫ := by
  obtain ⟨y₀, hy₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne
    ((continuous_const.sub continuous_id).norm.pow 2).continuousOn
  refine ⟨g - y₀, fun y hyK ↦ ?_⟩
  have hv_pos : 0 < ‖g - y₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hg (h ▸ hy₀K)))
  have hproj : ⟪g - y₀, y - y₀⟫ ≤ 0 := by
    by_contra! hpos
    set t := min (1 : ℝ) (⟪g - y₀, y - y₀⟫ / (‖y - y₀‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle : ‖g - y₀‖ ^ 2 ≤ ‖g - ((1 - t) • y₀ + t • y)‖ ^ 2 :=
      hmin (hK_conv hy₀K hyK (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring))
    rw [show g - ((1 - t) • y₀ + t • y) = (g - y₀) - t • (y - y₀) by module,
      norm_sub_sq_real (g - y₀) (t • (y - y₀)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
    have htb : t * (‖y - y₀‖ ^ 2 + 1) ≤ ⟪g - y₀, y - y₀⟫ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [sq_nonneg ‖y - y₀‖]
  have hid : ⟪g, g - y₀⟫ - ⟪y, g - y₀⟫ = ‖g - y₀‖ ^ 2 - ⟪g - y₀, y - y₀⟫ := by
    rw [← inner_sub_left, show g - y = (g - y₀) - (y - y₀) by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm (y - y₀) (g - y₀)]
  linarith

/-- **Rockafellar's active-index subdifferential formula on an interior domain.** On any real inner
product space `H`, for `x ∈ interior Ω`, `∂(maxAffineFun_Ω)(x) = convexHull ℝ` of active slopes. -/
theorem subdifferential_ite_maxAffineFun_eq_convexHull {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ X : ι → H) {Ω : Set H} [DecidablePred (· ∈ Ω)] {x : H} (hx : x ∈ interior Ω) :
    subdifferential (innerₗ H)
        (fun y ↦ if y ∈ Ω then (maxAffineFun s hne θ ξ X y : EReal) else ⊤) x =
      convexHull ℝ (ξ '' (activeMaxAffineSet s hne θ ξ X x : Set ι)) := by
  have hxΩ : x ∈ Ω := interior_subset hx; set I := activeMaxAffineSet s hne θ ξ X x
  refine Subset.antisymm ?_ fun g hg ↦ (mem_subdifferential_ite_iff (innerₗ H) hxΩ).2 fun y _ ↦
    (mem_subdifferential_coe_iff (innerₗ H) _).1
      (convexHull_activeMaxAffineSet_subset_subdifferential_coe hne θ ξ X x hg) y
  intro g hg; by_contra hgK
  obtain ⟨v, hv⟩ := exists_strict_sep_of_notMem_compact_convex
    ((nonempty_activeMaxAffineSet hne θ ξ X x).to_set.image ξ).convexHull
    ((I.finite_toSet.image ξ).isCompact_convexHull ℝ) (convex_convexHull ℝ _) hgK
  obtain ⟨δ₀, hδ₀, hray⟩ := radially_internal_of_mem_interior hx v
  classical
  let J : Finset ι := s.filter fun j ↦ j ∉ I
  let mrg : ι → ℝ := fun j ↦
    (maxAffineFun s hne θ ξ X x - (θ j + ⟪ξ j, x - X j⟫)) / (|⟪ξ j, v⟫| + |⟪g, v⟫| + 1)
  have hmp : ∀ j ∈ J, 0 < mrg j := fun j hj ↦ div_pos (sub_pos.2
    (lt_finsetSupFun_of_notMem_activeMaxSet hne (f := fun k y ↦ θ k + ⟪ξ k, y - X k⟫)
      (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2)) (by positivity)
  obtain ⟨t, ht_pos, ht_le_δ₀, ht_lt_m⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ δ₀ ∧ ∀ j ∈ J, t < mrg j := by
    by_cases hJ : J.Nonempty
    · set m := J.inf' hJ mrg; have hm_pos : 0 < m := (Finset.lt_inf'_iff hJ).2 hmp
      exact ⟨min δ₀ (m / 2), lt_min hδ₀ (half_pos hm_pos), min_le_left _ _, fun j hj ↦
        (min_le_right _ _).trans_lt ((half_lt_self hm_pos).trans_le (Finset.inf'_le mrg hj))⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hJ
      exact ⟨δ₀, hδ₀, le_rfl, fun j hj ↦ by simp [hJ] at hj⟩
  have hsub := (mem_subdifferential_ite_iff (innerₗ H) hxΩ).1 hg _
    (hray t (by rwa [abs_of_pos ht_pos]))
  rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm g v] at hsub
  obtain ⟨j, hjs, hj_eq⟩ :=
    exists_mem_finsetSupFun_eq hne (fun k y ↦ θ k + ⟪ξ k, y - X k⟫) (x + t • v)
  have hstrict : θ j + ⟪ξ j, (x + t • v) - X j⟫ < maxAffineFun s hne θ ξ X x + t * ⟪g, v⟫ := by
    rw [show x + t • v - X j = (x - X j) + t • v by abel, inner_add_right, real_inner_smul_right,
      ← add_assoc]
    by_cases hjI : j ∈ I
    · rw [((mem_activeMaxAffineSet_iff hne θ ξ X).1 hjI).2]
      linarith [mul_lt_mul_of_pos_left (hv (ξ j) (subset_convexHull ℝ _ ⟨j, hjI, rfl⟩)) ht_pos]
    · have htm := (lt_div_iff₀ (by positivity)).1 (ht_lt_m j (Finset.mem_filter.2 ⟨hjs, hjI⟩))
      nlinarith [le_abs_self ⟪ξ j, v⟫, neg_le_abs ⟪g, v⟫]
  exact hstrict.not_ge (hj_eq.symm ▸ hsub)

/-- **Rockafellar's active-index subdifferential formula (global form).** -/
theorem subdifferential_coe_maxAffineFun_eq_convexHull {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ X : ι → H) (x : H) :
    subdifferential (innerₗ H) (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) x =
      convexHull ℝ (ξ '' (activeMaxAffineSet s hne θ ξ X x : Set ι)) := by
  classical
  simpa using subdifferential_ite_maxAffineFun_eq_convexHull (Ω := Set.univ) hne θ ξ X
    (by simp : x ∈ interior (Set.univ : Set H))

theorem nonempty_subdifferential_coe_maxAffineFun {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ X : ι → H) (x : H) :
    (subdifferential (innerₗ H) (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) x).Nonempty := by
  rw [subdifferential_coe_maxAffineFun_eq_convexHull]
  exact ((nonempty_activeMaxAffineSet hne θ ξ X x).to_set.image ξ).convexHull

end MaxAffineFun

/-! ### Subdifferential characterizations of shape constraints on open convex domains -/

section ShapeGeneral

/-- On a real normed space `E`, convex `ψ` continuous on open `Ω` is `L`-Lipschitz on `Ω` (`0 ≤ L`)
iff every continuous linear subgradient `ℓ ∈ ∂ψ_Ω(x)` (`x ∈ Ω`) satisfies `‖ℓ‖ ≤ L`. -/
theorem lipschitzOn_iff_forall_mem_subdifferential_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : E → ℝ}
    (hψ : ConvexOn ℝ Ω ψ) (hcont : ContinuousOn ψ Ω) {L : ℝ} (hL : 0 ≤ L) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ L * ‖x - y‖) ↔
      ∀ x ∈ Ω, ∀ ℓ ∈ subdifferential (topDualPairing ℝ E).flip
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ‖ℓ‖ ≤ L := by
  constructor
  · intro hlip x hx ℓ hℓ
    refine ContinuousLinearMap.opNorm_le_bound ℓ hL fun v ↦ ?_
    obtain ⟨δ, hδ, hray⟩ := radially_internal_of_mem_interior (hΩ.interior_eq.symm ▸ hx) v
    have hstep (s : ℝ) (hs : |s| = δ) : s * ℓ v ≤ δ * (L * ‖v‖) := by
      have h1 := (mem_subdifferential_ite_iff (topDualPairing ℝ E).flip hx).1 hℓ _ (hray s hs.le)
      simp only [add_sub_cancel_left] at h1
      rw [LinearMap.flip_apply, topDualPairing_apply, map_smul, smul_eq_mul] at h1
      have h2 := hlip (x + s • v) (hray s hs.le) x hx
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hs] at h2
      linarith [(abs_le.1 h2).2]
    rw [Real.norm_eq_abs, abs_le]
    have hpos := hstep δ (abs_of_pos hδ); have hneg := hstep (-δ) (by rw [abs_neg, abs_of_pos hδ])
    exact ⟨by linarith [le_of_mul_le_mul_left (by linarith : δ * (-ℓ v) ≤ δ * (L * ‖v‖)) hδ],
      le_of_mul_le_mul_left hpos hδ⟩
  · intro hsub x hx y hy
    have hbd (u v : E) (hu : u ∈ Ω) (hv : v ∈ Ω) : ψ u - ψ v ≤ L * ‖u - v‖ := by
      obtain ⟨ℓ, hℓ⟩ := nonempty_subdifferential_ite hψ (hΩ.interior_eq.symm ▸ hu)
        (hcont.continuousAt (hΩ.mem_nhds hu))
      have h1 := (mem_subdifferential_ite_iff (topDualPairing ℝ E).flip hu).1 hℓ v hv
      simp only [LinearMap.flip_apply, topDualPairing_apply] at h1
      have h2 : |ℓ (v - u)| ≤ L * ‖u - v‖ := by
        rw [← Real.norm_eq_abs, ← norm_sub_rev v u]
        exact (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hsub u hu ℓ hℓ) (norm_nonneg _))
      linarith [(abs_le.1 h2).1]
    have hyx := hbd y x hy hx; rw [norm_sub_rev] at hyx; exact abs_le.2 ⟨by linarith, hbd x y hx hy⟩

theorem nonempty_subdifferential_innerₗ_ite {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} [DecidablePred (· ∈ Ω)] {ψ : H → ℝ}
    (hψ : ConvexOn ℝ Ω ψ) {x : H} (hx : x ∈ interior Ω) (hcont : ContinuousAt ψ x) :
    (subdifferential (innerₗ H) (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x).Nonempty := by
  obtain ⟨ℓ, hℓ⟩ := nonempty_subdifferential_ite hψ hx hcont
  exact ⟨(InnerProductSpace.toDual ℝ H).symm ℓ,
    mem_subdifferential_topDualPairing_toDual_iff.1 (by simpa using hℓ)⟩

theorem nonempty_subdifferential_innerₗ_coe {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) {x : H}
    (hcont : ContinuousAt ψ x) :
    (subdifferential (innerₗ H) (fun z ↦ (ψ z : EReal)) x).Nonempty := by
  classical
  simpa using nonempty_subdifferential_innerₗ_ite (Ω := Set.univ) hψ
    (by simp : x ∈ interior (Set.univ : Set H)) hcont

/-- Hilbert-space `innerₗ` version of `lipschitzOn_iff_forall_mem_subdifferential_norm_le`. -/
theorem lipschitzOn_innerₗ_iff_forall_mem_subdifferential_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω)
    {ψ : H → ℝ} (hψ : ConvexOn ℝ Ω ψ) (hcont : ContinuousOn ψ Ω) {L : ℝ} (hL : 0 ≤ L) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ L * ‖x - y‖) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ H)
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ‖g‖ ≤ L := by
  rw [lipschitzOn_iff_forall_mem_subdifferential_norm_le hΩ hψ hcont hL]
  refine ⟨fun h x hx g hg ↦ by
      simpa using h x hx (InnerProductSpace.toDual ℝ H g)
        (mem_subdifferential_topDualPairing_toDual_iff.2 hg),
    fun h x hx ℓ hℓ ↦ ?_⟩
  set g := (InnerProductSpace.toDual ℝ H).symm ℓ
  have hg : g ∈ subdifferential (innerₗ H) (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x :=
    mem_subdifferential_topDualPairing_toDual_iff.1 (by simpa [g] using hℓ)
  simpa [g] using h x hx g hg

end ShapeGeneral

/-! ### Shape-constraint characterizations on `EuclideanSpace ℝ d` -/

section ShapeEuclidean

variable {d : Type*} [Fintype d]

private lemma euclidean_inner_eq_sum (x y : EuclideanSpace ℝ d) :
    ⟪x, y⟫ = ∑ i : d, x i * y i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

private lemma euclidean_inner_single_left [DecidableEq d] (i : d) (a : ℝ)
    (g : EuclideanSpace ℝ d) : ⟪EuclideanSpace.single i a, g⟫ = a * g i := by
  rw [euclidean_inner_eq_sum]; simp [EuclideanSpace.single]

private lemma exists_subgrad_euclidean_ite {Ω : Set (EuclideanSpace ℝ d)} [DecidablePred (· ∈ Ω)]
    (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ) {x : EuclideanSpace ℝ d}
    (hx : x ∈ Ω) :
    ∃ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
      (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, True :=
  let ⟨g, hg⟩ := nonempty_subdifferential_innerₗ_ite hψ (hΩ.interior_eq.symm ▸ hx)
    ((hψ.continuousOn hΩ).continuousAt (hΩ.mem_nhds hx))
  ⟨g, hg, trivial⟩

private lemma subdiff_coord_step [DecidableEq d] {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] {ψ : EuclideanSpace ℝ d → ℝ} {x g : EuclideanSpace ℝ d} (hx : x ∈ Ω)
    (hg : g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
      (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x)
    (i : d) (c : ℝ) (hc : x + c • EuclideanSpace.single i (1 : ℝ) ∈ Ω) :
    ψ x + c * g i ≤ ψ (x + c • EuclideanSpace.single i (1 : ℝ)) := by
  simpa only [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left,
    euclidean_inner_single_left, one_mul] using
    (mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ d)) hx).1 hg _ hc

/-- **(S1) Signed coordinate monotonicity on an open convex domain.** -/
theorem monotoneOn_coords_iff_forall_mem_subdifferential_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ)
    {K₁ K₂ : Set d} (hdisj : Disjoint K₁ K₂) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, (∀ i ∈ K₁, x i ≤ y i) → (∀ i ∈ K₂, y i ≤ x i) →
        (∀ i, i ∉ K₁ → i ∉ K₂ → x i = y i) → ψ x ≤ ψ y) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x,
        (∀ i ∈ K₁, 0 ≤ g i) ∧ (∀ i ∈ K₂, g i ≤ 0) := by
  classical
  constructor
  · intro hmono x hx g hg; refine ⟨fun i hi₁ ↦ ?_, fun i hi₂ ↦ ?_⟩
    · obtain ⟨δ, hδ, hray⟩ := radially_internal_of_mem_interior (hΩ.interior_eq.symm ▸ hx)
        (EuclideanSpace.single i (1 : ℝ))
      have hyΩ := hray (-δ) (by rw [abs_neg, abs_of_pos hδ])
      have hyx := hmono _ hyΩ x hx
        (fun j _ ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> linarith)
        (fun j hj₂ ↦ by simp [EuclideanSpace.single,
          show j ≠ i from fun h ↦ Set.disjoint_left.1 hdisj hi₁ (h ▸ hj₂)])
        (fun j hj₁ _ ↦ by simp [EuclideanSpace.single, show j ≠ i from fun h ↦ hj₁ (h ▸ hi₁)])
      nlinarith [subdiff_coord_step hx hg i (-δ) hyΩ]
    · obtain ⟨δ, hδ, hray⟩ := radially_internal_of_mem_interior (hΩ.interior_eq.symm ▸ hx)
        (EuclideanSpace.single i (1 : ℝ))
      have hyΩ := hray δ (by rw [abs_of_pos hδ])
      have hyx := hmono _ hyΩ x hx
        (fun j hj₁ ↦ by simp [EuclideanSpace.single,
          show j ≠ i from fun h ↦ Set.disjoint_right.1 hdisj hi₂ (h ▸ hj₁)])
        (fun j _ ↦ by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> linarith)
        (fun j _ hj₂ ↦ by simp [EuclideanSpace.single, show j ≠ i from fun h ↦ hj₂ (h ▸ hi₂)])
      nlinarith [subdiff_coord_step hx hg i δ hyΩ]
  · intro hsub x hx y hy hK₁ hK₂ hrest
    obtain ⟨g, hg, -⟩ := exists_subgrad_euclidean_ite hΩ hψ hx
    have hle := (mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ d)) hx).1 hg y hy
    rw [innerₗ_apply_apply, euclidean_inner_eq_sum] at hle
    have hnn : 0 ≤ ∑ i : d, (y - x) i * g i := Finset.sum_nonneg fun i _ ↦ by
      rw [PiLp.sub_apply]
      by_cases hi₁ : i ∈ K₁
      · exact mul_nonneg (sub_nonneg.2 (hK₁ i hi₁)) ((hsub x hx g hg).1 i hi₁)
      · by_cases hi₂ : i ∈ K₂
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hK₂ i hi₂)) ((hsub x hx g hg).2 i hi₂)
        · simp [hrest i hi₁ hi₂]
    linarith

/-- **(S1) Global signed coordinate monotonicity on `EuclideanSpace ℝ d`.** -/
theorem monotone_coords_iff_forall_mem_subdifferential_coe {ψ : EuclideanSpace ℝ d → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {K₁ K₂ : Set d} (hdisj : Disjoint K₁ K₂) :
    (∀ x y : EuclideanSpace ℝ d, (∀ i ∈ K₁, x i ≤ y i) → (∀ i ∈ K₂, y i ≤ x i) →
        (∀ i, i ∉ K₁ → i ∉ K₂ → x i = y i) → ψ x ≤ ψ y) ↔
      ∀ (x : EuclideanSpace ℝ d), ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ (ψ z : EReal)) x, (∀ i ∈ K₁, 0 ≤ g i) ∧ (∀ i ∈ K₂, g i ≤ 0) := by
  classical
  simpa using monotoneOn_coords_iff_forall_mem_subdifferential_ite (Ω := Set.univ) isOpen_univ
    hψ hdisj

/-- Nonemptiness `L ≤ U` is forced when all subgradients on nonempty open `Ω` lie in `[L, U]`. -/
theorem le_of_forall_mem_subdifferential_box_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) (hΩ_ne : Ω.Nonempty) {ψ : EuclideanSpace ℝ d → ℝ}
    (hψ : ConvexOn ℝ Ω ψ) {L U : d → ℝ}
    (hsub : ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
      (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ∀ i, L i ≤ g i ∧ g i ≤ U i) (i : d) :
    L i ≤ U i := by
  obtain ⟨x, hx⟩ := hΩ_ne; obtain ⟨g, hg, -⟩ := exists_subgrad_euclidean_ite hΩ hψ hx
  exact (hsub x hx g hg i).1.trans (hsub x hx g hg i).2

/-- **(S2) Box subgradient bounds on an open convex domain.** -/
theorem boxBoundsOn_iff_forall_mem_subdifferential_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ)
    {L U : d → ℝ} (hLU : ∀ i, L i ≤ U i) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, ∑ i : d, min (L i * (y i - x i)) (U i * (y i - x i)) ≤ ψ y - ψ x ∧
        ψ y - ψ x ≤ ∑ i : d, max (L i * (y i - x i)) (U i * (y i - x i))) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ∀ i, L i ≤ g i ∧ g i ≤ U i := by
  classical
  constructor
  · intro hbox x hx g hg i
    obtain ⟨δ, hδ, hray⟩ := radially_internal_of_mem_interior (hΩ.interior_eq.symm ▸ hx)
      (EuclideanSpace.single i (1 : ℝ))
    have hstep (c : ℝ) (hcΩ : x + c • EuclideanSpace.single i (1 : ℝ) ∈ Ω) :
        c * g i ≤ max (L i * c) (U i * c) := by
      have hsub := subdiff_coord_step hx hg i c hcΩ; have hhi := (hbox x hx _ hcΩ).2
      have hsum : ∑ j : d, max (L j * ((x + c • EuclideanSpace.single i (1 : ℝ)) j - x j))
          (U j * ((x + c • EuclideanSpace.single i (1 : ℝ)) j - x j)) =
          max (L i * c) (U i * c) := by
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp [EuclideanSpace.single]
        · intro j _ hji; simp [EuclideanSpace.single, hji]
      linarith
    have h1 := hstep δ (hray δ (by rw [abs_of_pos hδ]))
    have h2 := hstep (-δ) (hray (-δ) (by rw [abs_neg, abs_of_pos hδ]))
    rw [max_eq_right (mul_le_mul_of_nonneg_right (hLU i) hδ.le)] at h1
    rw [max_eq_left (mul_le_mul_of_nonpos_right (hLU i) (neg_nonpos.2 hδ.le))] at h2
    exact ⟨by nlinarith, by nlinarith⟩
  · intro hsub x hx y hy
    have hlo (u v : EuclideanSpace ℝ d) (hu : u ∈ Ω) (hv : v ∈ Ω) :
        ∑ i : d, min (L i * (v i - u i)) (U i * (v i - u i)) ≤ ψ v - ψ u := by
      obtain ⟨g, hg, -⟩ := exists_subgrad_euclidean_ite hΩ hψ hu
      have h1 := (mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ d)) hu).1 hg v hv
      rw [innerₗ_apply_apply, euclidean_inner_eq_sum] at h1
      have hsum : ∑ i : d, min (L i * (v i - u i)) (U i * (v i - u i)) ≤
          ∑ i : d, (v - u) i * g i := Finset.sum_le_sum fun i _ ↦ by
        rw [PiLp.sub_apply]; obtain ⟨_, _⟩ := hsub u hu g hg i
        rcases le_total 0 (v i - u i) with _ | _
        · exact (min_le_left _ _).trans (by nlinarith)
        · exact (min_le_right _ _).trans (by nlinarith)
      linarith
    have hhi : -(∑ i : d, min (L i * (x i - y i)) (U i * (x i - y i))) =
        ∑ i : d, max (L i * (y i - x i)) (U i * (y i - x i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← max_neg_neg, show -(L i * (x i - y i)) = L i * (y i - x i) by ring,
          show -(U i * (x i - y i)) = U i * (y i - x i) by ring]
    exact ⟨hlo x y hx hy, by linarith [hlo y x hy hx]⟩

/-- **(S2) Global box subgradient bounds on `EuclideanSpace ℝ d`.** -/
theorem boxBounds_iff_forall_mem_subdifferential_coe {ψ : EuclideanSpace ℝ d → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {L U : d → ℝ} (hLU : ∀ i, L i ≤ U i) :
    (∀ x y : EuclideanSpace ℝ d, ∑ i : d, min (L i * (y i - x i)) (U i * (y i - x i)) ≤ ψ y - ψ x ∧
        ψ y - ψ x ≤ ∑ i : d, max (L i * (y i - x i)) (U i * (y i - x i))) ↔
      ∀ (x : EuclideanSpace ℝ d), ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ (ψ z : EReal)) x, ∀ i, L i ≤ g i ∧ g i ≤ U i := by
  classical
  simpa using boxBoundsOn_iff_forall_mem_subdifferential_ite (Ω := Set.univ) isOpen_univ hψ hLU

private lemma piLp_norm_one_eq_sum (x : EuclideanSpace ℝ d) :
    ‖WithLp.toLp 1 (WithLp.ofLp x)‖ = ∑ i : d, |x i| := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]; simp

private lemma piLp_norm_top_le_iff (x : EuclideanSpace ℝ d) {L : ℝ} (hL : 0 ≤ L) :
    ‖WithLp.toLp ∞ (WithLp.ofLp x)‖ ≤ L ↔ ∀ i : d, |x i| ≤ L := by
  rw [PiLp.norm_eq_ciSup]
  exact ⟨fun h i ↦ (le_ciSup (f := fun j : d ↦ ‖x j‖) (Set.finite_range _).bddAbove i).trans h,
    fun h ↦ Real.iSup_le (fun i ↦ by simpa using h i) hL⟩

private lemma toReal_holderConjugate_of_ne_top {p q : ℝ≥0∞} [p.HolderConjugate q]
    (hp_top : p ≠ ∞) (hq_top : q ≠ ∞) : p.toReal.HolderConjugate q.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero p q) hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (ENNReal.HolderConjugate.ne_zero q p) hq_top
  have hinv := congrArg ENNReal.toReal (ENNReal.HolderConjugate.inv_add_inv_eq_one p q)
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero p q))
    (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero q p)),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hinv
  exact Real.holderConjugate_iff.2
    ⟨(inv_lt_one_iff₀.1 (by linarith [inv_pos.2 hq_pos])).resolve_left (not_le_of_gt hp_pos), hinv⟩

private lemma sign_mul_eq_abs (r : ℝ) : (if 0 ≤ r then (1 : ℝ) else -1) * r = |r| := by
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

private lemma abs_inner_le_piLp_norm_mul {p q : ℝ≥0∞} [p.HolderConjugate q]
    (x g : EuclideanSpace ℝ d) :
    |⟪x, g⟫| ≤ ‖WithLp.toLp p (WithLp.ofLp x)‖ * ‖WithLp.toLp q (WithLp.ofLp g)‖ := by
  rw [euclidean_inner_eq_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [show ∑ i : d, |x i * g i| = ∑ i : d, |x i| * |g i| from
    Finset.sum_congr rfl fun i _ ↦ abs_mul _ _]
  have htop (u w : EuclideanSpace ℝ d) : ∑ i : d, |u i| * |w i| ≤
      ‖WithLp.toLp ∞ (WithLp.ofLp u)‖ * ‖WithLp.toLp 1 (WithLp.ofLp w)‖ := by
    rw [piLp_norm_one_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      ((piLp_norm_top_le_iff u (norm_nonneg _)).1 le_rfl i) (abs_nonneg _)
  by_cases hp_top : p = ∞
  · subst hp_top; obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    exact htop x g
  · by_cases hq_top : q = ∞
    · subst hq_top; obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
      simpa only [mul_comm] using htop g x
    · have hconj := toReal_holderConjugate_of_ne_top (p := p) (q := q) hp_top hq_top
      rw [PiLp.norm_eq_sum hconj.pos, PiLp.norm_eq_sum hconj.symm.pos]
      simpa only [Real.norm_eq_abs, one_div] using Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
        hconj (fun i _ ↦ abs_nonneg (x i)) (fun i _ ↦ abs_nonneg (g i))

private lemma piLp_norm_le_iff_forall_inner_le {p q : ℝ≥0∞} [p.HolderConjugate q]
    (g : EuclideanSpace ℝ d) {L : ℝ} (hL : 0 ≤ L) :
    ‖WithLp.toLp q (WithLp.ofLp g)‖ ≤ L ↔
      ∀ v : EuclideanSpace ℝ d, ⟪v, g⟫ ≤ L * ‖WithLp.toLp p (WithLp.ofLp v)‖ := by
  classical
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  refine ⟨fun hg v ↦ (le_abs_self _).trans ((abs_inner_le_piLp_norm_mul v g).trans
    (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_left hg (norm_nonneg _))), fun h ↦ ?_⟩
  by_cases hq_top : q = ∞
  · subst hq_top; have hp1 : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).1 rfl
    subst hp1; rw [piLp_norm_top_le_iff g hL]; intro i; rw [abs_le]
    have hsingle (a : ℝ) (ha : |a| = 1) : a * g i ≤ L := by
      have h1 := h (EuclideanSpace.single i a)
      have hn : ‖WithLp.toLp 1 (WithLp.ofLp (EuclideanSpace.single i a))‖ = 1 := by
        rw [piLp_norm_one_eq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simpa [EuclideanSpace.single] using ha
        · intro j _ hji; simp [EuclideanSpace.single, hji]
      rwa [euclidean_inner_single_left, hn, mul_one] at h1
    exact ⟨by linarith [hsingle (-1) (by norm_num)], by linarith [hsingle 1 (by norm_num)]⟩
  · by_cases hp_top : p = ∞
    · subst hp_top; have hq1 : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
      subst hq1
      set v : EuclideanSpace ℝ d := WithLp.toLp 2 fun i ↦ if 0 ≤ g i then (1 : ℝ) else -1
      have hv_norm : ‖WithLp.toLp ∞ (WithLp.ofLp v)‖ ≤ 1 :=
        (piLp_norm_top_le_iff v zero_le_one).2 fun i ↦ by simp only [v]; split_ifs <;> norm_num
      have hv_inner : ⟪v, g⟫ = ‖WithLp.toLp 1 (WithLp.ofLp g)‖ := by
        rw [euclidean_inner_eq_sum, piLp_norm_one_eq_sum]
        exact Finset.sum_congr rfl fun i _ ↦ sign_mul_eq_abs (g i)
      exact hv_inner ▸ (h v).trans (by nlinarith)
    · have hconj := toReal_holderConjugate_of_ne_top (p := p) (q := q) hp_top hq_top
      have hexp : (q.toReal - 1) * p.toReal = q.toReal := by
        have := hconj.pos.ne'; have := hconj.symm.pos.ne'; have hinv := hconj.inv_add_inv_eq_one
        field_simp at hinv ⊢; linarith
      set A : ℝ := ∑ i : d, |g i| ^ q.toReal
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [PiLp.norm_eq_sum hconj.symm.pos]; simp only [Real.norm_eq_abs]
      rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
      · rw [show (∑ i : d, |g i| ^ q.toReal) = 0 from hA0.symm,
          Real.zero_rpow (one_div_ne_zero hconj.symm.pos.ne')]; exact hL
      · set v : EuclideanSpace ℝ d :=
          WithLp.toLp 2 fun i ↦ (if 0 ≤ g i then (1 : ℝ) else -1) * |g i| ^ (q.toReal - 1)
        have hv_inner : ⟪v, g⟫ = A := by
          rw [euclidean_inner_eq_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [v]
          rw [show ((if 0 ≤ g i then (1 : ℝ) else -1) * |g i| ^ (q.toReal - 1)) * g i =
              |g i| ^ (q.toReal - 1) * |g i| by rw [← sign_mul_eq_abs (g i)]; ring]
          rcases eq_or_ne |g i| 0 with h0 | hne
          · rw [h0, mul_zero, Real.zero_rpow hconj.symm.pos.ne']
          · conv_lhs => rhs; rw [← Real.rpow_one |g i|]
            rw [← Real.rpow_add (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)), sub_add_cancel]
        have hv_norm : ‖WithLp.toLp p (WithLp.ofLp v)‖ = A ^ (1 / p.toReal) := by
          rw [PiLp.norm_eq_sum hconj.pos]; congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [v, Real.norm_eq_abs, abs_mul]
          rw [show |if 0 ≤ g i then (1 : ℝ) else -1| = 1 by split_ifs <;> norm_num, one_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _), hexp]
        have hbound := h v; rw [hv_inner, hv_norm] at hbound
        conv_lhs at hbound =>
          rw [show A = A ^ (1 / q.toReal) * A ^ (1 / p.toReal) by
            rw [← Real.rpow_add hA_pos, one_div, one_div, add_comm, hconj.inv_add_inv_eq_one,
              Real.rpow_one]]
        exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hA_pos _)

/-- **(S3) General `ℓ_p`/`ℓ_q` Lipschitz characterization on an open convex domain.** -/
theorem piLp_lipschitzOn_iff_forall_mem_subdifferential_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ)
    {p q : ℝ≥0∞} [p.HolderConjugate q] {L : ℝ} (hL : 0 ≤ L) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ L * ‖WithLp.toLp p (WithLp.ofLp (x - y))‖) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ‖WithLp.toLp q (WithLp.ofLp g)‖ ≤ L := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  constructor
  · intro hlip x hx g hg
    rw [piLp_norm_le_iff_forall_inner_le (p := p) (q := q) g hL]; intro v
    obtain ⟨δ, hδ, hray⟩ := radially_internal_of_mem_interior (hΩ.interior_eq.symm ▸ hx) v
    have hmem : x + δ • v ∈ Ω := hray δ (by rw [abs_of_pos hδ])
    have hsub := (mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ d)) hx).1 hg _ hmem
    rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left] at hsub
    have hxy := hlip (x + δ • v) hmem x hx; rw [add_sub_cancel_left] at hxy
    have hns : ‖WithLp.toLp p (WithLp.ofLp (δ • v))‖ = δ * ‖WithLp.toLp p (WithLp.ofLp v)‖ := by
      change ‖δ • WithLp.toLp p (WithLp.ofLp v)‖ = _; rw [norm_smul, Real.norm_of_nonneg hδ.le]
    rw [hns] at hxy
    exact le_of_mul_le_mul_left (by linarith [(abs_le.1 hxy).2] :
      δ * ⟪v, g⟫ ≤ δ * (L * ‖WithLp.toLp p (WithLp.ofLp v)‖)) hδ
  · intro hsub x hx y hy
    have hbd (u v : EuclideanSpace ℝ d) (hu : u ∈ Ω) (hv : v ∈ Ω) :
        ψ u - ψ v ≤ L * ‖WithLp.toLp p (WithLp.ofLp (u - v))‖ := by
      obtain ⟨g, hg, -⟩ := exists_subgrad_euclidean_ite hΩ hψ hu
      have h1 := (mem_subdifferential_ite_iff (innerₗ (EuclideanSpace ℝ d)) hu).1 hg v hv
      rw [innerₗ_apply_apply, show ⟪v - u, g⟫ = -⟪u - v, g⟫ by rw [← neg_sub u v, inner_neg_left]]
        at h1
      have h2 := (piLp_norm_le_iff_forall_inner_le (p := p) (q := q) g hL).1 (hsub u hu g hg)
        (u - v)
      linarith
    have hneg : ‖WithLp.toLp p (WithLp.ofLp (y - x))‖ = ‖WithLp.toLp p (WithLp.ofLp (x - y))‖ := by
      rw [show WithLp.toLp p (WithLp.ofLp (y - x)) = -WithLp.toLp p (WithLp.ofLp (x - y)) from
        by ext i; simp, norm_neg]
    have hyx := hbd y x hy hx; rw [hneg] at hyx; exact abs_le.2 ⟨by linarith, hbd x y hx hy⟩

/-- **(S3) Global `ℓ_p`/`ℓ_q` Lipschitz characterization on `EuclideanSpace ℝ d`.** -/
theorem piLp_lipschitz_iff_forall_mem_subdifferential_coe {ψ : EuclideanSpace ℝ d → ℝ}
    (hψ : ConvexOn ℝ Set.univ ψ) {p q : ℝ≥0∞} [p.HolderConjugate q] {L : ℝ} (hL : 0 ≤ L) :
    (∀ x y : EuclideanSpace ℝ d, |ψ x - ψ y| ≤ L * ‖WithLp.toLp p (WithLp.ofLp (x - y))‖) ↔
      ∀ (x : EuclideanSpace ℝ d), ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ (ψ z : EReal)) x, ‖WithLp.toLp q (WithLp.ofLp g)‖ ≤ L := by
  classical
  simpa using piLp_lipschitzOn_iff_forall_mem_subdifferential_ite (Ω := Set.univ) isOpen_univ
    hψ (p := p) (q := q) hL

/-- **(S3) `(1, ∞)` specialization**: `ℓ_1`-Lipschitz on `Ω` iff `∀ i, |g i| ≤ L`. -/
theorem l1_lipschitzOn_iff_forall_mem_subdifferential_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ)
    {L : ℝ} (hL : 0 ≤ L) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ L * ∑ i : d, |x i - y i|) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ∀ i : d, |g i| ≤ L := by
  have h := piLp_lipschitzOn_iff_forall_mem_subdifferential_ite hΩ hψ (p := 1) (q := ∞) hL
  simp only [piLp_norm_one_eq_sum, PiLp.sub_apply, piLp_norm_top_le_iff _ hL] at h; exact h

/-- **(S3) `(2, 2)` specialization**: Euclidean `ℓ_2`-Lipschitz on `Ω` iff `‖g‖ ≤ L`. -/
theorem l2_lipschitzOn_iff_forall_mem_subdifferential_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ)
    {L : ℝ} (hL : 0 ≤ L) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ L * ‖x - y‖) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ‖g‖ ≤ L :=
  piLp_lipschitzOn_iff_forall_mem_subdifferential_ite hΩ hψ (p := 2) (q := 2) hL

/-- **(S3) `(∞, 1)` specialization**: `ℓ_∞`-Lipschitz on `Ω` iff `∑ i, |g i| ≤ L`. -/
theorem linfty_lipschitzOn_iff_forall_mem_subdifferential_ite {Ω : Set (EuclideanSpace ℝ d)}
    [DecidablePred (· ∈ Ω)] (hΩ : IsOpen Ω) {ψ : EuclideanSpace ℝ d → ℝ} (hψ : ConvexOn ℝ Ω ψ)
    {L : ℝ} (hL : 0 ≤ L) :
    (∀ x ∈ Ω, ∀ y ∈ Ω, |ψ x - ψ y| ≤ L * ‖WithLp.toLp ∞ (WithLp.ofLp (x - y))‖) ↔
      ∀ x ∈ Ω, ∀ g ∈ subdifferential (innerₗ (EuclideanSpace ℝ d))
        (fun z ↦ if z ∈ Ω then (ψ z : EReal) else ⊤) x, ∑ i : d, |g i| ≤ L := by
  have h := piLp_lipschitzOn_iff_forall_mem_subdifferential_ite hΩ hψ (p := ∞) (q := 1) hL
  simp only [piLp_norm_one_eq_sum] at h; exact h

end ShapeEuclidean

/-! ### Moreau envelope smooth approximation sandwich (Beck–Teboulle) -/

section MoreauSmoothing

private lemma convex_epigraph_coe_of_convexOn_univ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {ψ : E → ℝ} (hψ : ConvexOn ℝ Set.univ ψ) :
    Convex ℝ {p : E × ℝ | (ψ p.1 : EReal) ≤ p.2} := by
  classical simpa only [Set.mem_univ, ↓reduceIte] using convexOn_iff_convex_epigraph_ite.1 hψ

private lemma lowerSemicontinuous_coe_of_continuous {X : Type*} [TopologicalSpace X] {ψ : X → ℝ}
    (hcont : Continuous ψ) : LowerSemicontinuous (fun y ↦ (ψ y : EReal)) :=
  (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Beck–Teboulle single-subgradient approximation bound.** -/
theorem toReal_sub_moreauEnvelope_le_mul_norm_sq {φ : H → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0}
    (hτ : 0 < τ) {x g : H} (hg : g ∈ subdifferential (innerₗ H) φ x) :
    (φ x).toReal - moreauEnvelope φ τ x ≤ (τ : ℝ) / 2 * ‖g‖ ^ 2 := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; set p := proximalMap φ τ x
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hg
    (apply_proximalMap_ne_top hφ hconv hlsc hτ x)
  rw [innerₗ_apply_apply, show p - x = -(x - p) by abel, inner_neg_left] at hsub
  have henv := moreauEnvelope_eq_toReal_add_div hφ hconv hlsc hτ x
  have hsq : ‖(x - p) - (τ : ℝ) • g‖ ^ 2 / (2 * (τ : ℝ)) =
      ‖x - p‖ ^ 2 / (2 * (τ : ℝ)) - ⟪x - p, g⟫ + (τ : ℝ) / 2 * ‖g‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hτ'.le, mul_pow]
    field_simp
  linarith [show 0 ≤ ‖(x - p) - (τ : ℝ) • g‖ ^ 2 / (2 * (τ : ℝ)) by positivity]

/-- **Beck–Teboulle subgradient-distance approximation sandwich.** -/
theorem toReal_sub_moreauEnvelope_le_mul_infDist_sq {φ : H → EReal} (hφ : IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous φ) {τ : ℝ≥0}
    (hτ : 0 < τ) {x : H} (hne : (subdifferential (innerₗ H) φ x).Nonempty) :
    0 ≤ (φ x).toReal - moreauEnvelope φ τ x ∧ (φ x).toReal - moreauEnvelope φ τ x ≤
      (τ : ℝ) / 2 * Metric.infDist 0 (subdifferential (innerₗ H) φ x) ^ 2 := by
  obtain ⟨g₀, hg₀⟩ := hne; have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hlow : 0 ≤ (φ x).toReal - moreauEnvelope φ τ x :=
    sub_nonneg.2 (moreauEnvelope_le_toReal hφ hconv hlsc hτ (ne_top_of_mem_subdifferential _ hg₀))
  refine ⟨hlow, ?_⟩
  have hle_sqrt : Real.sqrt (((φ x).toReal - moreauEnvelope φ τ x) * (2 / (τ : ℝ))) ≤
      Metric.infDist 0 (subdifferential (innerₗ H) φ x) :=
    (Metric.le_infDist ⟨g₀, hg₀⟩).2 fun g hg ↦ by
      rw [dist_zero_left]
      have h1 := mul_le_mul_of_nonneg_right
        (toReal_sub_moreauEnvelope_le_mul_norm_sq hφ hconv hlsc hτ hg)
        (by positivity : (0 : ℝ) ≤ 2 / τ)
      rw [show (τ : ℝ) / 2 * ‖g‖ ^ 2 * (2 / (τ : ℝ)) = ‖g‖ ^ 2 by field_simp] at h1
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (norm_nonneg g))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_sqrt 2
  rw [Real.sq_sqrt (by positivity)] at hsq
  have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (τ : ℝ) / 2)
  rwa [show (τ : ℝ) / 2 * (((φ x).toReal - moreauEnvelope φ τ x) * (2 / (τ : ℝ))) =
    (φ x).toReal - moreauEnvelope φ τ x by field_simp] at h1

/-- `moreauEnvelope ψ τ⁻¹ x` is the least value of `y ↦ ψ y + (τ / 2) * ‖y - x‖ ^ 2`, uniquely
attained at `proximalMap ψ τ⁻¹ x`. -/
theorem isLeast_moreauEnvelope_inv_coe {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hcont : Continuous ψ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    IsLeast ((fun y : H ↦ ψ y + (τ : ℝ) / 2 * ‖y - x‖ ^ 2) '' Set.univ)
        (moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹ x) ∧
      ∀ y : H, ψ y + (τ : ℝ) / 2 * ‖y - x‖ ^ 2 = moreauEnvelope (fun z ↦ (ψ z : EReal)) τ⁻¹ x ↔
        y = proximalMap (fun z ↦ (ψ z : EReal)) τ⁻¹ x := by
  have hprop := isProper_coe ψ; have hconv := convex_epigraph_coe_of_convexOn_univ hψ
  have hlsc := lowerSemicontinuous_coe_of_continuous hcont
  have hτ_inv : 0 < τ⁻¹ := inv_pos.2 hτ; have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hpen (a b : H) : ‖a - b‖ ^ 2 / (2 * ((τ⁻¹ : ℝ≥0) : ℝ)) = (τ : ℝ) / 2 * ‖b - a‖ ^ 2 := by
    rw [norm_sub_rev a b, NNReal.coe_inv]; field_simp
  set p := proximalMap (fun z ↦ (ψ z : EReal)) τ⁻¹ x
  have hp_eq : ψ p + (τ : ℝ) / 2 * ‖p - x‖ ^ 2 = moreauEnvelope (fun z ↦ (ψ z : EReal)) τ⁻¹ x := by
    rw [moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ_inv x, EReal.toReal_coe, hpen]
  have hle_all (y : H) : moreauEnvelope (fun z ↦ (ψ z : EReal)) τ⁻¹ x + (τ : ℝ) / 2 * ‖y - p‖ ^ 2 ≤
      ψ y + (τ : ℝ) / 2 * ‖y - x‖ ^ 2 := by
    have h := moreauEnvelope_add_div_le_toReal_add_div hprop hconv hlsc hτ_inv x
      (EReal.coe_ne_top (ψ y))
    rwa [EReal.toReal_coe, hpen x y, hpen y p, norm_sub_rev p y] at h
  refine ⟨⟨⟨p, mem_univ p, hp_eq⟩, fun _ ⟨y, _, hy⟩ ↦
      by linarith [hy, hle_all y, (by positivity : 0 ≤ (τ : ℝ) / 2 * ‖y - p‖ ^ 2)]⟩,
    fun y ↦ ⟨fun hy ↦ sub_eq_zero.1 (norm_eq_zero.1 (by
      by_contra hne; have hpos : 0 < ‖y - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have : 0 < (τ : ℝ) / 2 * ‖y - p‖ ^ 2 := by positivity
      linarith [hle_all y])), fun hy ↦ hy ▸ hp_eq⟩⟩

/-- **Epigraph QP equivalence for Moreau smoothing.** -/
theorem isLeast_epigraph_moreauEnvelope_inv_coe {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hcont : Continuous ψ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    IsLeast ((fun q : H × ℝ ↦ q.2 + (τ : ℝ) / 2 * ‖q.1 - x‖ ^ 2) '' {q : H × ℝ | ψ q.1 ≤ q.2})
        (moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹ x) ∧
      ∀ q ∈ {q : H × ℝ | ψ q.1 ≤ q.2},
        q.2 + (τ : ℝ) / 2 * ‖q.1 - x‖ ^ 2 = moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹ x ↔
          q = (proximalMap (fun y ↦ (ψ y : EReal)) τ⁻¹ x,
            ψ (proximalMap (fun y ↦ (ψ y : EReal)) τ⁻¹ x)) := by
  obtain ⟨hleast, huniq⟩ := isLeast_moreauEnvelope_inv_coe hψ hcont hτ x
  set p := proximalMap (fun y ↦ (ψ y : EReal)) τ⁻¹ x; have hp_eq := (huniq p).2 rfl
  refine ⟨⟨⟨(p, ψ p), show ψ p ≤ ψ p from le_rfl, hp_eq⟩, fun _ ⟨⟨y, t⟩, hyt, hq⟩ ↦ ?_⟩,
    fun ⟨y, t⟩ hyt ↦ ⟨fun heq ↦ ?_, fun hq ↦ hq ▸ hp_eq⟩⟩
  · have hlb := hleast.2 ⟨y, mem_univ y, rfl⟩; have hyt' : ψ y ≤ t := hyt; linarith
  · have hlb := hleast.2 ⟨y, mem_univ y, rfl⟩; have hyt' : ψ y ≤ t := hyt
    have hyp : y = p := (huniq y).1 (by linarith); exact Prod.ext hyp (by subst hyp; linarith)

theorem convexOn_moreauEnvelope_inv_coe {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hcont : Continuous ψ) {τ : ℝ≥0} (hτ : 0 < τ) :
    ConvexOn ℝ Set.univ (moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹) :=
  convexOn_moreauEnvelope (isProper_coe ψ) (convex_epigraph_coe_of_convexOn_univ hψ)
    (lowerSemicontinuous_coe_of_continuous hcont) (inv_pos.2 hτ)

theorem hasGradientAt_moreauEnvelope_inv_coe {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hcont : Continuous ψ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    HasGradientAt (moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹)
      ((τ : ℝ) • (x - proximalMap (fun y ↦ (ψ y : EReal)) τ⁻¹ x)) x := by
  simpa only [NNReal.coe_inv, inv_inv] using hasGradientAt_moreauEnvelope (isProper_coe ψ)
    (convex_epigraph_coe_of_convexOn_univ hψ) (lowerSemicontinuous_coe_of_continuous hcont)
    (inv_pos.2 hτ) x

/-- **Beck–Teboulle smooth approximation sandwich for continuous convex `ψ : H → ℝ`.** -/
theorem sub_moreauEnvelope_inv_coe_sandwich {ψ : H → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hcont : Continuous ψ) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    0 ≤ ψ x - moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹ x ∧
      (∀ g ∈ subdifferential (innerₗ H) (fun y ↦ (ψ y : EReal)) x,
        ψ x - moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹ x ≤ ‖g‖ ^ 2 / (2 * (τ : ℝ))) ∧
      ((subdifferential (innerₗ H) (fun y ↦ (ψ y : EReal)) x).Nonempty →
        ψ x - moreauEnvelope (fun y ↦ (ψ y : EReal)) τ⁻¹ x ≤
          Metric.infDist 0 (subdifferential (innerₗ H) (fun y ↦ (ψ y : EReal)) x) ^ 2 /
            (2 * (τ : ℝ))) := by
  have hprop := isProper_coe ψ; have hconv := convex_epigraph_coe_of_convexOn_univ hψ
  have hlsc := lowerSemicontinuous_coe_of_continuous hcont; have hτ_inv : 0 < τ⁻¹ := inv_pos.2 hτ
  have hrew (a : ℝ) : ((τ⁻¹ : ℝ≥0) : ℝ) / 2 * a = a / (2 * (τ : ℝ)) := by rw [NNReal.coe_inv]; ring
  refine ⟨sub_nonneg.2 (by
      simpa using moreauEnvelope_le_toReal hprop hconv hlsc hτ_inv (EReal.coe_ne_top (ψ x))),
    fun g hg ↦ by simpa only [EReal.toReal_coe, hrew] using
      toReal_sub_moreauEnvelope_le_mul_norm_sq hprop hconv hlsc hτ_inv hg,
    fun hne ↦ by simpa only [EReal.toReal_coe, hrew] using
      (toReal_sub_moreauEnvelope_le_mul_infDist_sq hprop hconv hlsc hτ_inv hne).2⟩

/-- **Epigraph QP equivalence for Moreau smoothing of a max-affine envelope.** -/
theorem isLeast_epigraph_moreauEnvelope_inv_maxAffineFun {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    IsLeast ((fun q : H × ℝ ↦ q.2 + (τ : ℝ) / 2 * ‖q.1 - x‖ ^ 2) ''
        {q : H × ℝ | ∀ j ∈ s, θ j + ⟪ξ j, q.1 - X j⟫ ≤ q.2})
      (moreauEnvelope (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) τ⁻¹ x) := by
  rw [show {q : H × ℝ | ∀ j ∈ s, θ j + ⟪ξ j, q.1 - X j⟫ ≤ q.2} =
      {q : H × ℝ | maxAffineFun s hne θ ξ X q.1 ≤ q.2} from by ext ⟨y, t⟩; simp]
  exact (isLeast_epigraph_moreauEnvelope_inv_coe (convexOn_maxAffineFun hne θ ξ X)
    (continuous_maxAffineFun hne θ ξ X) hτ x).1

theorem hasGradientAt_moreauEnvelope_inv_maxAffineFun {ι : Type*} {s : Finset ι}
    (hne : s.Nonempty) (θ : ι → ℝ) (ξ X : ι → H) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    HasGradientAt (moreauEnvelope (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) τ⁻¹)
      ((τ : ℝ) • (x - proximalMap (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) τ⁻¹ x)) x :=
  hasGradientAt_moreauEnvelope_inv_coe (convexOn_maxAffineFun hne θ ξ X)
    (continuous_maxAffineFun hne θ ξ X) hτ x

/-- **Beck–Teboulle smooth approximation sandwich for a max-affine envelope.** -/
theorem sub_moreauEnvelope_inv_maxAffineFun_sandwich {ι : Type*} {s : Finset ι} (hne : s.Nonempty)
    (θ : ι → ℝ) (ξ X : ι → H) {L : ℝ} (hξ : ∀ j ∈ s, ‖ξ j‖ ≤ L) {τ : ℝ≥0} (hτ : 0 < τ) (x : H) :
    let φ := maxAffineFun s hne θ ξ X
    0 ≤ φ x - moreauEnvelope (fun y ↦ (φ y : EReal)) τ⁻¹ x ∧
      φ x - moreauEnvelope (fun y ↦ (φ y : EReal)) τ⁻¹ x ≤
        Metric.infDist 0 (subdifferential (innerₗ H) (fun y ↦ (φ y : EReal)) x) ^ 2 /
          (2 * (τ : ℝ)) ∧
      Metric.infDist 0 (subdifferential (innerₗ H) (fun y ↦ (φ y : EReal)) x) ^ 2 /
        (2 * (τ : ℝ)) ≤ L ^ 2 / (2 * (τ : ℝ)) := by
  have hsand := sub_moreauEnvelope_inv_coe_sandwich (convexOn_maxAffineFun hne θ ξ X)
    (continuous_maxAffineFun hne θ ξ X) hτ x
  refine ⟨hsand.1, hsand.2.2 (nonempty_subdifferential_coe_maxAffineFun hne θ ξ X x), ?_⟩
  obtain ⟨j, hj⟩ := nonempty_activeMaxAffineSet hne θ ξ X x
  have hdist_le : Metric.infDist 0
      (subdifferential (innerₗ H) (fun y ↦ (maxAffineFun s hne θ ξ X y : EReal)) x) ≤ L :=
    (Metric.infDist_le_dist_of_mem
      (mem_subdifferential_maxAffineFun_of_mem_activeMaxAffineSet hne θ ξ X hj)).trans
      (by rw [dist_zero_left]; exact hξ j (activeMaxAffineSet_subset hne θ ξ X x hj))
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ; gcongr; exact Metric.infDist_nonneg

end MoreauSmoothing

/-! ### Domain-authentic `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- **Positive witness on `EuclideanSpace ℝ (Fin 2)`.** `φ(x) = max (x 0) (-x 1)`. -/
theorem exists_maxAffineFun_shape_witness_fin2 :
    ∃ (θ : Fin 2 → ℝ) (ξ X : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let φ := maxAffineFun Finset.univ Finset.univ_nonempty θ ξ X
      ConvexOn ℝ Set.univ φ ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), x 0 ≤ y 0 → y 1 ≤ x 1 → φ x ≤ φ y) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), |φ x - φ y| ≤ ‖x - y‖) ∧ ξ 0 ≠ ξ 1 ∧
      subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun z ↦ (φ z : EReal)) 0 =
        convexHull ℝ {ξ 0, ξ 1} ∧
      0 ≤ φ 0 - moreauEnvelope (fun z ↦ (φ z : EReal)) 1 0 ∧
      φ 0 - moreauEnvelope (fun z ↦ (φ z : EReal)) 1 0 ≤ 1 / 2 := by
  let θ : Fin 2 → ℝ := 0; let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
  let ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ if j = 0 then EuclideanSpace.single 0 (1 : ℝ) else EuclideanSpace.single 1 (-1 : ℝ)
  let φ := maxAffineFun Finset.univ Finset.univ_nonempty θ ξ X
  have hξ_norm : ∀ j ∈ (Finset.univ : Finset (Fin 2)), ‖ξ j‖ ≤ (1 : ℝ) := fun j _ ↦ by
    fin_cases j <;> simp [ξ, EuclideanSpace.single, PiLp.norm_single]
  have hsub0 : subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun z ↦ (φ z : EReal)) 0 =
      convexHull ℝ {ξ 0, ξ 1} := by
    rw [subdifferential_coe_maxAffineFun_eq_convexHull,
      show activeMaxAffineSet Finset.univ Finset.univ_nonempty θ ξ X 0 = Finset.univ from by
        ext j; simp only [mem_activeMaxAffineSet_iff, Finset.mem_univ, true_and, θ, X,
          Pi.zero_apply, sub_zero, inner_zero_right, add_zero]
        rw [maxAffineFun_def, finsetSupFun_def]; simp]
    congr 1; ext v; simp only [Finset.coe_univ, image_univ, mem_range, mem_insert_iff,
      mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp [← hj],
      fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  have hmono : ∀ x y : EuclideanSpace ℝ (Fin 2), x 0 ≤ y 0 → y 1 ≤ x 1 → φ x ≤ φ y := by
    have hhalf (i : Fin 2) (s : ℝ) : Convex ℝ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ s * v i} :=
      fun u hu v hv a b ha hb _ ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
        nlinarith
    have hiff := (monotone_coords_iff_forall_mem_subdifferential_coe
      (convexOn_maxAffineFun Finset.univ_nonempty θ ξ X)
      (by simp : Disjoint ({(0 : Fin 2)} : Set (Fin 2)) {1})).2 fun x g hg ↦ by
        rw [subdifferential_coe_maxAffineFun_eq_convexHull] at hg
        have ⟨h0, h1⟩ : g ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ 1 * v 0} ∩
            {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ (-1) * v 1} :=
          convexHull_min (fun _ hv ↦ by
            rcases hv with ⟨j, _, rfl⟩; fin_cases j <;> simp [ξ, EuclideanSpace.single])
            ((hhalf 0 1).inter (hhalf 1 (-1))) hg
        simp only [mem_ofPred_eq] at h0 h1
        exact ⟨fun i hi ↦ by rw [mem_singleton_iff.1 hi]; linarith,
          fun i hi ↦ by rw [mem_singleton_iff.1 hi]; linarith⟩
    exact fun x y h0 h1 ↦ hiff x y (fun i hi ↦ by rw [mem_singleton_iff.1 hi]; exact h0)
      (fun i hi ↦ by rw [mem_singleton_iff.1 hi]; exact h1)
      (fun i h0' h1' ↦ by fin_cases i <;> simp_all)
  have hlip : ∀ x y : EuclideanSpace ℝ (Fin 2), |φ x - φ y| ≤ ‖x - y‖ := fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using
      (lipschitzWith_maxAffineFun Finset.univ_nonempty θ ξ X (L := 1) hξ_norm).dist_le_mul x y
  have hsand := sub_moreauEnvelope_inv_maxAffineFun_sandwich Finset.univ_nonempty θ ξ X
    hξ_norm zero_lt_one 0
  exact ⟨θ, ξ, X, convexOn_maxAffineFun Finset.univ_nonempty θ ξ X, hmono, hlip,
    fun h ↦ by have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [ξ,
      EuclideanSpace.single] at h0,
    hsub0, by simpa using hsand.1, by simpa using hsand.2.1.trans hsand.2.2⟩

/-- **Negative witness on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem exists_shape_constraint_failure_fin2 :
    ∃ ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ Set.univ ψ₁ ∧ ConvexOn ℝ Set.univ ψ₂ ∧
      (¬ ∀ x y : EuclideanSpace ℝ (Fin 2), x 0 ≤ y 0 → y 1 ≤ x 1 → ψ₁ x ≤ ψ₁ y) ∧
      (¬ ∀ x y : EuclideanSpace ℝ (Fin 2), |ψ₂ x - ψ₂ y| ≤ ‖x - y‖) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hcv (c : ℝ) : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ c * x 0) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  refine ⟨fun x ↦ (-1 : ℝ) * x 0, fun x ↦ 2 * x 0, hcv (-1), hcv 2, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := h 0 e₀ (by simp [e₀, EuclideanSpace.single]) (by simp [e₀, EuclideanSpace.single])
    simp [e₀, EuclideanSpace.single] at hle; linarith
  · have hle := h e₀ 0; simp [e₀, EuclideanSpace.single, PiLp.norm_single] at hle

end Witnesses

end TauCeti

end

end
