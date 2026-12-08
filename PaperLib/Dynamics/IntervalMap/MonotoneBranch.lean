module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Monotone Branch Neighborhoods, Unimodal Critical Preimages, and Affine Branch Pullbacks

This module formalizes monotonicity on subsets of preorders, the standard tent map and symmetric
unimodal maps on $[0, 1]$, maximal convex monotone branch neighborhoods $U_n(x)$ and branch radii
$R_n(x)$, countability and Hausdorff dimension invariance of critical preimage sets, piecewise
affine branch pullbacks on closed intervals, and combinatorial two-step index progression.

## Main declarations

- `Dynamics.IsMonotoneOnSet`, `Dynamics.tentMap`, `Dynamics.IsSymmetricUnimodal`,
  `Dynamics.preimageCriticalSet`: subset monotonicity (`MonotoneOn` or `AntitoneOn`), the standard
  tent map $1 - |2x - 1|$, symmetric unimodal interval maps, and critical preimage sets.
- `Dynamics.monotoneNeighborhood`, `Dynamics.isMonotoneOnSet_monotoneNeighborhood`,
  `Dynamics.convex_monotoneNeighborhood`, `Dynamics.monotoneBranchRadius`,
  `Dynamics.monotoneBranchRadius_le_one`, `Dynamics.le_monotoneBranchRadius_of_Icc_subset`:
  maximal branch-compatible convex monotone neighborhoods $U_n(x) \subseteq [0, 1]$ on which
  $f^n$ is monotone, and branch radius bounds $R_n(x) \le 1$ and $R_n(x) \ge (b - a) / 2$.
- `Dynamics.IsSymmetricUnimodal.countable_preimageCriticalSet_inter_Icc`,
  `Dynamics.dimH_sdiff_countable`, `Dynamics.dimH_Icc_eq_one`,
  `Dynamics.IsSymmetricUnimodal.dimH_Icc_sdiff_preimageCriticalSet`: countability of critical
  preimages and Hausdorff dimension invariance under removing countable subsets.
- `Dynamics.IsAffineOnIcc`, `Dynamics.IsAffineOnIcc.image_Icc_eq_uIcc`,
  `Dynamics.IsAffineOnIcc.exists_sub_Icc_of_subset_uIcc`,
  `Dynamics.eventually_ge_of_step_or_two_step`: affine branches with non-zero slope on $[a, b]$,
  subinterval pullbacks, and two-step index progression.

## Source correspondence

- `sec:monotone-branch-neighborhood`: module overview
- `def:monotone-neighborhood-and-radius`: `Dynamics.IsMonotoneOnSet`,
  `Dynamics.isMonotoneOnSet_def`, `Dynamics.isMonotoneOnSet_iff`, `Dynamics.IsMonotoneOnSet.mono`,
  `Dynamics.IsMonotoneOnSet.comp`, `Dynamics.isMonotoneOnSet_id`,
  `Dynamics.isMonotoneOnSet_const`, `Dynamics.isMonotoneOnSet_of_subsingleton`,
  `Dynamics.isMonotoneOnSet_singleton`, `Dynamics.isMonotoneOnSet_mul_two`, `Dynamics.tentMap`,
  `Dynamics.tentMap_def`, `Dynamics.tentMap_apply`, `Dynamics.tentMap_zero`,
  `Dynamics.tentMap_one`, `Dynamics.tentMap_half`, `Dynamics.tentMap_one_sub`,
  `Dynamics.mapsTo_tentMap_Icc`, `Dynamics.continuous_tentMap`,
  `Dynamics.strictMonoOn_tentMap_left`, `Dynamics.strictAntiOn_tentMap_right`,
  `Dynamics.not_isMonotoneOnSet_tentMap_Icc`, `Dynamics.exists_isMonotoneOnSet`,
  `Dynamics.exists_not_isMonotoneOnSet`, `Dynamics.IsSymmetricUnimodal`,
  `Dynamics.isSymmetricUnimodal_def`, `Dynamics.isSymmetricUnimodal_iff`,
  `Dynamics.IsSymmetricUnimodal.continuousOn`, `Dynamics.IsSymmetricUnimodal.mapsTo_Icc`,
  `Dynamics.IsSymmetricUnimodal.map_zero`, `Dynamics.IsSymmetricUnimodal.map_one_sub`,
  `Dynamics.IsSymmetricUnimodal.map_one`, `Dynamics.IsSymmetricUnimodal.strictMonoOn_left`,
  `Dynamics.IsSymmetricUnimodal.strictAntiOn_right`, `Dynamics.isSymmetricUnimodal_tentMap`,
  `Dynamics.not_isSymmetricUnimodal_id`, `Dynamics.exists_isSymmetricUnimodal`,
  `Dynamics.exists_not_isSymmetricUnimodal`, `Dynamics.preimageCriticalSet`,
  `Dynamics.preimageCriticalSet_def`, `Dynamics.mem_preimageCriticalSet_iff`,
  `Dynamics.monotoneNeighborhood`, `Dynamics.monotoneNeighborhood_def`,
  `Dynamics.mem_monotoneNeighborhood_iff`, `Dynamics.monotoneBranchRadius`,
  `Dynamics.monotoneBranchRadius_def`, `Dynamics.monotoneBranchRadius_const_zero_succ`
- `prop:monotone-branch-and-countable-preimages`: `Dynamics.subset_monotoneNeighborhood`,
  `Dynamics.monotoneNeighborhood_subset_Icc`, `Dynamics.convex_monotoneNeighborhood`,
  `Dynamics.isMonotoneOnSet_monotoneNeighborhood`, `Dynamics.self_mem_monotoneNeighborhood`,
  `Dynamics.monotoneNeighborhood_eq_empty_of_notMem`,
  `Dynamics.monotoneNeighborhood_eq_Icc_of_isMonotoneOnSet`,
  `Dynamics.subset_monotoneNeighborhood_of_strictMonoOn`,
  `Dynamics.subset_monotoneNeighborhood_of_strictAntiOn`,
  `Dynamics.monotoneNeighborhood_zero_of_mem`, `Dynamics.monotoneNeighborhood_id_of_mem`,
  `Dynamics.monotoneNeighborhood_const_of_mem`,
  `Dynamics.monotoneNeighborhood_tentMap_one_half`,
  `Dynamics.monotoneNeighborhood_tentMap_one_of_mem_Ico`,
  `Dynamics.monotoneNeighborhood_tentMap_one_of_mem_Ioc`,
  `Dynamics.image_monotoneNeighborhood_subset_Icc`,
  `Dynamics.zero_mem_lowerBounds_image_monotoneNeighborhood`,
  `Dynamics.one_mem_upperBounds_image_monotoneNeighborhood`,
  `Dynamics.bddBelow_image_monotoneNeighborhood`, `Dynamics.bddAbove_image_monotoneNeighborhood`,
  `Dynamics.monotoneBranchRadius_nonneg`, `Dynamics.monotoneBranchRadius_zero_of_mem`,
  `Dynamics.monotoneBranchRadius_const_succ_of_mem`,
  `Dynamics.monotoneBranchRadius_tentMap_one_half`, `Dynamics.monotoneBranchRadius_le_one`,
  `Dynamics.le_monotoneBranchRadius_of_Icc_subset`,
  `Dynamics.le_monotoneBranchRadius_of_mapsTo_of_Icc_subset`,
  `Dynamics.IsSymmetricUnimodal.countable_preimage_inter_Icc`,
  `Dynamics.IsSymmetricUnimodal.countable_preimage_iterate_inter_Icc`,
  `Dynamics.IsSymmetricUnimodal.countable_preimageCriticalSet_inter_Icc`,
  `Dynamics.dimH_sdiff_countable`, `Dynamics.dimH_Icc_eq_one`,
  `Dynamics.dimH_sdiff_countable_eq_one_of_Icc_subset`,
  `Dynamics.dimH_sdiff_countable_eq_dimH_Icc_of_subset`,
  `Dynamics.IsSymmetricUnimodal.dimH_Icc_sdiff_preimageCriticalSet`
- `def:affine-branch-and-ifs`: `Dynamics.IsAffineOnIcc`, `Dynamics.isAffineOnIcc_def`,
  `Dynamics.isAffineOnIcc_iff`, `Dynamics.isAffineOnIcc_id`, `Dynamics.isAffineOnIcc_mul_two`,
  `Dynamics.exists_isAffineOnIcc`, `Dynamics.not_isAffineOnIcc_const_zero`,
  `Dynamics.exists_not_isAffineOnIcc`
- `prop:affine-branch-and-step-progression`: `Dynamics.IsAffineOnIcc.continuousOn`,
  `Dynamics.IsAffineOnIcc.isMonotoneOnSet`,
  `Dynamics.IsAffineOnIcc.Icc_subset_monotoneNeighborhood`, `Dynamics.IsAffineOnIcc.mono`,
  `Dynamics.IsAffineOnIcc.mem_uIcc`, `Dynamics.IsAffineOnIcc.uIcc_subset_image`,
  `Dynamics.IsAffineOnIcc.image_Icc_eq_uIcc`, `Dynamics.IsAffineOnIcc.comp`,
  `Dynamics.IsAffineOnIcc.exists_sub_Icc_of_subset_uIcc`, `Dynamics.IsAffineOnIcc.comp_of_uIcc_eq`,
  `Dynamics.uIcc_apply_eq_of_uIcc_eq_Icc`, `Dynamics.exists_ge_of_step_or_two_step`,
  `Dynamics.eventually_ge_of_step_or_two_step`
-/

@[expose] public section

namespace Dynamics

section MonotoneOnSet

open Set

/-- A map $f : \alpha \to \beta$ between preorders is monotone on $J \subseteq \alpha$ if it is
either nondecreasing (`MonotoneOn`) or nonincreasing (`AntitoneOn`) on $J$. -/
def IsMonotoneOnSet {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (J : Set α) : Prop :=
  MonotoneOn f J ∨ AntitoneOn f J

/-- Explicit unfolding equation for `Dynamics.IsMonotoneOnSet`. -/
lemma isMonotoneOnSet_def {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (J : Set α) :
    IsMonotoneOnSet f J = (MonotoneOn f J ∨ AntitoneOn f J) :=
  rfl

/-- Characterization of `Dynamics.IsMonotoneOnSet` as `MonotoneOn` or `AntitoneOn`. -/
@[simp, grind =]
lemma isMonotoneOnSet_iff {α β : Type*} [Preorder α] [Preorder β] {f : α → β} {J : Set α} :
    IsMonotoneOnSet f J ↔ MonotoneOn f J ∨ AntitoneOn f J :=
  Iff.rfl

/-- Subset monotonicity is preserved under restriction to $J_1 \subseteq J_2$. -/
lemma IsMonotoneOnSet.mono {α β : Type*} [Preorder α] [Preorder β] {f : α → β} {J₁ J₂ : Set α}
    (hf : IsMonotoneOnSet f J₂) (hJ : J₁ ⊆ J₂) : IsMonotoneOnSet f J₁ :=
  hf.imp (fun h ↦ h.mono hJ) (fun h ↦ h.mono hJ)

/-- Subset monotonicity is preserved under composition when $f(J_1) \subseteq J_2$. -/
lemma IsMonotoneOnSet.comp {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    {g : β → γ} {f : α → β} {J₁ : Set α} {J₂ : Set β}
    (hg : IsMonotoneOnSet g J₂) (hf : IsMonotoneOnSet f J₁) (hm : MapsTo f J₁ J₂) :
    IsMonotoneOnSet (g ∘ f) J₁ := by
  rcases hg with hg | hg <;> rcases hf with hf | hf
  · exact Or.inl (hg.comp hf hm)
  · exact Or.inr fun x hx y hy hxy ↦ hg (hm hy) (hm hx) (hf hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hg (hm hx) (hm hy) (hf hx hy hxy)
  · exact Or.inl (hg.comp hf hm)

/-- The identity map on any preorder is monotone on every subset $J$. -/
lemma isMonotoneOnSet_id {α : Type*} [Preorder α] (J : Set α) : IsMonotoneOnSet (id : α → α) J :=
  Or.inl monotoneOn_id

/-- Every constant map between preorders is monotone on every subset $J$. -/
lemma isMonotoneOnSet_const {α β : Type*} [Preorder α] [Preorder β] (c : β) (J : Set α) :
    IsMonotoneOnSet (fun _ : α ↦ c) J :=
  Or.inl monotoneOn_const

/-- Every map between preorders is monotone on any subsingleton subset $J$. -/
lemma isMonotoneOnSet_of_subsingleton {α β : Type*} [Preorder α] [Preorder β] (f : α → β)
    {J : Set α} (hJ : J.Subsingleton) : IsMonotoneOnSet f J :=
  Or.inl fun _ ha _ hb _ ↦ by rw [hJ ha hb]

/-- Every map between preorders is monotone on any singleton $\{x\}$. -/
lemma isMonotoneOnSet_singleton {α β : Type*} [Preorder α] [Preorder β] (f : α → β) (x : α) :
    IsMonotoneOnSet f ({x} : Set α) :=
  isMonotoneOnSet_of_subsingleton f subsingleton_singleton

end MonotoneOnSet

section TentAndSymmetricUnimodal

open Set

/-- The doubling map $x \mapsto 2x$ on $\mathbb{R}$ is monotone on every subset $J$. -/
lemma isMonotoneOnSet_mul_two (J : Set ℝ) : IsMonotoneOnSet (fun x : ℝ ↦ 2 * x) J :=
  Or.inl fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy (by norm_num)

/-- The standard tent map $T(x) = 1 - |2x - 1|$ on $\mathbb{R}$. -/
def tentMap (x : ℝ) : ℝ := 1 - |2 * x - 1|

/-- Explicit unfolding equation for `Dynamics.tentMap`. -/
lemma tentMap_def : tentMap = fun x : ℝ ↦ 1 - |2 * x - 1| := rfl

/-- Pointwise formula for `Dynamics.tentMap`. -/
@[simp, grind =]
lemma tentMap_apply (x : ℝ) : tentMap x = 1 - |2 * x - 1| := rfl

/-- Value of `Dynamics.tentMap` at $0$. -/
lemma tentMap_zero : tentMap 0 = 0 := by norm_num

/-- Value of `Dynamics.tentMap` at $1$. -/
lemma tentMap_one : tentMap 1 = 0 := by norm_num

/-- Peak value of `Dynamics.tentMap` at the critical point $1 / 2$. -/
lemma tentMap_half : tentMap (1 / 2) = 1 := by norm_num

/-- Reflection symmetry $T(1 - x) = T(x)$ of `Dynamics.tentMap`. -/
lemma tentMap_one_sub (x : ℝ) : tentMap (1 - x) = tentMap x := by
  have h : 2 * (1 - x) - 1 = -(2 * x - 1) := by ring
  rw [tentMap_apply, tentMap_apply, h, abs_neg]

/-- `Dynamics.tentMap` maps $[0, 1]$ into $[0, 1]$. -/
lemma mapsTo_tentMap_Icc : MapsTo tentMap (Icc 0 1) (Icc 0 1) := by
  rintro x ⟨hx0, hx1⟩
  have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨sub_nonneg.mpr habs, sub_le_self 1 (abs_nonneg _)⟩

/-- `Dynamics.tentMap` is continuous on $\mathbb{R}$. -/
lemma continuous_tentMap : Continuous tentMap := by
  rw [tentMap_def]
  exact continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const).abs

/-- `Dynamics.tentMap` is strictly increasing on $[0, 1 / 2]$. -/
lemma strictMonoOn_tentMap_left : StrictMonoOn tentMap (Icc 0 (1 / 2)) := by
  rintro x ⟨_, hx⟩ y ⟨_, hy⟩ hxy
  rw [tentMap_apply, tentMap_apply, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

/-- `Dynamics.tentMap` is strictly decreasing on $[1 / 2, 1]$. -/
lemma strictAntiOn_tentMap_right : StrictAntiOn tentMap (Icc (1 / 2) 1) := by
  rintro x ⟨hx, _⟩ y ⟨hy, _⟩ hxy
  rw [tentMap_apply, tentMap_apply, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

/-- `Dynamics.tentMap` is neither nondecreasing nor nonincreasing on $[0, 1]$. -/
lemma not_isMonotoneOnSet_tentMap_Icc : ¬ IsMonotoneOnSet tentMap (Icc 0 1) := by
  rintro (hmono | hanti)
  · have h := hmono ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    norm_num [tentMap_def] at h
  · have h := hanti ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num [tentMap_def] at h

/-- Positive witness for `Dynamics.IsMonotoneOnSet` on a nontrivial subset of $\mathbb{R}$. -/
lemma exists_isMonotoneOnSet :
    ∃ (f : ℝ → ℝ) (J : Set ℝ), J.Nontrivial ∧ IsMonotoneOnSet f J :=
  ⟨fun x ↦ 2 * x, Icc 0 1, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩,
    isMonotoneOnSet_mul_two (Icc 0 1)⟩

/-- Negative witness for `Dynamics.IsMonotoneOnSet` on a nontrivial subset of $\mathbb{R}$. -/
lemma exists_not_isMonotoneOnSet :
    ∃ (f : ℝ → ℝ) (J : Set ℝ), J.Nontrivial ∧ ¬ IsMonotoneOnSet f J :=
  ⟨tentMap, Icc 0 1, ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, zero_ne_one⟩,
    not_isMonotoneOnSet_tentMap_Icc⟩

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is symmetric unimodal on $[0, 1]$ if it is continuous on
$[0, 1]$, maps $[0, 1]$ into $[0, 1]$, satisfies $f(0) = 0$ and $f(1 - x) = f(x)$ on $[0, 1]$, is
strictly increasing on $[0, 1 / 2]$, and is strictly decreasing on $[1 / 2, 1]$. -/
def IsSymmetricUnimodal (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧ f 0 = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x) ∧
    StrictMonoOn f (Icc 0 (1 / 2)) ∧ StrictAntiOn f (Icc (1 / 2) 1)

/-- Explicit unfolding equation for `Dynamics.IsSymmetricUnimodal`. -/
lemma isSymmetricUnimodal_def (f : ℝ → ℝ) :
    IsSymmetricUnimodal f =
      (ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧ f 0 = 0 ∧
        (∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x) ∧
        StrictMonoOn f (Icc 0 (1 / 2)) ∧ StrictAntiOn f (Icc (1 / 2) 1)) :=
  rfl

/-- Logical characterization of `Dynamics.IsSymmetricUnimodal`. -/
@[simp, grind =]
lemma isSymmetricUnimodal_iff {f : ℝ → ℝ} :
    IsSymmetricUnimodal f ↔
      ContinuousOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧ f 0 = 0 ∧
        (∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = f x) ∧
        StrictMonoOn f (Icc 0 (1 / 2)) ∧ StrictAntiOn f (Icc (1 / 2) 1) :=
  Iff.rfl

/-- Continuity on $[0, 1]$ of a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.continuousOn {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) :
    ContinuousOn f (Icc 0 1) := hf.1

/-- Forward invariance of $[0, 1]$ under a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.mapsTo_Icc {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) :
    MapsTo f (Icc 0 1) (Icc 0 1) := hf.2.1

/-- Vanishing at $0$ of a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.map_zero {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) : f 0 = 0 := hf.2.2.1

/-- Reflection symmetry $f(1 - x) = f(x)$ on $[0, 1]$ for a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.map_one_sub {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) {x : ℝ}
    (hx : x ∈ Icc 0 1) : f (1 - x) = f x :=
  hf.2.2.2.1 x hx

/-- Vanishing at $1$ of a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.map_one {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) : f 1 = 0 := by
  have h := hf.map_one_sub ⟨zero_le_one, le_rfl⟩
  rw [sub_self, hf.map_zero] at h
  exact h.symm

/-- Strict monotonicity on $[0, 1 / 2]$ of a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.strictMonoOn_left {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) :
    StrictMonoOn f (Icc 0 (1 / 2)) := hf.2.2.2.2.1

/-- Strict antitonicity on $[1 / 2, 1]$ of a symmetric unimodal map. -/
lemma IsSymmetricUnimodal.strictAntiOn_right {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f) :
    StrictAntiOn f (Icc (1 / 2) 1) := hf.2.2.2.2.2

/-- The standard tent map is symmetric unimodal on $[0, 1]$. -/
lemma isSymmetricUnimodal_tentMap : IsSymmetricUnimodal tentMap :=
  ⟨continuous_tentMap.continuousOn, mapsTo_tentMap_Icc, tentMap_zero,
    fun x _ ↦ tentMap_one_sub x, strictMonoOn_tentMap_left, strictAntiOn_tentMap_right⟩

/-- The identity map on $\mathbb{R}$ is not symmetric unimodal on $[0, 1]$. -/
lemma not_isSymmetricUnimodal_id : ¬ IsSymmetricUnimodal id := by
  intro hf
  have h := hf.map_one
  norm_num at h

/-- Positive witness for `Dynamics.IsSymmetricUnimodal`. -/
lemma exists_isSymmetricUnimodal : ∃ f : ℝ → ℝ, IsSymmetricUnimodal f :=
  ⟨tentMap, isSymmetricUnimodal_tentMap⟩

/-- Negative witness for `Dynamics.IsSymmetricUnimodal`. -/
lemma exists_not_isSymmetricUnimodal : ∃ f : ℝ → ℝ, ¬ IsSymmetricUnimodal f :=
  ⟨id, not_isSymmetricUnimodal_id⟩

/-- The critical preimage set $\bigcup_{n \ge 0} f^{-n}(\{1 / 2\})$ of $f : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def preimageCriticalSet (f : ℝ → ℝ) : Set ℝ :=
  ⋃ n : ℕ, f^[n] ⁻¹' {(1 / 2 : ℝ)}

/-- Explicit unfolding equation for `Dynamics.preimageCriticalSet`. -/
lemma preimageCriticalSet_def (f : ℝ → ℝ) :
    preimageCriticalSet f = ⋃ n : ℕ, f^[n] ⁻¹' {(1 / 2 : ℝ)} :=
  rfl

/-- Membership in `Dynamics.preimageCriticalSet` holds iff some iterate hits $1 / 2$. -/
@[simp, grind =]
lemma mem_preimageCriticalSet_iff {f : ℝ → ℝ} {x : ℝ} :
    x ∈ preimageCriticalSet f ↔ ∃ n : ℕ, f^[n] x = 1 / 2 := by
  simp [preimageCriticalSet_def]

end TentAndSymmetricUnimodal

section MonotoneBranch

open Set
open scoped Topology

private lemma monotoneOn_union_of_convex {g : ℝ → ℝ} {J₁ J₂ : Set ℝ} {x : ℝ}
    (hJ₁ : Convex ℝ J₁) (hJ₂ : Convex ℝ J₂) (hx₁ : x ∈ J₁) (hx₂ : x ∈ J₂)
    (hg₁ : MonotoneOn g J₁) (hg₂ : MonotoneOn g J₂) :
    MonotoneOn g (J₁ ∪ J₂) := by
  intro y₁ hy₁ y₂ hy₂ hle
  rcases hy₁ with hy₁ | hy₁ <;> rcases hy₂ with hy₂ | hy₂
  · exact hg₁ hy₁ hy₂ hle
  · rcases le_total y₁ x with h1x | hx1
    · rcases le_total x y₂ with hx2 | h2x
      · exact (hg₁ hy₁ hx₁ h1x).trans (hg₂ hx₂ hy₂ hx2)
      · exact hg₁ hy₁ ((convex_iff_ordConnected.mp hJ₁).out hy₁ hx₁ ⟨hle, h2x⟩) hle
    · exact hg₂ ((convex_iff_ordConnected.mp hJ₂).out hx₂ hy₂ ⟨hx1, hle⟩) hy₂ hle
  · rcases le_total y₁ x with h1x | hx1
    · rcases le_total x y₂ with hx2 | h2x
      · exact (hg₂ hy₁ hx₂ h1x).trans (hg₁ hx₁ hy₂ hx2)
      · exact hg₂ hy₁ ((convex_iff_ordConnected.mp hJ₂).out hy₁ hx₂ ⟨hle, h2x⟩) hle
    · exact hg₁ ((convex_iff_ordConnected.mp hJ₁).out hx₁ hy₂ ⟨hx1, hle⟩) hy₂ hle
  · exact hg₂ hy₁ hy₂ hle

private lemma antitoneOn_union_of_convex {g : ℝ → ℝ} {J₁ J₂ : Set ℝ} {x : ℝ}
    (hJ₁ : Convex ℝ J₁) (hJ₂ : Convex ℝ J₂) (hx₁ : x ∈ J₁) (hx₂ : x ∈ J₂)
    (hg₁ : AntitoneOn g J₁) (hg₂ : AntitoneOn g J₂) :
    AntitoneOn g (J₁ ∪ J₂) := by
  intro y₁ hy₁ y₂ hy₂ hle
  rcases hy₁ with hy₁ | hy₁ <;> rcases hy₂ with hy₂ | hy₂
  · exact hg₁ hy₁ hy₂ hle
  · rcases le_total y₁ x with h1x | hx1
    · rcases le_total x y₂ with hx2 | h2x
      · exact (hg₂ hx₂ hy₂ hx2).trans (hg₁ hy₁ hx₁ h1x)
      · exact hg₁ hy₁ ((convex_iff_ordConnected.mp hJ₁).out hy₁ hx₁ ⟨hle, h2x⟩) hle
    · exact hg₂ ((convex_iff_ordConnected.mp hJ₂).out hx₂ hy₂ ⟨hx1, hle⟩) hy₂ hle
  · rcases le_total y₁ x with h1x | hx1
    · rcases le_total x y₂ with hx2 | h2x
      · exact (hg₁ hx₁ hy₂ hx2).trans (hg₂ hy₁ hx₂ h1x)
      · exact hg₂ hy₁ ((convex_iff_ordConnected.mp hJ₂).out hy₁ hx₂ ⟨hle, h2x⟩) hle
    · exact hg₁ ((convex_iff_ordConnected.mp hJ₁).out hx₁ hy₂ ⟨hx1, hle⟩) hy₂ hle
  · exact hg₂ hy₁ hy₂ hle

private def nondecreasingBranch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Set ℝ :=
  ⋃ (J : Set ℝ) (_ : J ⊆ Icc 0 1 ∧ Convex ℝ J ∧ x ∈ J ∧ MonotoneOn f^[n] J), J

private def nonincreasingBranch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Set ℝ :=
  ⋃ (J : Set ℝ) (_ : J ⊆ Icc 0 1 ∧ Convex ℝ J ∧ x ∈ J ∧ AntitoneOn f^[n] J), J

private lemma subset_nondecreasingBranch {f : ℝ → ℝ} {n : ℕ} {x : ℝ} {J : Set ℝ}
    (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J) (hx : x ∈ J)
    (hmono : MonotoneOn f^[n] J) : J ⊆ nondecreasingBranch f n x :=
  fun _ hy ↦ mem_iUnion₂.mpr ⟨J, ⟨hJ_sub, hJ_conv, hx, hmono⟩, hy⟩

private lemma subset_nonincreasingBranch {f : ℝ → ℝ} {n : ℕ} {x : ℝ} {J : Set ℝ}
    (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J) (hx : x ∈ J)
    (hanti : AntitoneOn f^[n] J) : J ⊆ nonincreasingBranch f n x :=
  fun _ hy ↦ mem_iUnion₂.mpr ⟨J, ⟨hJ_sub, hJ_conv, hx, hanti⟩, hy⟩

private lemma nondecreasingBranch_subset_Icc (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    nondecreasingBranch f n x ⊆ Icc 0 1 :=
  iUnion₂_subset fun _ hJ ↦ hJ.1

private lemma convex_nondecreasingBranch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    Convex ℝ (nondecreasingBranch f n x) := by
  rw [convex_iff_ordConnected]
  refine ⟨fun y₁ hy₁ y₂ hy₂ z hz ↦ ?_⟩
  obtain ⟨J₁, ⟨hJ₁_sub, hJ₁_conv, hx₁, hJ₁_mono⟩, hy₁J⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨J₂, ⟨hJ₂_sub, hJ₂_conv, hx₂, hJ₂_mono⟩, hy₂J⟩ := mem_iUnion₂.mp hy₂
  rcases le_total z x with hzx | hxz
  · exact subset_nondecreasingBranch hJ₁_sub hJ₁_conv hx₁ hJ₁_mono
      ((convex_iff_ordConnected.mp hJ₁_conv).out hy₁J hx₁ ⟨hz.1, hzx⟩)
  · exact subset_nondecreasingBranch hJ₂_sub hJ₂_conv hx₂ hJ₂_mono
      ((convex_iff_ordConnected.mp hJ₂_conv).out hx₂ hy₂J ⟨hxz, hz.2⟩)

private lemma monotoneOn_nondecreasingBranch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    MonotoneOn f^[n] (nondecreasingBranch f n x) := by
  intro y₁ hy₁ y₂ hy₂ hle
  obtain ⟨J₁, ⟨_, hJ₁_conv, hx₁, hJ₁_mono⟩, hy₁J⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨J₂, ⟨_, hJ₂_conv, hx₂, hJ₂_mono⟩, hy₂J⟩ := mem_iUnion₂.mp hy₂
  exact monotoneOn_union_of_convex hJ₁_conv hJ₂_conv hx₁ hx₂ hJ₁_mono hJ₂_mono
    (Or.inl hy₁J) (Or.inr hy₂J) hle

private lemma antitoneOn_nonincreasingBranch (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    AntitoneOn f^[n] (nonincreasingBranch f n x) := by
  intro y₁ hy₁ y₂ hy₂ hle
  obtain ⟨J₁, ⟨_, hJ₁_conv, hx₁, hJ₁_anti⟩, hy₁J⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨J₂, ⟨_, hJ₂_conv, hx₂, hJ₂_anti⟩, hy₂J⟩ := mem_iUnion₂.mp hy₂
  exact antitoneOn_union_of_convex hJ₁_conv hJ₂_conv hx₁ hx₂ hJ₁_anti hJ₂_anti
    (Or.inl hy₁J) (Or.inr hy₂J) hle

/-- Maximal branch-compatible convex neighborhood $U_n(x) \subseteq [0, 1]$ of $x \in \mathbb{R}$
on which $f^n$ is monotone (`Dynamics.IsMonotoneOnSet`). It is the union of all convex subsets
$J \subseteq [0, 1]$ containing $x$ on which $f^n$ is monotone and compatible with every convex
monotone subset $K \subseteq [0, 1]$ containing $x$ (meaning $f^n$ remains monotone on
$J \cup K$). Equivalently, $U_n(x)$ is the unique maximal convex monotone branch containing $x$
when one exists, and the intersection of the maximal nondecreasing and nonincreasing branches
otherwise, so $f^n$ is always monotone on $U_n(x)$. -/
def monotoneNeighborhood (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : Set ℝ :=
  ⋃ (J : Set ℝ) (_ : J ⊆ Icc 0 1 ∧ Convex ℝ J ∧ x ∈ J ∧ IsMonotoneOnSet f^[n] J ∧
    ∀ K : Set ℝ, K ⊆ Icc 0 1 → Convex ℝ K → x ∈ K → IsMonotoneOnSet f^[n] K →
      IsMonotoneOnSet f^[n] (J ∪ K)), J

/-- Explicit unfolding equation for `Dynamics.monotoneNeighborhood`. -/
lemma monotoneNeighborhood_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    monotoneNeighborhood f n x =
      ⋃ (J : Set ℝ) (_ : J ⊆ Icc 0 1 ∧ Convex ℝ J ∧ x ∈ J ∧ IsMonotoneOnSet f^[n] J ∧
        ∀ K : Set ℝ, K ⊆ Icc 0 1 → Convex ℝ K → x ∈ K → IsMonotoneOnSet f^[n] K →
          IsMonotoneOnSet f^[n] (J ∪ K)), J :=
  rfl

/-- Membership characterization for `Dynamics.monotoneNeighborhood`. -/
@[simp, grind =]
lemma mem_monotoneNeighborhood_iff {f : ℝ → ℝ} {n : ℕ} {x y : ℝ} :
    y ∈ monotoneNeighborhood f n x ↔
      ∃ J : Set ℝ, J ⊆ Icc 0 1 ∧ Convex ℝ J ∧ x ∈ J ∧ IsMonotoneOnSet f^[n] J ∧
        (∀ K : Set ℝ, K ⊆ Icc 0 1 → Convex ℝ K → x ∈ K → IsMonotoneOnSet f^[n] K →
          IsMonotoneOnSet f^[n] (J ∪ K)) ∧ y ∈ J := by
  simp only [monotoneNeighborhood_def, mem_iUnion, exists_prop]
  exact ⟨fun ⟨J, ⟨h1, h2, h3, h4, h5⟩, hy⟩ ↦ ⟨J, h1, h2, h3, h4, h5, hy⟩,
    fun ⟨J, h1, h2, h3, h4, h5, hy⟩ ↦ ⟨J, ⟨h1, h2, h3, h4, h5⟩, hy⟩⟩

/-- Every branch-compatible convex subset $J \subseteq [0, 1]$ containing $x$ on which $f^n$ is
monotone lies in $U_n(x)$. -/
lemma subset_monotoneNeighborhood {f : ℝ → ℝ} {n : ℕ} {x : ℝ} {J : Set ℝ}
    (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J) (hx : x ∈ J)
    (hmono : IsMonotoneOnSet f^[n] J)
    (hcompat : ∀ K : Set ℝ, K ⊆ Icc 0 1 → Convex ℝ K → x ∈ K → IsMonotoneOnSet f^[n] K →
      IsMonotoneOnSet f^[n] (J ∪ K)) :
    J ⊆ monotoneNeighborhood f n x :=
  fun _ hy ↦ mem_monotoneNeighborhood_iff.mpr ⟨J, hJ_sub, hJ_conv, hx, hmono, hcompat, hy⟩

/-- Every monotone branch neighborhood $U_n(x)$ is contained in $[0, 1]$. -/
lemma monotoneNeighborhood_subset_Icc (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    monotoneNeighborhood f n x ⊆ Icc 0 1 :=
  iUnion₂_subset fun _ hJ ↦ hJ.1

/-- Every monotone branch neighborhood $U_n(x) \subseteq [0, 1]$ is convex in $\mathbb{R}$. -/
lemma convex_monotoneNeighborhood (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    Convex ℝ (monotoneNeighborhood f n x) := by
  rw [convex_iff_ordConnected]
  refine ⟨fun y₁ hy₁ y₂ hy₂ z hz ↦ ?_⟩
  obtain ⟨J₁, hJ₁_sub, hJ₁_conv, hx₁, hJ₁_mono, hJ₁_compat, hy₁J⟩ :=
    mem_monotoneNeighborhood_iff.mp hy₁
  obtain ⟨J₂, hJ₂_sub, hJ₂_conv, hx₂, hJ₂_mono, hJ₂_compat, hy₂J⟩ :=
    mem_monotoneNeighborhood_iff.mp hy₂
  rcases le_total z x with hzx | hxz
  · exact subset_monotoneNeighborhood hJ₁_sub hJ₁_conv hx₁ hJ₁_mono hJ₁_compat
      ((convex_iff_ordConnected.mp hJ₁_conv).out hy₁J hx₁ ⟨hz.1, hzx⟩)
  · exact subset_monotoneNeighborhood hJ₂_sub hJ₂_conv hx₂ hJ₂_mono hJ₂_compat
      ((convex_iff_ordConnected.mp hJ₂_conv).out hx₂ hy₂J ⟨hxz, hz.2⟩)

/-- For every $f : \mathbb{R} \to \mathbb{R}$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$, the
iterate $f^n$ is monotone (`Dynamics.IsMonotoneOnSet`) on $U_n(x)$. -/
lemma isMonotoneOnSet_monotoneNeighborhood (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    IsMonotoneOnSet f^[n] (monotoneNeighborhood f n x) := by
  by_cases hx : x ∈ Icc 0 1
  · by_cases hsub : nondecreasingBranch f n x ⊆ nonincreasingBranch f n x
    · refine Or.inr ((antitoneOn_nonincreasingBranch f n x).mono fun y hy ↦ ?_)
      obtain ⟨J, hJ_sub, hJ_conv, hxJ, hJ_mono, _, hyJ⟩ := mem_monotoneNeighborhood_iff.mp hy
      rcases hJ_mono with hJ_inc | hJ_dec
      · exact hsub (subset_nondecreasingBranch hJ_sub hJ_conv hxJ hJ_inc hyJ)
      · exact subset_nonincreasingBranch hJ_sub hJ_conv hxJ hJ_dec hyJ
    · refine Or.inl ((monotoneOn_nondecreasingBranch f n x).mono fun y hy ↦ ?_)
      obtain ⟨J, hJ_sub, hJ_conv, hxJ, _, hJ_compat, hyJ⟩ := mem_monotoneNeighborhood_iff.mp hy
      have hxU : x ∈ nondecreasingBranch f n x :=
        subset_nondecreasingBranch (singleton_subset_iff.mpr hx) (convex_singleton x)
          (mem_singleton x) (monotoneOn_singleton (f := f^[n])) (mem_singleton x)
      have hU_mono := hJ_compat (nondecreasingBranch f n x) (nondecreasingBranch_subset_Icc f n x)
        (convex_nondecreasingBranch f n x) hxU (Or.inl (monotoneOn_nondecreasingBranch f n x))
      rcases hU_mono with hinc | hdec
      · exact subset_nondecreasingBranch hJ_sub hJ_conv hxJ (hinc.mono subset_union_left) hyJ
      · exact absurd (subset_nonincreasingBranch (nondecreasingBranch_subset_Icc f n x)
          (convex_nondecreasingBranch f n x) hxU (hdec.mono subset_union_right)) hsub
  · have hemp : monotoneNeighborhood f n x = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ?_
      obtain ⟨J, hJ_sub, _, hxJ, _, _, _⟩ := mem_monotoneNeighborhood_iff.mp hy
      exact hJ_sub hxJ
    rw [hemp]
    exact isMonotoneOnSet_of_subsingleton _ subsingleton_empty

/-- For every $x \in [0, 1]$ and $n \in \mathbb{N}$, $x$ belongs to $U_n(x)$. -/
lemma self_mem_monotoneNeighborhood (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    x ∈ monotoneNeighborhood f n x := by
  refine subset_monotoneNeighborhood (singleton_subset_iff.mpr hx) (convex_singleton x)
    (mem_singleton x) (isMonotoneOnSet_singleton f^[n] x) (fun K _ _ hxK hK_mono ↦ ?_)
    (mem_singleton x)
  rwa [singleton_union, insert_eq_of_mem hxK]

/-- If $x \notin [0, 1]$, then the monotone branch neighborhood $U_n(x)$ is empty. -/
lemma monotoneNeighborhood_eq_empty_of_notMem (f : ℝ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∉ Icc 0 1) :
    monotoneNeighborhood f n x = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx ?_
  obtain ⟨J, hJ_sub, _, hxJ, _, _, _⟩ := mem_monotoneNeighborhood_iff.mp hy
  exact hJ_sub hxJ

/-- If $f^n$ is monotone on all of $[0, 1]$, then $U_n(x) = [0, 1]$ for every $x \in [0, 1]$. -/
lemma monotoneNeighborhood_eq_Icc_of_isMonotoneOnSet {f : ℝ → ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc 0 1) (hmono : IsMonotoneOnSet f^[n] (Icc 0 1)) :
    monotoneNeighborhood f n x = Icc 0 1 := by
  refine Subset.antisymm (monotoneNeighborhood_subset_Icc f n x) ?_
  refine subset_monotoneNeighborhood Subset.rfl (convex_Icc 0 1) hx hmono
    fun K hK_sub _ _ _ ↦ ?_
  rwa [union_eq_left.mpr hK_sub]

/-- If $J \subseteq [0, 1]$ is a convex relative neighborhood of $x$ in $[0, 1]$ on which $f^n$
is strictly increasing, then $J \subseteq U_n(x)$. -/
lemma subset_monotoneNeighborhood_of_strictMonoOn {f : ℝ → ℝ} {n : ℕ} {x : ℝ} {J : Set ℝ}
    (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J) (hx : x ∈ J)
    (hJ_nhds : J ∈ 𝓝[Icc 0 1] x) (hstrict : StrictMonoOn f^[n] J) :
    J ⊆ monotoneNeighborhood f n x := by
  refine subset_monotoneNeighborhood hJ_sub hJ_conv hx (Or.inl hstrict.monotoneOn) ?_
  intro K hK_sub hK_conv hxK hK_mono
  rcases hK_mono with hK_inc | hK_dec
  · exact Or.inl (monotoneOn_union_of_convex hJ_conv hK_conv hx hxK hstrict.monotoneOn hK_inc)
  · have hK_sub_J : K ⊆ J := by
      intro y hyK
      by_contra hyJ
      have hyx : y ≠ x := fun h ↦ hyJ (h ▸ hx)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hJ_nhds
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · set z := max y (x - ε / 2)
        have hzx : z < x := max_lt hlt (by linarith)
        have hzK : z ∈ K :=
          (convex_iff_ordConnected.mp hK_conv).out hyK hxK ⟨le_max_left _ _, hzx.le⟩
        have hzJ : z ∈ J := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hzx)]
          have : x - ε / 2 ≤ z := le_max_right _ _
          linarith, hK_sub hzK⟩
        exact (hstrict hzJ hx hzx).not_ge (hK_dec hzK hxK hzx.le)
      · set z := min y (x + ε / 2)
        have hxz : x < z := lt_min hgt (by linarith)
        have hzK : z ∈ K :=
          (convex_iff_ordConnected.mp hK_conv).out hxK hyK ⟨hxz.le, min_le_left _ _⟩
        have hzJ : z ∈ J := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]
          have : z ≤ x + ε / 2 := min_le_right _ _
          linarith, hK_sub hzK⟩
        exact (hstrict hx hzJ hxz).not_ge (hK_dec hxK hzK hxz.le)
    rw [union_eq_left.mpr hK_sub_J]
    exact Or.inl hstrict.monotoneOn

/-- If $J \subseteq [0, 1]$ is a convex relative neighborhood of $x$ in $[0, 1]$ on which $f^n$
is strictly decreasing, then $J \subseteq U_n(x)$. -/
lemma subset_monotoneNeighborhood_of_strictAntiOn {f : ℝ → ℝ} {n : ℕ} {x : ℝ} {J : Set ℝ}
    (hJ_sub : J ⊆ Icc 0 1) (hJ_conv : Convex ℝ J) (hx : x ∈ J)
    (hJ_nhds : J ∈ 𝓝[Icc 0 1] x) (hstrict : StrictAntiOn f^[n] J) :
    J ⊆ monotoneNeighborhood f n x := by
  refine subset_monotoneNeighborhood hJ_sub hJ_conv hx (Or.inr hstrict.antitoneOn) ?_
  intro K hK_sub hK_conv hxK hK_mono
  rcases hK_mono with hK_inc | hK_dec
  · have hK_sub_J : K ⊆ J := by
      intro y hyK
      by_contra hyJ
      have hyx : y ≠ x := fun h ↦ hyJ (h ▸ hx)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hJ_nhds
      rcases lt_or_gt_of_ne hyx with hlt | hgt
      · set z := max y (x - ε / 2)
        have hzx : z < x := max_lt hlt (by linarith)
        have hzK : z ∈ K :=
          (convex_iff_ordConnected.mp hK_conv).out hyK hxK ⟨le_max_left _ _, hzx.le⟩
        have hzJ : z ∈ J := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hzx)]
          have : x - ε / 2 ≤ z := le_max_right _ _
          linarith, hK_sub hzK⟩
        exact (hstrict hzJ hx hzx).not_ge (hK_inc hzK hxK hzx.le)
      · set z := min y (x + ε / 2)
        have hxz : x < z := lt_min hgt (by linarith)
        have hzK : z ∈ K :=
          (convex_iff_ordConnected.mp hK_conv).out hxK hyK ⟨hxz.le, min_le_left _ _⟩
        have hzJ : z ∈ J := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]
          have : z ≤ x + ε / 2 := min_le_right _ _
          linarith, hK_sub hzK⟩
        exact (hstrict hx hzJ hxz).not_ge (hK_inc hxK hzK hxz.le)
    rw [union_eq_left.mpr hK_sub_J]
    exact Or.inr hstrict.antitoneOn
  · exact Or.inr (antitoneOn_union_of_convex hJ_conv hK_conv hx hxK hstrict.antitoneOn hK_dec)

/-- At iterate $n = 0$, $U_0(x) = [0, 1]$ for every $x \in [0, 1]$. -/
lemma monotoneNeighborhood_zero_of_mem (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    monotoneNeighborhood f 0 x = Icc 0 1 :=
  monotoneNeighborhood_eq_Icc_of_isMonotoneOnSet hx (isMonotoneOnSet_id (Icc 0 1))

/-- For the identity map on $\mathbb{R}$, $U_n(x) = [0, 1]$ for all $n$ and $x \in [0, 1]$. -/
lemma monotoneNeighborhood_id_of_mem (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    monotoneNeighborhood id n x = Icc 0 1 :=
  monotoneNeighborhood_eq_Icc_of_isMonotoneOnSet hx (by
    rw [Function.iterate_id]
    exact isMonotoneOnSet_id (Icc 0 1))

private lemma iterate_const_succ (c : ℝ) (n : ℕ) :
    (fun _ : ℝ ↦ c)^[n + 1] = fun _ ↦ c :=
  funext fun y ↦ Function.iterate_succ_apply' (fun _ : ℝ ↦ c) n y

/-- For any constant map on $\mathbb{R}$, $U_n(x) = [0, 1]$ for all $n$ and $x \in [0, 1]$. -/
lemma monotoneNeighborhood_const_of_mem (c : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    monotoneNeighborhood (fun _ ↦ c) n x = Icc 0 1 := by
  rcases n with _ | n
  · exact monotoneNeighborhood_zero_of_mem _ hx
  · exact monotoneNeighborhood_eq_Icc_of_isMonotoneOnSet hx (by
      rw [iterate_const_succ]
      exact isMonotoneOnSet_const c (Icc 0 1))

/-- At the turning point $x = 1 / 2$ of the standard tent map, $U_1(1 / 2) = \{1 / 2\}$ because
the increasing branch $[0, 1 / 2]$ and decreasing branch $[1 / 2, 1]$ cannot be combined into a
single monotone neighborhood. -/
lemma monotoneNeighborhood_tentMap_one_half :
    monotoneNeighborhood tentMap 1 (1 / 2) = {1 / 2} := by
  refine Subset.antisymm ?_
    (singleton_subset_iff.mpr (self_mem_monotoneNeighborhood tentMap 1 ⟨by norm_num, by norm_num⟩))
  intro y hy
  obtain ⟨J, hJ_sub, _, _, _, hJ_compat, hyJ⟩ := mem_monotoneNeighborhood_iff.mp hy
  have h1 : y ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    have hK := hJ_compat (Icc 0 (1 / 2)) (Icc_subset_Icc_right (by norm_num))
      (convex_Icc 0 (1 / 2)) ⟨by norm_num, le_rfl⟩
      (Or.inl (by simpa only [Function.iterate_one] using strictMonoOn_tentMap_left.monotoneOn))
    rcases hK with hinc | hdec
    · have hle := hinc (Or.inr ⟨by norm_num, le_rfl⟩) (Or.inl hyJ) hgt.le
      simp only [Function.iterate_one] at hle
      exact (strictAntiOn_tentMap_right ⟨le_rfl, by norm_num⟩ ⟨hgt.le, (hJ_sub hyJ).2⟩ hgt).not_ge
        hle
    · have hle := hdec (Or.inr ⟨le_rfl, by norm_num⟩) (Or.inr ⟨by norm_num, le_rfl⟩)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simp only [Function.iterate_one, tentMap_zero, tentMap_half] at hle
      linarith
  have h2 : 1 / 2 ≤ y := by
    by_contra hlt
    push Not at hlt
    have hK := hJ_compat (Icc (1 / 2) 1) (Icc_subset_Icc_left (by norm_num))
      (convex_Icc (1 / 2) 1) ⟨le_rfl, by norm_num⟩
      (Or.inr (by simpa only [Function.iterate_one] using strictAntiOn_tentMap_right.antitoneOn))
    rcases hK with hinc | hdec
    · have hle := hinc (Or.inr ⟨le_rfl, by norm_num⟩) (Or.inr ⟨by norm_num, le_rfl⟩)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      simp only [Function.iterate_one, tentMap_half, tentMap_one] at hle
      linarith
    · have hle := hdec (Or.inl hyJ) (Or.inr ⟨le_rfl, by norm_num⟩) hlt.le
      simp only [Function.iterate_one] at hle
      exact (strictMonoOn_tentMap_left ⟨(hJ_sub hyJ).1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).not_ge
        hle
  exact mem_singleton_iff.mpr (le_antisymm h1 h2)

/-- For $x \in [0, 1 / 2)$, the first-iterate monotone neighborhood of the standard tent map is
$U_1(x) = [0, 1 / 2]$. -/
lemma monotoneNeighborhood_tentMap_one_of_mem_Ico {x : ℝ} (hx : x ∈ Ico 0 (1 / 2)) :
    monotoneNeighborhood tentMap 1 x = Icc 0 (1 / 2) := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    have hy01 : y ∈ Icc 0 1 := monotoneNeighborhood_subset_Icc tentMap 1 x hy
    refine ⟨hy01.1, ?_⟩
    by_contra hgt
    push Not at hgt
    have hxU : x ∈ monotoneNeighborhood tentMap 1 x :=
      self_mem_monotoneNeighborhood tentMap 1 ⟨hx.1, hx.2.le.trans (by norm_num)⟩
    have hhalfU : (1 / 2 : ℝ) ∈ monotoneNeighborhood tentMap 1 x :=
      (convex_iff_ordConnected.mp (convex_monotoneNeighborhood tentMap 1 x)).out
        hxU hy ⟨hx.2.le, hgt.le⟩
    rcases isMonotoneOnSet_monotoneNeighborhood tentMap 1 x with hinc | hdec
    · have hle := hinc hhalfU hy hgt.le
      simp only [Function.iterate_one] at hle
      exact (strictAntiOn_tentMap_right ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hy01.2⟩ hgt).not_ge hle
    · have hle := hdec hxU hhalfU hx.2.le
      simp only [Function.iterate_one] at hle
      exact (strictMonoOn_tentMap_left ⟨hx.1, hx.2.le⟩ ⟨by norm_num, le_rfl⟩ hx.2).not_ge hle
  · refine subset_monotoneNeighborhood_of_strictMonoOn (Icc_subset_Icc_right (by norm_num))
      (convex_Icc 0 (1 / 2)) ⟨hx.1, hx.2.le⟩ ?_
      (by simpa only [Function.iterate_one] using strictMonoOn_tentMap_left)
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨1 / 2 - x, sub_pos.mpr hx.2, fun z ⟨hz_ball, hz01⟩ ↦ ⟨hz01.1, ?_⟩⟩
    rw [Metric.mem_ball, Real.dist_eq] at hz_ball
    linarith [(abs_lt.mp hz_ball).2]

/-- For $x \in (1 / 2, 1]$, the first-iterate monotone neighborhood of the standard tent map is
$U_1(x) = [1 / 2, 1]$. -/
lemma monotoneNeighborhood_tentMap_one_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc (1 / 2) 1) :
    monotoneNeighborhood tentMap 1 x = Icc (1 / 2) 1 := by
  refine Subset.antisymm ?_ ?_
  · intro y hy
    have hy01 : y ∈ Icc 0 1 := monotoneNeighborhood_subset_Icc tentMap 1 x hy
    refine ⟨?_, hy01.2⟩
    by_contra hlt
    push Not at hlt
    have hxU : x ∈ monotoneNeighborhood tentMap 1 x :=
      self_mem_monotoneNeighborhood tentMap 1 ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1.le, hx.2⟩
    have hhalfU : (1 / 2 : ℝ) ∈ monotoneNeighborhood tentMap 1 x :=
      (convex_iff_ordConnected.mp (convex_monotoneNeighborhood tentMap 1 x)).out
        hy hxU ⟨hlt.le, hx.1.le⟩
    rcases isMonotoneOnSet_monotoneNeighborhood tentMap 1 x with hinc | hdec
    · have hle := hinc hhalfU hxU hx.1.le
      simp only [Function.iterate_one] at hle
      exact (strictAntiOn_tentMap_right ⟨le_rfl, by norm_num⟩ ⟨hx.1.le, hx.2⟩ hx.1).not_ge hle
    · have hle := hdec hy hhalfU hlt.le
      simp only [Function.iterate_one] at hle
      exact (strictMonoOn_tentMap_left ⟨hy01.1, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt).not_ge hle
  · refine subset_monotoneNeighborhood_of_strictAntiOn (Icc_subset_Icc_left (by norm_num))
      (convex_Icc (1 / 2) 1) ⟨hx.1.le, hx.2⟩ ?_
      (by simpa only [Function.iterate_one] using strictAntiOn_tentMap_right)
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨x - 1 / 2, sub_pos.mpr hx.1, fun z ⟨hz_ball, hz01⟩ ↦ ⟨?_, hz01.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq] at hz_ball
    linarith [(abs_lt.mp hz_ball).1]

/-- When $f([0, 1]) \subseteq [0, 1]$, the image $f^n(U_n(x))$ is contained in $[0, 1]$. -/
lemma image_monotoneNeighborhood_subset_Icc {f : ℝ → ℝ} (hI : MapsTo f (Icc 0 1) (Icc 0 1))
    (x : ℝ) (n : ℕ) :
    f^[n] '' monotoneNeighborhood f n x ⊆ Icc 0 1 := by
  rintro _ ⟨y, hy, rfl⟩
  exact (hI.iterate n) (monotoneNeighborhood_subset_Icc f n x hy)

/-- When $f([0, 1]) \subseteq [0, 1]$, $0$ is a lower bound of $f^n(U_n(x))$. -/
lemma zero_mem_lowerBounds_image_monotoneNeighborhood {f : ℝ → ℝ}
    (hI : MapsTo f (Icc 0 1) (Icc 0 1)) (x : ℝ) (n : ℕ) :
    (0 : ℝ) ∈ lowerBounds (f^[n] '' monotoneNeighborhood f n x) :=
  fun _ hy ↦ (image_monotoneNeighborhood_subset_Icc hI x n hy).1

/-- When $f([0, 1]) \subseteq [0, 1]$, $1$ is an upper bound of $f^n(U_n(x))$. -/
lemma one_mem_upperBounds_image_monotoneNeighborhood {f : ℝ → ℝ}
    (hI : MapsTo f (Icc 0 1) (Icc 0 1)) (x : ℝ) (n : ℕ) :
    (1 : ℝ) ∈ upperBounds (f^[n] '' monotoneNeighborhood f n x) :=
  fun _ hy ↦ (image_monotoneNeighborhood_subset_Icc hI x n hy).2

/-- When $f([0, 1]) \subseteq [0, 1]$, $f^n(U_n(x))$ is bounded below (`BddBelow`). -/
lemma bddBelow_image_monotoneNeighborhood {f : ℝ → ℝ} (hfI : MapsTo f (Icc 0 1) (Icc 0 1))
    (x : ℝ) (n : ℕ) :
    BddBelow (f^[n] '' monotoneNeighborhood f n x) :=
  ⟨0, zero_mem_lowerBounds_image_monotoneNeighborhood hfI x n⟩

/-- When $f([0, 1]) \subseteq [0, 1]$, $f^n(U_n(x))$ is bounded above (`BddAbove`). -/
lemma bddAbove_image_monotoneNeighborhood {f : ℝ → ℝ} (hfI : MapsTo f (Icc 0 1) (Icc 0 1))
    (x : ℝ) (n : ℕ) :
    BddAbove (f^[n] '' monotoneNeighborhood f n x) :=
  ⟨1, one_mem_upperBounds_image_monotoneNeighborhood hfI x n⟩

/-- The branch radius $R_n(x)$ measuring the maximal distance from $f^n(x)$ to
$\inf f^n(U_n(x))$ and $\sup f^n(U_n(x))$. -/
noncomputable def monotoneBranchRadius (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max |f^[n] x - sInf (f^[n] '' monotoneNeighborhood f n x)|
    |sSup (f^[n] '' monotoneNeighborhood f n x) - f^[n] x|

/-- Explicit unfolding equation for `Dynamics.monotoneBranchRadius`. -/
lemma monotoneBranchRadius_def (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    monotoneBranchRadius f n x =
      max |f^[n] x - sInf (f^[n] '' monotoneNeighborhood f n x)|
        |sSup (f^[n] '' monotoneNeighborhood f n x) - f^[n] x| :=
  rfl

/-- The branch radius $R_n(x)$ is always nonnegative. -/
lemma monotoneBranchRadius_nonneg (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ monotoneBranchRadius f n x :=
  le_max_of_le_left (abs_nonneg _)

/-- At iterate $n = 0$, $R_0(x) = \max(x, 1 - x)$ for every $x \in [0, 1]$. -/
lemma monotoneBranchRadius_zero_of_mem (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    monotoneBranchRadius f 0 x = max x (1 - x) := by
  rw [monotoneBranchRadius_def, monotoneNeighborhood_zero_of_mem f hx, Function.iterate_zero,
    image_id, csInf_Icc zero_le_one, csSup_Icc zero_le_one, id_eq, sub_zero,
    abs_of_nonneg hx.1, abs_of_nonneg (sub_nonneg.mpr hx.2)]

/-- For a constant map $y \mapsto c$ and $n \in \mathbb{N}$, $R_{n+1}(x) = 0$ on $[0, 1]$. -/
lemma monotoneBranchRadius_const_succ_of_mem (c : ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    monotoneBranchRadius (fun _ ↦ c) (n + 1) x = 0 := by
  have hne : (monotoneNeighborhood (fun _ ↦ c) (n + 1) x).Nonempty :=
    ⟨x, self_mem_monotoneNeighborhood _ (n + 1) hx⟩
  rw [monotoneBranchRadius_def, iterate_const_succ, hne.image_const, csInf_singleton,
    csSup_singleton, sub_self, abs_zero, max_self]

/-- For the constant zero map on $\mathbb{R}$, $R_{n+1}(x) = 0$ for all $n$ and $x$. -/
@[simp, grind =]
lemma monotoneBranchRadius_const_zero_succ (n : ℕ) (x : ℝ) :
    monotoneBranchRadius (fun _ ↦ 0) (n + 1) x = 0 := by
  by_cases hx : x ∈ Icc 0 1
  · exact monotoneBranchRadius_const_succ_of_mem 0 n hx
  · rw [monotoneBranchRadius_def, monotoneNeighborhood_eq_empty_of_notMem _ (n + 1) hx,
      iterate_const_succ, image_empty, Real.sInf_empty, Real.sSup_empty, sub_self, abs_zero,
      max_self]

/-- At the turning point $x = 1 / 2$ of the standard tent map, $R_1(1 / 2) = 0$. -/
lemma monotoneBranchRadius_tentMap_one_half :
    monotoneBranchRadius tentMap 1 (1 / 2) = 0 := by
  rw [monotoneBranchRadius_def, monotoneNeighborhood_tentMap_one_half, image_singleton,
    csInf_singleton, csSup_singleton, sub_self, abs_zero, max_self]

/-- When $f([0, 1]) \subseteq [0, 1]$ and $x \in [0, 1]$, we have $R_n(x) \le 1$. -/
lemma monotoneBranchRadius_le_one {f : ℝ → ℝ} (hfI : MapsTo f (Icc 0 1) (Icc 0 1)) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    monotoneBranchRadius f n x ≤ 1 := by
  have hmem : f^[n] x ∈ f^[n] '' monotoneNeighborhood f n x :=
    mem_image_of_mem _ (self_mem_monotoneNeighborhood f n hx)
  have h0_le : 0 ≤ sInf (f^[n] '' monotoneNeighborhood f n x) :=
    le_csInf ⟨f^[n] x, hmem⟩ (zero_mem_lowerBounds_image_monotoneNeighborhood hfI x n)
  have hinf_le : sInf (f^[n] '' monotoneNeighborhood f n x) ≤ f^[n] x :=
    csInf_le (bddBelow_image_monotoneNeighborhood hfI x n) hmem
  have hle_sup : f^[n] x ≤ sSup (f^[n] '' monotoneNeighborhood f n x) :=
    le_csSup (bddAbove_image_monotoneNeighborhood hfI x n) hmem
  have hsup_le : sSup (f^[n] '' monotoneNeighborhood f n x) ≤ 1 :=
    csSup_le ⟨f^[n] x, hmem⟩ (one_mem_upperBounds_image_monotoneNeighborhood hfI x n)
  rw [monotoneBranchRadius_def, abs_of_nonneg (sub_nonneg.mpr hinf_le),
    abs_of_nonneg (sub_nonneg.mpr hle_sup)]
  exact max_le (by linarith) (by linarith)

/-- If $f^n(U_n(x))$ is bounded below and above and contains $[a, b]$ ($a \le b$), then
$R_n(x) \ge (b - a) / 2$. -/
lemma le_monotoneBranchRadius_of_Icc_subset {f : ℝ → ℝ} {n : ℕ} {x a b : ℝ} (hab : a ≤ b)
    (hBddBelow : BddBelow (f^[n] '' monotoneNeighborhood f n x))
    (hBddAbove : BddAbove (f^[n] '' monotoneNeighborhood f n x))
    (hsub : Icc a b ⊆ f^[n] '' monotoneNeighborhood f n x) :
    (b - a) / 2 ≤ monotoneBranchRadius f n x := by
  have ha : sInf (f^[n] '' monotoneNeighborhood f n x) ≤ a :=
    csInf_le hBddBelow (hsub ⟨le_rfl, hab⟩)
  have hb : b ≤ sSup (f^[n] '' monotoneNeighborhood f n x) :=
    le_csSup hBddAbove (hsub ⟨hab, le_rfl⟩)
  have h1 : f^[n] x - sInf (f^[n] '' monotoneNeighborhood f n x) ≤ monotoneBranchRadius f n x :=
    (le_abs_self _).trans (le_max_left _ _)
  have h2 : sSup (f^[n] '' monotoneNeighborhood f n x) - f^[n] x ≤ monotoneBranchRadius f n x :=
    (le_abs_self _).trans (le_max_right _ _)
  linarith

/-- When $f([0, 1]) \subseteq [0, 1]$ and $[a, b] \subseteq f^n(U_n(x))$ ($a \le b$), we have
$R_n(x) \ge (b - a) / 2$. -/
lemma le_monotoneBranchRadius_of_mapsTo_of_Icc_subset {f : ℝ → ℝ}
    (hfI : MapsTo f (Icc 0 1) (Icc 0 1)) {n : ℕ} {x a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ f^[n] '' monotoneNeighborhood f n x) :
    (b - a) / 2 ≤ monotoneBranchRadius f n x :=
  le_monotoneBranchRadius_of_Icc_subset hab (bddBelow_image_monotoneNeighborhood hfI x n)
    (bddAbove_image_monotoneNeighborhood hfI x n) hsub

end MonotoneBranch

section CriticalPreimageDimension

open MeasureTheory Set
open scoped ENNReal NNReal

/-- For a symmetric unimodal map $f$ on $[0, 1]$ and a countable set $S \subseteq \mathbb{R}$,
$f^{-1}(S) \cap [0, 1]$ is countable. -/
lemma IsSymmetricUnimodal.countable_preimage_inter_Icc {f : ℝ → ℝ} (hf : IsSymmetricUnimodal f)
    {S : Set ℝ} (hS : S.Countable) :
    ((f ⁻¹' S) ∩ Icc 0 1).Countable := by
  have hsub : (f ⁻¹' S) ∩ Icc 0 1 ⊆
      ((f ⁻¹' S) ∩ Icc 0 (1 / 2)) ∪ ((f ⁻¹' S) ∩ Icc (1 / 2) 1) := by
    rintro x ⟨hxS, hx0, hx1⟩
    rcases le_total x (1 / 2) with hle | hge
    · exact Or.inl ⟨hxS, hx0, hle⟩
    · exact Or.inr ⟨hxS, hge, hx1⟩
  have hm1 : MapsTo f ((f ⁻¹' S) ∩ Icc 0 (1 / 2)) S := fun _ hx ↦ hx.1
  have hm2 : MapsTo f ((f ⁻¹' S) ∩ Icc (1 / 2) 1) S := fun _ hx ↦ hx.1
  have h1 := hm1.countable_of_injOn (hf.strictMonoOn_left.injOn.mono inter_subset_right) hS
  have h2 := hm2.countable_of_injOn (hf.strictAntiOn_right.injOn.mono inter_subset_right) hS
  exact (h1.union h2).mono hsub

/-- For a symmetric unimodal map $f$ on $[0, 1]$, $(f^n)^{-1}(S) \cap [0, 1]$ is countable for
every countable set $S \subseteq \mathbb{R}$ and $n \in \mathbb{N}$. -/
lemma IsSymmetricUnimodal.countable_preimage_iterate_inter_Icc {f : ℝ → ℝ}
    (hf : IsSymmetricUnimodal f) {S : Set ℝ} (hS : S.Countable) (n : ℕ) :
    ((f^[n] ⁻¹' S) ∩ Icc 0 1).Countable := by
  induction n with
  | zero => exact hS.mono inter_subset_left
  | succ n ih =>
    refine (hf.countable_preimage_inter_Icc ih).mono fun x ⟨hxS, hxI⟩ ↦ ?_
    rw [Function.iterate_succ, mem_preimage] at hxS
    exact ⟨⟨hxS, hf.mapsTo_Icc hxI⟩, hxI⟩

/-- For a symmetric unimodal map $f$ on $[0, 1]$, $\mathcal{C}(f) \cap [0, 1]$ is countable. -/
lemma IsSymmetricUnimodal.countable_preimageCriticalSet_inter_Icc {f : ℝ → ℝ}
    (hf : IsSymmetricUnimodal f) :
    (preimageCriticalSet f ∩ Icc 0 1).Countable := by
  rw [preimageCriticalSet_def, iUnion_inter]
  exact countable_iUnion fun n ↦
    hf.countable_preimage_iterate_inter_Icc (countable_singleton _) n

/-- In any extended metric space $X$, removing a countable subset $C \subseteq X$ from
$S \subseteq X$ preserves Hausdorff dimension: $\dim_H(S \setminus C) = \dim_H(S)$. -/
lemma dimH_sdiff_countable {X : Type*} [EMetricSpace X] (S : Set X) {C : Set X}
    (hC : C.Countable) : dimH (S \ C) = dimH S := by
  refine le_antisymm (dimH_mono sdiff_subset) ?_
  calc dimH S ≤ dimH (S \ C ∪ C) := dimH_mono (subset_sdiff_union S C)
    _ = max (dimH (S \ C)) (dimH C) := dimH_union _ _
    _ = dimH (S \ C) := by simp [hC.dimH_zero]

private lemma dimH_eq_one_of_volume_pos {S : Set ℝ} (hS : 0 < volume S) : dimH S = 1 := by
  refine le_antisymm (by simpa only [Real.dimH_univ] using dimH_mono (subset_univ S)) ?_
  have hH : μH[(1 : ℝ≥0)] S ≠ 0 := by
    rw [NNReal.coe_one, hausdorffMeasure_real]
    exact hS.ne'
  simpa only [ENNReal.coe_one] using le_dimH_of_hausdorffMeasure_ne_zero hH

/-- Every non-degenerate closed interval $[a, b] \subseteq \mathbb{R}$ ($a < b$) has Hausdorff
dimension $1$. -/
theorem dimH_Icc_eq_one {a b : ℝ} (hab : a < b) : dimH (Icc a b) = 1 := by
  apply dimH_eq_one_of_volume_pos
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- If $S \subseteq \mathbb{R}$ contains $[a, b]$ ($a < b$) and $C \subseteq \mathbb{R}$ is
countable, then $\dim_H(S \setminus C) = 1$. -/
theorem dimH_sdiff_countable_eq_one_of_Icc_subset {S C : Set ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ S) (hC : C.Countable) :
    dimH (S \ C) = 1 := by
  have hvol_pos : 0 < volume (Icc a b) := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  rw [dimH_sdiff_countable S hC]
  exact dimH_eq_one_of_volume_pos (hvol_pos.trans_le (measure_mono hsub))

/-- If $S \subseteq \mathbb{R}$ contains $[a, b]$ ($a < b$) and $C \subseteq \mathbb{R}$ is
countable, then $\dim_H(S \setminus C) = \dim_H([a, b])$. -/
theorem dimH_sdiff_countable_eq_dimH_Icc_of_subset {S C : Set ℝ} {a b : ℝ}
    (hab : a < b) (hsub : Icc a b ⊆ S) (hC : C.Countable) :
    dimH (S \ C) = dimH (Icc a b) := by
  rw [dimH_sdiff_countable_eq_one_of_Icc_subset hab hsub hC, dimH_Icc_eq_one hab]

/-- Removing $\mathcal{C}(f) \cap [0, 1]$ for a symmetric unimodal map $f$ from any $[a, b]$
($a < b$) leaves Hausdorff dimension equal to $1$. -/
theorem IsSymmetricUnimodal.dimH_Icc_sdiff_preimageCriticalSet {f : ℝ → ℝ}
    (hf : IsSymmetricUnimodal f) {a b : ℝ} (hab : a < b) :
    dimH (Icc a b \ (preimageCriticalSet f ∩ Icc 0 1)) = 1 :=
  dimH_sdiff_countable_eq_one_of_Icc_subset hab Subset.rfl
    hf.countable_preimageCriticalSet_inter_Icc

end CriticalPreimageDimension

section AffineBranchPullbacks

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is affine with non-zero slope on $[a, b]$ if there
exists $s \ne 0$ such that $g(x) = g(a) + s(x - a)$ for all $x \in [a, b]$. -/
def IsAffineOnIcc (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ Set.Icc a b, g x = g a + s * (x - a)

/-- Explicit unfolding equation for `Dynamics.IsAffineOnIcc`. -/
lemma isAffineOnIcc_def (g : ℝ → ℝ) (a b : ℝ) :
    IsAffineOnIcc g a b = (∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ Set.Icc a b, g x = g a + s * (x - a)) :=
  rfl

/-- Logical characterization of `Dynamics.IsAffineOnIcc`. -/
@[simp, grind =]
lemma isAffineOnIcc_iff {g : ℝ → ℝ} {a b : ℝ} :
    IsAffineOnIcc g a b ↔ ∃ s : ℝ, s ≠ 0 ∧ ∀ x ∈ Set.Icc a b, g x = g a + s * (x - a) :=
  Iff.rfl

/-- The identity map on $\mathbb{R}$ is affine on $[0, 1]$ with slope $1$. -/
lemma isAffineOnIcc_id : IsAffineOnIcc id 0 1 :=
  ⟨1, one_ne_zero, fun x _ ↦ by dsimp; ring⟩

/-- The doubling map $x \mapsto 2x$ on $\mathbb{R}$ is affine on $[0, 1]$ with slope $2$. -/
lemma isAffineOnIcc_mul_two : IsAffineOnIcc (fun x : ℝ ↦ 2 * x) 0 1 :=
  ⟨2, two_ne_zero, fun x _ ↦ by ring⟩

/-- Positive witness for `Dynamics.IsAffineOnIcc` on a non-degenerate closed interval. -/
lemma exists_isAffineOnIcc : ∃ (g : ℝ → ℝ) (a b : ℝ), a < b ∧ IsAffineOnIcc g a b :=
  ⟨fun x ↦ 2 * x, 0, 1, zero_lt_one, isAffineOnIcc_mul_two⟩

/-- The constant zero map on $\mathbb{R}$ is not affine with non-zero slope on $[0, 1]$. -/
lemma not_isAffineOnIcc_const_zero : ¬ IsAffineOnIcc (fun _ ↦ 0) 0 1 := by
  rintro ⟨s, hs, h⟩
  have h1 := h 1 ⟨zero_le_one, le_rfl⟩
  ring_nf at h1
  exact hs h1.symm

/-- Negative witness for `Dynamics.IsAffineOnIcc` on a non-degenerate closed interval. -/
lemma exists_not_isAffineOnIcc : ∃ (g : ℝ → ℝ) (a b : ℝ), a < b ∧ ¬ IsAffineOnIcc g a b :=
  ⟨fun _ ↦ 0, 0, 1, zero_lt_one, not_isAffineOnIcc_const_zero⟩

/-- Any function affine on $[a, b]$ is continuous on $[a, b]$. -/
lemma IsAffineOnIcc.continuousOn {g : ℝ → ℝ} {a b : ℝ} (hg : IsAffineOnIcc g a b) :
    ContinuousOn g (Set.Icc a b) := by
  obtain ⟨s, _, h_eq⟩ := hg
  have hcont : Continuous (fun x : ℝ ↦ g a + s * (x - a)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  exact hcont.continuousOn.congr fun x hx ↦ h_eq x hx

/-- Any function affine with non-zero slope on $[a, b]$ is monotone on $[a, b]$. -/
lemma IsAffineOnIcc.isMonotoneOnSet {g : ℝ → ℝ} {a b : ℝ} (hg : IsAffineOnIcc g a b) :
    IsMonotoneOnSet g (Set.Icc a b) := by
  obtain ⟨s, hs, h_eq⟩ := hg
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · right
    intro x hx y hy hxy
    rw [h_eq x hx, h_eq y hy]
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hxy)]
  · left
    intro x hx y hy hxy
    rw [h_eq x hx, h_eq y hy]
    linarith [mul_nonneg hpos.le (sub_nonneg.mpr hxy)]

/-- If $f^n$ is affine with non-zero slope on $[a, b] \subseteq [0, 1]$ and $[a, b]$ is a relative
neighborhood of $x \in [a, b]$ in $[0, 1]$ (in particular whenever $x \in (a, b)$), then
$[a, b] \subseteq U_n(x)$. -/
lemma IsAffineOnIcc.Icc_subset_monotoneNeighborhood {f : ℝ → ℝ} {n : ℕ} {a b x : ℝ}
    (hg : IsAffineOnIcc f^[n] a b) (hsub : Set.Icc a b ⊆ Set.Icc 0 1)
    (hx : x ∈ Set.Icc a b) (hnhds : Set.Icc a b ∈ nhdsWithin x (Set.Icc 0 1)) :
    Set.Icc a b ⊆ monotoneNeighborhood f n x := by
  obtain ⟨s, hs, h_eq⟩ := hg
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine subset_monotoneNeighborhood_of_strictAntiOn hsub (convex_Icc a b) hx hnhds ?_
    intro u hu v hv huv
    rw [h_eq u hu, h_eq v hv]
    have hmul : s * (v - a) < s * (u - a) :=
      mul_lt_mul_of_neg_left (sub_lt_sub_right huv a) hneg
    linarith
  · refine subset_monotoneNeighborhood_of_strictMonoOn hsub (convex_Icc a b) hx hnhds ?_
    intro u hu v hv huv
    rw [h_eq u hu, h_eq v hv]
    have hmul : s * (u - a) < s * (v - a) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right huv a) hpos
    linarith

/-- Restriction of an affine branch on $[a, b]$ to $[a', b'] \subseteq [a, b]$ ($a' \le b'$)
remains affine with non-zero slope. -/
lemma IsAffineOnIcc.mono {g : ℝ → ℝ} {a b a' b' : ℝ} (hg : IsAffineOnIcc g a b) (hab' : a' ≤ b')
    (hsub : Set.Icc a' b' ⊆ Set.Icc a b) : IsAffineOnIcc g a' b' := by
  obtain ⟨s, hs, h_eq⟩ := hg
  refine ⟨s, hs, fun y hy ↦ ?_⟩
  rw [h_eq y (hsub hy), h_eq a' (hsub ⟨le_rfl, hab'⟩)]
  ring

/-- If $g$ is affine on $[a, b]$ ($a \le b$) and $x \in [a, b]$, then
$g(x) \in \mathrm{uIcc}(g(a), g(b))$. -/
lemma IsAffineOnIcc.mem_uIcc {g : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hg : IsAffineOnIcc g a b) (hx : x ∈ Set.Icc a b) :
    g x ∈ Set.uIcc (g a) (g b) := by
  obtain ⟨s, _, h_eq⟩ := hg
  rw [Set.uIcc, h_eq x hx, h_eq b ⟨hab, le_rfl⟩]
  rcases le_total 0 s with hs_pos | hs_neg
  · have h1 : 0 ≤ s * (x - a) := mul_nonneg hs_pos (sub_nonneg.mpr hx.1)
    have h2 : s * (x - a) ≤ s * (b - a) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 a) hs_pos
    exact ⟨(min_le_left _ _).trans (by linarith),
      (by linarith : g a + s * (x - a) ≤ g a + s * (b - a)).trans (le_max_right _ _)⟩
  · have h1 : s * (b - a) ≤ s * (x - a) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right hx.2 a) hs_neg
    have h2 : s * (x - a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs_neg (sub_nonneg.mpr hx.1)
    exact ⟨(min_le_right _ _).trans (by linarith),
      (by linarith : g a + s * (x - a) ≤ g a).trans (le_max_left _ _)⟩

/-- If $g$ is affine on $[a, b]$ ($a \le b$), $\mathrm{uIcc}(g(a), g(b)) \subseteq g([a, b])$. -/
lemma IsAffineOnIcc.uIcc_subset_image {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IsAffineOnIcc g a b) :
    Set.uIcc (g a) (g b) ⊆ g '' Set.Icc a b := by
  rw [← Set.uIcc_of_le hab]
  exact intermediate_value_uIcc (by rw [Set.uIcc_of_le hab]; exact hg.continuousOn)

/-- If $g$ is affine with non-zero slope on $[a, b]$ ($a \le b$), then
$g([a, b]) = \mathrm{uIcc}(g(a), g(b))$. -/
lemma IsAffineOnIcc.image_Icc_eq_uIcc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IsAffineOnIcc g a b) :
    g '' Set.Icc a b = Set.uIcc (g a) (g b) :=
  Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hg.mem_uIcc hab hx)
    (hg.uIcc_subset_image hab)

/-- Composition of $g_1$ affine on $[a, b]$ ($a \le b$) with $g_2$ affine on
$\mathrm{uIcc}(g_1(a), g_1(b))$ is affine on $[a, b]$. -/
lemma IsAffineOnIcc.comp {g₁ g₂ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg₁ : IsAffineOnIcc g₁ a b)
    (hg₂ : IsAffineOnIcc g₂ (min (g₁ a) (g₁ b)) (max (g₁ a) (g₁ b))) :
    IsAffineOnIcc (g₂ ∘ g₁) a b := by
  have hmem_x : ∀ x ∈ Set.Icc a b, g₁ x ∈ Set.uIcc (g₁ a) (g₁ b) :=
    fun x hx ↦ hg₁.mem_uIcc hab hx
  have hmem_a : g₁ a ∈ Set.uIcc (g₁ a) (g₁ b) := Set.left_mem_uIcc
  obtain ⟨s₁, hs₁, h₁⟩ := hg₁
  obtain ⟨s₂, hs₂, h₂⟩ := hg₂
  refine ⟨s₂ * s₁, mul_ne_zero hs₂ hs₁, fun x hx ↦ ?_⟩
  simp only [Function.comp_apply]
  rw [h₂ (g₁ x) (hmem_x x hx), h₂ (g₁ a) hmem_a, h₁ x hx]
  ring

/-- Subinterval pullback along an affine branch $g$ on $[a, b]$ ($a \le b$) for any target
subinterval $[c_1, c_2] \subseteq \mathrm{uIcc}(g(a), g(b))$ ($c_1 \le c_2$) containing $g(x)$. -/
lemma IsAffineOnIcc.exists_sub_Icc_of_subset_uIcc {g : ℝ → ℝ} {a b x c₁ c₂ : ℝ}
    (hab : a ≤ b) (hg : IsAffineOnIcc g a b) (hx : x ∈ Set.Icc a b) (hc : c₁ ≤ c₂)
    (hsub : Set.Icc c₁ c₂ ⊆ Set.uIcc (g a) (g b)) (hgx : g x ∈ Set.Icc c₁ c₂) :
    ∃ a' b' : ℝ, a' ≤ b' ∧ x ∈ Set.Icc a' b' ∧ Set.Icc a' b' ⊆ Set.Icc a b ∧
      IsAffineOnIcc g a' b' ∧ Set.uIcc (g a') (g b') = Set.Icc c₁ c₂ := by
  obtain ⟨w₁, hw₁, hgw₁⟩ := hg.uIcc_subset_image hab (hsub ⟨le_rfl, hc⟩)
  obtain ⟨w₂, hw₂, hgw₂⟩ := hg.uIcc_subset_image hab (hsub ⟨hc, le_rfl⟩)
  have hab' : min w₁ w₂ ≤ max w₁ w₂ := le_max_of_le_left (min_le_left _ _)
  have hsub_ab : Set.Icc (min w₁ w₂) (max w₁ w₂) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (le_min hw₁.1 hw₂.1) (max_le hw₁.2 hw₂.2)
  refine ⟨min w₁ w₂, max w₁ w₂, hab', ?_, hsub_ab, hg.mono hab' hsub_ab, ?_⟩
  · obtain ⟨s, hs, h_eq⟩ := hg
    have hx_eq : s * (x - a) = g x - g a := by linarith [h_eq x hx]
    have hw₁_eq : s * (w₁ - a) = c₁ - g a := by linarith [h_eq w₁ hw₁, hgw₁]
    have hw₂_eq : s * (w₂ - a) = c₂ - g a := by linarith [h_eq w₂ hw₂, hgw₂]
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · exact ⟨(min_le_right _ _).trans (by nlinarith [hgx.2]),
        (by nlinarith [hgx.1] : x ≤ w₁).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans (by nlinarith [hgx.1]),
        (by nlinarith [hgx.2] : x ≤ w₂).trans (le_max_right _ _)⟩
  · rcases le_total w₁ w₂ with hle | hle
    · rw [min_eq_left hle, max_eq_right hle, hgw₁, hgw₂, Set.uIcc_of_le hc]
    · rw [min_eq_right hle, max_eq_left hle, hgw₂, hgw₁, Set.uIcc_comm, Set.uIcc_of_le hc]

/-- If $g$ is affine on $[a', b']$ ($a' \le b'$) with $\mathrm{uIcc}(g(a'), g(b')) = [c_1, c_2]$
($c_1 \le c_2$) and $h$ is affine on $[c_1, c_2]$, then $h \circ g$ is affine on $[a', b']$. -/
lemma IsAffineOnIcc.comp_of_uIcc_eq {g h : ℝ → ℝ} {a' b' c₁ c₂ : ℝ}
    (hab' : a' ≤ b') (hc : c₁ ≤ c₂) (hg : IsAffineOnIcc g a' b')
    (huIcc : Set.uIcc (g a') (g b') = Set.Icc c₁ c₂) (hh : IsAffineOnIcc h c₁ c₂) :
    IsAffineOnIcc (h ∘ g) a' b' := by
  have h_ends := (Set.Icc_eq_Icc_iff hc).mp huIcc.symm
  exact hg.comp hab' (by rw [← h_ends.1, ← h_ends.2]; exact hh)

/-- In linear orders $\alpha$ and $\beta$, if $\mathrm{uIcc}(u, v) = [c_1, c_2]$ ($c_1 \le c_2$),
then $\mathrm{uIcc}(h(u), h(v)) = \mathrm{uIcc}(h(c_1), h(c_2))$ for any $h : \alpha \to \beta$. -/
lemma uIcc_apply_eq_of_uIcc_eq_Icc {α β : Type*} [LinearOrder α] [LinearOrder β] (h : α → β)
    {u v c₁ c₂ : α} (hc : c₁ ≤ c₂) (huIcc : Set.uIcc u v = Set.Icc c₁ c₂) :
    Set.uIcc (h u) (h v) = Set.uIcc (h c₁) (h c₂) := by
  have h_ends := (Set.Icc_eq_Icc_iff hc).mp huIcc.symm
  have hc₁ : c₁ = min u v := h_ends.1
  have hc₂ : c₂ = max u v := h_ends.2
  rcases le_total u v with hle | hle
  · rw [hc₁, hc₂, min_eq_left hle, max_eq_right hle]
  · rw [hc₁, hc₂, min_eq_right hle, max_eq_left hle, Set.uIcc_comm]

/-- If $b_r + 1 \le b_{r+1}$ or $b_r + 1 \le b_{r+2}$ whenever $r \ge I_0$ and $b_r \le K$, then
for every $n \le K + 1$ there exists $r \ge I_0$ with $n \le b_r$. -/
lemma exists_ge_of_step_or_two_step {b : ℕ → ℕ} {I₀ K : ℕ}
    (hstep : ∀ r ≥ I₀, b r ≤ K → b r + 1 ≤ b (r + 1) ∨ b r + 1 ≤ b (r + 2))
    {n : ℕ} (hn : n ≤ K + 1) :
    ∃ r ≥ I₀, n ≤ b r := by
  induction n with
  | zero => exact ⟨I₀, le_rfl, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨r, hrI, hmr⟩ := ih (by omega)
    rcases lt_or_ge m (b r) with hlt | hle
    · exact ⟨r, hrI, hlt⟩
    · have hbm : b r = m := le_antisymm hle hmr
      rcases hstep r hrI (by omega) with h1 | h2
      · exact ⟨r + 1, by omega, by omega⟩
      · exact ⟨r + 2, by omega, by omega⟩

/-- Combinatorial progression lemma for induced branch indices: if $b_r \le b_{r+1} + 1$ for all
$r \ge I_0$ and whenever $b_r \le K$ ($r \ge I_0$) we have $b_r + 1 \le b_{r+1}$ or
$b_r + 1 \le b_{r+2}$, then there exists $J \ge I_0$ such that $K - 1 \le b_i$ for all $i \ge J$. -/
lemma eventually_ge_of_step_or_two_step {b : ℕ → ℕ} {I₀ K : ℕ}
    (hdrop : ∀ r ≥ I₀, b r ≤ b (r + 1) + 1)
    (hstep : ∀ r ≥ I₀, b r ≤ K → b r + 1 ≤ b (r + 1) ∨ b r + 1 ≤ b (r + 2)) :
    ∃ J ≥ I₀, ∀ i ≥ J, K - 1 ≤ b i := by
  obtain ⟨J, hJI, hJK⟩ := exists_ge_of_step_or_two_step hstep (le_rfl : K + 1 ≤ K + 1)
  have hstay : ∀ d : ℕ, ∀ r ≥ I₀, K + 1 ≤ b r → K - 1 ≤ b (r + d) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro r hrI hbr
      rcases Nat.eq_zero_or_pos d with rfl | hd1
      · rw [Nat.add_zero]; omega
      · have hdr1 := hdrop r hrI
        rcases lt_or_ge K (b (r + 1)) with hgt | hle
        · rw [show r + d = (r + 1) + (d - 1) by omega]
          exact ih (d - 1) (by omega) (r + 1) (by omega) hgt
        · rcases eq_or_lt_of_le (by omega : 1 ≤ d) with hd_eq | hd2
          · rw [← hd_eq]; omega
          · have hst := hstep (r + 1) (by omega) hle
            rw [show r + 1 + 1 = r + 2 from rfl, show r + 1 + 2 = r + 3 from rfl] at hst
            rcases hst with hs1 | hs2
            · rw [show r + d = (r + 2) + (d - 2) by omega]
              exact ih (d - 2) (by omega) (r + 2) (by omega) (by omega)
            · rcases eq_or_lt_of_le (by omega : 2 ≤ d) with hd2_eq | hd3
              · have hdr2 := hdrop (r + 1) (by omega)
                rw [show r + 1 + 1 = r + 2 from rfl] at hdr2; rw [← hd2_eq]; omega
              · rw [show r + d = (r + 3) + (d - 3) by omega]
                exact ih (d - 3) (by omega) (r + 3) (by omega) (by omega)
  refine ⟨J, hJI, fun i hi ↦ ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact hstay d J hJI hJK

end AffineBranchPullbacks

end Dynamics
