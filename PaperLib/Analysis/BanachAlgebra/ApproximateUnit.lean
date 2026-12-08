/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.ContinuousMap.Cocompact.ZeroExtension
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix

import TauCeti.Analysis.Normed.Ring.ApproximateUnit

/-!
# One-Sided, Bounded, and Contractive Approximate Units

Filter, directed-net, and finite-subset formulations of left, right, and two-sided bounded and
contractive approximate units, Dixon's combination theorem, isometric multiplicative equivalence
transport, $C^*$-algebra and $C_0$-vanishing-subalgebra bridges, and $2 \times 2$ matrix separation
witnesses.

Side convention (contrasting with `Filter.IsApproximateUnit`, which names `m`'s side): a **left**
approximate unit satisfies `uᵢ * a → a` (`Tendsto (· * a) l (𝓝 a)`), and a **right** approximate
unit satisfies `a * uᵢ → a` (`Tendsto (a * ·) l (𝓝 a)`).

## Main declarations

* `Filter.IsLeftApproximateUnit`, `Filter.IsRightApproximateUnit`,
  `Filter.isApproximateUnit_iff_left_and_right`, `Filter.IsBounded*ApproximateUnit`,
  `Filter.IsContractive*ApproximateUnit`
* `NormedRing.HasBounded*ApproximateUnit`, `NormedRing.HasContractive*ApproximateUnit`,
  `NormedRing.hasBoundedApproximateUnit_iff_left_and_right`,
  `MulEquiv.has*ApproximateUnit_iff`, `LinearIsometryEquiv.has*ApproximateUnit_iff`
* `CStarAlgebra.hasContractiveApproximateUnit`, `ZeroAtInftyContinuousMap.vanishingSubalgebra`,
  `ZeroAtInftyContinuousMap.hasContractiveApproximateUnit_vanishingSubalgebra`,
  `ZeroAtInftyContinuousMap.exists_net_contractiveApproximateUnit_vanishing`
* `NormedRing.exists_hasContractiveRight_and_not_hasBoundedLeft`,
  `NormedRing.exists_hasContractiveLeft_and_not_hasBoundedRight`,
  `NormedRing.exists_hasBounded_and_not_hasContractive`
-/

@[expose] public section

open Filter Topology

universe u v

/-! ### Filter-level one-sided, bounded, and contractive approximate units -/

namespace Filter

section TopologicalMul
variable {α : Type*} [TopologicalSpace α] [Mul α]

/-- A proper filter `l` on `α` is a **left approximate unit** if `e * m → m` along `l`. -/
structure IsLeftApproximateUnit (l : Filter α) : Prop where
  /-- Left multiplication by elements along `l` tends to the identity map. -/
  tendsto_mul_right m : Tendsto (· * m) l (𝓝 m)
  /-- The filter is proper (`l ≠ ⊥`). -/
  protected [neBot : NeBot l]

/-- A proper filter `l` on `α` is a **right approximate unit** if `m * e → m` along `l`. -/
structure IsRightApproximateUnit (l : Filter α) : Prop where
  /-- Right multiplication by elements along `l` tends to the identity map. -/
  tendsto_mul_left m : Tendsto (m * ·) l (𝓝 m)
  /-- The filter is proper (`l ≠ ⊥`). -/
  protected [neBot : NeBot l]

/-- Equivalence characterizing `Filter.IsLeftApproximateUnit`. -/
@[grind =] theorem isLeftApproximateUnit_iff {l : Filter α} :
    l.IsLeftApproximateUnit ↔ l.NeBot ∧ ∀ m : α, Tendsto (· * m) l (𝓝 m) :=
  ⟨fun h ↦ ⟨h.neBot, h.tendsto_mul_right⟩, fun ⟨_, ht⟩ ↦ ⟨ht⟩⟩

/-- Equivalence characterizing `Filter.IsRightApproximateUnit`. -/
@[grind =] theorem isRightApproximateUnit_iff {l : Filter α} :
    l.IsRightApproximateUnit ↔ l.NeBot ∧ ∀ m : α, Tendsto (m * ·) l (𝓝 m) :=
  ⟨fun h ↦ ⟨h.neBot, h.tendsto_mul_left⟩, fun ⟨_, ht⟩ ↦ ⟨ht⟩⟩

/-- Every two-sided approximate unit filter is a left approximate unit. -/
theorem IsApproximateUnit.toIsLeftApproximateUnit {l : Filter α} (hl : l.IsApproximateUnit) :
    l.IsLeftApproximateUnit := have := hl.neBot; ⟨hl.tendsto_mul_right⟩

/-- Every two-sided approximate unit filter is a right approximate unit. -/
theorem IsApproximateUnit.toIsRightApproximateUnit {l : Filter α} (hl : l.IsApproximateUnit) :
    l.IsRightApproximateUnit := have := hl.neBot; ⟨hl.tendsto_mul_left⟩

/-- A filter that is both a left and a right approximate unit is a two-sided approximate unit. -/
theorem IsApproximateUnit.of_left_and_right {l : Filter α} (hl : l.IsLeftApproximateUnit)
    (hr : l.IsRightApproximateUnit) : l.IsApproximateUnit :=
  have := hl.neBot; ⟨hr.tendsto_mul_left, hl.tendsto_mul_right⟩

/-- A filter is a two-sided approximate unit iff it is both a left and a right approximate unit. -/
theorem isApproximateUnit_iff_left_and_right {l : Filter α} :
    l.IsApproximateUnit ↔ l.IsLeftApproximateUnit ∧ l.IsRightApproximateUnit :=
  ⟨fun h ↦ ⟨h.toIsLeftApproximateUnit, h.toIsRightApproximateUnit⟩,
    fun ⟨hl, hr⟩ ↦ IsApproximateUnit.of_left_and_right hl hr⟩

/-- Monotonicity of `Filter.IsLeftApproximateUnit` to smaller proper filters. -/
theorem IsLeftApproximateUnit.mono {l l' : Filter α} (hl : l.IsLeftApproximateUnit)
    (hle : l' ≤ l) [l'.NeBot] : l'.IsLeftApproximateUnit :=
  ⟨fun m ↦ (hl.tendsto_mul_right m).mono_left hle⟩

/-- Monotonicity of `Filter.IsRightApproximateUnit` to smaller proper filters. -/
theorem IsRightApproximateUnit.mono {l l' : Filter α} (hl : l.IsRightApproximateUnit)
    (hle : l' ≤ l) [l'.NeBot] : l'.IsRightApproximateUnit :=
  ⟨fun m ↦ (hl.tendsto_mul_left m).mono_left hle⟩

end TopologicalMul

section NormedMul
variable {α : Type*} [TopologicalSpace α] [Mul α] [Norm α]

/-- A left approximate unit filter with `∀ᶠ x in l, ‖x‖ ≤ r` for some `r > 0`. -/
structure IsBoundedLeftApproximateUnit (l : Filter α) : Prop extends l.IsLeftApproximateUnit where
  /-- Positive eventual norm bound along `l`. -/
  exists_norm_le : ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in l, ‖x‖ ≤ r

/-- A right approximate unit filter with `∀ᶠ x in l, ‖x‖ ≤ r` for some `r > 0`. -/
structure IsBoundedRightApproximateUnit (l : Filter α) : Prop extends l.IsRightApproximateUnit where
  /-- Positive eventual norm bound along `l`. -/
  exists_norm_le : ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in l, ‖x‖ ≤ r

/-- A two-sided approximate unit filter with `∀ᶠ x in l, ‖x‖ ≤ r` for some `r > 0`. -/
structure IsBoundedApproximateUnit (l : Filter α) : Prop extends l.IsApproximateUnit where
  /-- Positive eventual norm bound along `l`. -/
  exists_norm_le : ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in l, ‖x‖ ≤ r

/-- A left approximate unit filter with `∀ᶠ x in l, ‖x‖ ≤ 1`. -/
structure IsContractiveLeftApproximateUnit (l : Filter α) :
    Prop extends l.IsLeftApproximateUnit where
  /-- Elements along `l` eventually have norm at most `1`. -/
  eventually_norm_le_one : ∀ᶠ x in l, ‖x‖ ≤ 1

/-- A right approximate unit filter with `∀ᶠ x in l, ‖x‖ ≤ 1`. -/
structure IsContractiveRightApproximateUnit (l : Filter α) :
    Prop extends l.IsRightApproximateUnit where
  /-- Elements along `l` eventually have norm at most `1`. -/
  eventually_norm_le_one : ∀ᶠ x in l, ‖x‖ ≤ 1

/-- A two-sided approximate unit filter with `∀ᶠ x in l, ‖x‖ ≤ 1`. -/
structure IsContractiveApproximateUnit (l : Filter α) : Prop extends l.IsApproximateUnit where
  /-- Elements along `l` eventually have norm at most `1`. -/
  eventually_norm_le_one : ∀ᶠ x in l, ‖x‖ ≤ 1

/-- Equivalence characterizing `Filter.IsBoundedLeftApproximateUnit`. -/
@[grind =] theorem isBoundedLeftApproximateUnit_iff {l : Filter α} :
    l.IsBoundedLeftApproximateUnit ↔
      l.IsLeftApproximateUnit ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in l, ‖x‖ ≤ r :=
  ⟨fun h ↦ ⟨h.toIsLeftApproximateUnit, h.exists_norm_le⟩, fun ⟨hl, hr⟩ ↦ ⟨hl, hr⟩⟩

/-- Equivalence characterizing `Filter.IsBoundedRightApproximateUnit`. -/
@[grind =] theorem isBoundedRightApproximateUnit_iff {l : Filter α} :
    l.IsBoundedRightApproximateUnit ↔
      l.IsRightApproximateUnit ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in l, ‖x‖ ≤ r :=
  ⟨fun h ↦ ⟨h.toIsRightApproximateUnit, h.exists_norm_le⟩, fun ⟨hr, hb⟩ ↦ ⟨hr, hb⟩⟩

/-- Equivalence characterizing `Filter.IsBoundedApproximateUnit`. -/
@[grind =] theorem isBoundedApproximateUnit_iff {l : Filter α} :
    l.IsBoundedApproximateUnit ↔ l.IsApproximateUnit ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ x in l, ‖x‖ ≤ r :=
  ⟨fun h ↦ ⟨h.toIsApproximateUnit, h.exists_norm_le⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, hb⟩⟩

/-- Equivalence characterizing `Filter.IsContractiveLeftApproximateUnit`. -/
@[grind =] theorem isContractiveLeftApproximateUnit_iff {l : Filter α} :
    l.IsContractiveLeftApproximateUnit ↔ l.IsLeftApproximateUnit ∧ ∀ᶠ x in l, ‖x‖ ≤ 1 :=
  ⟨fun h ↦ ⟨h.toIsLeftApproximateUnit, h.eventually_norm_le_one⟩, fun ⟨hl, hn⟩ ↦ ⟨hl, hn⟩⟩

/-- Equivalence characterizing `Filter.IsContractiveRightApproximateUnit`. -/
@[grind =] theorem isContractiveRightApproximateUnit_iff {l : Filter α} :
    l.IsContractiveRightApproximateUnit ↔ l.IsRightApproximateUnit ∧ ∀ᶠ x in l, ‖x‖ ≤ 1 :=
  ⟨fun h ↦ ⟨h.toIsRightApproximateUnit, h.eventually_norm_le_one⟩, fun ⟨hr, hn⟩ ↦ ⟨hr, hn⟩⟩

/-- Equivalence characterizing `Filter.IsContractiveApproximateUnit`. -/
@[grind =] theorem isContractiveApproximateUnit_iff {l : Filter α} :
    l.IsContractiveApproximateUnit ↔ l.IsApproximateUnit ∧ ∀ᶠ x in l, ‖x‖ ≤ 1 :=
  ⟨fun h ↦ ⟨h.toIsApproximateUnit, h.eventually_norm_le_one⟩, fun ⟨ha, hn⟩ ↦ ⟨ha, hn⟩⟩

/-- Monotonicity of `Filter.IsBoundedLeftApproximateUnit` to smaller proper filters. -/
theorem IsBoundedLeftApproximateUnit.mono {l l' : Filter α} (hl : l.IsBoundedLeftApproximateUnit)
    (hle : l' ≤ l) [l'.NeBot] : l'.IsBoundedLeftApproximateUnit :=
  let ⟨r, hr, hb⟩ := hl.exists_norm_le
  ⟨⟨fun m ↦ (hl.tendsto_mul_right m).mono_left hle⟩, r, hr, hb.filter_mono hle⟩

/-- Monotonicity of `Filter.IsBoundedRightApproximateUnit` to smaller proper filters. -/
theorem IsBoundedRightApproximateUnit.mono {l l' : Filter α} (hl : l.IsBoundedRightApproximateUnit)
    (hle : l' ≤ l) [l'.NeBot] : l'.IsBoundedRightApproximateUnit :=
  let ⟨r, hr, hb⟩ := hl.exists_norm_le
  ⟨⟨fun m ↦ (hl.tendsto_mul_left m).mono_left hle⟩, r, hr, hb.filter_mono hle⟩

/-- Monotonicity of `Filter.IsBoundedApproximateUnit` to smaller proper filters. -/
theorem IsBoundedApproximateUnit.mono {l l' : Filter α} (hl : l.IsBoundedApproximateUnit)
    (hle : l' ≤ l) [l'.NeBot] : l'.IsBoundedApproximateUnit :=
  let ⟨r, hr, hb⟩ := hl.exists_norm_le
  ⟨⟨fun m ↦ (hl.tendsto_mul_left m).mono_left hle, fun m ↦ (hl.tendsto_mul_right m).mono_left hle⟩,
    r, hr, hb.filter_mono hle⟩

/-- Monotonicity of `Filter.IsContractiveLeftApproximateUnit` to smaller proper filters. -/
theorem IsContractiveLeftApproximateUnit.mono {l l' : Filter α}
    (hl : l.IsContractiveLeftApproximateUnit) (hle : l' ≤ l) [l'.NeBot] :
    l'.IsContractiveLeftApproximateUnit :=
  ⟨hl.toIsLeftApproximateUnit.mono hle, hl.eventually_norm_le_one.filter_mono hle⟩

/-- Monotonicity of `Filter.IsContractiveRightApproximateUnit` to smaller proper filters. -/
theorem IsContractiveRightApproximateUnit.mono {l l' : Filter α}
    (hl : l.IsContractiveRightApproximateUnit) (hle : l' ≤ l) [l'.NeBot] :
    l'.IsContractiveRightApproximateUnit :=
  ⟨hl.toIsRightApproximateUnit.mono hle, hl.eventually_norm_le_one.filter_mono hle⟩

/-- Monotonicity of `Filter.IsContractiveApproximateUnit` to smaller proper filters. -/
theorem IsContractiveApproximateUnit.mono {l l' : Filter α} (hl : l.IsContractiveApproximateUnit)
    (hle : l' ≤ l) [l'.NeBot] : l'.IsContractiveApproximateUnit :=
  ⟨⟨fun m ↦ (hl.tendsto_mul_left m).mono_left hle, fun m ↦ (hl.tendsto_mul_right m).mono_left hle⟩,
    hl.eventually_norm_le_one.filter_mono hle⟩

/-- Every bounded two-sided approximate unit filter is a bounded left approximate unit. -/
theorem IsBoundedApproximateUnit.toIsBoundedLeftApproximateUnit {l : Filter α}
    (hl : l.IsBoundedApproximateUnit) : l.IsBoundedLeftApproximateUnit :=
  ⟨hl.toIsApproximateUnit.toIsLeftApproximateUnit, hl.exists_norm_le⟩

/-- Every bounded two-sided approximate unit filter is a bounded right approximate unit. -/
theorem IsBoundedApproximateUnit.toIsBoundedRightApproximateUnit {l : Filter α}
    (hl : l.IsBoundedApproximateUnit) : l.IsBoundedRightApproximateUnit :=
  ⟨hl.toIsApproximateUnit.toIsRightApproximateUnit, hl.exists_norm_le⟩

/-- A filter is a bounded two-sided approximate unit iff it is both bounded left and right. -/
@[grind =] theorem isBoundedApproximateUnit_iff_left_and_right {l : Filter α} :
    l.IsBoundedApproximateUnit ↔
      l.IsBoundedLeftApproximateUnit ∧ l.IsBoundedRightApproximateUnit :=
  ⟨fun h ↦ ⟨h.toIsBoundedLeftApproximateUnit, h.toIsBoundedRightApproximateUnit⟩,
    fun ⟨hl, hr⟩ ↦ ⟨IsApproximateUnit.of_left_and_right hl.toIsLeftApproximateUnit
      hr.toIsRightApproximateUnit, hl.exists_norm_le⟩⟩

/-- Every contractive left approximate unit filter is bounded (`r = 1`). -/
theorem IsContractiveLeftApproximateUnit.toIsBoundedLeftApproximateUnit {l : Filter α}
    (hl : l.IsContractiveLeftApproximateUnit) : l.IsBoundedLeftApproximateUnit :=
  ⟨hl.toIsLeftApproximateUnit, 1, zero_lt_one, hl.eventually_norm_le_one⟩

/-- Every contractive right approximate unit filter is bounded (`r = 1`). -/
theorem IsContractiveRightApproximateUnit.toIsBoundedRightApproximateUnit {l : Filter α}
    (hl : l.IsContractiveRightApproximateUnit) : l.IsBoundedRightApproximateUnit :=
  ⟨hl.toIsRightApproximateUnit, 1, zero_lt_one, hl.eventually_norm_le_one⟩

/-- Every contractive two-sided approximate unit filter is bounded (`r = 1`). -/
theorem IsContractiveApproximateUnit.toIsBoundedApproximateUnit {l : Filter α}
    (hl : l.IsContractiveApproximateUnit) : l.IsBoundedApproximateUnit :=
  ⟨hl.toIsApproximateUnit, 1, zero_lt_one, hl.eventually_norm_le_one⟩

/-- Every contractive two-sided approximate unit filter is a contractive left approximate unit. -/
theorem IsContractiveApproximateUnit.toIsContractiveLeftApproximateUnit {l : Filter α}
    (hl : l.IsContractiveApproximateUnit) : l.IsContractiveLeftApproximateUnit :=
  ⟨hl.toIsApproximateUnit.toIsLeftApproximateUnit, hl.eventually_norm_le_one⟩

/-- Every contractive two-sided approximate unit filter is a contractive right approximate unit. -/
theorem IsContractiveApproximateUnit.toIsContractiveRightApproximateUnit {l : Filter α}
    (hl : l.IsContractiveApproximateUnit) : l.IsContractiveRightApproximateUnit :=
  ⟨hl.toIsApproximateUnit.toIsRightApproximateUnit, hl.eventually_norm_le_one⟩

/-- A filter is a contractive two-sided approximate unit iff it is contractive left and right. -/
@[grind =] theorem isContractiveApproximateUnit_iff_left_and_right {l : Filter α} :
    l.IsContractiveApproximateUnit ↔
      l.IsContractiveLeftApproximateUnit ∧ l.IsContractiveRightApproximateUnit :=
  ⟨fun h ↦ ⟨h.toIsContractiveLeftApproximateUnit, h.toIsContractiveRightApproximateUnit⟩,
    fun ⟨hl, hr⟩ ↦ ⟨IsApproximateUnit.of_left_and_right hl.toIsLeftApproximateUnit
      hr.toIsRightApproximateUnit, hl.eventually_norm_le_one⟩⟩

end NormedMul

/-- Every increasing approximate unit in a non-unital $C^*$-algebra is contractive two-sided. -/
theorem IsIncreasingApproximateUnit.toIsContractiveApproximateUnit {A : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] {l : Filter A}
    (hl : l.IsIncreasingApproximateUnit) : l.IsContractiveApproximateUnit where
  toIsApproximateUnit := hl.toIsApproximateUnit; eventually_norm_le_one := hl.eventually_norm

end Filter

/-! ### Net-level approximate unit predicates and characterizations -/

namespace NormedRing

section Definitions
variable (A : Type u) [TopologicalSpace A] [Mul A] [Norm A]

/-- `A` has a **bounded left approximate unit** if a bounded net `(uᵢ)` satisfies `uᵢ * a → a`. -/
def HasBoundedLeftApproximateUnit : Prop := ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ)
  (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧ (∀ i : Λ, ‖u i‖ ≤ r) ∧
  ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)

/-- `A` has a **bounded right approximate unit** if a bounded net `(uᵢ)` satisfies `a * uᵢ → a`. -/
def HasBoundedRightApproximateUnit : Prop := ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ)
  (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧ (∀ i : Λ, ‖u i‖ ≤ r) ∧
  ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)

/-- `A` has a **bounded approximate unit** if a bounded net fixes `A` on both sides. -/
def HasBoundedApproximateUnit : Prop := ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ)
  (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧ (∀ i : Λ, ‖u i‖ ≤ r) ∧
  (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
  ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)

/-- `A` has a **contractive left approximate unit** if a net with `‖uᵢ‖ ≤ 1` fixes left mul. -/
def HasContractiveLeftApproximateUnit : Prop := ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ)
  (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A), (∀ i : Λ, ‖u i‖ ≤ 1) ∧
  ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)

/-- `A` has a **contractive right approximate unit** if a net with `‖uᵢ‖ ≤ 1` fixes right mul. -/
def HasContractiveRightApproximateUnit : Prop := ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ)
  (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A), (∀ i : Λ, ‖u i‖ ≤ 1) ∧
  ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)

/-- `A` has a **contractive approximate unit** if a net with `‖uᵢ‖ ≤ 1` fixes both sides. -/
def HasContractiveApproximateUnit : Prop := ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ)
  (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A), (∀ i : Λ, ‖u i‖ ≤ 1) ∧
  (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
  ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)

/-- Definitional unfolding of `NormedRing.HasBoundedLeftApproximateUnit`. -/
theorem hasBoundedLeftApproximateUnit_def : HasBoundedLeftApproximateUnit A = ∃ (Λ : Type u)
    (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧
    (∀ i : Λ, ‖u i‖ ≤ r) ∧ ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a) := rfl

/-- Characterization of `NormedRing.HasBoundedLeftApproximateUnit`. -/
@[grind =] theorem hasBoundedLeftApproximateUnit_iff : HasBoundedLeftApproximateUnit A ↔
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A)
      (r : ℝ), 0 < r ∧ (∀ i : Λ, ‖u i‖ ≤ r) ∧
      ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a) := Iff.rfl

/-- Definitional unfolding of `NormedRing.HasBoundedRightApproximateUnit`. -/
theorem hasBoundedRightApproximateUnit_def : HasBoundedRightApproximateUnit A = ∃ (Λ : Type u)
    (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧
    (∀ i : Λ, ‖u i‖ ≤ r) ∧ ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := rfl

/-- Characterization of `NormedRing.HasBoundedRightApproximateUnit`. -/
@[grind =] theorem hasBoundedRightApproximateUnit_iff : HasBoundedRightApproximateUnit A ↔
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A)
      (r : ℝ), 0 < r ∧ (∀ i : Λ, ‖u i‖ ≤ r) ∧
      ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := Iff.rfl

/-- Definitional unfolding of `NormedRing.HasBoundedApproximateUnit`. -/
theorem hasBoundedApproximateUnit_def : HasBoundedApproximateUnit A = ∃ (Λ : Type u)
    (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧
    (∀ i : Λ, ‖u i‖ ≤ r) ∧ (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
    ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := rfl

/-- Characterization of `NormedRing.HasBoundedApproximateUnit`. -/
@[grind =] theorem hasBoundedApproximateUnit_iff : HasBoundedApproximateUnit A ↔ ∃ (Λ : Type u)
    (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A) (r : ℝ), 0 < r ∧
    (∀ i : Λ, ‖u i‖ ≤ r) ∧ (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
    ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := Iff.rfl

/-- Definitional unfolding of `NormedRing.HasContractiveLeftApproximateUnit`. -/
theorem hasContractiveLeftApproximateUnit_def : HasContractiveLeftApproximateUnit A =
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ 1) ∧ ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a) := rfl

/-- Characterization of `NormedRing.HasContractiveLeftApproximateUnit`. -/
@[grind =] theorem hasContractiveLeftApproximateUnit_iff : HasContractiveLeftApproximateUnit A ↔
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ 1) ∧ ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a) := Iff.rfl

/-- Definitional unfolding of `NormedRing.HasContractiveRightApproximateUnit`. -/
theorem hasContractiveRightApproximateUnit_def : HasContractiveRightApproximateUnit A =
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ 1) ∧ ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := rfl

/-- Characterization of `NormedRing.HasContractiveRightApproximateUnit`. -/
@[grind =] theorem hasContractiveRightApproximateUnit_iff : HasContractiveRightApproximateUnit A ↔
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ 1) ∧ ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := Iff.rfl

/-- Definitional unfolding of `NormedRing.HasContractiveApproximateUnit`. -/
theorem hasContractiveApproximateUnit_def : HasContractiveApproximateUnit A = ∃ (Λ : Type u)
    (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
    (∀ i : Λ, ‖u i‖ ≤ 1) ∧ (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
    ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := rfl

/-- Characterization of `NormedRing.HasContractiveApproximateUnit`. -/
@[grind =] theorem hasContractiveApproximateUnit_iff : HasContractiveApproximateUnit A ↔
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ 1) ∧ (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
      ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) := Iff.rfl

end Definitions

section ImplicationsAndFilters
variable {A : Type u} [TopologicalSpace A] [Mul A] [Norm A]

/-- A contractive left approximate unit is a bounded left approximate unit (`r = 1`). -/
theorem HasContractiveLeftApproximateUnit.hasBoundedLeftApproximateUnit
    (h : HasContractiveLeftApproximateUnit A) : HasBoundedLeftApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, hu, ht⟩ := h; ⟨Λ, hne, hpre, hdir, u, 1, zero_lt_one, hu, ht⟩

/-- A contractive right approximate unit is a bounded right approximate unit (`r = 1`). -/
theorem HasContractiveRightApproximateUnit.hasBoundedRightApproximateUnit
    (h : HasContractiveRightApproximateUnit A) : HasBoundedRightApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, hu, ht⟩ := h; ⟨Λ, hne, hpre, hdir, u, 1, zero_lt_one, hu, ht⟩

/-- A contractive two-sided approximate unit is a bounded two-sided approximate unit (`r = 1`). -/
theorem HasContractiveApproximateUnit.hasBoundedApproximateUnit
    (h : HasContractiveApproximateUnit A) : HasBoundedApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, hu, htl, htr⟩ := h
  ⟨Λ, hne, hpre, hdir, u, 1, zero_lt_one, hu, htl, htr⟩

/-- A bounded two-sided approximate unit is a bounded left approximate unit. -/
theorem HasBoundedApproximateUnit.hasBoundedLeftApproximateUnit
    (h : HasBoundedApproximateUnit A) : HasBoundedLeftApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, r, hr, hu, htl, _⟩ := h; ⟨Λ, hne, hpre, hdir, u, r, hr, hu, htl⟩

/-- A bounded two-sided approximate unit is a bounded right approximate unit. -/
theorem HasBoundedApproximateUnit.hasBoundedRightApproximateUnit
    (h : HasBoundedApproximateUnit A) : HasBoundedRightApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, r, hr, hu, _, htr⟩ := h; ⟨Λ, hne, hpre, hdir, u, r, hr, hu, htr⟩

/-- A contractive two-sided approximate unit is a contractive left approximate unit. -/
theorem HasContractiveApproximateUnit.hasContractiveLeftApproximateUnit
    (h : HasContractiveApproximateUnit A) : HasContractiveLeftApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, hu, htl, _⟩ := h; ⟨Λ, hne, hpre, hdir, u, hu, htl⟩

/-- A contractive two-sided approximate unit is a contractive right approximate unit. -/
theorem HasContractiveApproximateUnit.hasContractiveRightApproximateUnit
    (h : HasContractiveApproximateUnit A) : HasContractiveRightApproximateUnit A :=
  let ⟨Λ, hne, hpre, hdir, u, hu, _, htr⟩ := h; ⟨Λ, hne, hpre, hdir, u, hu, htr⟩

omit [TopologicalSpace A] [Mul A] in
private lemma exists_net_tendsto_filter_of_eventually_norm_le {l : Filter A} [hl : l.NeBot]
    {r : ℝ} (hb : ∀ᶠ x in l, ‖x‖ ≤ r) :
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ r) ∧ Tendsto u atTop l := by
  let E : Set A := {x : A | ‖x‖ ≤ r}
  let Λ : Type u := OrderDual {s : Set A // s ∈ l ∧ s ⊆ E}
  let _ : Nonempty Λ := ⟨OrderDual.toDual ⟨E, hb, Set.Subset.rfl⟩⟩
  have _ : IsDirectedOrder Λ := ⟨fun s t ↦
    ⟨OrderDual.toDual ⟨(OrderDual.ofDual s).1 ∩ (OrderDual.ofDual t).1,
      inter_mem (OrderDual.ofDual s).2.1 (OrderDual.ofDual t).2.1,
      Set.inter_subset_left.trans (OrderDual.ofDual s).2.2⟩,
      Set.inter_subset_left, Set.inter_subset_right⟩⟩
  let u : Λ → A := fun s ↦ (hl.nonempty_of_mem (OrderDual.ofDual s).2.1).choose
  have hu : ∀ s : Λ, u s ∈ (OrderDual.ofDual s).1 :=
    fun s ↦ (hl.nonempty_of_mem (OrderDual.ofDual s).2.1).choose_spec
  refine ⟨Λ, inferInstance, inferInstance, inferInstance, u,
    fun s ↦ (OrderDual.ofDual s).2.2 (hu s), fun U hU ↦ ?_⟩
  rw [mem_map, mem_atTop_sets]
  exact ⟨OrderDual.toDual ⟨U ∩ E, inter_mem hU hb, Set.inter_subset_right⟩,
    fun s hs ↦ (hs (hu s)).1⟩

omit [Mul A] in
private lemma filter_to_net_single {l : Filter A} (hnb : l.NeBot) {r : ℝ}
    (hb : ∀ᶠ x in l, ‖x‖ ≤ r) {G : A → A → A} (ht : ∀ a : A, Tendsto (G a) l (𝓝 a)) :
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ r) ∧ ∀ a : A, Tendsto (fun i ↦ G a (u i)) atTop (𝓝 a) :=
  let ⟨Λ, hne, hpre, hdir, u, hn, htu⟩ := exists_net_tendsto_filter_of_eventually_norm_le hb
  ⟨Λ, hne, hpre, hdir, u, hn, fun a ↦ (ht a).comp htu⟩

private lemma filter_to_net_two {l : Filter A} (hnb : l.NeBot) {r : ℝ}
    (hb : ∀ᶠ x in l, ‖x‖ ≤ r) (htl : ∀ a : A, Tendsto (· * a) l (𝓝 a))
    (htr : ∀ a : A, Tendsto (a * ·) l (𝓝 a)) :
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·)) (u : Λ → A),
      (∀ i : Λ, ‖u i‖ ≤ r) ∧ (∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) ∧
      ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a) :=
  let ⟨Λ, hne, hpre, hdir, u, hn, htu⟩ := exists_net_tendsto_filter_of_eventually_norm_le hb
  ⟨Λ, hne, hpre, hdir, u, hn, fun a ↦ (htl a).comp htu, fun a ↦ (htr a).comp htu⟩

omit [Norm A] in
private lemma map_isLeft {Λ : Type v} [Nonempty Λ] [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (u : Λ → A) (ht : ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) :
    (map u atTop).IsLeftApproximateUnit :=
  have := atTop_neBot.map u; ⟨fun a ↦ tendsto_map'_iff.2 (ht a)⟩

omit [Norm A] in
private lemma map_isRight {Λ : Type v} [Nonempty Λ] [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    (u : Λ → A) (ht : ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)) :
    (map u atTop).IsRightApproximateUnit :=
  have := atTop_neBot.map u; ⟨fun a ↦ tendsto_map'_iff.2 (ht a)⟩

/-- `HasBoundedLeftApproximateUnit` iff a `Filter.IsBoundedLeftApproximateUnit` exists. -/
@[grind =] theorem hasBoundedLeftApproximateUnit_iff_exists_filter :
    HasBoundedLeftApproximateUnit A ↔ ∃ l : Filter A, l.IsBoundedLeftApproximateUnit :=
  ⟨fun ⟨_, _, _, _, u, r, hr, hn, ht⟩ ↦
      ⟨map u atTop, map_isLeft u ht, r, hr, eventually_map.2 (.of_forall hn)⟩,
    fun ⟨_, hl⟩ ↦ let ⟨r, hr, hb⟩ := hl.exists_norm_le
      let ⟨Λ, hne, hpre, hdir, u, hn, ht⟩ := filter_to_net_single hl.neBot hb hl.tendsto_mul_right
      ⟨Λ, hne, hpre, hdir, u, r, hr, hn, ht⟩⟩

/-- `HasBoundedRightApproximateUnit` iff a `Filter.IsBoundedRightApproximateUnit` exists. -/
@[grind =] theorem hasBoundedRightApproximateUnit_iff_exists_filter :
    HasBoundedRightApproximateUnit A ↔ ∃ l : Filter A, l.IsBoundedRightApproximateUnit :=
  ⟨fun ⟨_, _, _, _, u, r, hr, hn, ht⟩ ↦
      ⟨map u atTop, map_isRight u ht, r, hr, eventually_map.2 (.of_forall hn)⟩,
    fun ⟨_, hl⟩ ↦ let ⟨r, hr, hb⟩ := hl.exists_norm_le
      let ⟨Λ, hne, hpre, hdir, u, hn, ht⟩ := filter_to_net_single hl.neBot hb hl.tendsto_mul_left
      ⟨Λ, hne, hpre, hdir, u, r, hr, hn, ht⟩⟩

/-- `HasBoundedApproximateUnit` iff a `Filter.IsBoundedApproximateUnit` exists. -/
@[grind =] theorem hasBoundedApproximateUnit_iff_exists_filter :
    HasBoundedApproximateUnit A ↔ ∃ l : Filter A, l.IsBoundedApproximateUnit :=
  ⟨fun ⟨_, _, _, _, u, r, hr, hn, htl, htr⟩ ↦
      ⟨map u atTop, .of_left_and_right (map_isLeft u htl) (map_isRight u htr),
        r, hr, eventually_map.2 (.of_forall hn)⟩,
    fun ⟨_, hl⟩ ↦ let ⟨r, hr, hb⟩ := hl.exists_norm_le
      let ⟨Λ, hne, hpre, hdir, u, hn, htl, htr⟩ :=
        filter_to_net_two hl.neBot hb hl.tendsto_mul_right hl.tendsto_mul_left
      ⟨Λ, hne, hpre, hdir, u, r, hr, hn, htl, htr⟩⟩

/-- `HasContractiveLeftApproximateUnit` iff a `Filter.IsContractiveLeftApproximateUnit` exists. -/
@[grind =] theorem hasContractiveLeftApproximateUnit_iff_exists_filter :
    HasContractiveLeftApproximateUnit A ↔ ∃ l : Filter A, l.IsContractiveLeftApproximateUnit :=
  ⟨fun ⟨_, _, _, _, u, hn, ht⟩ ↦ ⟨map u atTop, map_isLeft u ht, eventually_map.2 (.of_forall hn)⟩,
    fun ⟨_, hl⟩ ↦ filter_to_net_single hl.neBot hl.eventually_norm_le_one hl.tendsto_mul_right⟩

/-- `HasContractiveRightApproximateUnit` iff a `Filter.IsContractiveRightApproximateUnit` exists. -/
@[grind =] theorem hasContractiveRightApproximateUnit_iff_exists_filter :
    HasContractiveRightApproximateUnit A ↔ ∃ l : Filter A, l.IsContractiveRightApproximateUnit :=
  ⟨fun ⟨_, _, _, _, u, hn, ht⟩ ↦ ⟨map u atTop, map_isRight u ht, eventually_map.2 (.of_forall hn)⟩,
    fun ⟨_, hl⟩ ↦ filter_to_net_single hl.neBot hl.eventually_norm_le_one hl.tendsto_mul_left⟩

/-- `HasContractiveApproximateUnit` iff a `Filter.IsContractiveApproximateUnit` exists. -/
@[grind =] theorem hasContractiveApproximateUnit_iff_exists_filter :
    HasContractiveApproximateUnit A ↔ ∃ l : Filter A, l.IsContractiveApproximateUnit :=
  ⟨fun ⟨_, _, _, _, u, hn, htl, htr⟩ ↦
      ⟨map u atTop, .of_left_and_right (map_isLeft u htl) (map_isRight u htr),
        eventually_map.2 (.of_forall hn)⟩,
    fun ⟨_, hl⟩ ↦ filter_to_net_two hl.neBot hl.eventually_norm_le_one
      hl.tendsto_mul_right hl.tendsto_mul_left⟩

/-- Universe-polymorphic introduction of `HasBoundedLeftApproximateUnit` from a net. -/
theorem HasBoundedLeftApproximateUnit.of_net {Λ : Type v} [Nonempty Λ] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (u : Λ → A) {r : ℝ} (hr : 0 < r) (hnorm : ∀ i : Λ, ‖u i‖ ≤ r)
    (htend : ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) : HasBoundedLeftApproximateUnit A :=
  hasBoundedLeftApproximateUnit_iff_exists_filter.2
    ⟨map u atTop, map_isLeft u htend, r, hr, eventually_map.2 (.of_forall hnorm)⟩

/-- Universe-polymorphic introduction of `HasBoundedRightApproximateUnit` from a net. -/
theorem HasBoundedRightApproximateUnit.of_net {Λ : Type v} [Nonempty Λ] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (u : Λ → A) {r : ℝ} (hr : 0 < r) (hnorm : ∀ i : Λ, ‖u i‖ ≤ r)
    (htend : ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)) : HasBoundedRightApproximateUnit A :=
  hasBoundedRightApproximateUnit_iff_exists_filter.2
    ⟨map u atTop, map_isRight u htend, r, hr, eventually_map.2 (.of_forall hnorm)⟩

/-- Universe-polymorphic introduction of `HasBoundedApproximateUnit` from a net. -/
theorem HasBoundedApproximateUnit.of_net {Λ : Type v} [Nonempty Λ] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (u : Λ → A) {r : ℝ} (hr : 0 < r) (hnorm : ∀ i : Λ, ‖u i‖ ≤ r)
    (htl : ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a))
    (htr : ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)) : HasBoundedApproximateUnit A :=
  hasBoundedApproximateUnit_iff_exists_filter.2
    ⟨map u atTop, .of_left_and_right (map_isLeft u htl) (map_isRight u htr),
      r, hr, eventually_map.2 (.of_forall hnorm)⟩

/-- Universe-polymorphic introduction of `HasContractiveLeftApproximateUnit` from a net. -/
theorem HasContractiveLeftApproximateUnit.of_net {Λ : Type v} [Nonempty Λ] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (u : Λ → A) (hnorm : ∀ i : Λ, ‖u i‖ ≤ 1)
    (htend : ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a)) :
    HasContractiveLeftApproximateUnit A :=
  hasContractiveLeftApproximateUnit_iff_exists_filter.2
    ⟨map u atTop, map_isLeft u htend, eventually_map.2 (.of_forall hnorm)⟩

/-- Universe-polymorphic introduction of `HasContractiveRightApproximateUnit` from a net. -/
theorem HasContractiveRightApproximateUnit.of_net {Λ : Type v} [Nonempty Λ] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (u : Λ → A) (hnorm : ∀ i : Λ, ‖u i‖ ≤ 1)
    (htend : ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)) :
    HasContractiveRightApproximateUnit A :=
  hasContractiveRightApproximateUnit_iff_exists_filter.2
    ⟨map u atTop, map_isRight u htend, eventually_map.2 (.of_forall hnorm)⟩

/-- Universe-polymorphic introduction of `HasContractiveApproximateUnit` from a net. -/
theorem HasContractiveApproximateUnit.of_net {Λ : Type v} [Nonempty Λ] [Preorder Λ]
    [IsDirected Λ (· ≤ ·)] (u : Λ → A) (hnorm : ∀ i : Λ, ‖u i‖ ≤ 1)
    (htl : ∀ a : A, Tendsto (fun i ↦ u i * a) atTop (𝓝 a))
    (htr : ∀ a : A, Tendsto (fun i ↦ a * u i) atTop (𝓝 a)) : HasContractiveApproximateUnit A :=
  hasContractiveApproximateUnit_iff_exists_filter.2
    ⟨map u atTop, .of_left_and_right (map_isLeft u htl) (map_isRight u htr),
      eventually_map.2 (.of_forall hnorm)⟩

end ImplicationsAndFilters

section FiniteSubsetEquivalences
variable {A : Type u} [PseudoMetricSpace A] [Mul A] [Norm A]

omit [Mul A] in
private lemma filter_norm_le_iff_finset {r : ℝ} {F : A → A → A} :
    (∃ l : Filter A, l.NeBot ∧ (∀ᶠ u in l, ‖u‖ ≤ r) ∧ ∀ a : A, Tendsto (F a) l (𝓝 a)) ↔
      ∀ (S : Finset A) {ε : ℝ}, 0 < ε → ∃ u : A, ‖u‖ ≤ r ∧ ∀ a ∈ S, dist (F a u) a < ε :=
  TauCeti.exists_neBot_tendsto_iff_forall_finset_dist_lt.trans
    ⟨fun h S _ hε ↦ h S _ hε, fun h S _ hε ↦ h S hε⟩

private lemma filter_prod_norm_le_iff_finset {r : ℝ} :
    (∃ l : Filter A, l.NeBot ∧ (∀ᶠ u in l, ‖u‖ ≤ r) ∧
        ∀ a : A, Tendsto (fun u : A ↦ (u * a, a * u)) l (𝓝 (a, a))) ↔
      ∀ (S : Finset A) {ε : ℝ}, 0 < ε →
        ∃ u : A, ‖u‖ ≤ r ∧ ∀ a ∈ S, dist (u * a) a < ε ∧ dist (a * u) a < ε := by
  refine (TauCeti.exists_neBot_tendsto_iff_forall_finset_dist_lt (p := fun u : A ↦ ‖u‖ ≤ r)
    (F := fun a u ↦ (u * a, a * u)) (x := fun a ↦ (a, a))).trans ?_
  simp only [Prod.dist_eq, max_lt_iff]

/-- Finite-subset characterization of `HasBoundedLeftApproximateUnit`. -/
@[grind =] theorem hasBoundedLeftApproximateUnit_iff_forall_finset :
    HasBoundedLeftApproximateUnit A ↔ ∃ r : ℝ, 0 < r ∧ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : A, ‖u‖ ≤ r ∧ ∀ a ∈ F, dist (u * a) a < ε := by
  rw [hasBoundedLeftApproximateUnit_iff_exists_filter]
  simp only [isBoundedLeftApproximateUnit_iff, isLeftApproximateUnit_iff]
  exact ⟨fun ⟨l, ⟨hnb, ht⟩, r, hr, hb⟩ ↦ ⟨r, hr, filter_norm_le_iff_finset.1 ⟨l, hnb, hb, ht⟩⟩,
    fun ⟨r, hr, hF⟩ ↦
      let ⟨l, hnb, hb, ht⟩ := filter_norm_le_iff_finset.2 hF; ⟨l, ⟨hnb, ht⟩, r, hr, hb⟩⟩

/-- Finite-subset characterization of `HasBoundedRightApproximateUnit`. -/
@[grind =] theorem hasBoundedRightApproximateUnit_iff_forall_finset :
    HasBoundedRightApproximateUnit A ↔ ∃ r : ℝ, 0 < r ∧ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : A, ‖u‖ ≤ r ∧ ∀ a ∈ F, dist (a * u) a < ε := by
  rw [hasBoundedRightApproximateUnit_iff_exists_filter]
  simp only [isBoundedRightApproximateUnit_iff, isRightApproximateUnit_iff]
  exact ⟨fun ⟨l, ⟨hnb, ht⟩, r, hr, hb⟩ ↦ ⟨r, hr, filter_norm_le_iff_finset.1 ⟨l, hnb, hb, ht⟩⟩,
    fun ⟨r, hr, hF⟩ ↦
      let ⟨l, hnb, hb, ht⟩ := filter_norm_le_iff_finset.2 hF; ⟨l, ⟨hnb, ht⟩, r, hr, hb⟩⟩

/-- Finite-subset characterization of `HasBoundedApproximateUnit`. -/
@[grind =] theorem hasBoundedApproximateUnit_iff_forall_finset :
    HasBoundedApproximateUnit A ↔ ∃ r : ℝ, 0 < r ∧ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : A, ‖u‖ ≤ r ∧ ∀ a ∈ F, dist (u * a) a < ε ∧ dist (a * u) a < ε := by
  rw [hasBoundedApproximateUnit_iff_exists_filter]
  simp only [isBoundedApproximateUnit_iff, IsApproximateUnit.iff_neBot_and_tendsto_prod]
  exact ⟨fun ⟨l, ⟨hnb, ht⟩, r, hr, hb⟩ ↦
      ⟨r, hr, filter_prod_norm_le_iff_finset.1 ⟨l, hnb, hb, ht⟩⟩,
    fun ⟨r, hr, hF⟩ ↦ let ⟨l, hnb, hb, ht⟩ := filter_prod_norm_le_iff_finset.2 hF
      ⟨l, ⟨hnb, ht⟩, r, hr, hb⟩⟩

/-- Finite-subset characterization of `HasContractiveLeftApproximateUnit`. -/
@[grind =] theorem hasContractiveLeftApproximateUnit_iff_forall_finset :
    HasContractiveLeftApproximateUnit A ↔ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : A, ‖u‖ ≤ 1 ∧ ∀ a ∈ F, dist (u * a) a < ε := by
  rw [hasContractiveLeftApproximateUnit_iff_exists_filter,
    show (∃ l : Filter A, l.IsContractiveLeftApproximateUnit) ↔
      ∃ l : Filter A, l.NeBot ∧ (∀ᶠ u in l, ‖u‖ ≤ 1) ∧ ∀ a : A, Tendsto (· * a) l (𝓝 a) by
      simp only [isContractiveLeftApproximateUnit_iff, isLeftApproximateUnit_iff]; tauto]
  exact filter_norm_le_iff_finset

/-- Finite-subset characterization of `HasContractiveRightApproximateUnit`. -/
@[grind =] theorem hasContractiveRightApproximateUnit_iff_forall_finset :
    HasContractiveRightApproximateUnit A ↔ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : A, ‖u‖ ≤ 1 ∧ ∀ a ∈ F, dist (a * u) a < ε := by
  rw [hasContractiveRightApproximateUnit_iff_exists_filter,
    show (∃ l : Filter A, l.IsContractiveRightApproximateUnit) ↔
      ∃ l : Filter A, l.NeBot ∧ (∀ᶠ u in l, ‖u‖ ≤ 1) ∧ ∀ a : A, Tendsto (a * ·) l (𝓝 a) by
      simp only [isContractiveRightApproximateUnit_iff, isRightApproximateUnit_iff]; tauto]
  exact filter_norm_le_iff_finset

/-- Finite-subset characterization of `HasContractiveApproximateUnit`. -/
@[grind =] theorem hasContractiveApproximateUnit_iff_forall_finset :
    HasContractiveApproximateUnit A ↔ ∀ (F : Finset A) {ε : ℝ}, 0 < ε →
      ∃ u : A, ‖u‖ ≤ 1 ∧ ∀ a ∈ F, dist (u * a) a < ε ∧ dist (a * u) a < ε := by
  rw [hasContractiveApproximateUnit_iff_exists_filter,
    show (∃ l : Filter A, l.IsContractiveApproximateUnit) ↔ ∃ l : Filter A,
      l.NeBot ∧ (∀ᶠ u in l, ‖u‖ ≤ 1) ∧ ∀ a : A, Tendsto (fun u ↦ (u * a, a * u)) l (𝓝 (a, a)) by
      simp only [isContractiveApproximateUnit_iff, IsApproximateUnit.iff_neBot_and_tendsto_prod]
      tauto]
  exact filter_prod_norm_le_iff_finset

end FiniteSubsetEquivalences

section BaseCasesAndDixon

/-- Every topological unital magma with a norm has a bounded two-sided approximate unit. -/
theorem hasBoundedApproximateUnit_of_mulOneClass (A : Type u) [TopologicalSpace A] [MulOneClass A]
    [Norm A] : HasBoundedApproximateUnit A :=
  HasBoundedApproximateUnit.of_net (fun _ : Unit ↦ (1 : A)) (r := max ‖(1 : A)‖ 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) (fun _ ↦ le_max_left _ _)
    (fun a ↦ by simpa using tendsto_const_nhds) (fun a ↦ by simpa using tendsto_const_nhds)

/-- Every topological unital magma with `‖(1 : A)‖ ≤ 1` has a contractive approx unit. -/
theorem hasContractiveApproximateUnit_of_norm_one_le_one (A : Type u) [TopologicalSpace A]
    [MulOneClass A] [Norm A] (h1 : ‖(1 : A)‖ ≤ 1) : HasContractiveApproximateUnit A :=
  HasContractiveApproximateUnit.of_net (fun _ : Unit ↦ (1 : A)) (fun _ ↦ h1)
    (fun a ↦ by simpa using tendsto_const_nhds) (fun a ↦ by simpa using tendsto_const_nhds)

/-- Every subsingleton seminormed additive group with multiplication has a contractive
approximate unit. -/
theorem hasContractiveApproximateUnit_of_subsingleton (A : Type u) [SeminormedAddCommGroup A]
    [Mul A] [Subsingleton A] : HasContractiveApproximateUnit A :=
  HasContractiveApproximateUnit.of_net (fun _ : Unit ↦ (0 : A)) (fun _ ↦ by simp)
    (fun a ↦ by simp [Subsingleton.elim ((0 : A) * a) a])
    (fun a ↦ by simp [Subsingleton.elim (a * (0 : A)) a])

/-- **Dixon's combination bound**: bounded left (`≤ r₁`) and right (`≤ r₂`) approximate units
combine via `u + v - v * u` into a two-sided approximate unit bounded by `r₁ + r₂ + r₁ * r₂`. -/
theorem hasBoundedApproximateUnit_of_left_and_right_bound {A : Type u} [NonUnitalSeminormedRing A]
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hleft : ∃ l₁ : Filter A, l₁.IsLeftApproximateUnit ∧ ∀ᶠ u in l₁, ‖u‖ ≤ r₁)
    (hright : ∃ l₂ : Filter A, l₂.IsRightApproximateUnit ∧ ∀ᶠ v in l₂, ‖v‖ ≤ r₂) :
    ∃ l : Filter A, l.IsBoundedApproximateUnit ∧ ∀ᶠ w in l, ‖w‖ ≤ r₁ + r₂ + r₁ * r₂ := by
  obtain ⟨l₁, hl₁, hb₁⟩ := hleft; obtain ⟨l₂, hl₂, hb₂⟩ := hright
  exact (TauCeti.exists_isApproximateUnit_of_left_of_right
    ⟨l₁, hl₁.neBot, hb₁, hl₁.tendsto_mul_right⟩ ⟨l₂, hl₂.neBot, hb₂, hl₂.tendsto_mul_left⟩).imp
    fun _ ⟨hl_au, hl_bound⟩ ↦ ⟨⟨hl_au, r₁ + r₂ + r₁ * r₂, by positivity, hl_bound⟩, hl_bound⟩

/-- **Dixon's combination theorem**: a non-unital seminormed ring has a bounded two-sided
approximate unit iff it has both a bounded left and a bounded right approximate unit. -/
@[grind =] theorem hasBoundedApproximateUnit_iff_left_and_right {A : Type u}
    [NonUnitalSeminormedRing A] :
    HasBoundedApproximateUnit A ↔
      HasBoundedLeftApproximateUnit A ∧ HasBoundedRightApproximateUnit A := by
  refine ⟨fun h ↦ ⟨h.hasBoundedLeftApproximateUnit, h.hasBoundedRightApproximateUnit⟩,
    fun ⟨hl, hr⟩ ↦ ?_⟩
  obtain ⟨l₁, hl₁⟩ := hasBoundedLeftApproximateUnit_iff_exists_filter.1 hl
  obtain ⟨l₂, hl₂⟩ := hasBoundedRightApproximateUnit_iff_exists_filter.1 hr
  obtain ⟨r₁, hr₁, hb₁⟩ := hl₁.exists_norm_le; obtain ⟨r₂, hr₂, hb₂⟩ := hl₂.exists_norm_le
  obtain ⟨_, hl_bau, -⟩ := hasBoundedApproximateUnit_of_left_and_right_bound hr₁ hr₂
    ⟨l₁, hl₁.toIsLeftApproximateUnit, hb₁⟩ ⟨l₂, hl₂.toIsRightApproximateUnit, hb₂⟩
  exact hasBoundedApproximateUnit_iff_exists_filter.2 ⟨_, hl_bau⟩

end BaseCasesAndDixon

end NormedRing

/-! ### Isometric multiplicative equivalence transport -/

section EquivalenceTransfer

open NormedRing

private lemma tendsto_mulEquiv_apply {X Y : Type*} [TopologicalSpace X] [Mul X]
    [TopologicalSpace Y] [Mul Y] (e : X ≃* Y) (he : Continuous e) {Λ : Type*} [Preorder Λ]
    (u : Λ → X) {F : X → X → X} {G : Y → Y → Y} (hmap : ∀ x y, e (F x y) = G (e x) (e y))
    (ht : ∀ x : X, Tendsto (fun i ↦ F (u i) x) atTop (𝓝 x)) (y : Y) :
    Tendsto (fun i ↦ G (e (u i)) y) atTop (𝓝 y) := by
  simpa only [Function.comp_def, hmap, e.apply_symm_apply] using
    (he.tendsto (e.symm y)).comp (ht (e.symm y))

private lemma mulEquiv_norm_eq_of_isometry {X Y : Type*} [NonUnitalSeminormedRing X]
    [NonUnitalSeminormedRing Y] (e : X ≃* Y) (he : Isometry e) (x : X) : ‖e x‖ = ‖x‖ := by
  have he0 : e 0 = 0 := by
    calc e 0 = e (0 * e.symm 0) := by rw [zero_mul]
      _ = e 0 * e (e.symm 0) := map_mul e _ _
      _ = 0 := by rw [e.apply_symm_apply, mul_zero]
  rw [← dist_zero_right (e x), ← he0, he.dist_eq x 0, dist_zero_right]

private lemma isometry_symm {X Y : Type*} [PseudoMetricSpace X] [Mul X]
    [PseudoMetricSpace Y] [Mul Y] (e : X ≃* Y) (he : Isometry e) : Isometry e.symm :=
  Isometry.of_dist_eq fun y₁ y₂ ↦ by rw [← he.dist_eq, e.apply_symm_apply, e.apply_symm_apply]
section FwdHelpers
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [Mul X] [Norm X]
  [TopologicalSpace Y] [Mul Y] [Norm Y] (e : X ≃* Y) (hc : Continuous e)
  (hn : ∀ x : X, ‖e x‖ = ‖x‖)
include e hc hn

private lemma fwd_boundedLeft : HasBoundedLeftApproximateUnit X → HasBoundedLeftApproximateUnit Y
  | ⟨_, _, _, _, u, _, hr, hnorm, ht⟩ => .of_net (fun i ↦ e (u i)) hr
    (fun i ↦ (hn (u i)).le.trans (hnorm i)) (tendsto_mulEquiv_apply e hc u (map_mul e) ht)

private lemma fwd_boundedRight : HasBoundedRightApproximateUnit X → HasBoundedRightApproximateUnit Y
  | ⟨_, _, _, _, u, _, hr, hnorm, ht⟩ => .of_net (fun i ↦ e (u i)) hr
    (fun i ↦ (hn (u i)).le.trans (hnorm i))
    (tendsto_mulEquiv_apply (F := fun a b ↦ b * a) (G := fun a b ↦ b * a)
      e hc u (fun x y ↦ map_mul e y x) ht)

private lemma fwd_bounded : HasBoundedApproximateUnit X → HasBoundedApproximateUnit Y
  | ⟨_, _, _, _, u, _, hr, hnorm, htl, htr⟩ => .of_net (fun i ↦ e (u i)) hr
    (fun i ↦ (hn (u i)).le.trans (hnorm i))
    (tendsto_mulEquiv_apply e hc u (map_mul e) htl)
    (tendsto_mulEquiv_apply (F := fun a b ↦ b * a) (G := fun a b ↦ b * a)
      e hc u (fun x y ↦ map_mul e y x) htr)

private lemma fwd_contractiveLeft :
    HasContractiveLeftApproximateUnit X → HasContractiveLeftApproximateUnit Y
  | ⟨_, _, _, _, u, hnorm, ht⟩ => .of_net (fun i ↦ e (u i))
    (fun i ↦ (hn (u i)).le.trans (hnorm i)) (tendsto_mulEquiv_apply e hc u (map_mul e) ht)

private lemma fwd_contractiveRight :
    HasContractiveRightApproximateUnit X → HasContractiveRightApproximateUnit Y
  | ⟨_, _, _, _, u, hnorm, ht⟩ => .of_net (fun i ↦ e (u i))
    (fun i ↦ (hn (u i)).le.trans (hnorm i))
    (tendsto_mulEquiv_apply (F := fun a b ↦ b * a) (G := fun a b ↦ b * a)
      e hc u (fun x y ↦ map_mul e y x) ht)

private lemma fwd_contractive : HasContractiveApproximateUnit X → HasContractiveApproximateUnit Y
  | ⟨_, _, _, _, u, hnorm, htl, htr⟩ => .of_net (fun i ↦ e (u i))
    (fun i ↦ (hn (u i)).le.trans (hnorm i))
    (tendsto_mulEquiv_apply e hc u (map_mul e) htl)
    (tendsto_mulEquiv_apply (F := fun a b ↦ b * a) (G := fun a b ↦ b * a)
      e hc u (fun x y ↦ map_mul e y x) htr)

end FwdHelpers

namespace MulEquiv
variable {A : Type u} {B : Type v} [NonUnitalSeminormedRing A] [NonUnitalSeminormedRing B]

private lemma symm_cont (e : A ≃* B) (he : Isometry e) : Continuous e.symm :=
  (isometry_symm e he).continuous

private lemma symm_norm (e : A ≃* B) (he : Isometry e) (y : B) : ‖e.symm y‖ = ‖y‖ :=
  mulEquiv_norm_eq_of_isometry e.symm (isometry_symm e he) y

/-- An isometric multiplicative equivalence preserves `HasBoundedLeftApproximateUnit`. -/
theorem hasBoundedLeftApproximateUnit_iff (e : A ≃* B) (he : Isometry e) :
    HasBoundedLeftApproximateUnit A ↔ HasBoundedLeftApproximateUnit B :=
  ⟨fwd_boundedLeft e he.continuous (mulEquiv_norm_eq_of_isometry e he),
    fwd_boundedLeft e.symm (symm_cont e he) (symm_norm e he)⟩

/-- An isometric multiplicative equivalence preserves `HasBoundedRightApproximateUnit`. -/
theorem hasBoundedRightApproximateUnit_iff (e : A ≃* B) (he : Isometry e) :
    HasBoundedRightApproximateUnit A ↔ HasBoundedRightApproximateUnit B :=
  ⟨fwd_boundedRight e he.continuous (mulEquiv_norm_eq_of_isometry e he),
    fwd_boundedRight e.symm (symm_cont e he) (symm_norm e he)⟩

/-- An isometric multiplicative equivalence preserves `HasBoundedApproximateUnit`. -/
theorem hasBoundedApproximateUnit_iff (e : A ≃* B) (he : Isometry e) :
    HasBoundedApproximateUnit A ↔ HasBoundedApproximateUnit B :=
  ⟨fwd_bounded e he.continuous (mulEquiv_norm_eq_of_isometry e he),
    fwd_bounded e.symm (symm_cont e he) (symm_norm e he)⟩

/-- An isometric multiplicative equivalence preserves `HasContractiveLeftApproximateUnit`. -/
theorem hasContractiveLeftApproximateUnit_iff (e : A ≃* B) (he : Isometry e) :
    HasContractiveLeftApproximateUnit A ↔ HasContractiveLeftApproximateUnit B :=
  ⟨fwd_contractiveLeft e he.continuous (mulEquiv_norm_eq_of_isometry e he),
    fwd_contractiveLeft e.symm (symm_cont e he) (symm_norm e he)⟩

/-- An isometric multiplicative equivalence preserves `HasContractiveRightApproximateUnit`. -/
theorem hasContractiveRightApproximateUnit_iff (e : A ≃* B) (he : Isometry e) :
    HasContractiveRightApproximateUnit A ↔ HasContractiveRightApproximateUnit B :=
  ⟨fwd_contractiveRight e he.continuous (mulEquiv_norm_eq_of_isometry e he),
    fwd_contractiveRight e.symm (symm_cont e he) (symm_norm e he)⟩

/-- An isometric multiplicative equivalence preserves `HasContractiveApproximateUnit`. -/
theorem hasContractiveApproximateUnit_iff (e : A ≃* B) (he : Isometry e) :
    HasContractiveApproximateUnit A ↔ HasContractiveApproximateUnit B :=
  ⟨fwd_contractive e he.continuous (mulEquiv_norm_eq_of_isometry e he),
    fwd_contractive e.symm (symm_cont e he) (symm_norm e he)⟩

end MulEquiv

namespace LinearIsometryEquiv
variable {R : Type*} [Semiring R] {A : Type u} {B : Type v}
  [SeminormedAddCommGroup A] [Mul A] [Module R A]
  [SeminormedAddCommGroup B] [Mul B] [Module R B]

private def toMul (e : A ≃ₗᵢ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y) : A ≃* B :=
  { e.toEquiv with map_mul' := hmul }

private def symmMul (e : A ≃ₗᵢ[R] B) (hmul : ∀ x y : A, e (x * y) = e x * e y) : B ≃* A :=
  { e.symm.toEquiv with map_mul' := fun x y ↦ e.injective (by simp [hmul]) }

/-- A multiplicative linear isometric equivalence preserves `HasBoundedLeftApproximateUnit`. -/
theorem hasBoundedLeftApproximateUnit_iff (e : A ≃ₗᵢ[R] B) (hm : ∀ x y, e (x * y) = e x * e y) :
    HasBoundedLeftApproximateUnit A ↔ HasBoundedLeftApproximateUnit B :=
  ⟨fwd_boundedLeft (toMul e hm) e.continuous e.norm_map,
    fwd_boundedLeft (symmMul e hm) e.symm.continuous e.symm.norm_map⟩

/-- A multiplicative linear isometric equivalence preserves `HasBoundedRightApproximateUnit`. -/
theorem hasBoundedRightApproximateUnit_iff (e : A ≃ₗᵢ[R] B) (hm : ∀ x y, e (x * y) = e x * e y) :
    HasBoundedRightApproximateUnit A ↔ HasBoundedRightApproximateUnit B :=
  ⟨fwd_boundedRight (toMul e hm) e.continuous e.norm_map,
    fwd_boundedRight (symmMul e hm) e.symm.continuous e.symm.norm_map⟩

/-- A multiplicative linear isometric equivalence preserves `HasBoundedApproximateUnit`. -/
theorem hasBoundedApproximateUnit_iff (e : A ≃ₗᵢ[R] B) (hm : ∀ x y, e (x * y) = e x * e y) :
    HasBoundedApproximateUnit A ↔ HasBoundedApproximateUnit B :=
  ⟨fwd_bounded (toMul e hm) e.continuous e.norm_map,
    fwd_bounded (symmMul e hm) e.symm.continuous e.symm.norm_map⟩

/-- A multiplicative linear isometric equivalence preserves `HasContractiveLeftApproximateUnit`. -/
theorem hasContractiveLeftApproximateUnit_iff (e : A ≃ₗᵢ[R] B) (hm : ∀ x y, e (x * y) = e x * e y) :
    HasContractiveLeftApproximateUnit A ↔ HasContractiveLeftApproximateUnit B :=
  ⟨fwd_contractiveLeft (toMul e hm) e.continuous e.norm_map,
    fwd_contractiveLeft (symmMul e hm) e.symm.continuous e.symm.norm_map⟩

/-- A multiplicative linear isometric equivalence preserves
`HasContractiveRightApproximateUnit`. -/
theorem hasContractiveRightApproximateUnit_iff (e : A ≃ₗᵢ[R] B)
    (hm : ∀ x y, e (x * y) = e x * e y) :
    HasContractiveRightApproximateUnit A ↔ HasContractiveRightApproximateUnit B :=
  ⟨fwd_contractiveRight (toMul e hm) e.continuous e.norm_map,
    fwd_contractiveRight (symmMul e hm) e.symm.continuous e.symm.norm_map⟩

/-- A multiplicative linear isometric equivalence preserves `HasContractiveApproximateUnit`. -/
theorem hasContractiveApproximateUnit_iff (e : A ≃ₗᵢ[R] B) (hm : ∀ x y, e (x * y) = e x * e y) :
    HasContractiveApproximateUnit A ↔ HasContractiveApproximateUnit B :=
  ⟨fwd_contractive (toMul e hm) e.continuous e.norm_map,
    fwd_contractive (symmMul e hm) e.symm.continuous e.symm.norm_map⟩

end LinearIsometryEquiv

end EquivalenceTransfer

/-! ### $C^*$-algebra and $C_0$-vanishing-subalgebra bridges -/

namespace CStarAlgebra

/-- Every non-unital $C^*$-algebra admits a contractive two-sided approximate unit. -/
theorem hasContractiveApproximateUnit (A : Type u) [NonUnitalCStarAlgebra A] :
    NormedRing.HasContractiveApproximateUnit A := by
  let _ := CStarAlgebra.spectralOrder A; have _ := CStarAlgebra.spectralOrderedRing A
  exact NormedRing.hasContractiveApproximateUnit_iff_exists_filter.2
    ⟨_, IsIncreasingApproximateUnit.toIsContractiveApproximateUnit
      (CStarAlgebra.increasingApproximateUnit A)⟩

end CStarAlgebra

namespace ZeroAtInftyContinuousMap

open scoped ZeroAtInfty

/-- The non-unital subalgebra of functions in `C₀(X, ℂ)` vanishing pointwise on `K`. -/
def vanishingSubalgebra {X : Type*} [TopologicalSpace X] (K : Set X) :
    NonUnitalSubalgebra ℂ C₀(X, ℂ) where
  carrier := {f : C₀(X, ℂ) | ∀ x ∈ K, f x = 0}
  zero_mem' _ _ := rfl; add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  mul_mem' hf _ x hx := by simp [hf x hx]
  smul_mem' c {_} hf x hx := by simp [hf x hx]

/-- Definitional unfolding of `ZeroAtInftyContinuousMap.vanishingSubalgebra`. -/
lemma vanishingSubalgebra_def {X : Type*} [TopologicalSpace X] (K : Set X) :
    vanishingSubalgebra K =
      { carrier := {f : C₀(X, ℂ) | ∀ x ∈ K, f x = 0}, zero_mem' := fun _ _ ↦ rfl
        add_mem' := fun hf hg x hx ↦ by simp [hf x hx, hg x hx]
        mul_mem' := fun hf _ x hx ↦ by simp [hf x hx]
        smul_mem' := fun _ {_} hf x hx ↦ by simp [hf x hx] } := rfl

/-- Membership characterization for `ZeroAtInftyContinuousMap.vanishingSubalgebra`. -/
@[simp, grind =] theorem mem_vanishingSubalgebra {X : Type*} [TopologicalSpace X] {K : Set X}
    {f : C₀(X, ℂ)} : f ∈ vanishingSubalgebra K ↔ ∀ x ∈ K, f x = 0 := Iff.rfl

/-- Open zero-extension identifies `C₀(↥(Kᶜ : Set X), ℂ)` linearly and isometrically with
`vanishingSubalgebra K` when `X` is `R₁` and `K` is closed. -/
noncomputable def vanishingSubalgebraLinearIsometryEquiv {X : Type*} [TopologicalSpace X]
    [R1Space X] {K : Set X} (hK : IsClosed K) :
    C₀(↥(Kᶜ : Set X), ℂ) ≃ₗᵢ[ℂ] ↥(vanishingSubalgebra K) := by
  classical
  have hmem (f : C₀(↥(Kᶜ : Set X), ℂ)) :
      PaperLib.ZeroAtInftyContinuousMap.extendZero hK.isOpen_compl f ∈ vanishingSubalgebra K :=
    fun x hx ↦ PaperLib.ZeroAtInftyContinuousMap.extendZero_apply_of_notMem hK.isOpen_compl f
      (by simpa using hx)
  have hex (g : ↥(vanishingSubalgebra K)) :
      ∃ f, PaperLib.ZeroAtInftyContinuousMap.extendZero hK.isOpen_compl f = g.1 := by
    change g.1 ∈ Set.range (PaperLib.ZeroAtInftyContinuousMap.extendZero hK.isOpen_compl)
    rw [PaperLib.ZeroAtInftyContinuousMap.range_extendZero hK.isOpen_compl]
    exact fun x hx ↦ g.2 x (by simpa using hx)
  exact
    { toFun := fun f ↦ ⟨PaperLib.ZeroAtInftyContinuousMap.extendZero hK.isOpen_compl f, hmem f⟩
      invFun := fun g ↦ (hex g).choose
      left_inv := fun f ↦
        PaperLib.ZeroAtInftyContinuousMap.extendZero_injective hK.isOpen_compl (hex _).choose_spec
      right_inv := fun g ↦ Subtype.ext (hex g).choose_spec
      map_add' := fun f₁ f₂ ↦
        Subtype.ext (PaperLib.ZeroAtInftyContinuousMap.extendZero_add hK.isOpen_compl f₁ f₂)
      map_smul' := fun c f ↦
        Subtype.ext (PaperLib.ZeroAtInftyContinuousMap.extendZero_smul hK.isOpen_compl c f)
      norm_map' := fun f ↦ PaperLib.ZeroAtInftyContinuousMap.norm_extendZero hK.isOpen_compl f }

/-- Definitional evaluation formula for `vanishingSubalgebraLinearIsometryEquiv`. -/
@[simp, grind =] theorem vanishingSubalgebraLinearIsometryEquiv_apply {X : Type*}
    [TopologicalSpace X] [R1Space X] {K : Set X} (hK : IsClosed K) (f : C₀(↥(Kᶜ : Set X), ℂ)) :
    ((vanishingSubalgebraLinearIsometryEquiv hK f : ↥(vanishingSubalgebra K)) : C₀(X, ℂ)) =
      PaperLib.ZeroAtInftyContinuousMap.extendZero hK.isOpen_compl f := rfl

/-- `vanishingSubalgebraLinearIsometryEquiv` preserves multiplication. -/
theorem vanishingSubalgebraLinearIsometryEquiv_mul {X : Type*} [TopologicalSpace X]
    [R1Space X] {K : Set X} (hK : IsClosed K) (f₁ f₂ : C₀(↥(Kᶜ : Set X), ℂ)) :
    vanishingSubalgebraLinearIsometryEquiv hK (f₁ * f₂) =
      vanishingSubalgebraLinearIsometryEquiv hK f₁ * vanishingSubalgebraLinearIsometryEquiv hK f₂ :=
  Subtype.ext (PaperLib.ZeroAtInftyContinuousMap.extendZero_mul hK.isOpen_compl f₁ f₂)

/-- For `R1Space X` and closed `K`, `vanishingSubalgebra K` has a contractive approximate unit. -/
theorem hasContractiveApproximateUnit_vanishingSubalgebra {X : Type u} [TopologicalSpace X]
    [R1Space X] {K : Set X} (hK : IsClosed K) :
    NormedRing.HasContractiveApproximateUnit ↥(vanishingSubalgebra K) :=
  (LinearIsometryEquiv.hasContractiveApproximateUnit_iff
    (vanishingSubalgebraLinearIsometryEquiv hK) (vanishingSubalgebraLinearIsometryEquiv_mul hK)).1
    (CStarAlgebra.hasContractiveApproximateUnit C₀(↥(Kᶜ : Set X), ℂ))

/-- Explicit net extraction for the contractive approximate unit of `C₀(X, ℂ)` vanishing on
closed `K ⊆ X` in an `R₁` space `X`. -/
theorem exists_net_contractiveApproximateUnit_vanishing {X : Type u} [TopologicalSpace X]
    [R1Space X] {K : Set X} (hK : IsClosed K) :
    ∃ (Λ : Type u) (_ : Nonempty Λ) (_ : Preorder Λ) (_ : IsDirected Λ (· ≤ ·))
      (u : Λ → C₀(X, ℂ)), (∀ i : Λ, ∀ x ∈ K, u i x = 0) ∧ (∀ i : Λ, ‖u i‖ ≤ 1) ∧
      ∀ f : C₀(X, ℂ), (∀ x ∈ K, f x = 0) →
        Tendsto (fun i ↦ u i * f) atTop (𝓝 f) ∧ Tendsto (fun i ↦ f * u i) atTop (𝓝 f) := by
  obtain ⟨Λ, hne, hpre, hdir, u, hnorm, htl, htr⟩ :=
    hasContractiveApproximateUnit_vanishingSubalgebra hK
  let f₀ f hf : ↥(vanishingSubalgebra K) := ⟨f, hf⟩
  exact ⟨Λ, hne, hpre, hdir, fun i ↦ (u i).1, fun i x hx ↦ (u i).2 x hx, hnorm, fun f hf ↦
    ⟨(continuous_subtype_val.tendsto _).comp (htl (f₀ f hf)),
      (continuous_subtype_val.tendsto _).comp (htr (f₀ f hf))⟩⟩

end ZeroAtInftyContinuousMap

/-! ### Concrete $2 \times 2$ complex matrix separation witnesses -/

namespace NormedRing
section MatrixWitnesses
open scoped ComplexOrder

/-- The right-column subalgebra of `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def finTwoRightColSubalgebra : NonUnitalSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0}; zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  mul_mem' ha hb := by refine ⟨?_, ?_⟩ <;> simp [CStarMatrix.mul_apply, ha.1, ha.2, hb.1, hb.2]
  smul_mem' c {_} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- The top-row subalgebra of `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def finTwoTopRowSubalgebra : NonUnitalSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | M 1 0 = 0 ∧ M 1 1 = 0}; zero_mem' := ⟨rfl, rfl⟩
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  mul_mem' ha hb := by refine ⟨?_, ?_⟩ <;> simp [CStarMatrix.mul_apply, ha.1, ha.2, hb.1, hb.2]
  smul_mem' c {_} ha := ⟨by simp [ha.1], by simp [ha.2]⟩

/-- The idempotent matrix $\begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ in $M_2(\mathbb{C})$. -/
noncomputable def finTwoIdemMat : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0)

/-- Definitional unfolding of `NormedRing.finTwoIdemMat`. -/
lemma finTwoIdemMat_def :
    finTwoIdemMat = CStarMatrix.ofMatrix (Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else 0) :=
  rfl

/-- Entrywise evaluation of `NormedRing.finTwoIdemMat`. -/
@[simp, grind =] theorem finTwoIdemMat_apply (i j : Fin 2) :
    finTwoIdemMat i j = if i = 0 then (1 : ℂ) else 0 := rfl

/-- The matrix `NormedRing.finTwoIdemMat` is idempotent. -/
theorem finTwoIdemMat_mul_self : finTwoIdemMat * finTwoIdemMat = finTwoIdemMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [CStarMatrix.mul_apply]

/-- The 1-dimensional idempotent subalgebra $\mathbb{C} \cdot (1, 1; 0, 0)$ in $M_2(\mathbb{C})$. -/
noncomputable def finTwoIdempotentSubalgebra :
    NonUnitalSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | ∃ c : ℂ, M = c • finTwoIdemMat}; zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ + c₂, (add_smul c₁ c₂ _).symm⟩
  mul_mem' := by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩; exact ⟨c₁ * c₂, by
    rw [smul_mul_assoc, mul_smul_comm, finTwoIdemMat_mul_self, smul_smul]⟩
  smul_mem' := by rintro z _ ⟨c, rfl⟩; exact ⟨z * c, by rw [smul_smul]⟩

private lemma norm_matrix_unit_eq_one (i : Fin 2) :
    ‖CStarMatrix.ofMatrix (Matrix.single i i (1 : ℂ))‖ = 1 := by
  let e : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.ofMatrix (Matrix.single i i (1 : ℂ))
  have hstar : star e * e = e := by
    ext r s; fin_cases i <;> fin_cases r <;> fin_cases s <;>
      simp [e, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]
  have hsq : ‖e‖ * ‖e‖ = ‖e‖ := by rw [← CStarRing.norm_star_mul_self, hstar]
  have hne : e ≠ 0 := fun h ↦ by have := congr_fun (congr_fun h i) i; simp [e] at this
  exact mul_right_cancel₀ (norm_pos_iff.mpr hne).ne' (by simpa using hsq)

/-- Operator norm `‖NormedRing.finTwoIdemMat‖ = √2` in $M_2(\mathbb{C})$. -/
theorem norm_finTwoIdemMat : ‖finTwoIdemMat‖ = √2 := by
  let e₀₀ := CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ))
  have hprod : finTwoIdemMat * star finTwoIdemMat = (2 : ℂ) • e₀₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [e₀₀, CStarMatrix.mul_apply, CStarMatrix.star_apply]
  have hsq : ‖finTwoIdemMat‖ ^ 2 = 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star, hprod, norm_smul, norm_matrix_unit_eq_one 0, mul_one]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma not_tendsto_of_norm_sub_ge {α : Type*} [SeminormedAddCommGroup α]
    {Λ : Type*} [Nonempty Λ] [Preorder Λ] [IsDirected Λ (· ≤ ·)]
    {f : Λ → α} {a : α} {δ : ℝ} (hδ : 0 < δ) (h : ∀ i : Λ, δ ≤ ‖f i - a‖) :
    ¬ Tendsto f atTop (𝓝 a) := fun ht ↦ by
  obtain ⟨i, hi⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht δ hδ)
  exact ((show δ ≤ dist (f i) a by simpa only [dist_eq_norm] using h i).trans_lt
    (hi i le_rfl)).false

private lemma norm_single_zero_one_ge_one :
    1 ≤ ‖CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))‖ := by
  simpa using CStarMatrix.norm_entry_le_norm
    (M := CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ))) (i := 0) (j := 1)

/-- `finTwoRightColSubalgebra` has a contractive right approx unit and no bounded left one. -/
theorem exists_hasContractiveRight_and_not_hasBoundedLeft :
    ∃ S : NonUnitalSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      HasContractiveRightApproximateUnit S ∧ ¬ HasBoundedLeftApproximateUnit S := by
  let e₁₁ : ↥finTwoRightColSubalgebra :=
    ⟨CStarMatrix.ofMatrix (Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ)), ⟨by simp, by simp⟩⟩
  let e₀₁ : ↥finTwoRightColSubalgebra :=
    ⟨CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)), ⟨by simp, by simp⟩⟩
  refine ⟨finTwoRightColSubalgebra, HasContractiveRightApproximateUnit.of_net (fun _ : Unit ↦ e₁₁)
    (fun _ ↦ by simpa [e₁₁] using (norm_matrix_unit_eq_one 1).le) (fun a ↦ by
      have h : a * e₁₁ = a := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e₁₁, CStarMatrix.mul_apply, a.2.1, a.2.2]
      simpa only [h] using tendsto_const_nhds), fun ⟨Λ, _, _, _, u, _, _, _, ht⟩ ↦
    not_tendsto_of_norm_sub_ge zero_lt_one (f := fun i ↦ u i * e₀₁) (a := e₀₁) (fun i ↦ by
      have h0 : u i * e₀₁ = 0 := by ext r s; fin_cases r <;> fin_cases s <;>
        simp [e₀₁, CStarMatrix.mul_apply, Fin.sum_univ_two, (u i).2.1, (u i).2.2]
      rw [h0, zero_sub, norm_neg]; exact norm_single_zero_one_ge_one) (ht e₀₁)⟩

/-- `finTwoTopRowSubalgebra` has a contractive left approx unit and no bounded right one. -/
theorem exists_hasContractiveLeft_and_not_hasBoundedRight :
    ∃ S : NonUnitalSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      HasContractiveLeftApproximateUnit S ∧ ¬ HasBoundedRightApproximateUnit S := by
  let e₀₀ : ↥finTwoTopRowSubalgebra :=
    ⟨CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)), ⟨by simp, by simp⟩⟩
  let e₀₁ : ↥finTwoTopRowSubalgebra :=
    ⟨CStarMatrix.ofMatrix (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)), ⟨by simp, by simp⟩⟩
  refine ⟨finTwoTopRowSubalgebra, HasContractiveLeftApproximateUnit.of_net (fun _ : Unit ↦ e₀₀)
    (fun _ ↦ by simpa [e₀₀] using (norm_matrix_unit_eq_one 0).le) (fun a ↦ by
      have h : e₀₀ * a = a := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [e₀₀, CStarMatrix.mul_apply, a.2.1, a.2.2]
      simpa only [h] using tendsto_const_nhds), fun ⟨Λ, _, _, _, u, _, _, _, ht⟩ ↦
    not_tendsto_of_norm_sub_ge zero_lt_one (f := fun i ↦ e₀₁ * u i) (a := e₀₁) (fun i ↦ by
      have h0 : e₀₁ * u i = 0 := by ext r s; fin_cases r <;> fin_cases s <;>
        simp [e₀₁, CStarMatrix.mul_apply, Fin.sum_univ_two, (u i).2.1, (u i).2.2]
      rw [h0, zero_sub, norm_neg]; exact norm_single_zero_one_ge_one) (ht e₀₁)⟩

/-- `finTwoIdempotentSubalgebra` has a bounded two-sided approximate unit and no contractive
left, right, or two-sided approximate unit. -/
theorem exists_hasBounded_and_not_hasContractive :
    ∃ S : NonUnitalSubalgebra ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ),
      HasBoundedApproximateUnit S ∧ ¬ HasContractiveApproximateUnit S ∧
        ¬ HasContractiveLeftApproximateUnit S ∧ ¬ HasContractiveRightApproximateUnit S := by
  let e : ↥finTwoIdempotentSubalgebra := ⟨finTwoIdemMat, ⟨1, by simp⟩⟩
  have hunit (a : ↥finTwoIdempotentSubalgebra) : e * a = a ∧ a * e = a := by
    obtain ⟨c, hc⟩ := a.2; refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · change finTwoIdemMat * a.1 = a.1; rw [hc, mul_smul_comm, finTwoIdemMat_mul_self]
    · change a.1 * finTwoIdemMat = a.1; rw [hc, smul_mul_assoc, finTwoIdemMat_mul_self]
  have hbound : HasBoundedApproximateUnit ↥finTwoIdempotentSubalgebra :=
    HasBoundedApproximateUnit.of_net (fun _ : Unit ↦ e) (r := 2) zero_lt_two
      (fun _ ↦ by change ‖finTwoIdemMat‖ ≤ 2; rw [norm_finTwoIdemMat]
                  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
      (fun a ↦ by simpa only [(hunit a).1] using tendsto_const_nhds)
      (fun a ↦ by simpa only [(hunit a).2] using tendsto_const_nhds)
  have hgap : 0 < √2 - 1 :=
    sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num))
  have hgap_le (m : ↥finTwoIdempotentSubalgebra) (hm : ‖m‖ ≤ 1) : √2 - 1 ≤ ‖m - e‖ := by
    rw [norm_sub_rev]; have := norm_sub_norm_le e m; have : ‖e‖ = √2 := norm_finTwoIdemMat; linarith
  have hnotL : ¬ HasContractiveLeftApproximateUnit ↥finTwoIdempotentSubalgebra :=
    fun ⟨_, _, _, _, u, hn, ht⟩ ↦ not_tendsto_of_norm_sub_ge hgap (f := fun i ↦ u i * e) (a := e)
      (fun i ↦ by rw [(hunit (u i)).2]; exact hgap_le (u i) (hn i)) (ht e)
  exact ⟨finTwoIdempotentSubalgebra, hbound, fun h ↦ hnotL h.hasContractiveLeftApproximateUnit,
    hnotL, fun ⟨_, _, _, _, u, hn, ht⟩ ↦ not_tendsto_of_norm_sub_ge hgap (f := fun i ↦ e * u i)
      (a := e) (fun i ↦ by rw [(hunit (u i)).1]; exact hgap_le (u i) (hn i)) (ht e)⟩

end MatrixWitnesses
end NormedRing
