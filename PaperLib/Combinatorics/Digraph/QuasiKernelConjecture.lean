module

public import PaperLib.Combinatorics.Digraph.Kernel
public import PaperLib.Combinatorics.Digraph.KernelPerfect
public import Mathlib.Basic.Real.Basic

/-!
# Quasi-Kernel Bounds, Erdős–Székely and Spiro Conjectures, and Sharpness Witnesses

This module defines the quantitative quasi-kernel bound predicates, canonical open conjecture
predicates under standard Lean axioms (`RiemannHypothesis` / `CaccettaHaggkvist` pattern),
unconditional
kernel-perfect bounds, and concrete sharpness witnesses for directed graphs, building on
`PaperLib.Combinatorics.Digraph.Kernel` and `PaperLib.Combinatorics.Digraph.KernelPerfect`:

1. **Object-level quasi-kernel bound predicates**:
   `Digraph.HasSmallQuasiKernel` (sink-free guarded `(1 - α) |V|` upper bound),
   `Digraph.HasSourceSmallQuasiKernel` (non-sink-source-adjusted `|V| - α |S^{ns}(D)|` upper
   bound), `Digraph.HasLargeQuasiKernel` (closed in-neighborhood `α |V|` lower bound), and
   `Digraph.HasSharpLargeQuasiKernel` (half-weighted `(Q.ncard / 2 + |N⁻(Q)|)` lower bound),
   with `_def`, `@[grind =] _iff`, downward `mono` in `α`, `@[simp]` empty-type instances,
   `Digraph.Iso` transport, sharp-large-to-large and small-to-source-small implications, and the
   dichotomy `Digraph.IsLoopless.hasSmallQuasiKernel_or_hasLargeQuasiKernel` for `α ≤ 1 / 2`.
2. **Canonical open conjecture predicates**:
   `Digraph.SmallQuasiKernelConjectureAt` (with `Digraph.smallQuasiKernelConjecture_iff_at_half`
   identifying its `α = 1 / 2` specialization with `Digraph.SmallQuasiKernelConjecture` from
   `PaperLib.Combinatorics.Digraph.Kernel`), `Digraph.SourceSmallQuasiKernelConjectureAt`,
   `Digraph.SourceSmallQuasiKernelSinkFreeConjectureAt`, `Digraph.LargeQuasiKernelConjectureAt`,
   `Digraph.LargeQuasiKernelSinkFreeConjectureAt`, `Digraph.LargeQuasiKernelConjecture` (Spiro
   2024, `α = 1 / 2`), `Digraph.SharpLargeQuasiKernelConjectureAt`, and
   `Digraph.SharpLargeQuasiKernelSinkFreeConjectureAt`, together with `_def`, `_iff`, `mono`,
   universe-polymorphic `*_iff_finite.{u}` equivalences, conditional implication hierarchy, and
   unconditional `α ≤ 0` base cases.
3. **Kernel-perfect bounds**:
   `Digraph.IsKernelPerfect.hasSourceSmallQuasiKernel_one` (proved via a kernel `K_A` of
   `D[V \ D.nonSinkSourceSet]`) and `Digraph.IsKernelPerfect.hasLargeQuasiKernel_one` (proved
   via a kernel `K` of `D`).
4. **Sharpness witnesses and threshold refutations**:
   - the directed `2`-cycle `Digraph.twoCycleFinTwo` on `Fin 2` (`0 ↔ 1`), satisfying
     `HasSmallQuasiKernel · (1 / 2)` with every quasi-kernel of size `1`, refuting
     `SmallQuasiKernelConjectureAt α` for all `1 / 2 < α`;
   - the directed `4`-cycle `Digraph.fourCycleFinFour` on `Fin 4` (`0 → 1 → 2 → 3 → 0`), which
     is kernel-perfect and sink-free yet fails `HasSmallQuasiKernel · 1` and
     `HasSharpLargeQuasiKernel · 1`;
   - the cyclic `3`-tournament `Digraph.cycTournamentFinThree` on `Fin 3`, which is sink-free
     and satisfies `HasSharpLargeQuasiKernel · (1 / 2)` while every quasi-kernel evaluates to
     `3 / 2`, refuting both `SharpLargeQuasiKernelSinkFreeConjectureAt α` and
     `SharpLargeQuasiKernelConjectureAt α` for all `1 / 2 < α`.

## Main declarations

- `Digraph.HasSmallQuasiKernel`, `Digraph.HasSourceSmallQuasiKernel`,
  `Digraph.HasLargeQuasiKernel`, `Digraph.HasSharpLargeQuasiKernel`,
  `Digraph.HasSharpLargeQuasiKernel.hasLargeQuasiKernel`,
  `Digraph.HasSmallQuasiKernel.hasSourceSmallQuasiKernel_of_isSinkFree`,
  `Digraph.IsLoopless.hasSmallQuasiKernel_or_hasLargeQuasiKernel`
- `Digraph.SmallQuasiKernelConjectureAt`, `Digraph.smallQuasiKernelConjecture_iff_at_half`,
  `Digraph.SourceSmallQuasiKernelConjectureAt`,
  `Digraph.SourceSmallQuasiKernelSinkFreeConjectureAt`,
  `Digraph.LargeQuasiKernelConjectureAt`, `Digraph.LargeQuasiKernelSinkFreeConjectureAt`,
  `Digraph.LargeQuasiKernelConjecture`, `Digraph.SharpLargeQuasiKernelConjectureAt`,
  `Digraph.SharpLargeQuasiKernelSinkFreeConjectureAt`
- `Digraph.IsKernelPerfect.hasSourceSmallQuasiKernel_one`,
  `Digraph.IsKernelPerfect.hasLargeQuasiKernel_one`
- `Digraph.twoCycleFinTwo`, `Digraph.not_smallQuasiKernelConjectureAt_of_half_lt`,
  `Digraph.fourCycleFinFour`, `Digraph.not_hasSmallQuasiKernel_fourCycleFinFour_one`,
  `Digraph.not_hasSharpLargeQuasiKernel_fourCycleFinFour_one`,
  `Digraph.cycTournamentFinThree_sharpLarge_value_eq`,
  `Digraph.hasSharpLargeQuasiKernel_cycTournamentFinThree_half`,
  `Digraph.not_sharpLargeQuasiKernelSinkFreeConjectureAt_of_half_lt`,
  `Digraph.not_sharpLargeQuasiKernelConjectureAt_of_half_lt`
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### 1. Object-Level Quasi-Kernel Bound Predicates -/

section ObjectBounds
variable {V W : Type*}

/-- A digraph `D` satisfies the `α`-small quasi-kernel bound if, whenever `D` is sink-free, `D`
admits a quasi-kernel `Q` with `(Q.ncard : ℝ) ≤ (1 - α) * (Nat.card V : ℝ)`. -/
def HasSmallQuasiKernel (D : Digraph V) (α : ℝ) : Prop :=
  D.IsSinkFree → ∃ Q : Set V, D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (1 - α) * (Nat.card V : ℝ)

/-- Definitional unfolding of `Digraph.HasSmallQuasiKernel`. -/
lemma hasSmallQuasiKernel_def (D : Digraph V) (α : ℝ) :
    D.HasSmallQuasiKernel α =
      (D.IsSinkFree →
        ∃ Q : Set V, D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (1 - α) * (Nat.card V : ℝ)) := rfl

/-- Characterization of `Digraph.HasSmallQuasiKernel`. -/
@[grind =] theorem hasSmallQuasiKernel_iff {D : Digraph V} {α : ℝ} :
    D.HasSmallQuasiKernel α ↔
      (D.IsSinkFree →
        ∃ Q : Set V, D.IsQuasiKernel Q ∧ (Q.ncard : ℝ) ≤ (1 - α) * (Nat.card V : ℝ)) := .rfl

/-- Downward monotonicity of `Digraph.HasSmallQuasiKernel` in `α`. -/
theorem HasSmallQuasiKernel.mono {D : Digraph V} {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : D.HasSmallQuasiKernel α₂) : D.HasSmallQuasiKernel α₁ := fun hs ↦ by
  obtain ⟨Q, hQ, hcard⟩ := h hs
  refine ⟨Q, hQ, hcard.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) (Nat.cast_nonneg _)

/-- Every digraph on an empty vertex type satisfies `HasSmallQuasiKernel` for every `α`. -/
@[simp] theorem hasSmallQuasiKernel_of_isEmpty [IsEmpty V] (D : Digraph V) (α : ℝ) :
    D.HasSmallQuasiKernel α := fun _ ↦
  ⟨∅, isQuasiKernel_empty_iff.mpr inferInstance, by simp⟩

private lemma Iso.hasSmallQuasiKernel_mp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α : ℝ} (h : D.HasSmallQuasiKernel α) : E.HasSmallQuasiKernel α := by
  rw [hasSmallQuasiKernel_iff]
  intro hsE
  obtain ⟨Q, hQ, hcard⟩ := (hasSmallQuasiKernel_iff.mp h) (φ.isSinkFree_iff.mpr hsE)
  refine ⟨φ '' Q, φ.isQuasiKernel_image_iff.mpr hQ, ?_⟩
  rw [Set.ncard_image_of_injective Q φ.injective, ← Nat.card_congr φ.toEquiv]
  exact hcard

/-- Digraph isomorphisms preserve and reflect `Digraph.HasSmallQuasiKernel`. -/
theorem Iso.hasSmallQuasiKernel_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : ℝ} :
    D.HasSmallQuasiKernel α ↔ E.HasSmallQuasiKernel α :=
  ⟨Iso.hasSmallQuasiKernel_mp φ, Iso.hasSmallQuasiKernel_mp φ.symm⟩

/-- A digraph `D` satisfies the `α`-source-small quasi-kernel bound if `D` admits a quasi-kernel
`Q` with `(Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - α * (D.nonSinkSourceSet.ncard : ℝ)`. -/
def HasSourceSmallQuasiKernel (D : Digraph V) (α : ℝ) : Prop :=
  ∃ Q : Set V, D.IsQuasiKernel Q ∧
    (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - α * (D.nonSinkSourceSet.ncard : ℝ)

/-- Definitional unfolding of `Digraph.HasSourceSmallQuasiKernel`. -/
lemma hasSourceSmallQuasiKernel_def (D : Digraph V) (α : ℝ) :
    D.HasSourceSmallQuasiKernel α =
      (∃ Q : Set V, D.IsQuasiKernel Q ∧
        (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - α * (D.nonSinkSourceSet.ncard : ℝ)) := rfl

/-- Characterization of `Digraph.HasSourceSmallQuasiKernel`. -/
@[grind =] theorem hasSourceSmallQuasiKernel_iff {D : Digraph V} {α : ℝ} :
    D.HasSourceSmallQuasiKernel α ↔
      ∃ Q : Set V, D.IsQuasiKernel Q ∧
        (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) - α * (D.nonSinkSourceSet.ncard : ℝ) := .rfl

/-- Downward monotonicity of `Digraph.HasSourceSmallQuasiKernel` in `α`. -/
theorem HasSourceSmallQuasiKernel.mono {D : Digraph V} {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : D.HasSourceSmallQuasiKernel α₂) : D.HasSourceSmallQuasiKernel α₁ := by
  obtain ⟨Q, hQ, hcard⟩ := h
  refine ⟨Q, hQ, hcard.trans ?_⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) _

/-- Every digraph on an empty vertex type satisfies `HasSourceSmallQuasiKernel` for every `α`. -/
@[simp] theorem hasSourceSmallQuasiKernel_of_isEmpty [IsEmpty V] (D : Digraph V) (α : ℝ) :
    D.HasSourceSmallQuasiKernel α := by
  refine ⟨∅, isQuasiKernel_empty_iff.mpr inferInstance, ?_⟩
  have hns : D.nonSinkSourceSet = ∅ := Set.eq_empty_of_isEmpty _
  simp [hns]

private lemma Iso.hasSourceSmallQuasiKernel_mp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α : ℝ} (h : D.HasSourceSmallQuasiKernel α) : E.HasSourceSmallQuasiKernel α := by
  obtain ⟨Q, hQ, hcard⟩ := h
  refine ⟨φ '' Q, φ.isQuasiKernel_image_iff.mpr hQ, ?_⟩
  rw [Set.ncard_image_of_injective Q φ.injective, φ.nonSinkSourceSet_image,
    Set.ncard_image_of_injective D.nonSinkSourceSet φ.injective, ← Nat.card_congr φ.toEquiv]
  exact hcard

/-- Digraph isomorphisms preserve and reflect `Digraph.HasSourceSmallQuasiKernel`. -/
theorem Iso.hasSourceSmallQuasiKernel_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α : ℝ} : D.HasSourceSmallQuasiKernel α ↔ E.HasSourceSmallQuasiKernel α :=
  ⟨Iso.hasSourceSmallQuasiKernel_mp φ, Iso.hasSourceSmallQuasiKernel_mp φ.symm⟩

/-- A digraph `D` satisfies the `α`-large quasi-kernel bound if `D` admits a quasi-kernel `Q`
with `α * (Nat.card V : ℝ) ≤ ((D.closedInNeighborSet Q).ncard : ℝ)`. -/
def HasLargeQuasiKernel (D : Digraph V) (α : ℝ) : Prop :=
  ∃ Q : Set V, D.IsQuasiKernel Q ∧
    α * (Nat.card V : ℝ) ≤ ((D.closedInNeighborSet Q).ncard : ℝ)

/-- Definitional unfolding of `Digraph.HasLargeQuasiKernel`. -/
lemma hasLargeQuasiKernel_def (D : Digraph V) (α : ℝ) :
    D.HasLargeQuasiKernel α =
      (∃ Q : Set V, D.IsQuasiKernel Q ∧
        α * (Nat.card V : ℝ) ≤ ((D.closedInNeighborSet Q).ncard : ℝ)) := rfl

/-- Characterization of `Digraph.HasLargeQuasiKernel`. -/
@[grind =] theorem hasLargeQuasiKernel_iff {D : Digraph V} {α : ℝ} :
    D.HasLargeQuasiKernel α ↔
      ∃ Q : Set V, D.IsQuasiKernel Q ∧
        α * (Nat.card V : ℝ) ≤ ((D.closedInNeighborSet Q).ncard : ℝ) := .rfl

/-- Downward monotonicity of `Digraph.HasLargeQuasiKernel` in `α`. -/
theorem HasLargeQuasiKernel.mono {D : Digraph V} {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : D.HasLargeQuasiKernel α₂) : D.HasLargeQuasiKernel α₁ := by
  obtain ⟨Q, hQ, hcard⟩ := h
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hcard⟩

/-- Every digraph on an empty vertex type satisfies `HasLargeQuasiKernel` for every `α`. -/
@[simp] theorem hasLargeQuasiKernel_of_isEmpty [IsEmpty V] (D : Digraph V) (α : ℝ) :
    D.HasLargeQuasiKernel α :=
  ⟨∅, isQuasiKernel_empty_iff.mpr inferInstance, by simp⟩

private lemma Iso.hasLargeQuasiKernel_mp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α : ℝ} (h : D.HasLargeQuasiKernel α) : E.HasLargeQuasiKernel α := by
  obtain ⟨Q, hQ, hcard⟩ := h
  refine ⟨φ '' Q, φ.isQuasiKernel_image_iff.mpr hQ, ?_⟩
  rw [φ.closedInNeighborSet_image Q, Set.ncard_image_of_injective _ φ.injective,
    ← Nat.card_congr φ.toEquiv]
  exact hcard

/-- Digraph isomorphisms preserve and reflect `Digraph.HasLargeQuasiKernel`. -/
theorem Iso.hasLargeQuasiKernel_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : ℝ} :
    D.HasLargeQuasiKernel α ↔ E.HasLargeQuasiKernel α :=
  ⟨Iso.hasLargeQuasiKernel_mp φ, Iso.hasLargeQuasiKernel_mp φ.symm⟩

/-- A digraph `D` satisfies the `α`-sharp-large quasi-kernel bound if `D` admits a quasi-kernel
`Q` with `α * (Nat.card V : ℝ) ≤ (Q.ncard : ℝ) / 2 + ((D.openInNeighborSet Q).ncard : ℝ)`. -/
def HasSharpLargeQuasiKernel (D : Digraph V) (α : ℝ) : Prop :=
  ∃ Q : Set V, D.IsQuasiKernel Q ∧
    α * (Nat.card V : ℝ) ≤ (Q.ncard : ℝ) / 2 + ((D.openInNeighborSet Q).ncard : ℝ)

/-- Definitional unfolding of `Digraph.HasSharpLargeQuasiKernel`. -/
lemma hasSharpLargeQuasiKernel_def (D : Digraph V) (α : ℝ) :
    D.HasSharpLargeQuasiKernel α =
      (∃ Q : Set V, D.IsQuasiKernel Q ∧
        α * (Nat.card V : ℝ) ≤ (Q.ncard : ℝ) / 2 + ((D.openInNeighborSet Q).ncard : ℝ)) := rfl

/-- Characterization of `Digraph.HasSharpLargeQuasiKernel`. -/
@[grind =] theorem hasSharpLargeQuasiKernel_iff {D : Digraph V} {α : ℝ} :
    D.HasSharpLargeQuasiKernel α ↔
      ∃ Q : Set V, D.IsQuasiKernel Q ∧
        α * (Nat.card V : ℝ) ≤ (Q.ncard : ℝ) / 2 + ((D.openInNeighborSet Q).ncard : ℝ) := .rfl

/-- Downward monotonicity of `Digraph.HasSharpLargeQuasiKernel` in `α`. -/
theorem HasSharpLargeQuasiKernel.mono {D : Digraph V} {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : D.HasSharpLargeQuasiKernel α₂) : D.HasSharpLargeQuasiKernel α₁ := by
  obtain ⟨Q, hQ, hcard⟩ := h
  exact ⟨Q, hQ, (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hcard⟩

/-- Every digraph on an empty vertex type satisfies `HasSharpLargeQuasiKernel` for every `α`. -/
@[simp] theorem hasSharpLargeQuasiKernel_of_isEmpty [IsEmpty V] (D : Digraph V) (α : ℝ) :
    D.HasSharpLargeQuasiKernel α :=
  ⟨∅, isQuasiKernel_empty_iff.mpr inferInstance, by simp⟩

private lemma Iso.hasSharpLargeQuasiKernel_mp {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α : ℝ} (h : D.HasSharpLargeQuasiKernel α) : E.HasSharpLargeQuasiKernel α := by
  obtain ⟨Q, hQ, hcard⟩ := h
  refine ⟨φ '' Q, φ.isQuasiKernel_image_iff.mpr hQ, ?_⟩
  rw [φ.openInNeighborSet_image Q, Set.ncard_image_of_injective Q φ.injective,
    Set.ncard_image_of_injective _ φ.injective, ← Nat.card_congr φ.toEquiv]
  exact hcard

/-- Digraph isomorphisms preserve and reflect `Digraph.HasSharpLargeQuasiKernel`. -/
theorem Iso.hasSharpLargeQuasiKernel_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α : ℝ} : D.HasSharpLargeQuasiKernel α ↔ E.HasSharpLargeQuasiKernel α :=
  ⟨Iso.hasSharpLargeQuasiKernel_mp φ, Iso.hasSharpLargeQuasiKernel_mp φ.symm⟩

/-- On a finite vertex type, `HasSharpLargeQuasiKernel` implies `HasLargeQuasiKernel` because
`N⁻[Q]` is the disjoint union of `Q` and `N⁻(Q)`. -/
theorem HasSharpLargeQuasiKernel.hasLargeQuasiKernel [Finite V] {D : Digraph V} {α : ℝ}
    (h : D.HasSharpLargeQuasiKernel α) : D.HasLargeQuasiKernel α := by
  obtain ⟨Q, hQ, hbound⟩ := h
  refine ⟨Q, hQ, hbound.trans ?_⟩
  have hpart : (D.closedInNeighborSet Q).ncard = Q.ncard + (D.openInNeighborSet Q).ncard :=
    D.ncard_closedInNeighborSet Q
  have hcast : ((D.closedInNeighborSet Q).ncard : ℝ) =
      (Q.ncard : ℝ) + ((D.openInNeighborSet Q).ncard : ℝ) := by exact_mod_cast hpart
  linarith [show (0 : ℝ) ≤ (Q.ncard : ℝ) from Nat.cast_nonneg _]

/-- On a finite sink-free digraph, `HasSmallQuasiKernel` implies `HasSourceSmallQuasiKernel`. -/
theorem HasSmallQuasiKernel.hasSourceSmallQuasiKernel_of_isSinkFree [Finite V] {D : Digraph V}
    {α : ℝ} (h : D.HasSmallQuasiKernel α) (hs : D.IsSinkFree) :
    D.HasSourceSmallQuasiKernel α := by
  obtain ⟨Q, hQ, hcard⟩ := h hs
  refine ⟨Q, hQ, ?_⟩
  by_cases hα : 0 ≤ α
  · have hsub : D.nonSinkSourceSet.ncard ≤ Nat.card V := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    have hsubR : (D.nonSinkSourceSet.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hsub
    have hmul : α * (D.nonSinkSourceSet.ncard : ℝ) ≤ α * (Nat.card V : ℝ) :=
      mul_le_mul_of_nonneg_left hsubR hα
    linarith
  · have hQle : Q.ncard ≤ Nat.card V := by
      rw [← Set.ncard_univ]
      exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
    have hQleR : (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hQle
    have hneg : α * (D.nonSinkSourceSet.ncard : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.mp hα).le (Nat.cast_nonneg _)
    linarith

/-- For every `α ≤ 1 / 2`, every finite loopless digraph satisfies either
`D.HasSmallQuasiKernel α` or `D.HasLargeQuasiKernel α` (using any Chvátal–Lovász quasi-kernel
`Q`: if `(Q.ncard : ℝ) > (1 - α) * (Nat.card V : ℝ)` then
`α * |V| ≤ (1 - α) * |V| < |Q| ≤ |N⁻[Q]|`). -/
theorem IsLoopless.hasSmallQuasiKernel_or_hasLargeQuasiKernel [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : ℝ} (hα : α ≤ 1 / 2) :
    D.HasSmallQuasiKernel α ∨ D.HasLargeQuasiKernel α := by
  obtain ⟨Q, hQ⟩ := hD.exists_isQuasiKernel
  by_cases hle : (Q.ncard : ℝ) ≤ (1 - α) * (Nat.card V : ℝ)
  · exact .inl fun _ ↦ ⟨Q, hQ, hle⟩
  · refine .inr ⟨Q, hQ, ?_⟩
    have hlt : (1 - α) * (Nat.card V : ℝ) < (Q.ncard : ℝ) := not_le.mp hle
    have hsub : Q.ncard ≤ (D.closedInNeighborSet Q).ncard :=
      Set.ncard_le_ncard (D.subset_closedInNeighborSet Q) (Set.toFinite _)
    have hsubR : (Q.ncard : ℝ) ≤ ((D.closedInNeighborSet Q).ncard : ℝ) := by exact_mod_cast hsub
    have hmul : α * (Nat.card V : ℝ) ≤ (1 - α) * (Nat.card V : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    exact hmul.trans (hlt.le.trans hsubR)

/-- Unconditional baseline for `α ≤ 0`: every finite loopless digraph satisfies all four
quasi-kernel bound predicates at nonpositive `α`. -/
theorem IsLoopless.hasSmallQuasiKernel_of_nonpos [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {α : ℝ} (hα : α ≤ 0) : D.HasSmallQuasiKernel α := fun _ ↦ by
  obtain ⟨Q, hQ⟩ := hD.exists_isQuasiKernel
  have hQle : Q.ncard ≤ Nat.card V := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  have hQleR : (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hQle
  have h1 : (Nat.card V : ℝ) ≤ (1 - α) * (Nat.card V : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (Nat.card V : ℝ) from Nat.cast_nonneg _]
  exact ⟨Q, hQ, hQleR.trans h1⟩

/-- Unconditional `α ≤ 0` baseline for `HasSourceSmallQuasiKernel` on finite loopless digraphs. -/
theorem IsLoopless.hasSourceSmallQuasiKernel_of_nonpos [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : ℝ} (hα : α ≤ 0) : D.HasSourceSmallQuasiKernel α := by
  obtain ⟨Q, hQ⟩ := hD.exists_isQuasiKernel
  have hQle : Q.ncard ≤ Nat.card V := by
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  have hQleR : (Q.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hQle
  have hneg : α * (D.nonSinkSourceSet.ncard : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg _)
  exact ⟨Q, hQ, by linarith⟩

/-- Unconditional `α ≤ 0` baseline for `HasLargeQuasiKernel` on finite loopless digraphs. -/
theorem IsLoopless.hasLargeQuasiKernel_of_nonpos [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : ℝ} (hα : α ≤ 0) : D.HasLargeQuasiKernel α := by
  obtain ⟨Q, hQ⟩ := hD.exists_isQuasiKernel
  have hneg : α * (Nat.card V : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg _)
  exact ⟨Q, hQ, hneg.trans (Nat.cast_nonneg _)⟩

/-- Unconditional `α ≤ 0` baseline for `HasSharpLargeQuasiKernel` on finite loopless digraphs. -/
theorem IsLoopless.hasSharpLargeQuasiKernel_of_nonpos [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {α : ℝ} (hα : α ≤ 0) : D.HasSharpLargeQuasiKernel α := by
  obtain ⟨Q, hQ⟩ := hD.exists_isQuasiKernel
  have hneg : α * (Nat.card V : ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hα (Nat.cast_nonneg _)
  have hpos : (0 : ℝ) ≤ (Q.ncard : ℝ) / 2 + ((D.openInNeighborSet Q).ncard : ℝ) := by positivity
  exact ⟨Q, hQ, hneg.trans hpos⟩

end ObjectBounds

/-! ### 2. Canonical Open Conjecture Predicates -/

section Conjectures

private lemma forall_fin_iff_forall_finite.{u}
    {P₀ : ∀ {V : Type}, Digraph V → Prop} {Pᵤ : ∀ {V : Type u}, Digraph V → Prop}
    (hiso : ∀ {V₁ : Type} {V₂ : Type u} {D₁ : Digraph V₁} {D₂ : Digraph V₂},
      D₁.Iso D₂ → (P₀ D₁ ↔ Pᵤ D₂)) :
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → P₀ D) ↔
      (∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → Pᵤ D) := by
  refine ⟨fun h V _ D hD ↦ ?_, fun h n D hD ↦ ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    let E : Digraph (Fin n) := D.mapEquiv e
    let φ : E.Iso D := (D.isoMapEquiv e).symm
    exact (hiso φ).mp (h n E (φ.isLoopless_iff.mpr hD))
  · let e : Fin n ≃ ULift.{u} (Fin n) := Equiv.ulift.symm
    let E : Digraph (ULift.{u} (Fin n)) := D.mapEquiv e
    let φ : D.Iso E := D.isoMapEquiv e
    exact (hiso φ).mpr (h (ULift.{u} (Fin n)) E (φ.isLoopless_iff.mp hD))

private lemma forall_fin_sinkFree_iff_forall_finite.{u}
    {P₀ : ∀ {V : Type}, Digraph V → Prop} {Pᵤ : ∀ {V : Type u}, Digraph V → Prop}
    (hiso : ∀ {V₁ : Type} {V₂ : Type u} {D₁ : Digraph V₁} {D₂ : Digraph V₂},
      D₁.Iso D₂ → (P₀ D₁ ↔ Pᵤ D₂)) :
    (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsSinkFree → P₀ D) ↔
      (∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → D.IsSinkFree → Pᵤ D) :=
  forall_fin_iff_forall_finite.{u}
    (P₀ := fun D ↦ D.IsSinkFree → P₀ D) (Pᵤ := fun D ↦ D.IsSinkFree → Pᵤ D)
    fun φ ↦ imp_congr φ.isSinkFree_iff (hiso φ)

/-- The **Small Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite loopless sink-free
digraph admits a quasi-kernel of size at most `(1 - α) |V|`. -/
def SmallQuasiKernelConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSmallQuasiKernel α

/-- Definitional unfolding of `Digraph.SmallQuasiKernelConjectureAt`. -/
lemma smallQuasiKernelConjectureAt_def (α : ℝ) :
    SmallQuasiKernelConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSmallQuasiKernel α) := rfl

/-- Characterization of `Digraph.SmallQuasiKernelConjectureAt`. -/
theorem smallQuasiKernelConjectureAt_iff {α : ℝ} :
    SmallQuasiKernelConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSmallQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.SmallQuasiKernelConjectureAt` in `α`. -/
theorem SmallQuasiKernelConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : SmallQuasiKernelConjectureAt α₂) : SmallQuasiKernelConjectureAt α₁ :=
  fun n D hD ↦ (h n D hD).mono hle

/-- `SmallQuasiKernelConjectureAt α` is equivalent to the same statement quantified over arbitrary
finite vertex types in any universe. -/
theorem smallQuasiKernelConjectureAt_iff_finite.{u} (α : ℝ) :
    SmallQuasiKernelConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → D.HasSmallQuasiKernel α :=
  forall_fin_iff_forall_finite.{u} fun φ ↦ φ.hasSmallQuasiKernel_iff

private lemma isQuasiKernel_iff_reverse_isStepKernel_two {V : Type*} {D : Digraph V} {Q : Set V} :
    D.IsQuasiKernel Q ↔ D.reverse.IsStepKernel 2 Q := by
  rw [isQuasiKernel_iff_forall, isStepKernel_iff, stepCovers_two_iff]
  refine and_congr (by rw [isStableSet_reverse_iff]; rfl) ⟨fun h y _ ↦ ?_, fun h u ↦ ?_⟩
  · rcases h y with hy | ⟨x, hx, hyx⟩ | ⟨w, hyw, x, hx, hwx⟩
    exacts [.inl hy, .inr (.inl ⟨x, hx, hyx⟩), .inr (.inr ⟨x, hx, w, hwx, hyw⟩)]
  · rcases h u (Set.mem_univ u) with hu | ⟨x, hx, hxu⟩ | ⟨x, hx, w, hxw, hwu⟩
    exacts [.inl hu, .inr (.inl ⟨x, hx, hxu⟩), .inr (.inr ⟨w, hwu, x, hx, hxw⟩)]

/-- The canonical Erdős–Székely conjecture `Digraph.SmallQuasiKernelConjecture` (from
`PaperLib.Combinatorics.Digraph.Kernel`, in the source-free out-`2`-kernel convention) is
equivalent to `Digraph.SmallQuasiKernelConjectureAt (1 / 2)` (via digraph reversal). -/
theorem smallQuasiKernelConjecture_iff_at_half :
    SmallQuasiKernelConjecture ↔ SmallQuasiKernelConjectureAt (1 / 2) := by
  refine ⟨fun h n D hD hs ↦ ?_, fun h n D hD hns ↦ ?_⟩
  · obtain ⟨Q, hQ, hc⟩ := h n D.reverse (isLoopless_reverse_iff.mpr hD)
      (isSourceFree_reverse_iff.mpr hs)
    refine ⟨Q, isQuasiKernel_iff_reverse_isStepKernel_two.mpr hQ, ?_⟩
    simpa only [Nat.card_fin] using (by linarith : (Q.ncard : ℝ) ≤ (1 - 1 / 2) * (n : ℝ))
  · obtain ⟨K, hK, hc⟩ := h n D.reverse (isLoopless_reverse_iff.mpr hD)
      (isSinkFree_reverse_iff.mpr hns)
    refine ⟨K, isQuasiKernel_iff_reverse_isStepKernel_two.mp hK, ?_⟩
    simp only [Nat.card_fin] at hc
    linarith

/-- The **Source-Small Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite loopless
digraph admits a quasi-kernel `Q` with `|Q| ≤ |V| - α |S^{ns}(D)|`. -/
def SourceSmallQuasiKernelConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSourceSmallQuasiKernel α

/-- Definitional unfolding of `Digraph.SourceSmallQuasiKernelConjectureAt`. -/
lemma sourceSmallQuasiKernelConjectureAt_def (α : ℝ) :
    SourceSmallQuasiKernelConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSourceSmallQuasiKernel α) := rfl

/-- Characterization of `Digraph.SourceSmallQuasiKernelConjectureAt`. -/
theorem sourceSmallQuasiKernelConjectureAt_iff {α : ℝ} :
    SourceSmallQuasiKernelConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSourceSmallQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.SourceSmallQuasiKernelConjectureAt` in `α`. -/
theorem SourceSmallQuasiKernelConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : SourceSmallQuasiKernelConjectureAt α₂) : SourceSmallQuasiKernelConjectureAt α₁ :=
  fun n D hD ↦ (h n D hD).mono hle

/-- `SourceSmallQuasiKernelConjectureAt α` is equivalent to the same statement quantified over
arbitrary finite vertex types in any universe. -/
theorem sourceSmallQuasiKernelConjectureAt_iff_finite.{u} (α : ℝ) :
    SourceSmallQuasiKernelConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V),
        D.IsLoopless → D.HasSourceSmallQuasiKernel α :=
  forall_fin_iff_forall_finite.{u} fun φ ↦ φ.hasSourceSmallQuasiKernel_iff

/-- The sink-free **Source-Small Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite
loopless sink-free digraph admits a quasi-kernel `Q` with `|Q| ≤ |V| - α |S^{ns}(D)|`. -/
def SourceSmallQuasiKernelSinkFreeConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsSinkFree → D.HasSourceSmallQuasiKernel α

/-- Definitional unfolding of `Digraph.SourceSmallQuasiKernelSinkFreeConjectureAt`. -/
lemma sourceSmallQuasiKernelSinkFreeConjectureAt_def (α : ℝ) :
    SourceSmallQuasiKernelSinkFreeConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → D.IsSinkFree → D.HasSourceSmallQuasiKernel α) := rfl

/-- Characterization of `Digraph.SourceSmallQuasiKernelSinkFreeConjectureAt`. -/
theorem sourceSmallQuasiKernelSinkFreeConjectureAt_iff {α : ℝ} :
    SourceSmallQuasiKernelSinkFreeConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → D.IsSinkFree → D.HasSourceSmallQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.SourceSmallQuasiKernelSinkFreeConjectureAt` in `α`. -/
theorem SourceSmallQuasiKernelSinkFreeConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : SourceSmallQuasiKernelSinkFreeConjectureAt α₂) :
    SourceSmallQuasiKernelSinkFreeConjectureAt α₁ :=
  fun n D hD hs ↦ (h n D hD hs).mono hle

/-- `SourceSmallQuasiKernelSinkFreeConjectureAt α` is equivalent to the same statement quantified
over arbitrary finite vertex types in any universe. -/
theorem sourceSmallQuasiKernelSinkFreeConjectureAt_iff_finite.{u} (α : ℝ) :
    SourceSmallQuasiKernelSinkFreeConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V),
        D.IsLoopless → D.IsSinkFree → D.HasSourceSmallQuasiKernel α :=
  forall_fin_sinkFree_iff_forall_finite.{u} fun φ ↦ φ.hasSourceSmallQuasiKernel_iff

/-- The **Large Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite loopless digraph
admits a quasi-kernel `Q` with `|N⁻[Q]| ≥ α |V|`. -/
def LargeQuasiKernelConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasLargeQuasiKernel α

/-- Definitional unfolding of `Digraph.LargeQuasiKernelConjectureAt`. -/
lemma largeQuasiKernelConjectureAt_def (α : ℝ) :
    LargeQuasiKernelConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasLargeQuasiKernel α) := rfl

/-- Characterization of `Digraph.LargeQuasiKernelConjectureAt`. -/
theorem largeQuasiKernelConjectureAt_iff {α : ℝ} :
    LargeQuasiKernelConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasLargeQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.LargeQuasiKernelConjectureAt` in `α`. -/
theorem LargeQuasiKernelConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : LargeQuasiKernelConjectureAt α₂) : LargeQuasiKernelConjectureAt α₁ :=
  fun n D hD ↦ (h n D hD).mono hle

/-- `LargeQuasiKernelConjectureAt α` is equivalent to the same statement quantified over arbitrary
finite vertex types in any universe. -/
theorem largeQuasiKernelConjectureAt_iff_finite.{u} (α : ℝ) :
    LargeQuasiKernelConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V), D.IsLoopless → D.HasLargeQuasiKernel α :=
  forall_fin_iff_forall_finite.{u} fun φ ↦ φ.hasLargeQuasiKernel_iff

/-- The sink-free **Large Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite loopless
sink-free digraph admits a quasi-kernel `Q` with `|N⁻[Q]| ≥ α |V|`. -/
def LargeQuasiKernelSinkFreeConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsSinkFree → D.HasLargeQuasiKernel α

/-- Definitional unfolding of `Digraph.LargeQuasiKernelSinkFreeConjectureAt`. -/
lemma largeQuasiKernelSinkFreeConjectureAt_def (α : ℝ) :
    LargeQuasiKernelSinkFreeConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → D.IsSinkFree → D.HasLargeQuasiKernel α) := rfl

/-- Characterization of `Digraph.LargeQuasiKernelSinkFreeConjectureAt`. -/
theorem largeQuasiKernelSinkFreeConjectureAt_iff {α : ℝ} :
    LargeQuasiKernelSinkFreeConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → D.IsSinkFree → D.HasLargeQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.LargeQuasiKernelSinkFreeConjectureAt` in `α`. -/
theorem LargeQuasiKernelSinkFreeConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : LargeQuasiKernelSinkFreeConjectureAt α₂) : LargeQuasiKernelSinkFreeConjectureAt α₁ :=
  fun n D hD hs ↦ (h n D hD hs).mono hle

/-- `LargeQuasiKernelSinkFreeConjectureAt α` is equivalent to the same statement quantified over
arbitrary finite vertex types in any universe. -/
theorem largeQuasiKernelSinkFreeConjectureAt_iff_finite.{u} (α : ℝ) :
    LargeQuasiKernelSinkFreeConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V),
        D.IsLoopless → D.IsSinkFree → D.HasLargeQuasiKernel α :=
  forall_fin_sinkFree_iff_forall_finite.{u} fun φ ↦ φ.hasLargeQuasiKernel_iff

/-- **Spiro's Large Quasi-Kernel Conjecture** (2024): every finite loopless digraph on `n`
vertices admits a quasi-kernel `Q` satisfying `|N⁻[Q]| ≥ n / 2`. -/
def LargeQuasiKernelConjecture : Prop := LargeQuasiKernelConjectureAt (1 / 2)

/-- Definitional unfolding of `Digraph.LargeQuasiKernelConjecture`. -/
lemma largeQuasiKernelConjecture_def :
    LargeQuasiKernelConjecture = LargeQuasiKernelConjectureAt (1 / 2) := rfl

/-- Characterization of `Digraph.LargeQuasiKernelConjecture`. -/
theorem largeQuasiKernelConjecture_iff :
    LargeQuasiKernelConjecture ↔ LargeQuasiKernelConjectureAt (1 / 2) := .rfl

/-- The **Sharp Large Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite loopless
digraph admits a quasi-kernel `Q` with `|Q| / 2 + |N⁻(Q)| ≥ α |V|`. -/
def SharpLargeQuasiKernelConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSharpLargeQuasiKernel α

/-- Definitional unfolding of `Digraph.SharpLargeQuasiKernelConjectureAt`. -/
lemma sharpLargeQuasiKernelConjectureAt_def (α : ℝ) :
    SharpLargeQuasiKernelConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSharpLargeQuasiKernel α) := rfl

/-- Characterization of `Digraph.SharpLargeQuasiKernelConjectureAt`. -/
theorem sharpLargeQuasiKernelConjectureAt_iff {α : ℝ} :
    SharpLargeQuasiKernelConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.HasSharpLargeQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.SharpLargeQuasiKernelConjectureAt` in `α`. -/
theorem SharpLargeQuasiKernelConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : SharpLargeQuasiKernelConjectureAt α₂) : SharpLargeQuasiKernelConjectureAt α₁ :=
  fun n D hD ↦ (h n D hD).mono hle

/-- `SharpLargeQuasiKernelConjectureAt α` is equivalent to the same statement quantified over
arbitrary finite vertex types in any universe. -/
theorem sharpLargeQuasiKernelConjectureAt_iff_finite.{u} (α : ℝ) :
    SharpLargeQuasiKernelConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V),
        D.IsLoopless → D.HasSharpLargeQuasiKernel α :=
  forall_fin_iff_forall_finite.{u} fun φ ↦ φ.hasSharpLargeQuasiKernel_iff

/-- The sink-free **Sharp Large Quasi-Kernel Conjecture** at threshold `α : ℝ`: every finite
loopless sink-free digraph admits a quasi-kernel `Q` with `|Q| / 2 + |N⁻(Q)| ≥ α |V|`. -/
def SharpLargeQuasiKernelSinkFreeConjectureAt (α : ℝ) : Prop :=
  ∀ (n : ℕ) (D : Digraph (Fin n)), D.IsLoopless → D.IsSinkFree → D.HasSharpLargeQuasiKernel α

/-- Definitional unfolding of `Digraph.SharpLargeQuasiKernelSinkFreeConjectureAt`. -/
lemma sharpLargeQuasiKernelSinkFreeConjectureAt_def (α : ℝ) :
    SharpLargeQuasiKernelSinkFreeConjectureAt α =
      (∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → D.IsSinkFree → D.HasSharpLargeQuasiKernel α) := rfl

/-- Characterization of `Digraph.SharpLargeQuasiKernelSinkFreeConjectureAt`. -/
theorem sharpLargeQuasiKernelSinkFreeConjectureAt_iff {α : ℝ} :
    SharpLargeQuasiKernelSinkFreeConjectureAt α ↔
      ∀ (n : ℕ) (D : Digraph (Fin n)),
        D.IsLoopless → D.IsSinkFree → D.HasSharpLargeQuasiKernel α := .rfl

/-- Downward monotonicity of `Digraph.SharpLargeQuasiKernelSinkFreeConjectureAt` in `α`. -/
theorem SharpLargeQuasiKernelSinkFreeConjectureAt.mono {α₁ α₂ : ℝ} (hle : α₁ ≤ α₂)
    (h : SharpLargeQuasiKernelSinkFreeConjectureAt α₂) :
    SharpLargeQuasiKernelSinkFreeConjectureAt α₁ :=
  fun n D hD hs ↦ (h n D hD hs).mono hle

/-- `SharpLargeQuasiKernelSinkFreeConjectureAt α` is equivalent to the same statement quantified
over arbitrary finite vertex types in any universe. -/
theorem sharpLargeQuasiKernelSinkFreeConjectureAt_iff_finite.{u} (α : ℝ) :
    SharpLargeQuasiKernelSinkFreeConjectureAt α ↔
      ∀ (V : Type u) [Finite V] (D : Digraph V),
        D.IsLoopless → D.IsSinkFree → D.HasSharpLargeQuasiKernel α :=
  forall_fin_sinkFree_iff_forall_finite.{u} fun φ ↦ φ.hasSharpLargeQuasiKernel_iff

/-- General `SourceSmallQuasiKernelConjectureAt` implies its sink-free specialization. -/
theorem SourceSmallQuasiKernelConjectureAt.sinkFree {α : ℝ}
    (h : SourceSmallQuasiKernelConjectureAt α) :
    SourceSmallQuasiKernelSinkFreeConjectureAt α := fun n D hD _ ↦ h n D hD

/-- General `LargeQuasiKernelConjectureAt` implies its sink-free specialization. -/
theorem LargeQuasiKernelConjectureAt.sinkFree {α : ℝ} (h : LargeQuasiKernelConjectureAt α) :
    LargeQuasiKernelSinkFreeConjectureAt α := fun n D hD _ ↦ h n D hD

/-- General `SharpLargeQuasiKernelConjectureAt` implies its sink-free specialization. -/
theorem SharpLargeQuasiKernelConjectureAt.sinkFree {α : ℝ}
    (h : SharpLargeQuasiKernelConjectureAt α) :
    SharpLargeQuasiKernelSinkFreeConjectureAt α := fun n D hD _ ↦ h n D hD

/-- `SharpLargeQuasiKernelConjectureAt α` implies `LargeQuasiKernelConjectureAt α`. -/
theorem SharpLargeQuasiKernelConjectureAt.largeQuasiKernelConjectureAt {α : ℝ}
    (h : SharpLargeQuasiKernelConjectureAt α) : LargeQuasiKernelConjectureAt α :=
  fun n D hD ↦ (h n D hD).hasLargeQuasiKernel

/-- `SharpLargeQuasiKernelSinkFreeConjectureAt α` implies
`LargeQuasiKernelSinkFreeConjectureAt α`. -/
theorem SharpLargeQuasiKernelSinkFreeConjectureAt.largeQuasiKernelSinkFreeConjectureAt {α : ℝ}
    (h : SharpLargeQuasiKernelSinkFreeConjectureAt α) :
    LargeQuasiKernelSinkFreeConjectureAt α :=
  fun n D hD hs ↦ (h n D hD hs).hasLargeQuasiKernel

/-- `SmallQuasiKernelConjectureAt α` implies `SourceSmallQuasiKernelSinkFreeConjectureAt α`. -/
theorem SmallQuasiKernelConjectureAt.sourceSmallQuasiKernelSinkFreeConjectureAt {α : ℝ}
    (h : SmallQuasiKernelConjectureAt α) : SourceSmallQuasiKernelSinkFreeConjectureAt α :=
  fun n D hD hs ↦ (h n D hD).hasSourceSmallQuasiKernel_of_isSinkFree hs

/-- Unconditional base case for `α ≤ 0`: `SmallQuasiKernelConjectureAt α` holds. -/
theorem smallQuasiKernelConjectureAt_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    SmallQuasiKernelConjectureAt α :=
  fun _ _ hD ↦ hD.hasSmallQuasiKernel_of_nonpos hα

/-- Unconditional base case for `α ≤ 0`: `SourceSmallQuasiKernelConjectureAt α` holds. -/
theorem sourceSmallQuasiKernelConjectureAt_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    SourceSmallQuasiKernelConjectureAt α :=
  fun _ _ hD ↦ hD.hasSourceSmallQuasiKernel_of_nonpos hα

/-- Unconditional base case for `α ≤ 0`: `LargeQuasiKernelConjectureAt α` holds. -/
theorem largeQuasiKernelConjectureAt_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    LargeQuasiKernelConjectureAt α :=
  fun _ _ hD ↦ hD.hasLargeQuasiKernel_of_nonpos hα

/-- Unconditional base case for `α ≤ 0`: `SharpLargeQuasiKernelConjectureAt α` holds. -/
theorem sharpLargeQuasiKernelConjectureAt_of_nonpos {α : ℝ} (hα : α ≤ 0) :
    SharpLargeQuasiKernelConjectureAt α :=
  fun _ _ hD ↦ hD.hasSharpLargeQuasiKernel_of_nonpos hα

end Conjectures

/-! ### 3. Unconditional Kernel-Perfect Bounds -/

section KernelPerfectBounds
variable {V : Type*}

/-- Every finite kernel-perfect digraph `D` satisfies `D.HasSourceSmallQuasiKernel 1`: taking a
kernel `K_A` of `D[V \ D.nonSinkSourceSet]` gives a quasi-kernel of `D` disjoint from
`D.nonSinkSourceSet`. -/
theorem IsKernelPerfect.hasSourceSmallQuasiKernel_one [Finite V] {D : Digraph V}
    (hD : D.IsKernelPerfect) : D.HasSourceSmallQuasiKernel 1 := by
  let A : Set V := D.nonSinkSourceSet
  obtain ⟨K_A, hK_A⟩ := hD Aᶜ
  let Q : Set V := Subtype.val '' K_A
  have hQ_indep : D.IsIndepSet Q := IsIndepSet.induce_iff.mp hK_A.isIndepSet
  have hQ_qk : D.IsQuasiKernel Q := by
    rw [isQuasiKernel_iff_forall]
    refine ⟨hQ_indep, fun u ↦ ?_⟩
    by_cases hu : u ∈ Aᶜ
    · rcases (isKernelSet_iff_forall.mp hK_A).2 ⟨u, hu⟩ with huK | ⟨y, hyK, huy⟩
      · exact .inl ⟨⟨u, hu⟩, huK, rfl⟩
      · exact .inr (.inl ⟨y.1, ⟨y, hyK, rfl⟩, induce_adj.mp huy⟩)
    · have huA : u ∈ A := not_not.mp hu
      have hns : ¬ D.IsSink u := (mem_nonSinkSourceSet_iff.mp huA).2
      rw [isSink_iff] at hns
      push Not at hns
      obtain ⟨w, huw⟩ := hns
      have hw : w ∈ Aᶜ := fun hwA ↦ (mem_nonSinkSourceSet_iff.mp hwA).1 u huw
      rcases (isKernelSet_iff_forall.mp hK_A).2 ⟨w, hw⟩ with hwK | ⟨y, hyK, hwy⟩
      · exact .inr (.inl ⟨w, ⟨⟨w, hw⟩, hwK, rfl⟩, huw⟩)
      · exact .inr (.inr ⟨w, huw, y.1, ⟨y, hyK, rfl⟩, induce_adj.mp hwy⟩)
  refine ⟨Q, hQ_qk, ?_⟩
  have hQ_sub : Q ⊆ Aᶜ := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hle_compl : Q.ncard ≤ Aᶜ.ncard := Set.ncard_le_ncard hQ_sub (Set.toFinite _)
  have hsum : A.ncard + Aᶜ.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
      Set.union_compl_self, Set.ncard_univ]
  have hnat : Q.ncard + A.ncard ≤ Nat.card V := by omega
  have hreal : (Q.ncard : ℝ) + (A.ncard : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast hnat
  linarith

/-- Every kernel-perfect digraph `D` satisfies `D.HasLargeQuasiKernel 1`: any kernel `K` of `D`
is a quasi-kernel with `D.closedInNeighborSet K = Set.univ`. -/
theorem IsKernelPerfect.hasLargeQuasiKernel_one {D : Digraph V}
    (hD : D.IsKernelPerfect) : D.HasLargeQuasiKernel 1 := by
  obtain ⟨K, hK⟩ := hD.exists_isKernelSet
  refine ⟨K, hK.isQuasiKernel, ?_⟩
  have hcov : D.closedInNeighborSet K = Set.univ := (isKernelSet_iff.mp hK).2
  rw [hcov, Set.ncard_univ, one_mul]

end KernelPerfectBounds

/-! ### 4. Sharpness Witnesses and Threshold Refutations -/

section Witnesses

/-- The directed `2`-cycle `0 ↔ 1` on `Fin 2`. -/
def twoCycleFinTwo : Digraph (Fin 2) where Adj u v := u ≠ v

/-- Definitional unfolding of `Digraph.twoCycleFinTwo`. -/
lemma twoCycleFinTwo_def : twoCycleFinTwo = ⟨fun u v : Fin 2 ↦ u ≠ v⟩ := rfl

/-- Adjacency characterization for `Digraph.twoCycleFinTwo`. -/
@[simp, grind =] theorem twoCycleFinTwo_adj (u v : Fin 2) :
    twoCycleFinTwo.Adj u v ↔ u ≠ v := .rfl

/-- Decidable adjacency instance for `twoCycleFinTwo`. -/
instance instDecidableRelTwoCycleFinTwoAdj : DecidableRel twoCycleFinTwo.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v))

/-- `twoCycleFinTwo` is loopless. -/
theorem isLoopless_twoCycleFinTwo : twoCycleFinTwo.IsLoopless := fun _ h ↦ h rfl

/-- `twoCycleFinTwo` is sink-free. -/
theorem isSinkFree_twoCycleFinTwo : twoCycleFinTwo.IsSinkFree := by
  rw [isSinkFree_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

/-- Every quasi-kernel of `twoCycleFinTwo` has cardinality `1`. -/
theorem twoCycleFinTwo_ncard_eq_one_of_isQuasiKernel {Q : Set (Fin 2)}
    (hQ : twoCycleFinTwo.IsQuasiKernel Q) : Q.ncard = 1 := by
  obtain ⟨q, hq⟩ := hQ.nonempty
  have hsub : Q ⊆ {q} := fun x hx ↦ by
    by_contra hne
    exact hQ.isIndepSet hq hx ((twoCycleFinTwo_adj q x).mpr (Ne.symm hne))
  have heq : Q = {q} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hq)
  rw [heq, Set.ncard_singleton]

/-- `twoCycleFinTwo` satisfies `HasSmallQuasiKernel` at `α = 1 / 2`. -/
theorem hasSmallQuasiKernel_twoCycleFinTwo_half :
    twoCycleFinTwo.HasSmallQuasiKernel (1 / 2) := fun _ ↦ by
  refine ⟨{0}, isQuasiKernel_iff_forall.mpr ⟨isLoopless_twoCycleFinTwo.isIndepSet_singleton 0,
    fun u ↦ ?_⟩, by norm_num⟩
  fin_cases u
  · exact .inl rfl
  · exact .inr (.inl ⟨0, rfl, by simp⟩)

/-- For every `α > 1 / 2`, `twoCycleFinTwo` fails `HasSmallQuasiKernel α`. -/
theorem not_hasSmallQuasiKernel_twoCycleFinTwo_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    ¬ twoCycleFinTwo.HasSmallQuasiKernel α := by
  intro h
  obtain ⟨Q, hQ, hcard⟩ := h isSinkFree_twoCycleFinTwo
  have h1 : Q.ncard = 1 := twoCycleFinTwo_ncard_eq_one_of_isQuasiKernel hQ
  rw [h1] at hcard
  simp only [Nat.cast_one, Nat.card_fin, Nat.cast_ofNat] at hcard
  linarith

/-- Sharpness of `α = 1 / 2` in Erdős–Székely's conjecture: `SmallQuasiKernelConjectureAt α` is
false for every `α > 1 / 2`, witnessed by `twoCycleFinTwo`. -/
theorem not_smallQuasiKernelConjectureAt_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    ¬ SmallQuasiKernelConjectureAt α := fun h ↦
  not_hasSmallQuasiKernel_twoCycleFinTwo_of_half_lt hα
    (h 2 twoCycleFinTwo isLoopless_twoCycleFinTwo)

/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
def fourCycleFinFour : Digraph (Fin 4) where Adj u v := (u.val + 1) % 4 = v.val

/-- Definitional unfolding of `Digraph.fourCycleFinFour`. -/
lemma fourCycleFinFour_def :
    fourCycleFinFour = ⟨fun u v : Fin 4 ↦ (u.val + 1) % 4 = v.val⟩ := rfl

/-- Adjacency characterization for `Digraph.fourCycleFinFour`. -/
@[simp, grind =] theorem fourCycleFinFour_adj (u v : Fin 4) :
    fourCycleFinFour.Adj u v ↔ (u.val + 1) % 4 = v.val := .rfl

/-- Decidable adjacency instance for `fourCycleFinFour`. -/
instance instDecidableRelFourCycleFinFourAdj : DecidableRel fourCycleFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val))

/-- `fourCycleFinFour` is loopless. -/
theorem isLoopless_fourCycleFinFour : fourCycleFinFour.IsLoopless := fun v hv ↦ by
  fin_cases v <;> simp at hv

/-- `fourCycleFinFour` is sink-free. -/
theorem isSinkFree_fourCycleFinFour : fourCycleFinFour.IsSinkFree := by
  rw [isSinkFree_iff]
  intro v
  fin_cases v
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩

/-- `fourCycleFinFour` is kernel-perfect (via bipartite `2`-coloring). -/
theorem isKernelPerfect_fourCycleFinFour : fourCycleFinFour.IsKernelPerfect := by
  have hbip : fourCycleFinFour.toSimpleGraphInclusive.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u : Fin 4 ↦ ⟨u.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      fun {u v} huv hEq ↦ ?_⟩
    rcases huv.2 with h | h <;> fin_cases u <;> fin_cases v <;> simp_all
  exact hbip.isKernelPerfect_of_isLoopless isLoopless_fourCycleFinFour

/-- Even though `fourCycleFinFour` is kernel-perfect and sink-free, it fails
`HasSmallQuasiKernel · 1` (showing `IsKernelPerfect.hasSourceSmallQuasiKernel_one` cannot drop
sources to reach `HasSmallQuasiKernel · 1`). -/
theorem not_hasSmallQuasiKernel_fourCycleFinFour_one :
    ¬ fourCycleFinFour.HasSmallQuasiKernel 1 := by
  intro h
  obtain ⟨Q, hQ, hcard⟩ := h isSinkFree_fourCycleFinFour
  obtain ⟨q, hq⟩ := hQ.nonempty
  have hpos : (1 : ℝ) ≤ (Q.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨q, hq⟩
  simp only [sub_self, zero_mul] at hcard
  linarith

/-- Even though `fourCycleFinFour` is kernel-perfect and sink-free, it fails
`HasSharpLargeQuasiKernel · 1` (showing `IsKernelPerfect.hasLargeQuasiKernel_one` does not
strengthen to `HasSharpLargeQuasiKernel · 1`). -/
theorem not_hasSharpLargeQuasiKernel_fourCycleFinFour_one :
    ¬ fourCycleFinFour.HasSharpLargeQuasiKernel 1 := by
  intro h
  obtain ⟨Q, hQ, hbound⟩ := h
  obtain ⟨q, hq⟩ := hQ.nonempty
  have hpos : (1 : ℝ) ≤ (Q.ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨q, hq⟩
  have hpart : (fourCycleFinFour.closedInNeighborSet Q).ncard =
      Q.ncard + (fourCycleFinFour.openInNeighborSet Q).ncard :=
    fourCycleFinFour.ncard_closedInNeighborSet Q
  have hle : (fourCycleFinFour.closedInNeighborSet Q).ncard ≤ 4 := by
    have huniv : (Set.univ : Set (Fin 4)).ncard = 4 := by simp
    exact (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq huniv
  have hsum : (Q.ncard : ℝ) + ((fourCycleFinFour.openInNeighborSet Q).ncard : ℝ) ≤ 4 := by
    exact_mod_cast hpart.symm.trans_le hle
  simp only [Nat.card_fin, Nat.cast_ofNat, one_mul] at hbound
  linarith

/-- `cycTournamentFinThree` is sink-free. -/
theorem isSinkFree_cycTournamentFinThree : cycTournamentFinThree.IsSinkFree := by
  rw [isSinkFree_iff]
  intro v
  fin_cases v
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp⟩
  · exact ⟨0, by simp⟩

/-- Every quasi-kernel `Q` of `cycTournamentFinThree` achieves
`(Q.ncard : ℝ) / 2 + ((cycTournamentFinThree.openInNeighborSet Q).ncard : ℝ) = 3 / 2`. -/
theorem cycTournamentFinThree_sharpLarge_value_eq {Q : Set (Fin 3)}
    (hQ : cycTournamentFinThree.IsQuasiKernel Q) :
    (Q.ncard : ℝ) / 2 + ((cycTournamentFinThree.openInNeighborSet Q).ncard : ℝ) = 3 / 2 := by
  obtain ⟨v, rfl⟩ := cycTournamentFinThree_isQuasiKernel_iff.mp hQ
  have hopen : cycTournamentFinThree.openInNeighborSet {v} =
      {(⟨(v.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)} := by
    ext u
    fin_cases v <;> fin_cases u <;> simp [mem_openInNeighborSet_iff]
  rw [Set.ncard_singleton, hopen, Set.ncard_singleton]
  norm_num

/-- `cycTournamentFinThree` satisfies `HasSharpLargeQuasiKernel (1 / 2)`. -/
theorem hasSharpLargeQuasiKernel_cycTournamentFinThree_half :
    cycTournamentFinThree.HasSharpLargeQuasiKernel (1 / 2) := by
  have hQ : cycTournamentFinThree.IsQuasiKernel {0} :=
    cycTournamentFinThree_isQuasiKernel_singleton 0
  refine ⟨{0}, hQ, ?_⟩
  rw [cycTournamentFinThree_sharpLarge_value_eq hQ]
  norm_num

/-- For every `α > 1 / 2`, `cycTournamentFinThree` fails `HasSharpLargeQuasiKernel α`. -/
theorem not_hasSharpLargeQuasiKernel_cycTournamentFinThree_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    ¬ cycTournamentFinThree.HasSharpLargeQuasiKernel α := by
  intro h
  obtain ⟨Q, hQ, hbound⟩ := h
  rw [cycTournamentFinThree_sharpLarge_value_eq hQ, Nat.card_fin] at hbound
  norm_num at hbound
  linarith

/-- Sharpness of `α = 1 / 2` in the sink-free sharp large quasi-kernel conjecture:
`SharpLargeQuasiKernelSinkFreeConjectureAt α` is false for every `α > 1 / 2`, witnessed by
`cycTournamentFinThree`. -/
theorem not_sharpLargeQuasiKernelSinkFreeConjectureAt_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    ¬ SharpLargeQuasiKernelSinkFreeConjectureAt α := fun h ↦
  not_hasSharpLargeQuasiKernel_cycTournamentFinThree_of_half_lt hα
    (h 3 cycTournamentFinThree isTournament_cycTournamentFinThree.isLoopless
      isSinkFree_cycTournamentFinThree)

/-- Sharpness of `α = 1 / 2` in the sharp large quasi-kernel conjecture:
`SharpLargeQuasiKernelConjectureAt α` is false for every `α > 1 / 2`, witnessed by
`cycTournamentFinThree`. -/
theorem not_sharpLargeQuasiKernelConjectureAt_of_half_lt {α : ℝ} (hα : 1 / 2 < α) :
    ¬ SharpLargeQuasiKernelConjectureAt α := fun h ↦
  not_sharpLargeQuasiKernelSinkFreeConjectureAt_of_half_lt hα h.sinkFree

end Witnesses

end Digraph
