module

public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.Setoid.Basic

import Mathlib.Topology.Algebra.Order.Floor

/-!
# Finite Partitions of `Fin n`, Merger Tuples, and Restrictions

This module defines the space `ProbabilityTheory.FinPartition n` of partitions of `Fin n`,
wrapping `Setoid (Fin n)` with its canonical refinement partial order, discrete `0`-`1` metric
space and discrete measurable structure, canonical block enumeration by least elements, merger
size tuples between comparable partitions, restriction maps along `m ≤ n` and from `Setoid ℕ`,
and single-element extension fiber equivalences.

## Main declarations

* `ProbabilityTheory.FinPartition`, `ProbabilityTheory.finPartitionEquivSetoid`,
  `ProbabilityTheory.FinPartition.Rel`: finite partitions of `Fin n` and their equivalence relation.
* `ProbabilityTheory.FinPartition.instFintype`, `ProbabilityTheory.FinPartition.instPartialOrder`,
  `ProbabilityTheory.FinPartition.instBoundedOrder`,
  `ProbabilityTheory.FinPartition.instMetricSpace`,
  `ProbabilityTheory.FinPartition.instDiscreteTopology`,
  `ProbabilityTheory.FinPartition.instMeasurableSpace`,
  `ProbabilityTheory.FinPartition.instBorelSpace`: finite, order, discrete metric, and measurable
  structures on `FinPartition n`.
* `ProbabilityTheory.FinPartition.block`, `ProbabilityTheory.FinPartition.blocks`,
  `ProbabilityTheory.FinPartition.numBlocks`, `ProbabilityTheory.FinPartition.blockEquiv`,
  `ProbabilityTheory.FinPartition.blockOfIndex`, `ProbabilityTheory.FinPartition.blockIndex`,
  `ProbabilityTheory.FinPartition.subBlocks`, `ProbabilityTheory.FinPartition.subBlockCount`,
  `ProbabilityTheory.FinPartition.mergerSizes`, `ProbabilityTheory.FinPartition.liftBlocks`,
  `ProbabilityTheory.FinPartition.projBlocks`, `ProbabilityTheory.FinPartition.coarseEquiv`:
  blocks, canonical enumeration by minimum element, merger size tuples, and quotient-partition
  bijection.
* `ProbabilityTheory.FinPartition.restrictLe`, `ProbabilityTheory.FinPartition.restrictNat`,
  `ProbabilityTheory.FinPartition.extendStep`, `ProbabilityTheory.FinPartition.extendStepEquiv`:
  order-preserving restriction maps and single-element extension fiber equivalences.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set MeasureTheory TopologicalSpace
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### Finite partitions of `Fin n` -/

/-- A partition of `Fin n`, represented by its underlying equivalence relation `Setoid (Fin n)`. -/
@[ext]
structure FinPartition (n : ℕ) where
  /-- The underlying equivalence relation on `Fin n`. -/
  toSetoid : Setoid (Fin n)

/-- Canonical equivalence between `FinPartition n` and `Setoid (Fin n)`. -/
def finPartitionEquivSetoid (n : ℕ) : FinPartition n ≃ Setoid (Fin n) where
  toFun := FinPartition.toSetoid
  invFun := FinPartition.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
lemma finPartitionEquivSetoid_apply {n : ℕ} (π : FinPartition n) :
    finPartitionEquivSetoid n π = π.toSetoid := rfl

@[simp, grind =]
lemma finPartitionEquivSetoid_symm_apply {n : ℕ} (s : Setoid (Fin n)) :
    (finPartitionEquivSetoid n).symm s = ⟨s⟩ := rfl

namespace FinPartition

section BasicStructure

variable {n : ℕ}

/-- The equivalence relation `i ~_π j` determined by a finite partition `π : FinPartition n`. -/
def Rel (π : FinPartition n) (i j : Fin n) : Prop :=
  π.toSetoid.r i j

/-- Definitional unfolding of `FinPartition.Rel`. -/
lemma rel_def (π : FinPartition n) (i j : Fin n) :
    π.Rel i j ↔ π.toSetoid.r i j := Iff.rfl

/-- Extensionality for `FinPartition n` in terms of `FinPartition.Rel`. -/
theorem ext_rel {π₁ π₂ : FinPartition n} (h : ∀ i j, π₁.Rel i j ↔ π₂.Rel i j) :
    π₁ = π₂ :=
  FinPartition.ext (Setoid.ext h)

/-- Reflexivity of `FinPartition.Rel`. -/
@[refl, simp]
theorem rel_refl (π : FinPartition n) (i : Fin n) : π.Rel i i :=
  π.toSetoid.refl i

/-- Symmetry of `FinPartition.Rel`. -/
@[symm]
theorem rel_symm {π : FinPartition n} {i j : Fin n} (h : π.Rel i j) : π.Rel j i :=
  π.toSetoid.symm h

/-- Transitivity of `FinPartition.Rel`. -/
@[trans]
theorem rel_trans {π : FinPartition n} {i j k : Fin n} (h₁ : π.Rel i j) (h₂ : π.Rel j k) :
    π.Rel i k :=
  π.toSetoid.trans h₁ h₂

/-- Symmetry equivalence for `FinPartition.Rel`. -/
theorem rel_comm {π : FinPartition n} {i j : Fin n} : π.Rel i j ↔ π.Rel j i :=
  ⟨rel_symm, rel_symm⟩

/-- `FinPartition n` is finite, via the injective map into binary relations on `Fin n`. -/
instance instFinite : Finite (FinPartition n) :=
  Finite.of_injective (fun π : FinPartition n ↦ fun p : Fin n × Fin n ↦ π.Rel p.1 p.2)
    fun _ _ h ↦ ext_rel fun i j ↦ iff_of_eq (congrFun h (i, j))

/-- Canonical `Fintype` instance on `FinPartition n`. -/
noncomputable instance instFintype : Fintype (FinPartition n) :=
  Fintype.ofFinite (FinPartition n)

/-- Partial order on `FinPartition n` by coarsening: `π ≤ π'` iff every relation in `π` holds
in `π'`. -/
instance instPartialOrder : PartialOrder (FinPartition n) where
  le π₁ π₂ := ∀ i j, π₁.Rel i j → π₂.Rel i j
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ i j h := h₂₃ i j (h₁₂ i j h)
  le_antisymm _ _ h₁₂ h₂₁ := ext_rel fun i j ↦ ⟨h₁₂ i j, h₂₁ i j⟩

/-- Characterization of `π₁ ≤ π₂` in `FinPartition n`. -/
@[simp, grind =]
lemma le_iff {π₁ π₂ : FinPartition n} :
    π₁ ≤ π₂ ↔ ∀ i j, π₁.Rel i j → π₂.Rel i j := Iff.rfl

/-- `π₁ ≤ π₂` holds iff the underlying setoids satisfy `π₁.toSetoid ≤ π₂.toSetoid`. -/
lemma le_iff_toSetoid_le {π₁ π₂ : FinPartition n} :
    π₁ ≤ π₂ ↔ π₁.toSetoid ≤ π₂.toSetoid := Iff.rfl

/-- The finest partition `⊥` of `Fin n`, whose blocks are singletons. -/
instance instBot : Bot (FinPartition n) := ⟨⟨⊥⟩⟩

/-- The coarsest partition `⊤` of `Fin n`, consisting of a single block containing all of
`Fin n`. -/
instance instTop : Top (FinPartition n) := ⟨⟨⊤⟩⟩

/-- Bounded-order structure on `FinPartition n` with bottom `⊥` (equality) and top `⊤`
(universal relation). -/
instance instBoundedOrder : BoundedOrder (FinPartition n) where
  le_top _ _ _ _ := trivial
  bot_le π _ _ h := h ▸ π.rel_refl _

/-- `FinPartition n` is inhabited by the singleton partition `⊥`. -/
instance instInhabited : Inhabited (FinPartition n) := ⟨⊥⟩

@[simp, grind =]
lemma bot_toSetoid : (⊥ : FinPartition n).toSetoid = ⊥ := rfl

@[simp, grind =]
lemma top_toSetoid : (⊤ : FinPartition n).toSetoid = ⊤ := rfl

@[simp, grind =]
lemma bot_rel (i j : Fin n) : (⊥ : FinPartition n).Rel i j ↔ i = j := Iff.rfl

@[simp, grind =]
lemma top_rel (i j : Fin n) : (⊤ : FinPartition n).Rel i j ↔ True := Iff.rfl

/-- For `n ≥ 2`, `⊥ ≠ ⊤` in `FinPartition n`. -/
theorem bot_ne_top_of_two_le (hn : 2 ≤ n) : (⊥ : FinPartition n) ≠ ⊤ := by
  intro h
  have hrel : (⊥ : FinPartition n).Rel ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [h]
    exact trivial
  rw [bot_rel] at hrel
  have hval : (0 : ℕ) = 1 := congrArg Fin.val hrel
  omega

/-- Discrete `0`-`1` metric space on `FinPartition n`, inducing the discrete topology. -/
noncomputable instance instMetricSpace : MetricSpace (FinPartition n) := by
  classical
  exact
    { dist := fun π₁ π₂ ↦ if π₁ = π₂ then 0 else 1
      dist_self := fun _ ↦ ite_eq_left rfl
      dist_comm := fun π₁ π₂ ↦ by by_cases h : π₁ = π₂ <;> simp [h, eq_comm]
      dist_triangle := fun π₁ π₂ π₃ ↦ by
        by_cases h12 : π₁ = π₂
        · subst h12; simp
        · by_cases h23 : π₂ = π₃
          · subst h23; simp [h12]
          · by_cases h13 : π₁ = π₃ <;> simp [h12, h23, h13]
            split_ifs <;> norm_num
      eq_of_dist_eq_zero := fun {π₁ π₂} h ↦ by
        by_contra hne
        simp [hne] at h }

/-- Formula for the discrete `0`-`1` distance on `FinPartition n`. -/
lemma dist_eq (π₁ π₂ : FinPartition n) :
    dist π₁ π₂ = by classical exact if π₁ = π₂ then 0 else 1 := rfl

/-- The distance between distinct partitions in `FinPartition n` is `1`. -/
lemma dist_eq_one_of_ne {π₁ π₂ : FinPartition n} (h : π₁ ≠ π₂) : dist π₁ π₂ = 1 := by
  classical
  simp [dist_eq, h]

/-- `FinPartition n` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (FinPartition n) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro π
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1, zero_lt_one, fun π' hlt ↦ ?_⟩
  by_contra hne
  rw [dist_eq_one_of_ne hne] at hlt
  exact lt_irrefl _ hlt

/-- `FinPartition n` carries the discrete (all-sets) measurable space `⊤`. -/
instance instMeasurableSpace : MeasurableSpace (FinPartition n) := ⊤

/-- `FinPartition n` is a discrete measurable space. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace (FinPartition n) := ⟨fun _ ↦ trivial⟩

/-- The discrete measurable space on `FinPartition n` coincides with its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (FinPartition n) where
  measurable_eq := by
    refine le_antisymm ?_ le_top
    intro s _
    exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)

/-- `FinPartition n` is second countable (being finite and discrete). -/
instance instSecondCountableTopology : SecondCountableTopology (FinPartition n) :=
  inferInstance

/-- Singletons are measurable in `FinPartition n`. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass (FinPartition n) :=
  inferInstance

end BasicStructure

/-! ### Blocks, canonical enumeration, and merger sizes -/

section BlocksAndMergers

variable {n : ℕ}

/-- The block (equivalence class) of `i : Fin n` in `π : FinPartition n`. -/
noncomputable def block (π : FinPartition n) (i : Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun j ↦ π.Rel i j)

/-- Unfolding formula for `FinPartition.block`. -/
lemma block_def (π : FinPartition n) (i : Fin n) :
    π.block i = by classical exact Finset.univ.filter (fun j ↦ π.Rel i j) := rfl

/-- Membership characterization for `FinPartition.block`: `j ∈ π.block i ↔ π.Rel i j`. -/
@[simp, grind =]
lemma mem_block_iff (π : FinPartition n) (i j : Fin n) :
    j ∈ π.block i ↔ π.Rel i j := by
  classical
  simp [block]

/-- Every element belongs to its own block. -/
lemma self_mem_block (π : FinPartition n) (i : Fin n) : i ∈ π.block i :=
  (mem_block_iff π i i).mpr (π.rel_refl i)

/-- Every block `π.block i` is nonempty. -/
lemma block_nonempty (π : FinPartition n) (i : Fin n) : (π.block i).Nonempty :=
  ⟨i, π.self_mem_block i⟩

/-- Two elements have equal blocks in `π` iff they are related by `π`. -/
theorem block_eq_iff (π : FinPartition n) (i j : Fin n) :
    π.block i = π.block j ↔ π.Rel i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hj : j ∈ π.block i := h ▸ π.self_mem_block j
    exact (mem_block_iff π i j).mp hj
  · ext k
    simp only [mem_block_iff]
    exact ⟨fun hik ↦ π.rel_trans (π.rel_symm h) hik, fun hjk ↦ π.rel_trans h hjk⟩

/-- Any two blocks `π.block i` and `π.block j` are either equal or disjoint. -/
theorem block_eq_or_disjoint (π : FinPartition n) (i j : Fin n) :
    π.block i = π.block j ∨ Disjoint (π.block i) (π.block j) := by
  by_cases h : π.Rel i j
  · exact Or.inl ((π.block_eq_iff i j).mpr h)
  · refine Or.inr (Finset.disjoint_left.mpr fun k hik hjk ↦ h ?_)
    exact π.rel_trans ((mem_block_iff π i k).mp hik)
      (π.rel_symm ((mem_block_iff π j k).mp hjk))

/-- In the finest partition `⊥`, each block is a singleton `{i}`. -/
@[simp, grind =]
lemma bot_block (i : Fin n) : (⊥ : FinPartition n).block i = {i} := by
  ext j
  simp [eq_comm]

/-- In the coarsest partition `⊤`, every block is `Finset.univ`. -/
@[simp, grind =]
lemma top_block (i : Fin n) : (⊤ : FinPartition n).block i = Finset.univ := by
  ext j
  simp

/-- If `π ≤ π'`, then every block of `π` is contained in the corresponding block of `π'`. -/
lemma block_subset_of_le {π π' : FinPartition n} (h : π ≤ π') (i : Fin n) :
    π.block i ⊆ π'.block i := fun j hj ↦
  (mem_block_iff π' i j).mpr (h i j ((mem_block_iff π i j).mp hj))

/-- The finite set of all blocks of `π : FinPartition n`. -/
noncomputable def blocks (π : FinPartition n) : Finset (Finset (Fin n)) := by
  classical exact Finset.univ.image π.block

/-- Unfolding formula for `FinPartition.blocks`. -/
lemma blocks_def (π : FinPartition n) :
    π.blocks = by classical exact Finset.univ.image π.block := rfl

/-- Membership characterization for `FinPartition.blocks`. -/
@[simp, grind =]
lemma mem_blocks_iff (π : FinPartition n) (B : Finset (Fin n)) :
    B ∈ π.blocks ↔ ∃ i : Fin n, π.block i = B := by
  classical
  simp [blocks]

/-- Every element's block belongs to `π.blocks`. -/
lemma block_mem_blocks (π : FinPartition n) (i : Fin n) : π.block i ∈ π.blocks :=
  (mem_blocks_iff π _).mpr ⟨i, rfl⟩

/-- Every block in `π.blocks` is nonempty. -/
theorem nonempty_of_mem_blocks {π : FinPartition n} {B : Finset (Fin n)} (hB : B ∈ π.blocks) :
    B.Nonempty := by
  rcases (mem_blocks_iff π B).mp hB with ⟨i, rfl⟩
  exact π.block_nonempty i

/-- If `B ∈ π.blocks` and `i ∈ B`, then `B = π.block i`. -/
theorem eq_block_of_mem_blocks {π : FinPartition n} {B : Finset (Fin n)} (hB : B ∈ π.blocks)
    {i : Fin n} (hi : i ∈ B) : B = π.block i := by
  rcases (mem_blocks_iff π B).mp hB with ⟨j, rfl⟩
  exact (π.block_eq_iff j i).mpr ((mem_block_iff π j i).mp hi)

/-- Distinct blocks in `π.blocks` are pairwise disjoint. -/
theorem pairwiseDisjoint_blocks (π : FinPartition n) :
    (π.blocks : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rcases (mem_blocks_iff π B₁).mp hB₁ with ⟨i, rfl⟩
  rcases (mem_blocks_iff π B₂).mp hB₂ with ⟨j, rfl⟩
  exact (π.block_eq_or_disjoint i j).resolve_left hne

/-- The disjoint union of all blocks of `π` equals `Finset.univ`. -/
theorem biUnion_blocks (π : FinPartition n) :
    π.blocks.biUnion id = Finset.univ := by
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨π.block i, π.block_mem_blocks i, π.self_mem_block i⟩

/-- The sum of cardinalities of all blocks of `π` equals `n`. -/
theorem sum_card_blocks (π : FinPartition n) :
    ∑ B ∈ π.blocks, B.card = n := by
  classical
  have h := Finset.card_biUnion (s := π.blocks) (t := id) fun B₁ hB₁ B₂ hB₂ hne ↦
    π.pairwiseDisjoint_blocks hB₁ hB₂ hne
  simpa [π.biUnion_blocks] using h.symm

/-- The number of blocks of `π : FinPartition n`. -/
noncomputable def numBlocks (π : FinPartition n) : ℕ :=
  π.blocks.card

/-- Unfolding formula for `FinPartition.numBlocks`. -/
lemma numBlocks_def (π : FinPartition n) : π.numBlocks = π.blocks.card := rfl

/-- When `1 ≤ n`, every partition `π : FinPartition n` has at least one block. -/
theorem one_le_numBlocks (π : FinPartition n) (hn : 1 ≤ n) : 1 ≤ π.numBlocks := by
  have hne : π.blocks.Nonempty := ⟨π.block ⟨0, by omega⟩, π.block_mem_blocks _⟩
  exact Finset.one_le_card.mpr hne

/-- Every partition `π : FinPartition n` has at most `n` blocks. -/
theorem numBlocks_le (π : FinPartition n) : π.numBlocks ≤ n := by
  classical
  rw [numBlocks_def, blocks_def]
  exact Finset.card_image_le.trans (by simp)

/-- The finest partition `⊥` of `Fin n` has `n` blocks. -/
@[simp, grind =]
theorem bot_numBlocks : (⊥ : FinPartition n).numBlocks = n := by
  classical
  rw [numBlocks_def, blocks_def, Finset.card_image_of_injective]
  · simp
  · intro i j h
    simpa [bot_block] using h

/-- For `1 ≤ n`, the coarsest partition `⊤` of `Fin n` has `1` block. -/
theorem top_numBlocks (hn : 1 ≤ n) : (⊤ : FinPartition n).numBlocks = 1 := by
  classical
  have hblocks : (⊤ : FinPartition n).blocks = {Finset.univ} := by
    ext B
    simp only [mem_blocks_iff, top_block, Finset.mem_singleton, eq_comm]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, by omega⟩, h⟩⟩
  rw [numBlocks_def, hblocks, Finset.card_singleton]

/-- The finest partition `⊥` is the unique partition of `Fin n` with `n` blocks. -/
theorem eq_bot_of_numBlocks_eq (π : FinPartition n) (h : π.numBlocks = n) : π = ⊥ := by
  apply ext_rel
  intro i j
  rw [bot_rel]
  refine ⟨fun hij ↦ ?_, fun heq ↦ heq ▸ π.rel_refl i⟩
  by_contra hne
  have hcard : 2 ≤ (π.block i).card :=
    Finset.one_lt_card.mpr ⟨i, π.self_mem_block i, j, (mem_block_iff π i j).mpr hij, hne⟩
  have hsum : ∑ B ∈ π.blocks, B.card = n := π.sum_card_blocks
  classical
  have hsplit : ∑ B ∈ π.blocks, B.card =
      (π.block i).card + ∑ B ∈ π.blocks.erase (π.block i), B.card :=
    (Finset.add_sum_erase π.blocks Finset.card (π.block_mem_blocks i)).symm
  have hrest : (π.blocks.erase (π.block i)).card ≤
      ∑ B ∈ π.blocks.erase (π.block i), B.card := by
    calc (π.blocks.erase (π.block i)).card
        = ∑ _B ∈ π.blocks.erase (π.block i), 1 := by simp
      _ ≤ ∑ B ∈ π.blocks.erase (π.block i), B.card :=
          Finset.sum_le_sum fun B hB ↦
            Finset.one_le_card.mpr (π.nonempty_of_mem_blocks (Finset.mem_of_mem_erase hB))
  have herase : (π.blocks.erase (π.block i)).card + 1 = π.numBlocks := by
    rw [numBlocks_def, Finset.card_erase_add_one (π.block_mem_blocks i)]
  omega

/-- The set of blocks of `π` contained in a block `B'` of a coarser partition `π'`. -/
noncomputable def subBlocks (π : FinPartition n) (B' : Finset (Fin n)) :
    Finset (Finset (Fin n)) := by
  classical exact π.blocks.filter (fun B ↦ B ⊆ B')

/-- Unfolding formula for `FinPartition.subBlocks`. -/
lemma subBlocks_def (π : FinPartition n) (B' : Finset (Fin n)) :
    π.subBlocks B' = by classical exact π.blocks.filter (fun B ↦ B ⊆ B') := rfl

/-- Membership characterization for `FinPartition.subBlocks`. -/
@[simp, grind =]
lemma mem_subBlocks_iff (π : FinPartition n) (B' B : Finset (Fin n)) :
    B ∈ π.subBlocks B' ↔ B ∈ π.blocks ∧ B ⊆ B' := by
  classical
  simp [subBlocks]

/-- Number of blocks of `π` contained in `B'`. -/
noncomputable def subBlockCount (π : FinPartition n) (B' : Finset (Fin n)) : ℕ :=
  (π.subBlocks B').card

/-- Unfolding formula for `FinPartition.subBlockCount`. -/
lemma subBlockCount_def (π : FinPartition n) (B' : Finset (Fin n)) :
    π.subBlockCount B' = (π.subBlocks B').card := rfl

/-- When `π ≤ π'`, every block `B ∈ π.blocks` is contained in a unique block of `π'`, namely
`π'.block i` for any `i ∈ B`. -/
theorem exists_unique_block_superset_of_le {π π' : FinPartition n} (h : π ≤ π')
    {B : Finset (Fin n)} (hB : B ∈ π.blocks) :
    ∃! B' ∈ π'.blocks, B ⊆ B' := by
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_blocks hB
  refine ⟨π'.block i, ⟨π'.block_mem_blocks i, ?_⟩, fun B' ⟨hB', hsub⟩ ↦ ?_⟩
  · rw [π.eq_block_of_mem_blocks hB hi]
    exact block_subset_of_le h i
  · exact π'.eq_block_of_mem_blocks hB' (hsub hi)

/-- When `π ≤ π'`, each block `B' ∈ π'.blocks` contains at least one block of `π`. -/
theorem one_le_subBlockCount_of_le {π π' : FinPartition n} (h : π ≤ π')
    {B' : Finset (Fin n)} (hB' : B' ∈ π'.blocks) :
    1 ≤ π.subBlockCount B' := by
  obtain ⟨i, hi⟩ := π'.nonempty_of_mem_blocks hB'
  refine Finset.one_le_card.mpr
    ⟨π.block i, (mem_subBlocks_iff π B' _).mpr ⟨π.block_mem_blocks i, ?_⟩⟩
  rw [π'.eq_block_of_mem_blocks hB' hi]
  exact block_subset_of_le h i

/-- When `π ≤ π'`, the families `π.subBlocks B'` (`B' ∈ π'.blocks`) partition `π.blocks`. -/
theorem biUnion_subBlocks_of_le {π π' : FinPartition n} (h : π ≤ π') :
    π'.blocks.biUnion (π.subBlocks) = π.blocks := by
  ext B
  simp only [Finset.mem_biUnion, mem_subBlocks_iff]
  refine ⟨fun ⟨_, _, hB, _⟩ ↦ hB, fun hB ↦ ?_⟩
  obtain ⟨B', ⟨hB', hsub⟩, _⟩ := exists_unique_block_superset_of_le h hB
  exact ⟨B', hB', hB, hsub⟩

/-- When `π ≤ π'`, the sub-block families `π.subBlocks B'` are pairwise disjoint over
`B' ∈ π'.blocks`. -/
theorem pairwiseDisjoint_subBlocks_of_le {π π' : FinPartition n} (_h : π ≤ π') :
    (π'.blocks : Set (Finset (Fin n))).PairwiseDisjoint (π.subBlocks) := by
  intro B₁ hB₁ B₂ hB₂ hne
  refine Finset.disjoint_left.mpr fun B h₁ h₂ ↦ ?_
  have hB : B ∈ π.blocks := ((mem_subBlocks_iff π B₁ B).mp h₁).1
  obtain ⟨i, hi⟩ := π.nonempty_of_mem_blocks hB
  have h1 : i ∈ B₁ := ((mem_subBlocks_iff π B₁ B).mp h₁).2 hi
  have h2 : i ∈ B₂ := ((mem_subBlocks_iff π B₂ B).mp h₂).2 hi
  exact Finset.disjoint_left.mp (π'.pairwiseDisjoint_blocks hB₁ hB₂ hne) h1 h2

/-- When `π ≤ π'`, the sum of `subBlockCount π B'` over `B' ∈ π'.blocks` equals `π.numBlocks`. -/
theorem sum_subBlockCount_of_le {π π' : FinPartition n} (h : π ≤ π') :
    ∑ B' ∈ π'.blocks, π.subBlockCount B' = π.numBlocks := by
  classical
  have hcard := Finset.card_biUnion (s := π'.blocks) (t := π.subBlocks)
    fun B₁ hB₁ B₂ hB₂ hne ↦ pairwiseDisjoint_subBlocks_of_le h hB₁ hB₂ hne
  rw [biUnion_subBlocks_of_le h] at hcard
  simpa [numBlocks_def, subBlockCount_def] using hcard.symm

/-- Coarsening a partition cannot increase its number of blocks. -/
theorem numBlocks_anti {π π' : FinPartition n} (h : π ≤ π') :
    π'.numBlocks ≤ π.numBlocks := by
  rw [← sum_subBlockCount_of_le h, numBlocks_def]
  calc π'.blocks.card = ∑ _B' ∈ π'.blocks, 1 := by simp
    _ ≤ ∑ B' ∈ π'.blocks, π.subBlockCount B' :=
        Finset.sum_le_sum fun B' hB' ↦ one_le_subBlockCount_of_le h hB'

/-- If `π ≤ π'` and `π'.numBlocks = π.numBlocks`, then `π = π'`. -/
theorem eq_of_le_of_numBlocks_eq {π π' : FinPartition n} (h : π ≤ π')
    (hcard : π'.numBlocks = π.numBlocks) : π = π' := by
  have hall : ∀ B' ∈ π'.blocks, π.subBlockCount B' = 1 := by
    have hsum : ∑ B' ∈ π'.blocks, (1 : ℕ) = ∑ B' ∈ π'.blocks, π.subBlockCount B' := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, ← numBlocks_def, hcard, sum_subBlockCount_of_le h]
    intro B' hB'
    have hle := Finset.sum_eq_sum_iff_of_le
      (fun B'' hB'' ↦ one_le_subBlockCount_of_le h hB'')
    exact (hle.mp hsum B' hB').symm
  apply ext_rel
  intro i j
  refine ⟨h i j, fun hij ↦ ?_⟩
  have hB' : π'.block i ∈ π'.blocks := π'.block_mem_blocks i
  have hsubi : π.block i ∈ π.subBlocks (π'.block i) :=
    (mem_subBlocks_iff π _ _).mpr ⟨π.block_mem_blocks i, block_subset_of_le h i⟩
  have hsubj : π.block j ∈ π.subBlocks (π'.block i) := by
    refine (mem_subBlocks_iff π _ _).mpr ⟨π.block_mem_blocks j, ?_⟩
    rw [(π'.block_eq_iff i j).mpr hij]
    exact block_subset_of_le h j
  have hsingleton : (π.subBlocks (π'.block i)).card = 1 := hall (π'.block i) hB'
  obtain ⟨B₀, hB₀⟩ := Finset.card_eq_one.mp hsingleton
  have hi_eq : π.block i = B₀ := Finset.mem_singleton.mp (hB₀ ▸ hsubi)
  have hj_eq : π.block j = B₀ := Finset.mem_singleton.mp (hB₀ ▸ hsubj)
  exact (π.block_eq_iff i j).mp (hi_eq.trans hj_eq.symm)

/-- The set of block leaders (minimum elements of blocks) of `π : FinPartition n`. -/
noncomputable def blockLeaders (π : FinPartition n) : Finset (Fin n) := by
  classical exact Finset.univ.filter (fun i ↦ ∀ j : Fin n, π.Rel i j → i ≤ j)

/-- Unfolding formula for `FinPartition.blockLeaders`. -/
lemma blockLeaders_def (π : FinPartition n) :
    π.blockLeaders =
      by classical exact Finset.univ.filter (fun i ↦ ∀ j : Fin n, π.Rel i j → i ≤ j) :=
  rfl

/-- Membership characterization for `FinPartition.blockLeaders`. -/
@[simp, grind =]
lemma mem_blockLeaders_iff (π : FinPartition n) (i : Fin n) :
    i ∈ π.blockLeaders ↔ ∀ j : Fin n, π.Rel i j → i ≤ j := by
  classical
  simp [blockLeaders]

/-- The minimum element `blockMin π B` of a block `B ∈ π.blocks`. -/
noncomputable def blockMin (π : FinPartition n) (B : π.blocks) : Fin n :=
  B.1.min' (π.nonempty_of_mem_blocks B.2)

/-- `blockMin π B` belongs to `B`. -/
lemma blockMin_mem (π : FinPartition n) (B : π.blocks) : π.blockMin B ∈ B.1 :=
  Finset.min'_mem B.1 (π.nonempty_of_mem_blocks B.2)

/-- `blockMin π B` is a block leader of `π`. -/
lemma blockMin_mem_blockLeaders (π : FinPartition n) (B : π.blocks) :
    π.blockMin B ∈ π.blockLeaders := by
  rw [mem_blockLeaders_iff]
  intro j hj
  have hB : B.1 = π.block (π.blockMin B) := π.eq_block_of_mem_blocks B.2 (π.blockMin_mem B)
  have hjB : j ∈ B.1 := hB ▸ (mem_block_iff π _ j).mpr hj
  exact Finset.min'_le B.1 j hjB

/-- The map `blockMin π` is injective on `π.blocks`. -/
theorem blockMin_injective (π : FinPartition n) : Function.Injective π.blockMin := by
  intro B₁ B₂ h
  apply Subtype.ext
  have h1 : B₁.1 = π.block (π.blockMin B₁) := π.eq_block_of_mem_blocks B₁.2 (π.blockMin_mem B₁)
  have h2 : B₂.1 = π.block (π.blockMin B₂) := π.eq_block_of_mem_blocks B₂.2 (π.blockMin_mem B₂)
  rw [h1, h2, h]

/-- `π.blocks` and `π.blockLeaders` are in canonical bijection via `blockMin` and `block`. -/
noncomputable def blocksEquivLeaders (π : FinPartition n) : π.blocks ≃ π.blockLeaders where
  toFun B := ⟨π.blockMin B, π.blockMin_mem_blockLeaders B⟩
  invFun i := ⟨π.block i.1, π.block_mem_blocks i.1⟩
  left_inv B := by
    apply Subtype.ext
    exact (π.eq_block_of_mem_blocks B.2 (π.blockMin_mem B)).symm
  right_inv i := by
    apply Subtype.ext
    have hmin_mem : π.blockMin ⟨π.block i.1, π.block_mem_blocks i.1⟩ ∈ π.block i.1 :=
      π.blockMin_mem ⟨π.block i.1, π.block_mem_blocks i.1⟩
    have hle1 : π.blockMin ⟨π.block i.1, π.block_mem_blocks i.1⟩ ≤ i.1 :=
      Finset.min'_le (π.block i.1) i.1 (π.self_mem_block i.1)
    have hle2 : i.1 ≤ π.blockMin ⟨π.block i.1, π.block_mem_blocks i.1⟩ :=
      (mem_blockLeaders_iff π i.1).mp i.2 _ ((mem_block_iff π i.1 _).mp hmin_mem)
    exact le_antisymm hle1 hle2

/-- The number of block leaders equals `π.numBlocks`. -/
theorem card_blockLeaders (π : FinPartition n) : π.blockLeaders.card = π.numBlocks := by
  have h := Fintype.card_congr π.blocksEquivLeaders
  rw [Fintype.card_coe, Fintype.card_coe] at h
  exact h.symm

/-- Canonical enumeration `Fin π.numBlocks ≃ π.blocks`, ordering blocks by their least element. -/
noncomputable def blockEquiv (π : FinPartition n) : Fin π.numBlocks ≃ π.blocks :=
  (π.blockLeaders.orderIsoOfFin π.card_blockLeaders).toEquiv.trans π.blocksEquivLeaders.symm

/-- The `r`-th block of `π` in increasing order of least elements. -/
noncomputable def blockOfIndex (π : FinPartition n) (r : Fin π.numBlocks) : Finset (Fin n) :=
  (π.blockEquiv r).1

/-- Unfolding formula for `FinPartition.blockOfIndex`. -/
lemma blockOfIndex_def (π : FinPartition n) (r : Fin π.numBlocks) :
    π.blockOfIndex r = (π.blockEquiv r).1 := rfl

/-- Every indexed block `π.blockOfIndex r` lies in `π.blocks`. -/
lemma blockOfIndex_mem_blocks (π : FinPartition n) (r : Fin π.numBlocks) :
    π.blockOfIndex r ∈ π.blocks := (π.blockEquiv r).2

/-- The canonical block enumeration `r ↦ blockMin π (blockEquiv π r)` is strictly increasing. -/
theorem strictMono_blockMin_blockEquiv (π : FinPartition n) :
    StrictMono (fun r : Fin π.numBlocks ↦ π.blockMin (π.blockEquiv r)) := by
  intro r₁ r₂ hr
  dsimp only
  have h1 : π.blockMin (π.blockEquiv r₁) =
      (π.blockLeaders.orderIsoOfFin π.card_blockLeaders r₁).1 := by
    have := congrArg Subtype.val
      (π.blocksEquivLeaders.apply_symm_apply
        (π.blockLeaders.orderIsoOfFin π.card_blockLeaders r₁))
    simpa [blockEquiv, blocksEquivLeaders] using this
  have h2 : π.blockMin (π.blockEquiv r₂) =
      (π.blockLeaders.orderIsoOfFin π.card_blockLeaders r₂).1 := by
    have := congrArg Subtype.val
      (π.blocksEquivLeaders.apply_symm_apply
        (π.blockLeaders.orderIsoOfFin π.card_blockLeaders r₂))
    simpa [blockEquiv, blocksEquivLeaders] using this
  rw [h1, h2]
  exact (π.blockLeaders.orderIsoOfFin π.card_blockLeaders).strictMono hr

/-- The tuple of merger sizes `(k_0, ..., k_{b'-1})` for `π, π' : FinPartition n`, where `k_r`
counts the blocks of `π` contained in the `r`-th block of `π'`. -/
noncomputable def mergerSizes (π π' : FinPartition n) : Fin π'.numBlocks → ℕ :=
  fun r ↦ π.subBlockCount (π'.blockOfIndex r)

/-- Unfolding formula for `FinPartition.mergerSizes`. -/
lemma mergerSizes_def (π π' : FinPartition n) :
    mergerSizes π π' = fun r ↦ π.subBlockCount (π'.blockOfIndex r) := rfl

/-- Evaluation lemma for `FinPartition.mergerSizes`. -/
@[simp, grind =]
lemma mergerSizes_apply (π π' : FinPartition n) (r : Fin π'.numBlocks) :
    mergerSizes π π' r = π.subBlockCount (π'.blockOfIndex r) := rfl

/-- If `π ≤ π'`, every merger size is at least `1`. -/
theorem one_le_mergerSizes {π π' : FinPartition n} (h : π ≤ π') (r : Fin π'.numBlocks) :
    1 ≤ mergerSizes π π' r :=
  one_le_subBlockCount_of_le h (π'.blockOfIndex_mem_blocks r)

/-- If `π ≤ π'`, the merger sizes sum to `π.numBlocks`. -/
theorem sum_mergerSizes {π π' : FinPartition n} (h : π ≤ π') :
    ∑ r : Fin π'.numBlocks, mergerSizes π π' r = π.numBlocks := by
  have hbij : ∑ r : Fin π'.numBlocks, π.subBlockCount (π'.blockOfIndex r) =
      ∑ B' : π'.blocks, π.subBlockCount B'.1 :=
    Fintype.sum_equiv π'.blockEquiv _ _ fun _ ↦ rfl
  rw [show (∑ r : Fin π'.numBlocks, mergerSizes π π' r) =
      ∑ r : Fin π'.numBlocks, π.subBlockCount (π'.blockOfIndex r) from rfl,
    hbij, Finset.sum_coe_sort π'.blocks (fun B' ↦ π.subBlockCount B')]
  exact sum_subBlockCount_of_le h

/-- Self-merger sizes are all equal to `1`. -/
@[simp, grind =]
theorem mergerSizes_self (π : FinPartition n) :
    mergerSizes π π = fun _ ↦ 1 := by
  ext r
  rw [mergerSizes_apply, subBlockCount_def]
  have hsub : π.subBlocks (π.blockOfIndex r) = {π.blockOfIndex r} := by
    ext B
    simp only [mem_subBlocks_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hB, hle⟩ ↦ ?_, ?_⟩
    · obtain ⟨i, hi⟩ := π.nonempty_of_mem_blocks hB
      rw [π.eq_block_of_mem_blocks hB hi,
        π.eq_block_of_mem_blocks (π.blockOfIndex_mem_blocks r) (hle hi)]
    · rintro rfl
      exact ⟨π.blockOfIndex_mem_blocks r, Subset.rfl⟩
  rw [hsub, Finset.card_singleton]

/-- Merging `⊥` into `⊤` on `Fin n` (`1 ≤ n`) yields a single merger of size `n`. -/
theorem mergerSizes_bot_top_apply (hn : 1 ≤ n) (r : Fin (⊤ : FinPartition n).numBlocks) :
    mergerSizes (⊥ : FinPartition n) ⊤ r = n := by
  have hsum := sum_mergerSizes (bot_le : (⊥ : FinPartition n) ≤ ⊤)
  have hcard : (⊤ : FinPartition n).numBlocks = 1 := top_numBlocks hn
  have huniq : ∀ s : Fin (⊤ : FinPartition n).numBlocks, s = r := fun s ↦ by
    ext; have := s.2; have := r.2; omega
  rw [Fintype.sum_eq_single r (fun s hs ↦ (hs (huniq s)).elim), bot_numBlocks] at hsum
  exact hsum

/-- For `n ≥ 1`, under the cast `top_numBlocks hn`, `mergerSizes ⊥ ⊤` is the 1-tuple `![n]`. -/
theorem mergerSizes_bot_top_cast (hn : 1 ≤ n) :
    (fun i : Fin 1 ↦
      mergerSizes (⊥ : FinPartition n) ⊤ (i.cast (top_numBlocks hn).symm)) = ![n] := by
  ext i
  fin_cases i
  simpa using mergerSizes_bot_top_apply hn _

/-- The canonical block index `blockIndex π i : Fin π.numBlocks` of `i : Fin n`, such that
`π.block i = π.blockOfIndex (π.blockIndex i)`. -/
noncomputable def blockIndex (π : FinPartition n) (i : Fin n) : Fin π.numBlocks :=
  π.blockEquiv.symm ⟨π.block i, π.block_mem_blocks i⟩

/-- Unfolding formula for `FinPartition.blockIndex`. -/
lemma blockIndex_def (π : FinPartition n) (i : Fin n) :
    π.blockIndex i = π.blockEquiv.symm ⟨π.block i, π.block_mem_blocks i⟩ := rfl

/-- The block indexed by `π.blockIndex i` is `π.block i`. -/
@[simp, grind =]
theorem blockOfIndex_blockIndex (π : FinPartition n) (i : Fin n) :
    π.blockOfIndex (π.blockIndex i) = π.block i := by
  rw [blockOfIndex_def, blockIndex_def, Equiv.apply_symm_apply]

/-- Every element belongs to `π.blockOfIndex (π.blockIndex i)`. -/
lemma mem_blockOfIndex_blockIndex (π : FinPartition n) (i : Fin n) :
    i ∈ π.blockOfIndex (π.blockIndex i) := by
  rw [blockOfIndex_blockIndex]
  exact π.self_mem_block i

/-- Two elements have the same `blockIndex` in `π` iff they are related by `π`. -/
@[simp, grind =]
theorem blockIndex_eq_iff (π : FinPartition n) (i j : Fin n) :
    π.blockIndex i = π.blockIndex j ↔ π.Rel i j := by
  rw [blockIndex_def, blockIndex_def, Equiv.apply_eq_iff_eq, Subtype.ext_iff, block_eq_iff]

/-- Every block index `r : Fin π.numBlocks` is attained by `π.blockMin (π.blockEquiv r)`. -/
@[simp, grind =]
theorem blockIndex_blockMin_blockEquiv (π : FinPartition n) (r : Fin π.numBlocks) :
    π.blockIndex (π.blockMin (π.blockEquiv r)) = r := by
  apply π.blockEquiv.injective
  apply Subtype.ext
  change π.blockOfIndex (π.blockIndex (π.blockMin (π.blockEquiv r))) = (π.blockEquiv r).1
  rw [blockOfIndex_blockIndex]
  exact (π.eq_block_of_mem_blocks (π.blockEquiv r).2 (π.blockMin_mem (π.blockEquiv r))).symm

/-- `blockIndex π` is surjective onto `Fin π.numBlocks`. -/
theorem blockIndex_surjective (π : FinPartition n) : Function.Surjective π.blockIndex :=
  fun r ↦ ⟨π.blockMin (π.blockEquiv r), π.blockIndex_blockMin_blockEquiv r⟩

/-- `blockIndex` is strictly order-preserving on block leaders: if `i` is a block leader and
`j` has strictly smaller `blockIndex`, then `j` cannot precede `i`... more precisely, for any
`r₁ < r₂`, the leader of `r₁` is strictly less than every element of block `r₂`. -/
theorem blockMin_lt_of_blockIndex_lt (π : FinPartition n) {r₁ r₂ : Fin π.numBlocks}
    (hr : r₁ < r₂) {j : Fin n} (hj : j ∈ π.blockOfIndex r₂) :
    π.blockMin (π.blockEquiv r₁) < j := by
  have hlt := π.strictMono_blockMin_blockEquiv hr
  have hle : π.blockMin (π.blockEquiv r₂) ≤ j :=
    Finset.min'_le (π.blockEquiv r₂).1 j hj
  exact lt_of_lt_of_le hlt hle

/-- Lifting a partition `σ : FinPartition π.numBlocks` of the block indices of `π` to a coarser
partition of `Fin n`. -/
noncomputable def liftBlocks (π : FinPartition n) (σ : FinPartition π.numBlocks) :
    FinPartition n where
  toSetoid := σ.toSetoid.comap π.blockIndex

/-- Relation characterization for `FinPartition.liftBlocks`. -/
@[simp, grind =]
lemma liftBlocks_rel (π : FinPartition n) (σ : FinPartition π.numBlocks) (i j : Fin n) :
    (π.liftBlocks σ).Rel i j ↔ σ.Rel (π.blockIndex i) (π.blockIndex j) := Iff.rfl

/-- `π ≤ π.liftBlocks σ` for every `σ : FinPartition π.numBlocks`. -/
theorem le_liftBlocks (π : FinPartition n) (σ : FinPartition π.numBlocks) :
    π ≤ π.liftBlocks σ := by
  intro i j hij
  rw [liftBlocks_rel, (π.blockIndex_eq_iff i j).mpr hij]

/-- Projecting a partition `π'` down to a partition of `Fin π.numBlocks` via the block leaders
of `π`. -/
noncomputable def projBlocks (π π' : FinPartition n) : FinPartition π.numBlocks where
  toSetoid :=
    { r := fun r₁ r₂ ↦ π'.Rel (π.blockMin (π.blockEquiv r₁)) (π.blockMin (π.blockEquiv r₂))
      iseqv :=
        { refl := fun _ ↦ π'.rel_refl _
          symm := fun hij ↦ π'.rel_symm hij
          trans := fun h₁ h₂ ↦ π'.rel_trans h₁ h₂ } }

/-- Relation characterization for `FinPartition.projBlocks`: two block indices `r₁, r₂` are
related iff their block minimums are related in `π'`. -/
@[simp, grind =]
lemma projBlocks_rel (π π' : FinPartition n) (r₁ r₂ : Fin π.numBlocks) :
    (π.projBlocks π').Rel r₁ r₂ ↔
      π'.Rel (π.blockMin (π.blockEquiv r₁)) (π.blockMin (π.blockEquiv r₂)) := Iff.rfl

/-- Equivalence between `{π' : FinPartition n // π ≤ π'}` and `FinPartition π.numBlocks`. -/
noncomputable def coarseEquiv (π : FinPartition n) :
    {π' : FinPartition n // π ≤ π'} ≃ FinPartition π.numBlocks where
  toFun π' := π.projBlocks π'.1
  invFun σ := ⟨π.liftBlocks σ, π.le_liftBlocks σ⟩
  left_inv := fun ⟨π', h⟩ ↦ by
    apply Subtype.ext
    apply ext_rel
    intro i j
    simp only [liftBlocks_rel, projBlocks_rel]
    have hi : π.Rel i (π.blockMin (π.blockEquiv (π.blockIndex i))) := by
      rw [← block_eq_iff, ← blockOfIndex_blockIndex]
      exact π.eq_block_of_mem_blocks (π.blockEquiv _).2 (π.blockMin_mem _)
    have hj : π.Rel j (π.blockMin (π.blockEquiv (π.blockIndex j))) := by
      rw [← block_eq_iff, ← blockOfIndex_blockIndex]
      exact π.eq_block_of_mem_blocks (π.blockEquiv _).2 (π.blockMin_mem _)
    exact ⟨fun hij ↦ π'.rel_trans (h _ _ hi) (π'.rel_trans hij (π'.rel_symm (h _ _ hj))),
      fun hij ↦ π'.rel_trans (π'.rel_symm (h _ _ hi)) (π'.rel_trans hij (h _ _ hj))⟩
  right_inv σ := by
    apply ext_rel
    intro r₁ r₂
    simp only [projBlocks_rel, liftBlocks_rel, blockIndex_blockMin_blockEquiv]

@[simp, grind =]
lemma coarseEquiv_symm_val (π : FinPartition n) (σ : FinPartition π.numBlocks) :
    (π.coarseEquiv.symm σ).1 = π.liftBlocks σ := rfl

/-- Under `liftBlocks`, the blocks of `π.liftBlocks σ` correspond order-isomorphically to the
blocks of `σ`, so `(π.liftBlocks σ).numBlocks = σ.numBlocks`. -/
theorem numBlocks_liftBlocks (π : FinPartition n) (σ : FinPartition π.numBlocks) :
    (π.liftBlocks σ).numBlocks = σ.numBlocks := by
  classical
  -- Map each block leader of σ to the corresponding block leader of π
  let f : σ.blockLeaders → (π.liftBlocks σ).blockLeaders := fun r ↦
    ⟨π.blockMin (π.blockEquiv r.1), by
      rw [mem_blockLeaders_iff]
      intro j hj
      rw [liftBlocks_rel, blockIndex_blockMin_blockEquiv] at hj
      have hr_le : r.1 ≤ π.blockIndex j := (mem_blockLeaders_iff σ r.1).mp r.2 _ hj
      rcases eq_or_lt_of_le hr_le with heq | hlt
      · rw [heq]
        exact Finset.min'_le _ j (π.mem_blockOfIndex_blockIndex j)
      · exact (π.blockMin_lt_of_blockIndex_lt hlt (π.mem_blockOfIndex_blockIndex j)).le⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun r₁ r₂ heq ↦ ?_, fun i ↦ ?_⟩
    · apply Subtype.ext
      apply π.blockEquiv.injective
      exact π.blockMin_injective (congrArg Subtype.val heq)
    · refine ⟨⟨π.blockIndex i.1, ?_⟩, ?_⟩
      · rw [mem_blockLeaders_iff]
        intro s hs
        by_contra! hlt
        have hrel : (π.liftBlocks σ).Rel i.1 (π.blockMin (π.blockEquiv s)) := by
          rw [liftBlocks_rel, blockIndex_blockMin_blockEquiv]
          exact hs
        have hle : i.1 ≤ π.blockMin (π.blockEquiv s) :=
          (mem_blockLeaders_iff (π.liftBlocks σ) i.1).mp i.2 _ hrel
        have hgt : π.blockMin (π.blockEquiv s) < i.1 :=
          π.blockMin_lt_of_blockIndex_lt hlt (π.mem_blockOfIndex_blockIndex i.1)
        exact not_lt_of_ge hle hgt
      · apply Subtype.ext
        dsimp only [f]
        have hmem := π.mem_blockOfIndex_blockIndex i.1
        have h1 : π.blockMin (π.blockEquiv (π.blockIndex i.1)) ≤ i.1 :=
          Finset.min'_le _ i.1 hmem
        have hrel : (π.liftBlocks σ).Rel i.1 (π.blockMin (π.blockEquiv (π.blockIndex i.1))) := by
          rw [liftBlocks_rel, blockIndex_blockMin_blockEquiv]
        have h2 : i.1 ≤ π.blockMin (π.blockEquiv (π.blockIndex i.1)) :=
          (mem_blockLeaders_iff (π.liftBlocks σ) i.1).mp i.2 _ hrel
        exact le_antisymm h1 h2
  rw [← card_blockLeaders, ← card_blockLeaders]
  have hcard := (Fintype.card_of_bijective hbij).symm
  rwa [Fintype.card_coe, Fintype.card_coe] at hcard

/-- Every block `B` of `⊥` is a singleton `{s}`. -/
lemma subBlockCount_bot_eq_card {b : ℕ} (S : Finset (Fin b)) :
    (⊥ : FinPartition b).subBlockCount S = S.card := by
  classical
  rw [subBlockCount_def]
  have hbij : S.image (fun s : Fin b ↦ ({s} : Finset (Fin b))) =
      (⊥ : FinPartition b).subBlocks S := by
    ext B
    simp only [Finset.mem_image, mem_subBlocks_iff, mem_blocks_iff, bot_block]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, rfl⟩, Finset.singleton_subset_iff.mpr hs⟩
    · rintro ⟨⟨s, rfl⟩, hs⟩
      exact ⟨s, Finset.singleton_subset_iff.mp hs, rfl⟩
  rw [← hbij, Finset.card_image_of_injective]
  intro s₁ s₂ h
  exact Finset.singleton_inj.mp h

/-- `mergerSizes π (π.liftBlocks σ)` coincides with `mergerSizes ⊥ σ` along
`numBlocks_liftBlocks`. -/
theorem mergerSizes_liftBlocks (π : FinPartition n) (σ : FinPartition π.numBlocks)
    (r : Fin σ.numBlocks) :
    mergerSizes π (π.liftBlocks σ) (r.cast (π.numBlocks_liftBlocks σ).symm) =
      mergerSizes (⊥ : FinPartition π.numBlocks) σ r := by
  classical
  let Lσ := σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders
  let Lπ := (π.liftBlocks σ).blockLeaders.orderEmbOfFin (π.liftBlocks σ).card_blockLeaders
  have hcard : (π.liftBlocks σ).blockLeaders.card = σ.numBlocks := by
    rw [card_blockLeaders, numBlocks_liftBlocks]
  have hmem : ∀ s : Fin σ.numBlocks,
      π.blockMin (π.blockEquiv (Lσ s)) ∈ (π.liftBlocks σ).blockLeaders := by
    intro s
    rw [mem_blockLeaders_iff]
    intro j hj
    rw [liftBlocks_rel, blockIndex_blockMin_blockEquiv] at hj
    have hs_le : Lσ s ≤ π.blockIndex j :=
      (mem_blockLeaders_iff σ (Lσ s)).mp (σ.blockLeaders.orderEmbOfFin_mem σ.card_blockLeaders s) _
        hj
    rcases eq_or_lt_of_le hs_le with heq | hlt
    · rw [heq]; exact Finset.min'_le _ j (π.mem_blockOfIndex_blockIndex j)
    · exact (π.blockMin_lt_of_blockIndex_lt hlt (π.mem_blockOfIndex_blockIndex j)).le
  have hmono : StrictMono (fun s : Fin σ.numBlocks ↦ π.blockMin (π.blockEquiv (Lσ s))) :=
    π.strictMono_blockMin_blockEquiv.comp Lσ.strictMono
  have hunique := Finset.orderEmbOfFin_unique hcard hmem hmono
  have hL_eq : Lπ (r.cast (π.numBlocks_liftBlocks σ).symm) =
      π.blockMin (π.blockEquiv (Lσ r)) := by
    have h1 := congrFun hunique r
    have h2 : Lπ (r.cast (π.numBlocks_liftBlocks σ).symm) =
        (π.liftBlocks σ).blockLeaders.orderEmbOfFin hcard r := by
      exact congrFun (Finset.orderEmbOfFin_unique hcard
        (fun s ↦ (π.liftBlocks σ).blockLeaders.orderEmbOfFin_mem
          (π.liftBlocks σ).card_blockLeaders (s.cast (π.numBlocks_liftBlocks σ).symm))
        (Lπ.strictMono.comp (Fin.castOrderIso (π.numBlocks_liftBlocks σ).symm).strictMono)) r
    exact h2.trans h1.symm
  have hBσ : σ.blockOfIndex r = σ.block (Lσ r) := rfl
  have hBπ : (π.liftBlocks σ).blockOfIndex (r.cast (π.numBlocks_liftBlocks σ).symm) =
      (π.liftBlocks σ).block (Lπ (r.cast (π.numBlocks_liftBlocks σ).symm)) := rfl
  rw [mergerSizes_apply, mergerSizes_apply, subBlockCount_bot_eq_card, hBσ, hBπ, hL_eq,
    subBlockCount_def]
  -- Bijection between `σ.block (Lσ r)` and `π.subBlocks ((π.liftBlocks σ).block ...)`
  have himg : (σ.block (Lσ r)).image π.blockOfIndex =
      π.subBlocks ((π.liftBlocks σ).block (π.blockMin (π.blockEquiv (Lσ r)))) := by
    ext B
    simp only [Finset.mem_image, mem_block_iff, mem_subBlocks_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨π.blockOfIndex_mem_blocks s, fun j hj ↦ ?_⟩
      rw [mem_block_iff, liftBlocks_rel, blockIndex_blockMin_blockEquiv]
      have hjs : π.blockIndex j = s := by
        apply π.blockEquiv.injective
        apply Subtype.ext
        change π.blockOfIndex (π.blockIndex j) = π.blockOfIndex s
        rw [blockOfIndex_blockIndex, ← π.eq_block_of_mem_blocks (π.blockOfIndex_mem_blocks s) hj]
      rwa [hjs]
    · rintro ⟨hB, hsub⟩
      obtain ⟨j, hj⟩ := π.nonempty_of_mem_blocks hB
      refine ⟨π.blockIndex j, ?_, ?_⟩
      · have hj' := hsub hj
        rw [mem_block_iff, liftBlocks_rel, blockIndex_blockMin_blockEquiv] at hj'
        exact hj'
      · rw [blockOfIndex_blockIndex, ← π.eq_block_of_mem_blocks hB hj]
  rw [← himg, Finset.card_image_of_injective]
  intro s₁ s₂ h
  exact π.blockEquiv.injective (Subtype.ext h)

end BlocksAndMergers

/-! ### Restriction maps on finite and infinite partitions -/

section Restrictions

/-- Restriction of a partition of `Fin n` to `Fin m` along `h : m ≤ n`. -/
def restrictLe {m n : ℕ} (h : m ≤ n) (π : FinPartition n) : FinPartition m where
  toSetoid := π.toSetoid.comap (Fin.castLE h)

/-- Unfolding formula for `FinPartition.restrictLe`. -/
lemma restrictLe_def {m n : ℕ} (h : m ≤ n) (π : FinPartition n) :
    π.restrictLe h = ⟨π.toSetoid.comap (Fin.castLE h)⟩ := rfl

/-- Relation characterization for `FinPartition.restrictLe`. -/
@[simp, grind =]
lemma restrictLe_rel {m n : ℕ} (h : m ≤ n) (π : FinPartition n) (i j : Fin m) :
    (π.restrictLe h).Rel i j ↔ π.Rel (Fin.castLE h i) (Fin.castLE h j) := Iff.rfl

/-- Restriction along `m ≤ n` is monotone with respect to partition refinement. -/
theorem restrictLe_mono {m n : ℕ} (h : m ≤ n) {π₁ π₂ : FinPartition n} (hle : π₁ ≤ π₂) :
    π₁.restrictLe h ≤ π₂.restrictLe h :=
  fun i j hij ↦ hle (Fin.castLE h i) (Fin.castLE h j) hij

/-- Restriction along `le_rfl` is the identity map. -/
@[simp, grind =]
theorem restrictLe_refl {n : ℕ} (π : FinPartition n) :
    π.restrictLe le_rfl = π := by
  apply ext_rel
  intro i j
  simp

/-- Restriction is functorial: restricting from `n` to `k` then `k` to `m` equals restricting
directly from `n` to `m`. -/
theorem restrictLe_comp {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (π : FinPartition n) :
    (π.restrictLe hkn).restrictLe hmk = π.restrictLe (hmk.trans hkn) := by
  apply ext_rel
  intro _ _
  rfl

/-- Restricting `⊥` yields `⊥`. -/
@[simp, grind =]
theorem restrictLe_bot {m n : ℕ} (h : m ≤ n) :
    (⊥ : FinPartition n).restrictLe h = ⊥ := by
  apply ext_rel
  intro i j
  simp [Fin.ext_iff]

/-- Restricting `⊤` yields `⊤`. -/
@[simp, grind =]
theorem restrictLe_top {m n : ℕ} (h : m ≤ n) :
    (⊤ : FinPartition n).restrictLe h = ⊤ := by
  apply ext_rel
  intro i j
  simp

/-- Restriction of an infinite partition `π : Setoid ℕ` to `Fin n`. -/
def restrictNat (n : ℕ) (π : Setoid ℕ) : FinPartition n where
  toSetoid := π.comap (fun i : Fin n ↦ (i : ℕ))

/-- Unfolding formula for `FinPartition.restrictNat`. -/
lemma restrictNat_def (n : ℕ) (π : Setoid ℕ) :
    restrictNat n π = ⟨π.comap (fun i : Fin n ↦ (i : ℕ))⟩ := rfl

/-- Relation characterization for `FinPartition.restrictNat`. -/
@[simp, grind =]
lemma restrictNat_rel (n : ℕ) (π : Setoid ℕ) (i j : Fin n) :
    (restrictNat n π).Rel i j ↔ π.r i.1 j.1 := Iff.rfl

/-- Restriction from `Setoid ℕ` is monotone. -/
theorem restrictNat_mono (n : ℕ) {π₁ π₂ : Setoid ℕ} (h : π₁ ≤ π₂) :
    restrictNat n π₁ ≤ restrictNat n π₂ :=
  fun _ _ hij ↦ h hij

/-- Restriction from `Setoid ℕ` commutes with `restrictLe`. -/
theorem restrictLe_restrictNat {m n : ℕ} (h : m ≤ n) (π : Setoid ℕ) :
    (restrictNat n π).restrictLe h = restrictNat m π := by
  apply ext_rel
  intro _ _
  rfl

/-- Restricting `⊥ : Setoid ℕ` to `Fin n` yields `⊥ : FinPartition n`. -/
@[simp, grind =]
theorem restrictNat_bot (n : ℕ) : restrictNat n (⊥ : Setoid ℕ) = ⊥ := by
  apply ext_rel
  intro i j
  simp [Fin.ext_iff]

/-- Restricting `⊤ : Setoid ℕ` to `Fin n` yields `⊤ : FinPartition n`. -/
@[simp, grind =]
theorem restrictNat_top (n : ℕ) : restrictNat n (⊤ : Setoid ℕ) = ⊤ := by
  apply ext_rel
  intro i j
  simp

/-- Extending a partition `σ : FinPartition n` to `Fin (n + 1)` by either placing `Fin.last n`
in its own singleton block (`opt = none`) or adjoining `Fin.last n` to the `r`-th block of `σ`
(`opt = some r`). -/
noncomputable def extendStep {n : ℕ} (σ : FinPartition n) (opt : Option (Fin σ.numBlocks)) :
    FinPartition (n + 1) where
  toSetoid := Setoid.ker (Fin.lastCases opt (fun i ↦ some (σ.blockIndex i)))

/-- Unfolding characterization of `(σ.extendStep opt).Rel` via `Fin.lastCases`. -/
lemma extendStep_rel {n : ℕ} (σ : FinPartition n) (opt : Option (Fin σ.numBlocks))
    (i j : Fin (n + 1)) :
    (σ.extendStep opt).Rel i j ↔
      Fin.lastCases (motive := fun _ ↦ Option (Fin σ.numBlocks))
        opt (fun k ↦ some (σ.blockIndex k)) i =
      Fin.lastCases (motive := fun _ ↦ Option (Fin σ.numBlocks))
        opt (fun k ↦ some (σ.blockIndex k)) j :=
  Iff.rfl

@[simp]
lemma extendStep_rel_castSucc_castSucc {n : ℕ} (σ : FinPartition n)
    (opt : Option (Fin σ.numBlocks)) (a b : Fin n) :
    (σ.extendStep opt).Rel a.castSucc b.castSucc ↔ σ.Rel a b := by
  rw [extendStep_rel, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Option.some.injEq,
    blockIndex_eq_iff]

@[simp]
lemma extendStep_rel_castSucc_last {n : ℕ} (σ : FinPartition n)
    (opt : Option (Fin σ.numBlocks)) (a : Fin n) :
    (σ.extendStep opt).Rel a.castSucc (Fin.last n) ↔ some (σ.blockIndex a) = opt := by
  rw [extendStep_rel, Fin.lastCases_castSucc, Fin.lastCases_last]

@[simp]
lemma extendStep_rel_last_castSucc {n : ℕ} (σ : FinPartition n)
    (opt : Option (Fin σ.numBlocks)) (a : Fin n) :
    (σ.extendStep opt).Rel (Fin.last n) a.castSucc ↔ opt = some (σ.blockIndex a) := by
  rw [extendStep_rel, Fin.lastCases_last, Fin.lastCases_castSucc]

/-- Restricting `σ.extendStep opt` back to `Fin n` recovers `σ`. -/
@[simp, grind =]
theorem restrictLe_extendStep {n : ℕ} (σ : FinPartition n) (opt : Option (Fin σ.numBlocks)) :
    (σ.extendStep opt).restrictLe (Nat.le_succ n) = σ := by
  apply ext_rel
  intro i j
  have hcast : ∀ k : Fin n, Fin.castLE (Nat.le_succ n) k = k.castSucc := fun _ ↦ rfl
  rw [restrictLe_rel, hcast i, hcast j, extendStep_rel_castSucc_castSucc]

/-- Every partition `π' : FinPartition (n + 1)` restricting to `σ` on `Fin n` is uniquely of the
form `σ.extendStep opt` for `opt : Option (Fin σ.numBlocks)`. -/
noncomputable def extendStepEquiv {n : ℕ} (σ : FinPartition n) :
    Option (Fin σ.numBlocks) ≃
      {π' : FinPartition (n + 1) // π'.restrictLe (Nat.le_succ n) = σ} where
  toFun opt := ⟨σ.extendStep opt, σ.restrictLe_extendStep opt⟩
  invFun π' := by
    classical
    exact if h : ∃ i : Fin n, π'.1.Rel i.castSucc (Fin.last n)
      then some (σ.blockIndex h.choose)
      else none
  left_inv opt := by
    classical
    cases opt with
    | none =>
      have hno : ¬ ∃ i : Fin n, (σ.extendStep none).Rel i.castSucc (Fin.last n) := by
        rintro ⟨i, hi⟩
        simp at hi
      dsimp only
      rw [dite_eq_right_iff]
      exact fun h ↦ (hno h).elim
    | some r =>
      have hex : ∃ i : Fin n, (σ.extendStep (some r)).Rel i.castSucc (Fin.last n) := by
        refine ⟨σ.blockMin (σ.blockEquiv r), ?_⟩
        simp
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hspec := hex.choose_spec
      rw [extendStep_rel_castSucc_last, Option.some.injEq] at hspec
      exact congrArg some hspec
  right_inv := fun ⟨π', hπ'⟩ ↦ by
    classical
    apply Subtype.ext
    apply ext_rel
    intro i j
    have hrel_sub : ∀ a b : Fin n, π'.Rel a.castSucc b.castSucc ↔ σ.Rel a b := by
      intro a b
      rw [← hπ', restrictLe_rel]
      rfl
    dsimp only
    split_ifs with hex
    · have hk := hex.choose_spec
      refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp
      · rw [extendStep_rel_last_castSucc, Option.some.injEq, blockIndex_eq_iff, ← hrel_sub]
        exact ⟨fun h ↦ π'.rel_trans (π'.rel_symm hk) h,
          fun h ↦ π'.rel_trans hk h⟩
      · rw [extendStep_rel_castSucc_last, Option.some.injEq, blockIndex_eq_iff, ← hrel_sub]
        exact ⟨fun h ↦ π'.rel_trans h hk, fun h ↦ π'.rel_trans h (π'.rel_symm hk)⟩
      · rw [extendStep_rel_castSucc_castSucc, hrel_sub]
    · refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp
      · simp only [extendStep_rel_last_castSucc, reduceCtorEq, false_iff]
        exact fun h ↦ hex ⟨b, π'.rel_symm h⟩
      · simp only [extendStep_rel_castSucc_last, reduceCtorEq, false_iff]
        exact fun h ↦ hex ⟨a, h⟩
      · rw [extendStep_rel_castSucc_castSucc, hrel_sub]

@[simp, grind =]
lemma extendStepEquiv_apply_val {n : ℕ} (σ : FinPartition n) (opt : Option (Fin σ.numBlocks)) :
    (σ.extendStepEquiv opt).1 = σ.extendStep opt := rfl

@[simp]
lemma blockIndex_orderEmbOfFin_blockLeaders {n : ℕ} (σ : FinPartition n) (s : Fin σ.numBlocks) :
    σ.blockIndex (σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders s) = s := by
  have hmin : σ.blockMin (σ.blockEquiv s) =
      σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders s := by
    have := congrArg Subtype.val
      (σ.blocksEquivLeaders.apply_symm_apply
        (σ.blockLeaders.orderIsoOfFin σ.card_blockLeaders s))
    simpa [blockEquiv, blocksEquivLeaders] using this
  rw [← hmin, blockIndex_blockMin_blockEquiv]

/-- Placing `Fin.last n` in a singleton block increases `numBlocks` by `1`. -/
theorem numBlocks_extendStep_none {n : ℕ} (σ : FinPartition n) :
    (σ.extendStep none).numBlocks = σ.numBlocks + 1 := by
  classical
  have hleaders : (σ.extendStep none).blockLeaders =
      insert (Fin.last n) (σ.blockLeaders.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
    ext x
    refine Fin.lastCases ?_ (fun i ↦ ?_) x
    · simp only [mem_blockLeaders_iff, Finset.mem_insert, true_or, iff_true]
      refine Fin.lastCases (fun _ ↦ le_rfl) (fun b hb ↦ ?_)
      simp at hb
    · simp only [mem_blockLeaders_iff, Finset.mem_insert, Fin.castSucc_ne_last, false_or,
        Finset.mem_map, Function.Embedding.coeFn_mk, Fin.castSucc_inj, exists_eq_right]
      refine ⟨fun hi k hk ↦ ?_, fun hi ↦ ?_⟩
      · have hrel : (σ.extendStep none).Rel i.castSucc k.castSucc := by
          rwa [extendStep_rel_castSucc_castSucc]
        exact Fin.castSucc_le_castSucc_iff.mp (hi k.castSucc hrel)
      · refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun k hk ↦ ?_)
        rw [extendStep_rel_castSucc_castSucc] at hk
        exact Fin.castSucc_le_castSucc_iff.mpr (hi k hk)
  rw [← card_blockLeaders, hleaders, Finset.card_insert_of_notMem (by simp), Finset.card_map,
    card_blockLeaders]

/-- Merger sizes from `⊥` to `σ.extendStep none` equal `Fin.snoc (mergerSizes ⊥ σ) 1`. -/
theorem mergerSizes_bot_extendStep_none {n : ℕ} (σ : FinPartition n)
    (r : Fin (σ.numBlocks + 1)) :
    mergerSizes (⊥ : FinPartition (n + 1)) (σ.extendStep none)
      (r.cast (σ.numBlocks_extendStep_none).symm) =
      Fin.snoc (α := fun _ ↦ ℕ) (mergerSizes (⊥ : FinPartition n) σ) 1 r := by
  classical
  let Lσ := σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders
  let Lext := (σ.extendStep none).blockLeaders.orderEmbOfFin
    (σ.extendStep none).card_blockLeaders
  have hcard : (σ.extendStep none).blockLeaders.card = σ.numBlocks + 1 := by
    rw [card_blockLeaders, numBlocks_extendStep_none]
  let f : Fin (σ.numBlocks + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) (fun s ↦ (Lσ s).castSucc)
  have hf_mem : ∀ s, f s ∈ (σ.extendStep none).blockLeaders := by
    refine Fin.lastCases ?_ (fun s ↦ ?_)
    · dsimp only [f]
      rw [Fin.lastCases_last, mem_blockLeaders_iff]
      refine Fin.lastCases (fun _ ↦ le_rfl) (fun b hb ↦ ?_)
      simp at hb
    · dsimp only [f]
      rw [Fin.lastCases_castSucc, mem_blockLeaders_iff]
      refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun k hk ↦ ?_)
      rw [extendStep_rel_castSucc_castSucc] at hk
      exact Fin.castSucc_le_castSucc_iff.mpr
        ((mem_blockLeaders_iff σ (Lσ s)).mp (σ.blockLeaders.orderEmbOfFin_mem σ.card_blockLeaders s)
          k hk)
  have hf_mono : StrictMono f := by
    refine Fin.lastCases ?_ (fun ia ↦ ?_)
    · refine Fin.lastCases (fun hab ↦ absurd hab (lt_irrefl _)) (fun ib hab ↦ ?_)
      exact absurd (Fin.le_last ib.castSucc) (not_le_of_gt hab)
    · refine Fin.lastCases (fun _ ↦ ?_) (fun ib hab ↦ ?_)
      · dsimp only [f]
        rw [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact Fin.castSucc_lt_last _
      · dsimp only [f]
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact Fin.castSucc_lt_castSucc_iff.mpr (Lσ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab))
  have hunique := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have hL_eq : Lext (r.cast (σ.numBlocks_extendStep_none).symm) = f r := by
    have h1 := congrFun hunique r
    have h2 : Lext (r.cast (σ.numBlocks_extendStep_none).symm) =
        (σ.extendStep none).blockLeaders.orderEmbOfFin hcard r :=
      congrFun (Finset.orderEmbOfFin_unique hcard
        (fun s ↦ (σ.extendStep none).blockLeaders.orderEmbOfFin_mem
          (σ.extendStep none).card_blockLeaders (s.cast (σ.numBlocks_extendStep_none).symm))
        (Lext.strictMono.comp (Fin.castOrderIso (σ.numBlocks_extendStep_none).symm).strictMono)) r
    exact h2.trans h1.symm
  have hBext : (σ.extendStep none).blockOfIndex (r.cast (σ.numBlocks_extendStep_none).symm) =
      (σ.extendStep none).block (Lext (r.cast (σ.numBlocks_extendStep_none).symm)) := rfl
  rw [mergerSizes_apply, subBlockCount_bot_eq_card, hBext, hL_eq]
  refine Fin.lastCases ?_ (fun s ↦ ?_) r
  · dsimp only [f]
    rw [Fin.lastCases_last, Fin.snoc_last]
    have hblk : (σ.extendStep none).block (Fin.last n) = {Fin.last n} := by
      ext j
      refine Fin.lastCases (by simp) (fun b ↦ ?_) j
      simp [Fin.castSucc_ne_last]
    rw [hblk, Finset.card_singleton]
  · dsimp only [f]
    rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, mergerSizes_apply, subBlockCount_bot_eq_card]
    have hBσ : σ.blockOfIndex s = σ.block (Lσ s) := rfl
    rw [hBσ]
    have hblk : (σ.extendStep none).block (Lσ s).castSucc =
        (σ.block (Lσ s)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
      ext j
      refine Fin.lastCases (by simp) (fun b ↦ ?_) j
      simp
    rw [hblk, Finset.card_map]

/-- Joining `Fin.last n` to block `i` of `σ` preserves `numBlocks`. -/
theorem numBlocks_extendStep_some {n : ℕ} (σ : FinPartition n) (i : Fin σ.numBlocks) :
    (σ.extendStep (some i)).numBlocks = σ.numBlocks := by
  classical
  have hleaders : (σ.extendStep (some i)).blockLeaders =
      σ.blockLeaders.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext x
    refine Fin.lastCases ?_ (fun a ↦ ?_) x
    · rw [mem_blockLeaders_iff]
      have hnot_mem : Fin.last n ∉
          σ.blockLeaders.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by simp
      refine iff_of_false (fun h ↦ ?_) hnot_mem
      have hrel : (σ.extendStep (some i)).Rel (Fin.last n)
          (σ.blockMin (σ.blockEquiv i)).castSucc := by simp
      exact absurd (h _ hrel) (not_le_of_gt (Fin.castSucc_lt_last _))
    · simp only [mem_blockLeaders_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
        Fin.castSucc_inj, exists_eq_right]
      refine ⟨fun ha b hb ↦ ?_, fun ha ↦ ?_⟩
      · have hrel : (σ.extendStep (some i)).Rel a.castSucc b.castSucc := by
          rwa [extendStep_rel_castSucc_castSucc]
        exact Fin.castSucc_le_castSucc_iff.mp (ha b.castSucc hrel)
      · refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun b hb ↦ ?_)
        rw [extendStep_rel_castSucc_castSucc] at hb
        exact Fin.castSucc_le_castSucc_iff.mpr (ha b hb)
  rw [← card_blockLeaders, hleaders, Finset.card_map, card_blockLeaders]

/-- Merger sizes from `⊥` to `σ.extendStep (some i)` equal
`Function.update (mergerSizes ⊥ σ) i (mergerSizes ⊥ σ i + 1)`. -/
theorem mergerSizes_bot_extendStep_some {n : ℕ} (σ : FinPartition n) (i : Fin σ.numBlocks)
    (r : Fin σ.numBlocks) :
    mergerSizes (⊥ : FinPartition (n + 1)) (σ.extendStep (some i))
      (r.cast (σ.numBlocks_extendStep_some i).symm) =
      Function.update (mergerSizes (⊥ : FinPartition n) σ) i
        (mergerSizes (⊥ : FinPartition n) σ i + 1) r := by
  classical
  let Lσ := σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders
  let Lext := (σ.extendStep (some i)).blockLeaders.orderEmbOfFin
    (σ.extendStep (some i)).card_blockLeaders
  have hcard : (σ.extendStep (some i)).blockLeaders.card = σ.numBlocks := by
    rw [card_blockLeaders, numBlocks_extendStep_some]
  let f : Fin σ.numBlocks → Fin (n + 1) := fun s ↦ (Lσ s).castSucc
  have hf_mem : ∀ s, f s ∈ (σ.extendStep (some i)).blockLeaders := by
    intro s
    rw [mem_blockLeaders_iff]
    refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun b hb ↦ ?_)
    dsimp only [f] at hb
    rw [extendStep_rel_castSucc_castSucc] at hb
    exact Fin.castSucc_le_castSucc_iff.mpr
      ((mem_blockLeaders_iff σ (Lσ s)).mp (σ.blockLeaders.orderEmbOfFin_mem σ.card_blockLeaders s)
        b hb)
  have hf_mono : StrictMono f := fun _ _ hab ↦
    Fin.castSucc_lt_castSucc_iff.mpr (Lσ.strictMono hab)
  have hunique := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have hL_eq : Lext (r.cast (σ.numBlocks_extendStep_some i).symm) = (Lσ r).castSucc := by
    have h1 := congrFun hunique r
    have h2 : Lext (r.cast (σ.numBlocks_extendStep_some i).symm) =
        (σ.extendStep (some i)).blockLeaders.orderEmbOfFin hcard r :=
      congrFun (Finset.orderEmbOfFin_unique hcard
        (fun s ↦ (σ.extendStep (some i)).blockLeaders.orderEmbOfFin_mem
          (σ.extendStep (some i)).card_blockLeaders (s.cast (σ.numBlocks_extendStep_some i).symm))
        (Lext.strictMono.comp (Fin.castOrderIso (σ.numBlocks_extendStep_some i).symm).strictMono)) r
    exact h2.trans h1.symm
  have hBext : (σ.extendStep (some i)).blockOfIndex (r.cast (σ.numBlocks_extendStep_some i).symm) =
      (σ.extendStep (some i)).block (Lext (r.cast (σ.numBlocks_extendStep_some i).symm)) := rfl
  have hBσ : ∀ s, σ.blockOfIndex s = σ.block (Lσ s) := fun _ ↦ rfl
  have hidx : ∀ s, σ.blockIndex (Lσ s) = s := fun s ↦ by
    have hmin : σ.blockMin (σ.blockEquiv s) = Lσ s := by
      have := congrArg Subtype.val
        (σ.blocksEquivLeaders.apply_symm_apply
          (σ.blockLeaders.orderIsoOfFin σ.card_blockLeaders s))
      simpa [blockEquiv, blocksEquivLeaders, Lσ] using this
    rw [← hmin, blockIndex_blockMin_blockEquiv]
  rw [mergerSizes_apply, subBlockCount_bot_eq_card, hBext, hL_eq]
  by_cases hri : r = i
  · subst hri
    rw [Function.update_self, mergerSizes_apply, subBlockCount_bot_eq_card, hBσ]
    have hblk : (σ.extendStep (some r)).block (Lσ r).castSucc =
        insert (Fin.last n) ((σ.block (Lσ r)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) := by
      ext j
      refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [hidx r]
      · simp
    rw [hblk, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]
  · rw [Function.update_of_ne hri, mergerSizes_apply, subBlockCount_bot_eq_card, hBσ]
    have hblk : (σ.extendStep (some i)).block (Lσ r).castSucc =
        (σ.block (Lσ r)).map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
      ext j
      refine Fin.lastCases ?_ (fun b ↦ ?_) j
      · simp [hidx r, hri]
      · simp
    rw [hblk, Finset.card_map]

end Restrictions

end FinPartition

end ProbabilityTheory
