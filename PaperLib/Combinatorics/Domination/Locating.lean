module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SimpleGraph.TwinFree

/-!
# Locating Sets, Locating-Dominating Sets, and the Location-Domination Conjecture

Reusable foundations for vertex distinction, locating sets, locating-dominating sets, Slater's
locating and locating-domination numbers, disjoint graph sums, locating bipartitions, and the
Location-Domination Conjecture on canonical Mathlib `SimpleGraph` carriers under standard Lean
axioms.

## Main declarations

- **Distinction, locating sets, and locating-dominating sets**: `SimpleGraph.Distinguishes`,
  `SimpleGraph.IsLocatingSet`, `SimpleGraph.IsLocatingDominatingSet`,
  `SimpleGraph.IsLocatingSet.subsingleton_outside_disjoint`,
  `SimpleGraph.IsLocatingSet.isLocatingDominatingSet_insert`,
  `SimpleGraph.IsLocatingSet.exists_isLocatingDominatingSet_finset_card_le`,
  `SimpleGraph.instDecidableIsLocatingSetCoe`,
  `SimpleGraph.instDecidableIsLocatingDominatingSetCoe`.
- **Locating invariants, disjoint sums, and exact small-graph values**:
  `SimpleGraph.locatingNumber`, `SimpleGraph.locatingDominationNumber`,
  `SimpleGraph.dominationNumber_le_locatingDominationNumber`,
  `SimpleGraph.locatingNumber_le_locatingDominationNumber`,
  `SimpleGraph.locatingDominationNumber_le_locatingNumber_add_one`,
  `SimpleGraph.isLocatingDominatingSet_sum_iff`, `SimpleGraph.locatingDominationNumber_sum`,
  `SimpleGraph.locatingNumber_top`, `SimpleGraph.locatingDominationNumber_top`,
  `SimpleGraph.locatingNumber_bot`, `SimpleGraph.locatingDominationNumber_bot`,
  `SimpleGraph.locatingNumber_pathGraph_four`,
  `SimpleGraph.locatingDominationNumber_pathGraph_four`.
- **Locating bipartitions and the Location-Domination Conjecture**:
  `SimpleGraph.HasLocatingBipartition`,
  `SimpleGraph.HasLocatingBipartition.two_mul_locatingNumber_le`,
  `SimpleGraph.hasLocatingBipartition_pathGraph_four`, `SimpleGraph.LocationDominationBoundFor`,
  `SimpleGraph.LocationDominationConjecture`, `SimpleGraph.locationDominationConjecture_iff`,
  `SimpleGraph.LocationDominationConjecture.apply`,
  `SimpleGraph.UnrestrictedLocationDominationConjecture`,
  `SimpleGraph.unrestrictedLocationDominationConjecture_iff`,
  `SimpleGraph.locatingDominationNumber_unit_sum_pathGraph_four`,
  `SimpleGraph.not_unrestrictedLocationDominationConjecture`.
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Distinction, Locating Sets, and Locating-Dominating Sets -/

section Locating

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `X` **distinguishes** vertices `u` and `v` in `G` if
$N_G(u) \cap X \neq N_G(v) \cap X$. -/
def Distinguishes (G : SimpleGraph V) (X : Set V) (u v : V) : Prop :=
  G.neighborSet u ∩ X ≠ G.neighborSet v ∩ X

theorem distinguishes_def (G : SimpleGraph V) (X : Set V) (u v : V) :
    G.Distinguishes X u v = (G.neighborSet u ∩ X ≠ G.neighborSet v ∩ X) := by rfl

@[simp, grind =]
theorem distinguishes_iff {X : Set V} {u v : V} :
    G.Distinguishes X u v ↔ G.neighborSet u ∩ X ≠ G.neighborSet v ∩ X := Iff.rfl

theorem Distinguishes.ne {X : Set V} {u v : V} (h : G.Distinguishes X u v) : u ≠ v :=
  fun huv ↦ h (huv ▸ rfl)

@[symm]
theorem Distinguishes.symm {X : Set V} {u v : V} (h : G.Distinguishes X u v) :
    G.Distinguishes X v u := Ne.symm h

theorem distinguishes_comm {X : Set V} {u v : V} :
    G.Distinguishes X u v ↔ G.Distinguishes X v u := ne_comm

theorem Distinguishes.mono {X Y : Set V} {u v : V} (h : G.Distinguishes X u v) (hXY : X ⊆ Y) :
    G.Distinguishes Y u v := fun heq ↦ h <| by
  rw [← Set.inter_eq_self_of_subset_right hXY, ← Set.inter_assoc, heq, Set.inter_assoc]

/-- `X` distinguishes `u` and `v` iff some `x ∈ X` has distinct adjacencies to `u` and `v`. -/
theorem distinguishes_iff_exists {X : Set V} {u v : V} :
    G.Distinguishes X u v ↔ ∃ x ∈ X, ¬ (G.Adj x u ↔ G.Adj x v) := by
  rw [distinguishes_iff, ne_eq, Set.ext_iff, not_forall]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, hxX, hiff⟩ ↦ ⟨x, ?_⟩⟩
  · by_cases hxX : x ∈ X
    · exact ⟨x, hxX, by simpa [Set.mem_inter_iff, mem_neighborSet, hxX, adj_comm] using hx⟩
    · simp [hxX] at hx
  · simpa [Set.mem_inter_iff, mem_neighborSet, hxX, adj_comm] using hiff

/-- A singleton `{x}` distinguishes `u` and `v` iff `x` has distinct adjacencies to `u` and `v`. -/
theorem distinguishes_singleton_iff {x u v : V} :
    G.Distinguishes {x} u v ↔ ¬ (G.Adj x u ↔ G.Adj x v) := by
  rw [distinguishes_iff_exists]; simp

/-- Graph isomorphisms preserve and reflect vertex distinction under direct image. -/
theorem Iso.distinguishes_image_iff (e : G ≃g H) {X : Set V} {u v : V} :
    H.Distinguishes (e '' X) (e u) (e v) ↔ G.Distinguishes X u v := by
  rw [distinguishes_iff_exists, distinguishes_iff_exists]; simp [e.map_adj_iff]

/-- A subset `X : Set V` is a **locating set** of `G` if distinct vertices outside `X` have
distinct open-neighborhood intersections with `X`. -/
def IsLocatingSet (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∉ X → ∀ ⦃v : V⦄, v ∉ X → G.neighborSet u ∩ X = G.neighborSet v ∩ X → u = v

theorem isLocatingSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsLocatingSet X =
      (∀ ⦃u : V⦄, u ∉ X → ∀ ⦃v : V⦄, v ∉ X → G.neighborSet u ∩ X = G.neighborSet v ∩ X → u = v) :=
  by rfl

@[grind =]
theorem isLocatingSet_iff {X : Set V} :
    G.IsLocatingSet X ↔
      ∀ ⦃u : V⦄, u ∉ X → ∀ ⦃v : V⦄, v ∉ X → G.neighborSet u ∩ X = G.neighborSet v ∩ X → u = v :=
  Iff.rfl

/-- `X` is a locating set of `G` iff `X` distinguishes every pair of distinct vertices outside
`X`. -/
theorem isLocatingSet_iff_distinguishes {X : Set V} :
    G.IsLocatingSet X ↔ ∀ ⦃u : V⦄, u ∉ X → ∀ ⦃v : V⦄, v ∉ X → u ≠ v → G.Distinguishes X u v :=
  ⟨fun h _ hu _ hv huv heq ↦ huv (h hu hv heq),
    fun h _ hu _ hv heq ↦ by_contra fun huv ↦ h hu hv huv heq⟩

@[simp]
theorem isLocatingSet_univ (G : SimpleGraph V) : G.IsLocatingSet Set.univ :=
  fun _ hu ↦ absurd (Set.mem_univ _) hu

/-- The complement `{v}ᶜ` of any single vertex `v` is always a locating set. -/
theorem isLocatingSet_compl_singleton (G : SimpleGraph V) (v : V) :
    G.IsLocatingSet ({v}ᶜ : Set V) := fun _ hu₁ _ hu₂ _ ↦ by
  rw [Set.mem_compl_singleton_iff, not_not] at hu₁ hu₂; exact hu₁.trans hu₂.symm

/-- The empty set is a locating set of `G` iff `V` is a subsingleton. -/
@[simp]
theorem isLocatingSet_empty_iff_subsingleton : G.IsLocatingSet ∅ ↔ Subsingleton V :=
  ⟨fun h ↦ ⟨fun u v ↦ h (Set.notMem_empty u) (Set.notMem_empty v) (by simp)⟩,
    fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Supersets of locating sets are locating sets. -/
theorem IsLocatingSet.mono {X Y : Set V} (hX : G.IsLocatingSet X) (hXY : X ⊆ Y) :
    G.IsLocatingSet Y := by
  rw [isLocatingSet_iff_distinguishes] at hX ⊢
  exact fun _ hu _ hv huv ↦ (hX (fun h ↦ hu (hXY h)) (fun h ↦ hv (hXY h)) huv).mono hXY

/-- Graph isomorphisms preserve and reflect locating sets under direct image. -/
theorem Iso.isLocatingSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsLocatingSet (e '' X) ↔ G.IsLocatingSet X := by
  simp only [isLocatingSet_iff_distinguishes]
  refine ⟨fun h _ hu _ hv huv ↦ ?_, fun h w₁ hw₁ w₂ hw₂ hw ↦ ?_⟩
  · exact e.distinguishes_image_iff.mp (h (fun ⟨z, hz, hzu⟩ ↦ hu (e.injective hzu ▸ hz))
      (fun ⟨z, hz, hzv⟩ ↦ hv (e.injective hzv ▸ hz)) (e.injective.ne huv))
  · obtain ⟨u, rfl⟩ := e.surjective w₁; obtain ⟨v, rfl⟩ := e.surjective w₂
    exact e.distinguishes_image_iff.mpr
      (h (fun hu ↦ hw₁ ⟨u, hu, rfl⟩) (fun hv ↦ hw₂ ⟨v, hv, rfl⟩) (fun huv ↦ hw (congrArg e huv)))

/-- Decidability of `SimpleGraph.IsLocatingSet` for a finset in a finite decidable graph. -/
instance instDecidableIsLocatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsLocatingSet (S : Set V)) :=
  decidable_of_iff'
    (∀ u : V, u ∉ S → ∀ v : V, v ∉ S → u ≠ v → ∃ x ∈ S, ¬ (G.Adj x u ↔ G.Adj x v))
    (by simp only [isLocatingSet_iff_distinguishes, distinguishes_iff_exists, Finset.mem_coe])

/-- A subset `X : Set V` is a **locating-dominating set** of `G` (Slater, 1988) if it is both a
locating set and a dominating set of `G`. -/
def IsLocatingDominatingSet (G : SimpleGraph V) (X : Set V) : Prop :=
  G.IsLocatingSet X ∧ G.IsDominatingSet X

theorem isLocatingDominatingSet_def (G : SimpleGraph V) (X : Set V) :
    G.IsLocatingDominatingSet X = (G.IsLocatingSet X ∧ G.IsDominatingSet X) := by rfl

@[grind =]
theorem isLocatingDominatingSet_iff {X : Set V} :
    G.IsLocatingDominatingSet X ↔ G.IsLocatingSet X ∧ G.IsDominatingSet X := Iff.rfl

@[simp]
theorem isLocatingDominatingSet_univ (G : SimpleGraph V) :
    G.IsLocatingDominatingSet Set.univ := ⟨G.isLocatingSet_univ, G.isDominatingSet_univ⟩

theorem IsLocatingDominatingSet.isLocatingSet {X : Set V} (h : G.IsLocatingDominatingSet X) :
    G.IsLocatingSet X := h.1

theorem IsLocatingDominatingSet.isDominatingSet {X : Set V} (h : G.IsLocatingDominatingSet X) :
    G.IsDominatingSet X := h.2

/-- Supersets of locating-dominating sets are locating-dominating sets. -/
theorem IsLocatingDominatingSet.mono {X Y : Set V} (hX : G.IsLocatingDominatingSet X)
    (hXY : X ⊆ Y) : G.IsLocatingDominatingSet Y :=
  ⟨hX.isLocatingSet.mono hXY, hX.isDominatingSet.mono hXY⟩

/-- Graph isomorphisms preserve and reflect locating-dominating sets under direct image. -/
theorem Iso.isLocatingDominatingSet_image_iff (e : G ≃g H) {X : Set V} :
    H.IsLocatingDominatingSet (e '' X) ↔ G.IsLocatingDominatingSet X := by
  rw [isLocatingDominatingSet_iff, isLocatingDominatingSet_iff, e.isLocatingSet_image_iff,
    e.isDominatingSet_image_iff]

/-- Decidability of `SimpleGraph.IsLocatingDominatingSet` for a finset in a finite decidable
graph. -/
instance instDecidableIsLocatingDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsLocatingDominatingSet (S : Set V)) :=
  decidable_of_iff' (G.IsLocatingSet (S : Set V) ∧ G.IsDominatingSet (S : Set V))
    isLocatingDominatingSet_iff

/-- At most one vertex outside a locating set `X` has empty neighborhood intersection with `X`. -/
theorem IsLocatingSet.subsingleton_outside_disjoint {X : Set V} (hX : G.IsLocatingSet X) :
    {v : V | v ∉ X ∧ G.neighborSet v ∩ X = ∅}.Subsingleton :=
  fun _ ⟨hu, hu0⟩ _ ⟨hv, hv0⟩ ↦ hX hu hv (hu0.trans hv0.symm)

/-- Slater's bridge: inserting the unique undominated outside vertex `v₀` into a locating set `X`
yields a locating-dominating set `insert v₀ X`. -/
theorem IsLocatingSet.isLocatingDominatingSet_insert {X : Set V} (hX : G.IsLocatingSet X) {v₀ : V}
    (hv₀ : v₀ ∉ X) (hempty : G.neighborSet v₀ ∩ X = ∅) :
    G.IsLocatingDominatingSet (insert v₀ X) := by
  refine ⟨hX.mono (Set.subset_insert v₀ X),
    isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_⟩
  rw [Set.mem_insert_iff, not_or] at hu
  obtain ⟨x, hadj, hxX⟩ := Set.nonempty_iff_ne_empty.mpr fun hu0 ↦
    hu.1 (hX.subsingleton_outside_disjoint ⟨hu.2, hu0⟩ ⟨hv₀, hempty⟩)
  exact ⟨x, Set.mem_insert_of_mem v₀ hxX, hadj⟩

/-- Every finite locating set `S` extends by at most one vertex to a locating-dominating finset `T`
with `T.card ≤ S.card + 1`. -/
theorem IsLocatingSet.exists_isLocatingDominatingSet_finset_card_le {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsLocatingSet (S : Set V)) :
    ∃ T : Finset V, S ⊆ T ∧ G.IsLocatingDominatingSet (T : Set V) ∧ T.card ≤ S.card + 1 := by
  classical
  by_cases hdom : G.IsDominatingSet (S : Set V)
  · exact ⟨S, Finset.Subset.rfl, ⟨hS, hdom⟩, Nat.le_succ _⟩
  · rw [isDominatingSet_iff, not_forall] at hdom
    obtain ⟨v₀, hv₀⟩ := hdom; push Not at hv₀
    have hempty : G.neighborSet v₀ ∩ (S : Set V) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hadj, hx⟩ ↦ hv₀.2 x hx hadj
    exact ⟨insert v₀ S, Finset.subset_insert v₀ S,
      Finset.coe_insert v₀ S ▸ hS.isLocatingDominatingSet_insert hv₀.1 hempty,
      Finset.card_insert_le v₀ S⟩

end Locating

/-! ### 2. Locating Numbers, Disjoint Sums, and Exact Values -/

section Invariants

variable {V W : Type*}

/-- The **locating number** $\ln(G)$ of a finite graph `G`: the minimum cardinality of a locating
set of `G`. -/
noncomputable def locatingNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsLocatingSet (S : Set V) ∧ S.card = k}

theorem locatingNumber_def [Fintype V] (G : SimpleGraph V) :
    G.locatingNumber = sInf {k | ∃ S : Finset V, G.IsLocatingSet (S : Set V) ∧ S.card = k} := by
  rw [locatingNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a locating finset achieving its locating number. -/
theorem exists_isLocatingSet_card_eq_locatingNumber [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsLocatingSet (S : Set V) ∧ S.card = G.locatingNumber := by
  rw [locatingNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, G.IsLocatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

theorem locatingNumber_le_of_isLocatingSet [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsLocatingSet (S : Set V)) : G.locatingNumber ≤ S.card := by
  rw [locatingNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

theorem locatingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.locatingNumber ≤ Fintype.card V :=
  (G.locatingNumber_le_of_isLocatingSet (S := Finset.univ) (by simp)).trans_eq Finset.card_univ

/-- For any finite graph `G`, `G.locatingNumber ≤ Fintype.card V - 1`. -/
theorem locatingNumber_le_card_sub_one [Fintype V] (G : SimpleGraph V) :
    G.locatingNumber ≤ Fintype.card V - 1 := by
  classical
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
  · exact G.locatingNumber_le_card.trans (by simp)
  · have hcoe : ((Finset.univ.erase v : Finset V) : Set V) = ({v}ᶜ : Set V) := by ext; simp
    exact (G.locatingNumber_le_of_isLocatingSet
      (hcoe ▸ G.isLocatingSet_compl_singleton v)).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])

@[simp]
theorem locatingNumber_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    G.locatingNumber = 0 :=
  Nat.eq_zero_of_le_zero <| (G.locatingNumber_le_of_isLocatingSet (S := ∅)
    (by simpa using ‹Subsingleton V›)).trans_eq Finset.card_empty

/-- Graph isomorphisms preserve the locating number. -/
theorem Iso.locatingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.locatingNumber = H.locatingNumber := by
  rw [locatingNumber_def, locatingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using e.isLocatingSet_image_iff.mpr hS
  · simpa [Finset.coe_map] using e.symm.isLocatingSet_image_iff.mpr hT

/-- The **locating-domination number** $\gamma_L(G)$ of a finite graph `G`: the minimum cardinality
of a locating-dominating set of `G`. -/
noncomputable def locatingDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, G.IsLocatingDominatingSet (S : Set V) ∧ S.card = k}

theorem locatingDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.locatingDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsLocatingDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [locatingDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a locating-dominating finset achieving its locating-domination
number. -/
theorem exists_isLocatingDominatingSet_card_eq_locatingDominationNumber [Fintype V]
    (G : SimpleGraph V) : ∃ S : Finset V,
      G.IsLocatingDominatingSet (S : Set V) ∧ S.card = G.locatingDominationNumber := by
  rw [locatingDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsLocatingDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

theorem locatingDominationNumber_le_of_isLocatingDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsLocatingDominatingSet (S : Set V)) :
    G.locatingDominationNumber ≤ S.card := by
  rw [locatingDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

theorem locatingDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.locatingDominationNumber ≤ Fintype.card V :=
  (G.locatingDominationNumber_le_of_isLocatingDominatingSet (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

/-- The domination number never exceeds the locating-domination number:
$\gamma(G) \le \gamma_L(G)$. -/
theorem dominationNumber_le_locatingDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.locatingDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
  exact hcard ▸ G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet

/-- The locating number never exceeds the locating-domination number: $\ln(G) \le \gamma_L(G)$. -/
theorem locatingNumber_le_locatingDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.locatingNumber ≤ G.locatingDominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
  exact hcard ▸ G.locatingNumber_le_of_isLocatingSet hS.isLocatingSet

/-- Slater's inequality: $\gamma_L(G) \le \ln(G) + 1$ for every finite graph `G`. -/
theorem locatingDominationNumber_le_locatingNumber_add_one [Fintype V] (G : SimpleGraph V) :
    G.locatingDominationNumber ≤ G.locatingNumber + 1 := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isLocatingSet_card_eq_locatingNumber
  obtain ⟨T, _, hT, hTcard⟩ := hS.exists_isLocatingDominatingSet_finset_card_le
  exact (G.locatingDominationNumber_le_of_isLocatingDominatingSet hT).trans (hcard ▸ hTcard)

/-- Graph isomorphisms preserve the locating-domination number. -/
theorem Iso.locatingDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.locatingDominationNumber = H.locatingDominationNumber := by
  rw [locatingDominationNumber_def, locatingDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using e.isLocatingDominatingSet_image_iff.mpr hS
  · simpa [Finset.coe_map] using e.symm.isLocatingDominatingSet_image_iff.mpr hT

/-- A vertex subset `S` is locating-dominating in `G ⊕g H` iff its left and right preimages are
locating-dominating in `G` and `H`. -/
@[simp]
theorem isLocatingDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsLocatingDominatingSet S ↔
      G.IsLocatingDominatingSet (Sum.inl ⁻¹' S) ∧ H.IsLocatingDominatingSet (Sum.inr ⁻¹' S) := by
  simp only [isLocatingDominatingSet_iff, isDominatingSet_iff, isLocatingSet_iff]
  refine ⟨fun ⟨hloc, hdom⟩ ↦ ⟨⟨fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun u ↦ ?_⟩,
      ⟨fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun w ↦ ?_⟩⟩,
    fun ⟨⟨hlocG, hdomG⟩, ⟨hlocH, hdomH⟩⟩ ↦ ⟨fun x hx y hy heq ↦ ?_, fun x ↦ ?_⟩⟩
  · refine Sum.inl_injective (hloc hu₁ hu₂ (Set.ext fun z ↦ ?_))
    rcases z with a | b; · simpa using Set.ext_iff.mp heq a
    simp
  · rcases hdom (.inl u) with hu | ⟨v | v, hy, hadj⟩
    · exact Or.inl hu
    · exact Or.inr ⟨v, hy, sum_adj_inl.mp hadj⟩
    · simp at hadj
  · refine Sum.inr_injective (hloc hw₁ hw₂ (Set.ext fun z ↦ ?_))
    rcases z with a | b; · simp
    simpa using Set.ext_iff.mp heq b
  · rcases hdom (.inr w) with hw | ⟨w' | w', hy, hadj⟩
    · exact Or.inl hw
    · simp at hadj
    · exact Or.inr ⟨w', hy, sum_adj_inr.mp hadj⟩
  · rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
    · exact congrArg Sum.inl
        (hlocG hx hy (Set.ext fun a ↦ by simpa using Set.ext_iff.mp heq (.inl a)))
    · obtain ⟨v, hv, hadj⟩ := (hdomG u₁).resolve_left hx
      have hmem : Sum.inl v ∈ (G ⊕g H).neighborSet (.inr w₂) ∩ S :=
        heq ▸ ⟨by simpa using hadj, hv⟩
      simp at hmem
    · obtain ⟨w', hw', hadj⟩ := (hdomH w₁).resolve_left hx
      have hmem : Sum.inr w' ∈ (G ⊕g H).neighborSet (.inl u₂) ∩ S :=
        heq ▸ ⟨by simpa using hadj, hw'⟩
      simp at hmem
    · exact congrArg Sum.inr
        (hlocH hx hy (Set.ext fun b ↦ by simpa using Set.ext_iff.mp heq (.inr b)))
  · rcases x with u | w
    · exact (hdomG u).imp id fun ⟨v, hv, hadj⟩ ↦ ⟨.inl v, hv, by simpa using hadj⟩
    · exact (hdomH w).imp id fun ⟨w', hw', hadj⟩ ↦ ⟨.inr w', hw', by simpa using hadj⟩

/-- Additivity of the locating-domination number over disjoint graph sums:
$\gamma_L(G \oplus H) = \gamma_L(G) + \gamma_L(H)$. -/
theorem locatingDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) : (G ⊕g H).locatingDominationNumber =
      G.locatingDominationNumber + H.locatingDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := G.exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
    obtain ⟨S₂, hS₂, hcard₂⟩ := H.exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
    have hld : (G ⊕g H).IsLocatingDominatingSet
        ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isLocatingDominatingSet_sum_iff]
      refine ⟨?_, ?_⟩ <;> [convert hS₁; convert hS₂] <;> ext <;> simp
    exact ((G ⊕g H).locatingDominationNumber_le_of_isLocatingDominatingSet hld).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ :=
      (G ⊕g H).exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
    have hLR := (isLocatingDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    have hL : Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp
    have hR : Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp
    rw [hL, hR] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (G.locatingDominationNumber_le_of_isLocatingDominatingSet hLR.1)
      (H.locatingDominationNumber_le_of_isLocatingDominatingSet hLR.2)

/-- The locating number of a finite complete graph `⊤` is `|V| - 1`. -/
@[simp]
theorem locatingNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).locatingNumber = Fintype.card V - 1 := by
  refine le_antisymm (⊤ : SimpleGraph V).locatingNumber_le_card_sub_one ?_
  classical
  obtain ⟨S, hS, hcard⟩ := (⊤ : SimpleGraph V).exists_isLocatingSet_card_eq_locatingNumber
  rw [← hcard]
  have hcompl : (Sᶜ : Finset V).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
    rw [Finset.mem_compl] at hu hv
    refine hS hu hv (Set.ext fun x ↦ ?_)
    by_cases hx : x ∈ S
    · simp only [Set.mem_inter_iff, mem_neighborSet, top_adj, Finset.mem_coe, hx, and_true]
      exact ⟨fun _ h ↦ hv (h ▸ hx), fun _ h ↦ hu (h ▸ hx)⟩
    · simp [hx]
  have := Finset.card_add_card_compl S; omega

/-- The locating-domination number of a finite complete graph `⊤` on a nontrivial vertex type
(`|V| ≥ 2`) is `|V| - 1`. -/
@[simp]
theorem locatingDominationNumber_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).locatingDominationNumber = Fintype.card V - 1 := by
  refine le_antisymm ?_
    (locatingNumber_top (V := V) ▸ (⊤ : SimpleGraph V).locatingNumber_le_locatingDominationNumber)
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  let S : Finset V := Finset.univ.erase u
  have hcoe : (S : Set V) = ({u}ᶜ : Set V) := by ext; simp [S]
  have hdom : (⊤ : SimpleGraph V).IsDominatingSet (S : Set V) :=
    isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ by
      have hwu : w = u := by simpa [hcoe] using hw
      exact hwu ▸ ⟨v, by simp [S, huv.symm], by simp [huv]⟩
  exact ((⊤ : SimpleGraph V).locatingDominationNumber_le_of_isLocatingDominatingSet
    ⟨hcoe ▸ (⊤ : SimpleGraph V).isLocatingSet_compl_singleton u, hdom⟩).trans_eq
    (by simp [S, Finset.card_erase_of_mem])

/-- The locating number of a finite edgeless graph `⊥` is `|V| - 1`. -/
@[simp]
theorem locatingNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).locatingNumber = Fintype.card V - 1 := by
  refine le_antisymm (⊥ : SimpleGraph V).locatingNumber_le_card_sub_one ?_
  classical
  obtain ⟨S, hS, hcard⟩ := (⊥ : SimpleGraph V).exists_isLocatingSet_card_eq_locatingNumber
  rw [← hcard]
  have hcompl : (Sᶜ : Finset V).card ≤ 1 := Finset.card_le_one.mpr fun u hu v hv ↦ by
    rw [Finset.mem_compl] at hu hv; exact hS hu hv (by simp)
  have := Finset.card_add_card_compl S; omega

/-- The locating-domination number of a finite edgeless graph `⊥` is `|V|`. -/
@[simp]
theorem locatingDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).locatingDominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).locatingDominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ :=
    (⊥ : SimpleGraph V).exists_isLocatingDominatingSet_card_eq_locatingDominationNumber
  have huniv : S = Finset.univ := Finset.ext fun v ↦ ⟨fun _ ↦ Finset.mem_univ v, fun _ ↦ by
    rcases isDominatingSet_iff.mp hS.isDominatingSet v with hv | ⟨_, _, hadj⟩
    · exact hv
    · simp at hadj⟩
  rw [← hcard, huniv, Finset.card_univ]

private lemma isLocatingDominatingSet_pathGraph_four_ends :
    (pathGraph 4).IsLocatingDominatingSet (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  refine ⟨isLocatingSet_iff_distinguishes.mpr fun u hu v hv huv ↦ ?_,
    isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_⟩
  · fin_cases u <;> fin_cases v <;> simp_all only [Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue, or_true, true_or, not_true_eq_false, ne_eq]
    · exact distinguishes_iff_exists.mpr ⟨0, by simp, by simp [pathGraph_adj]⟩
    · exact distinguishes_iff_exists.mpr ⟨0, by simp, by simp [pathGraph_adj]⟩
  · fin_cases u <;> simp_all only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, or_true,
      true_or, not_true_eq_false]
    · exact ⟨0, by simp, pathGraph_adj.mpr (Or.inr rfl)⟩
    · exact ⟨3, by simp, pathGraph_adj.mpr (Or.inl rfl)⟩

private lemma two_le_locatingNumber_pathGraph_four : 2 ≤ (pathGraph 4).locatingNumber := by
  obtain ⟨S, hS, hcard⟩ := (pathGraph 4).exists_isLocatingSet_card_eq_locatingNumber
  rw [← hcard]
  by_contra hlt
  have hle : #S ≤ 1 := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, isLocatingSet_empty_iff_subsingleton] at hS
    exact absurd (hS.elim (0 : Fin 4) 1) (by decide)
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.coe_singleton, isLocatingSet_iff_distinguishes] at hS
    fin_cases x
    · exact hS (u := 2) (by simp) (v := 3) (by simp) (by decide) (by simp [pathGraph_adj])
    · exact hS (u := 0) (by simp) (v := 2) (by simp) (by decide) (by ext y; simp [pathGraph_adj])
    · exact hS (u := 1) (by simp) (v := 3) (by simp) (by decide) (by ext y; simp [pathGraph_adj])
    · exact hS (u := 0) (by simp) (v := 1) (by simp) (by decide) (by simp [pathGraph_adj])

private lemma locatingDominationNumber_pathGraph_four_le_two :
    (pathGraph 4).locatingDominationNumber ≤ 2 :=
  ((pathGraph 4).locatingDominationNumber_le_of_isLocatingDominatingSet
    isLocatingDominatingSet_pathGraph_four_ends).trans (by decide)

/-- The locating number of `pathGraph 4` is `2`. -/
theorem locatingNumber_pathGraph_four : (pathGraph 4).locatingNumber = 2 :=
  le_antisymm
    ((pathGraph 4).locatingNumber_le_locatingDominationNumber.trans
      locatingDominationNumber_pathGraph_four_le_two)
    two_le_locatingNumber_pathGraph_four

/-- The locating-domination number of `pathGraph 4` is `2`. -/
theorem locatingDominationNumber_pathGraph_four : (pathGraph 4).locatingDominationNumber = 2 :=
  le_antisymm locatingDominationNumber_pathGraph_four_le_two
    (two_le_locatingNumber_pathGraph_four.trans
      (pathGraph 4).locatingNumber_le_locatingDominationNumber)

end Invariants

/-! ### 3. Locating Bipartitions and the Location-Domination Conjecture -/

section Conjecture

variable {V W : Type*}

/-- A graph `G` admits a **locating bipartition** if `V` splits into complementary locating sets
`X` and `Xᶜ`. -/
def HasLocatingBipartition (G : SimpleGraph V) : Prop :=
  ∃ X : Set V, G.IsLocatingSet X ∧ G.IsLocatingSet Xᶜ

theorem hasLocatingBipartition_def (G : SimpleGraph V) :
    G.HasLocatingBipartition = ∃ X : Set V, G.IsLocatingSet X ∧ G.IsLocatingSet Xᶜ := by rfl

@[grind =]
theorem hasLocatingBipartition_iff {G : SimpleGraph V} :
    G.HasLocatingBipartition ↔ ∃ X : Set V, G.IsLocatingSet X ∧ G.IsLocatingSet Xᶜ := Iff.rfl

private lemma Iso.compl_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (S : Set V) :
    ((e : V → W) '' S)ᶜ = (e : V → W) '' Sᶜ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y; simp [e.injective.eq_iff]

/-- Having a locating bipartition is invariant under graph isomorphism. -/
theorem Iso.hasLocatingBipartition_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasLocatingBipartition ↔ H.HasLocatingBipartition := by
  refine ⟨fun ⟨X, hX, hXc⟩ ↦ ⟨e '' X, e.isLocatingSet_image_iff.mpr hX, ?_⟩,
    fun ⟨Y, hY, hYc⟩ ↦ ⟨e.symm '' Y, e.symm.isLocatingSet_image_iff.mpr hY, ?_⟩⟩
  · rw [e.compl_image]; exact e.isLocatingSet_image_iff.mpr hXc
  · rw [e.symm.compl_image]; exact e.symm.isLocatingSet_image_iff.mpr hYc

/-- Every finite graph with a locating bipartition satisfies $2 \ln(G) \le |V|$. -/
theorem HasLocatingBipartition.two_mul_locatingNumber_le [Fintype V] {G : SimpleGraph V}
    (h : G.HasLocatingBipartition) : 2 * G.locatingNumber ≤ Fintype.card V := by
  classical
  obtain ⟨X, hX, hXc⟩ := h
  let S : Finset V := X.toFinset
  have h1 := G.locatingNumber_le_of_isLocatingSet (S := S) (by simpa [S] using hX)
  have h2 := G.locatingNumber_le_of_isLocatingSet (S := Sᶜ)
    (by simpa [S, Finset.coe_compl] using hXc)
  have := Finset.card_add_card_compl S; omega

/-- The `4`-vertex path graph `pathGraph 4` admits a locating bipartition (`{0, 3}` and
`{1, 2}`). -/
theorem hasLocatingBipartition_pathGraph_four : (pathGraph 4).HasLocatingBipartition := by
  refine ⟨(({0, 3} : Finset (Fin 4)) : Set (Fin 4)),
    isLocatingDominatingSet_pathGraph_four_ends.isLocatingSet, ?_⟩
  have hcompl : (({0, 3} : Finset (Fin 4)) : Set (Fin 4))ᶜ = ({1, 2} : Set (Fin 4)) := by
    ext i; fin_cases i <;> simp
  rw [hcompl, isLocatingSet_iff_distinguishes]
  intro u hu v hv huv
  fin_cases u <;> fin_cases v <;> simp_all only [Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, or_true, true_or, not_true_eq_false,
    ne_eq]
  · exact distinguishes_iff_exists.mpr ⟨1, by simp, by simp [pathGraph_adj]⟩
  · exact distinguishes_iff_exists.mpr ⟨1, by simp, by simp [pathGraph_adj]⟩

/-- The half-order upper bound $2 \gamma_L(G) \le |V|$ for a finite graph `G`. -/
def LocationDominationBoundFor [Fintype V] (G : SimpleGraph V) : Prop :=
  2 * G.locatingDominationNumber ≤ Fintype.card V

theorem locationDominationBoundFor_def [Fintype V] (G : SimpleGraph V) :
    G.LocationDominationBoundFor = (2 * G.locatingDominationNumber ≤ Fintype.card V) := by rfl

@[simp, grind =]
theorem locationDominationBoundFor_iff [Fintype V] {G : SimpleGraph V} :
    G.LocationDominationBoundFor ↔ 2 * G.locatingDominationNumber ≤ Fintype.card V := Iff.rfl

private def comapSymmIso {α β : Type*} (G : SimpleGraph α) (e : α ≃ β) :
    G ≃g G.comap e.symm where
  toEquiv := e
  map_rel_iff' := by intro a b; simp

/-- The **Location-Domination Conjecture** (Garijo–González–Márquez, 2014;
Foucaud–Henning–Löwenstein–Sasse, 2016): every finite twin-free graph without isolated vertices
satisfies $2 \gamma_L(G) \le |V|$. -/
def LocationDominationConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    G.IsTwinFreeGraph → (∀ v, (G.neighborSet v).Nonempty) → G.LocationDominationBoundFor

theorem locationDominationConjecture_def :
    LocationDominationConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsTwinFreeGraph → (∀ v, (G.neighborSet v).Nonempty) →
          G.LocationDominationBoundFor := by rfl

@[simp, grind =]
theorem locationDominationConjecture_iff :
    LocationDominationConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsTwinFreeGraph → (∀ v, (G.neighborSet v).Nonempty) → G.LocationDominationBoundFor :=
  Iff.rfl

/-- Universe-polymorphic transfer of `SimpleGraph.LocationDominationConjecture` from `Fin n` to
arbitrary finite vertex types. -/
theorem LocationDominationConjecture.apply (hconj : LocationDominationConjecture) {V : Type*}
    [Fintype V] {G : SimpleGraph V} (hG : G.IsTwinFreeGraph)
    (hiso : ∀ v, (G.neighborSet v).Nonempty) : G.LocationDominationBoundFor := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let iso : G ≃g G.comap e.symm := comapSymmIso G e
  have hne : ∀ w : Fin (Fintype.card V), ((G.comap e.symm).neighborSet w).Nonempty := fun w ↦ by
    obtain ⟨u, hu⟩ := hiso (e.symm w); exact ⟨e u, by simpa using hu⟩
  have hbound := hconj (Fintype.card V) (G.comap e.symm) (iso.isTwinFreeGraph_iff.mp hG) hne
  rwa [locationDominationBoundFor_iff, ← iso.locatingDominationNumber_eq, Fintype.card_fin]
    at hbound

/-- The unrestricted variant of the Location-Domination Conjecture omitting the
no-isolated-vertices hypothesis. -/
def UnrestrictedLocationDominationConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTwinFreeGraph → G.LocationDominationBoundFor

theorem unrestrictedLocationDominationConjecture_def :
    UnrestrictedLocationDominationConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.IsTwinFreeGraph → G.LocationDominationBoundFor := by rfl

@[simp, grind =]
theorem unrestrictedLocationDominationConjecture_iff :
    UnrestrictedLocationDominationConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTwinFreeGraph → G.LocationDominationBoundFor :=
  Iff.rfl

/-- `UnrestrictedLocationDominationConjecture` implies `LocationDominationConjecture`. -/
theorem UnrestrictedLocationDominationConjecture.locationDominationConjecture
    (h : UnrestrictedLocationDominationConjecture) : LocationDominationConjecture :=
  fun n G hG _ ↦ h n G hG

/-- The `5`-vertex twin-free graph $K_1 \oplus P_4$ has locating-domination number `3`. -/
theorem locatingDominationNumber_unit_sum_pathGraph_four :
    ((⊥ : SimpleGraph Unit) ⊕g pathGraph 4).locatingDominationNumber = 3 := by
  rw [locatingDominationNumber_sum, locatingDominationNumber_bot,
    locatingDominationNumber_pathGraph_four]; rfl

/-- Sharpness of the isolate-free hypothesis in `SimpleGraph.LocationDominationConjecture`:
`UnrestrictedLocationDominationConjecture` is false, refuted at `n = 5` by transporting
$K_1 \oplus P_4$ (`(⊥ : SimpleGraph Unit) ⊕g pathGraph 4`, which is twin-free with
$\gamma_L = 3 > 5/2$) to `Fin 5`. -/
theorem not_unrestrictedLocationDominationConjecture :
    ¬ UnrestrictedLocationDominationConjecture := by
  intro hconj
  let G₀ : SimpleGraph (Unit ⊕ Fin 4) := (⊥ : SimpleGraph Unit) ⊕g pathGraph 4
  have htf₀ : G₀.IsTwinFreeGraph :=
    isTwinFreeGraph_sum_bot_of_subsingleton (isTwinFreeGraph_pathGraph (by omega))
      (neighborSet_pathGraph_nonempty (by omega))
  let e : Unit ⊕ Fin 4 ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp)
  let iso : G₀ ≃g G₀.comap e.symm := comapSymmIso G₀ e
  have hbound := hconj 5 (G₀.comap e.symm) (iso.isTwinFreeGraph_iff.mp htf₀)
  rw [locationDominationBoundFor_iff, ← iso.locatingDominationNumber_eq,
    locatingDominationNumber_unit_sum_pathGraph_four, Fintype.card_fin] at hbound
  omega

end Conjecture

end SimpleGraph
