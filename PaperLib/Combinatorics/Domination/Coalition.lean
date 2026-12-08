module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Graph Coalitions and Restrained Coalition Partitions

Reusable Layer-3 combinatorics for dominating coalitions, coalition partitions, coalition graphs,
the coalition number $C(G)$ (including the sharp bound $C(G) \le 6$ for graphs with
$\Delta(G) \le 2$), restrained dominating sets and restrained domination number $\gamma_r(G)$, and
restrained dominating coalitions, RD-partitions, RD-coalition graphs, and the restrained coalition
number $C_r(G)$ on canonical Mathlib `SimpleGraph` carriers.

## Main declarations

- **Dominating coalitions and coalition partitions**: `SimpleGraph.IsCoalition`,
  `SimpleGraph.isCoalition_def`, `SimpleGraph.isCoalition_iff`,
  `SimpleGraph.IsCoalition.disjoint_sets`, `SimpleGraph.IsCoalition.not_isDominatingSet_left`,
  `SimpleGraph.IsCoalition.not_isDominatingSet_right`,
  `SimpleGraph.IsCoalition.isDominatingSet_union`, `SimpleGraph.IsCoalition.symm`,
  `SimpleGraph.IsCoalition.ne`, `SimpleGraph.IsCoalition.disjoint`,
  `SimpleGraph.Iso.isCoalition_image_iff`, `SimpleGraph.decidableIsCoalitionCoe`,
  `SimpleGraph.Iso.mapFinpartition`, `SimpleGraph.IsCoalitionPartition`,
  `SimpleGraph.isCoalitionPartition_def`, `SimpleGraph.isCoalitionPartition_iff`,
  `SimpleGraph.Iso.isCoalitionPartition_map_iff`, `SimpleGraph.exists_isCoalitionPartition`,
  `SimpleGraph.two_le_card_parts_of_isCoalitionPartition`, `SimpleGraph.coalitionNumber`,
  `SimpleGraph.coalitionNumber_def`,
  `SimpleGraph.exists_isCoalitionPartition_card_eq_coalitionNumber`,
  `SimpleGraph.card_le_coalitionNumber_of_isCoalitionPartition`,
  `SimpleGraph.coalitionNumber_le_card`, `SimpleGraph.two_le_coalitionNumber_of_two_le_card`,
  `SimpleGraph.coalitionNumber_top`, `SimpleGraph.Iso.coalitionNumber_eq`,
  `SimpleGraph.coalitionGraph`, `SimpleGraph.coalitionGraph_adj_iff`,
  `SimpleGraph.Iso.coalitionGraphIso`, `SimpleGraph.coalitionNumber_le_six_of_maxDegree_le_two`.
- **Restrained dominating sets and RD-partitions**: `SimpleGraph.IsRestrainedDominatingSet`,
  `SimpleGraph.isRestrainedDominatingSet_def`, `SimpleGraph.isRestrainedDominatingSet_iff`,
  `SimpleGraph.IsRestrainedDominatingSet.isDominatingSet`,
  `SimpleGraph.isRestrainedDominatingSet_univ`, `SimpleGraph.isRestrainedDominatingSet_empty_iff`,
  `SimpleGraph.Iso.isRestrainedDominatingSet_image_iff`,
  `SimpleGraph.decidableIsRestrainedDominatingSetCoe`,
  `SimpleGraph.mem_of_degree_eq_one_of_isRestrainedDominatingSet`,
  `SimpleGraph.restrainedDominationNumber`, `SimpleGraph.restrainedDominationNumber_def`,
  `SimpleGraph.exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber`,
  `SimpleGraph.restrainedDominationNumber_le_of_isRestrainedDominatingSet`,
  `SimpleGraph.restrainedDominationNumber_le_card`,
  `SimpleGraph.one_le_restrainedDominationNumber_of_nonempty`,
  `SimpleGraph.dominationNumber_le_restrainedDominationNumber`,
  `SimpleGraph.Iso.restrainedDominationNumber_eq`, `SimpleGraph.IsRDCoalition`,
  `SimpleGraph.isRDCoalition_def`, `SimpleGraph.isRDCoalition_iff`,
  `SimpleGraph.IsRDCoalition.disjoint_sets`,
  `SimpleGraph.IsRDCoalition.not_isRestrainedDominatingSet_left`,
  `SimpleGraph.IsRDCoalition.not_isRestrainedDominatingSet_right`,
  `SimpleGraph.IsRDCoalition.isRestrainedDominatingSet_union`, `SimpleGraph.IsRDCoalition.symm`,
  `SimpleGraph.IsRDCoalition.ne`, `SimpleGraph.IsRDCoalition.disjoint`,
  `SimpleGraph.Iso.isRDCoalition_image_iff`,
  `SimpleGraph.decidableIsRDCoalitionCoe`, `SimpleGraph.IsRDPartition`,
  `SimpleGraph.isRDPartition_def`, `SimpleGraph.isRDPartition_iff`,
  `SimpleGraph.Iso.isRDPartition_map_iff`, `SimpleGraph.exists_isRDPartition`,
  `SimpleGraph.restrainedCoalitionNumber`, `SimpleGraph.restrainedCoalitionNumber_def`,
  `SimpleGraph.exists_isRDPartition_card_eq_restrainedCoalitionNumber`,
  `SimpleGraph.card_le_restrainedCoalitionNumber_of_isRDPartition`,
  `SimpleGraph.restrainedCoalitionNumber_le_card`,
  `SimpleGraph.two_le_restrainedCoalitionNumber_of_two_le_card`,
  `SimpleGraph.restrainedCoalitionNumber_top`, `SimpleGraph.Iso.restrainedCoalitionNumber_eq`,
  `SimpleGraph.restrainedCoalitionGraph`, `SimpleGraph.restrainedCoalitionGraph_adj_iff`,
  `SimpleGraph.Iso.restrainedCoalitionGraphIso`.
- **Nontrivial witnesses**: `SimpleGraph.isDominatingSet_top_fin_two_zero`,
  `SimpleGraph.not_isRestrainedDominatingSet_top_fin_two_zero`,
  `SimpleGraph.restrainedDominationNumber_top_fin_two`, `SimpleGraph.coalitionNumber_top_fin_two`,
  `SimpleGraph.restrainedCoalitionNumber_top_fin_two`,
  `SimpleGraph.isRestrainedDominatingSet_top_fin_three_zero`,
  `SimpleGraph.restrainedDominationNumber_top_fin_three`,
  `SimpleGraph.coalitionNumber_top_fin_three`,
  `SimpleGraph.restrainedCoalitionNumber_top_fin_three`,
  `SimpleGraph.restrainedDominationNumber_cycleGraph_four`,
  `SimpleGraph.isCoalition_cycleGraph_four_zero_two`,
  `SimpleGraph.not_isCoalition_cycleGraph_six_overlap`,
  `SimpleGraph.not_isRDCoalition_cycleGraph_four_zero_two`,
  `SimpleGraph.not_isRDCoalition_top_fin_three_overlap`,
  `SimpleGraph.isRDCoalition_cycleGraph_four_zero_one`,
  `SimpleGraph.coalitionNumber_cycleGraph_four`,
  `SimpleGraph.restrainedCoalitionNumber_cycleGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Dominating Coalitions, Coalition Partitions, and Coalition Number -/

section Coalitions

variable {V W : Type*}

/-- Two disjoint vertex sets `A` and `B` form a **coalition** in `G` if neither `A` nor `B`
dominates `G` individually, while their union `A ∪ B` dominates `G`. -/
def IsCoalition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ G.IsDominatingSet A ∧ ¬ G.IsDominatingSet B ∧ G.IsDominatingSet (A ∪ B)

lemma isCoalition_def (G : SimpleGraph V) (A B : Set V) :
    G.IsCoalition A B =
      (Disjoint A B ∧ ¬ G.IsDominatingSet A ∧ ¬ G.IsDominatingSet B ∧
        G.IsDominatingSet (A ∪ B)) := rfl

@[simp, grind =]
lemma isCoalition_iff (G : SimpleGraph V) (A B : Set V) :
    G.IsCoalition A B ↔
      Disjoint A B ∧ ¬ G.IsDominatingSet A ∧ ¬ G.IsDominatingSet B ∧
        G.IsDominatingSet (A ∪ B) := Iff.rfl

lemma IsCoalition.disjoint_sets {G : SimpleGraph V} {A B : Set V} (h : G.IsCoalition A B) :
    Disjoint A B := h.1

lemma IsCoalition.not_isDominatingSet_left {G : SimpleGraph V} {A B : Set V}
    (h : G.IsCoalition A B) : ¬ G.IsDominatingSet A := h.2.1

lemma IsCoalition.not_isDominatingSet_right {G : SimpleGraph V} {A B : Set V}
    (h : G.IsCoalition A B) : ¬ G.IsDominatingSet B := h.2.2.1

lemma IsCoalition.isDominatingSet_union {G : SimpleGraph V} {A B : Set V}
    (h : G.IsCoalition A B) : G.IsDominatingSet (A ∪ B) := h.2.2.2

lemma IsCoalition.symm {G : SimpleGraph V} {A B : Set V} (h : G.IsCoalition A B) :
    G.IsCoalition B A := ⟨h.1.symm, h.2.2.1, h.2.1, Set.union_comm A B ▸ h.2.2.2⟩

lemma IsCoalition.ne {G : SimpleGraph V} {A B : Set V} (h : G.IsCoalition A B) : A ≠ B := by
  intro heq; subst heq; exact h.2.1 (by simpa using h.2.2.2)

/-- Finite vertex sets forming a coalition in `G` are disjoint. -/
lemma IsCoalition.disjoint {G : SimpleGraph V} {A B : Finset V}
    (h : G.IsCoalition (A : Set V) (B : Set V)) : Disjoint A B :=
  Finset.disjoint_coe.mp h.1

lemma Iso.isCoalition_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : Set V) : H.IsCoalition (e '' A) (e '' B) ↔ G.IsCoalition A B := by
  simp only [isCoalition_iff, ← Set.image_union, e.isDominatingSet_image_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h ↦ Set.disjoint_left.mpr fun x hxA hxB ↦
      Set.disjoint_left.mp h (Set.mem_image_of_mem e hxA) (Set.mem_image_of_mem e hxB),
    fun h ↦ Set.disjoint_left.mpr fun _ ⟨x, hxA, hxEq⟩ ⟨y, hxB, heq⟩ ↦
      Set.disjoint_left.mp h hxA (e.injective (heq.trans hxEq.symm) ▸ hxB)⟩

/-- Decidability of the coalition predicate on finsets of a finite decidable graph. -/
instance decidableIsCoalitionCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : Decidable (G.IsCoalition (A : Set V) (B : Set V)) :=
  decidable_of_iff'
    (Disjoint A B ∧ ¬ G.IsDominatingSet (A : Set V) ∧ ¬ G.IsDominatingSet (B : Set V) ∧
      G.IsDominatingSet ((A ∪ B : Finset V) : Set V))
    (by simp [isCoalition_iff, Finset.coe_union])

/-- Transport a partition of `Finset.univ : Finset V` along a graph isomorphism `e : G ≃g H`. -/
def Iso.mapFinpartition [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) : Finpartition (Finset.univ : Finset W) :=
  (π.map
    { toEquiv := Equiv.finsetCongr e.toEquiv
      map_rel_iff' := Finset.map_subset_map }).copy (Finset.map_univ_equiv e.toEquiv)

@[simp]
lemma Iso.parts_mapFinpartition [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    (e.mapFinpartition π).parts =
      π.parts.map (Finset.mapEmbedding e.toEquiv.toEmbedding).toEmbedding := rfl

lemma Iso.mem_parts_mapFinpartition_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) (B : Finset W) :
    B ∈ (e.mapFinpartition π).parts ↔ ∃ A ∈ π.parts, A.map e.toEquiv.toEmbedding = B := by
  simp [Iso.parts_mapFinpartition]

lemma Iso.card_parts_mapFinpartition [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    (e.mapFinpartition π).parts.card = π.parts.card := by simp [Iso.parts_mapFinpartition]

@[simp]
lemma Iso.symm_mapFinpartition [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    e.symm.mapFinpartition (e.mapFinpartition π) = π := by
  ext B
  simp only [Iso.parts_mapFinpartition, Finset.mem_map]
  refine ⟨?_, fun hB ↦ ⟨B.map e.toEquiv.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, hAB⟩
    have heq : (A.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = A := by
      rw [Finset.map_map]; ext v; simp
    rw [← hAB]; change (A.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding ∈ π.parts
    rwa [heq]
  · change (B.map e.toEquiv.toEmbedding).map e.symm.toEquiv.toEmbedding = B
    rw [Finset.map_map]; ext v; simp

/-- A finite vertex partition `π` of `G` is a **coalition partition** if every non-dominating part
forms a coalition with some part of `π` and every dominating part is a singleton. -/
def IsCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  (∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V) →
      ∃ B ∈ π.parts, G.IsCoalition (A : Set V) (B : Set V)) ∧
    (∀ A ∈ π.parts, G.IsDominatingSet (A : Set V) → A.card = 1)

lemma isCoalitionPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsCoalitionPartition π =
      ((∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V) →
          ∃ B ∈ π.parts, G.IsCoalition (A : Set V) (B : Set V)) ∧
        (∀ A ∈ π.parts, G.IsDominatingSet (A : Set V) → A.card = 1)) := rfl

@[simp, grind =]
lemma isCoalitionPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsCoalitionPartition π ↔
      (∀ A ∈ π.parts, ¬ G.IsDominatingSet (A : Set V) →
          ∃ B ∈ π.parts, G.IsCoalition (A : Set V) (B : Set V)) ∧
        (∀ A ∈ π.parts, G.IsDominatingSet (A : Set V) → A.card = 1) := Iff.rfl

private lemma isCoalitionPartition_map_imp [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π) :
    H.IsCoalitionPartition (e.mapFinpartition π) := by
  rw [isCoalitionPartition_iff]
  refine ⟨fun B hB hnB ↦ ?_, fun B hB hdomB ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.isDominatingSet_image_iff] at hnB
    obtain ⟨C, hC, hcoal⟩ := hπ.1 A hA hnB
    refine ⟨C.map e.toEquiv.toEmbedding, (e.mem_parts_mapFinpartition_iff π _).mpr ⟨C, hC, rfl⟩, ?_⟩
    simpa [Finset.coe_map] using (e.isCoalition_image_iff (A : Set V) (C : Set V)).mpr hcoal
  · obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.isDominatingSet_image_iff] at hdomB
    simpa using hπ.2 A hA hdomB

lemma Iso.isCoalitionPartition_map_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    H.IsCoalitionPartition (e.mapFinpartition π) ↔ G.IsCoalitionPartition π :=
  ⟨fun h ↦ by simpa [e.symm_mapFinpartition] using isCoalitionPartition_map_imp e.symm h,
    isCoalitionPartition_map_imp e⟩

private lemma merge_finpartition_exists [DecidableEq V] {s : Finset V} (σ : Finpartition s)
    {A B : Finset V} (hA : A ∈ σ.parts) (hB : B ∈ σ.parts) (hAB : A ≠ B) :
    ∃ σ' : Finpartition s,
      σ'.parts = insert (A ∪ B) ((σ.parts.erase A).erase B) ∧ σ'.parts.card < σ.parts.card := by
  have hdisjAB : Disjoint A B := σ.disjoint hA hB hAB
  have hneA : A.Nonempty := σ.nonempty_of_mem_parts hA
  have hnot : A ∪ B ∉ (σ.parts.erase A).erase B := by
    intro hmem
    have hmem' : A ∪ B ∈ σ.parts := Finset.erase_subset _ _ (Finset.erase_subset _ _ hmem)
    have hne : A ∪ B ≠ A := fun heq ↦ σ.ne_empty hB <| by
      simpa [Finset.inter_eq_right.mpr (heq ▸ Finset.subset_union_right)] using
        Finset.disjoint_iff_inter_eq_empty.mp hdisjAB
    have hdisj : Disjoint (A ∪ B) A := σ.disjoint hmem' hA hne
    exact hneA.ne_empty (Finset.eq_empty_of_forall_notMem fun x hx ↦
      (Finset.disjoint_left.mp hdisj) (Finset.mem_union_left B hx) hx)
  refine ⟨{
    parts := insert (A ∪ B) ((σ.parts.erase A).erase B)
    supIndep := by
      rw [Finset.supIndep_iff_pairwiseDisjoint]
      intro X hX Y hY hXY
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase,
        ne_eq] at hX hY
      rcases hX with rfl | ⟨hXB, hXA, hXσ⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYσ⟩
      · exact absurd rfl hXY
      · exact Finset.disjoint_union_left.mpr
          ⟨σ.disjoint hA hYσ (Ne.symm hYA), σ.disjoint hB hYσ (Ne.symm hYB)⟩
      · exact Finset.disjoint_union_right.mpr
          ⟨σ.disjoint hXσ hA hXA, σ.disjoint hXσ hB hXB⟩
      · exact σ.disjoint hXσ hYσ hXY
    sup_parts := by
      rw [Finset.sup_insert, id_eq]
      have hB' : B ∈ σ.parts.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
      have hsupB : B ∪ ((σ.parts.erase A).erase B).sup id = (σ.parts.erase A).sup id := by
        simpa [id_eq] using (Finset.sup_insert (s := (σ.parts.erase A).erase B) (b := B)
          (f := id)).symm.trans (by rw [Finset.insert_erase hB'])
      have hsupA : A ∪ (σ.parts.erase A).sup id = s := by
        simpa [id_eq] using (Finset.sup_insert (s := σ.parts.erase A) (b := A)
          (f := id)).symm.trans (by rw [Finset.insert_erase hA, σ.sup_parts])
      change (A ∪ B) ∪ ((σ.parts.erase A).erase B).sup id = s
      rw [Finset.union_assoc, hsupB, hsupA]
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_insert, Finset.mem_erase, ne_eq, not_or, not_and]
      exact ⟨fun heq ↦ hneA.ne_empty (Finset.subset_empty.mp (heq ▸ Finset.subset_union_left)),
        fun _ _ h ↦ σ.bot_notMem h⟩ }, rfl, ?_⟩
  rw [Finset.card_insert_of_notMem hnot]
  have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hAB.symm, hB⟩)
  have hc2 := Finset.card_erase_add_one hA
  omega

/-- Every finite simple graph admits a coalition partition. -/
theorem exists_isCoalitionPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V), G.IsCoalitionPartition π := by
  classical
  let U : Finset V := Finset.univ.filter fun u : V ↦ G.IsDominatingSet ({u} : Set V)
  let R : Finset V := Finset.univ \ U
  by_cases hR : R = ∅
  · refine ⟨⊥, fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have huU : u ∈ U := by
        by_contra hu
        exact Finset.notMem_empty u (hR ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩)
      exact absurd (Finset.mem_filter.mp huU).2 (by simpa using hnA)
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
    have hRdom : G.IsDominatingSet (R : Set V) := by
      refine isDominatingSet_iff.mpr fun x ↦ or_iff_not_imp_left.mpr fun hx ↦ ?_
      have hxU : x ∈ U := by simpa [R] using (show x ∉ R by simpa using hx)
      obtain ⟨r, hr⟩ := hRne
      have hrx : r ∉ ({x} : Set V) := fun h ↦ hx (h ▸ hr)
      obtain ⟨y, hy, hadj⟩ :=
        (isDominatingSet_iff.mp (Finset.mem_filter.mp hxU).2 r).resolve_left hrx
      exact ⟨r, hr, (by simpa using hy : y = x) ▸ hadj.symm⟩
    let ℱ : Finset (Finpartition R) :=
      Finset.univ.filter fun σ : Finpartition R ↦ ∀ A ∈ σ.parts, ¬ G.IsDominatingSet (A : Set V)
    have hbotℱ : (⊥ : Finpartition R) ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun A hA ↦ by
      obtain ⟨r, hrR, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      simpa [U] using (Finset.mem_sdiff.mp hrR).2⟩
    obtain ⟨σ, hσℱ, hσmin⟩ := ℱ.exists_min_image (fun τ : Finpartition R ↦ τ.parts.card) ⟨⊥, hbotℱ⟩
    have hσnondom : ∀ A ∈ σ.parts, ¬ G.IsDominatingSet (A : Set V) := (Finset.mem_filter.mp hσℱ).2
    have hσcoal : ∀ A ∈ σ.parts, ∃ B ∈ σ.parts, G.IsCoalition (A : Set V) (B : Set V) := by
      intro A hA; by_contra hnone; push Not at hnone
      have h1 : σ.parts.card ≠ 1 := fun hc ↦ by
        obtain ⟨A', hA'⟩ := Finset.card_eq_one.mp hc
        exact hσnondom A' (by simp [hA']) ((by simpa [hA'] using σ.sup_parts : A' = R) ▸ hRdom)
      have hpos : 0 < σ.parts.card := Finset.card_pos.mpr ⟨A, hA⟩
      obtain ⟨X, hX, Y, hY, hXY⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.parts.card)
      obtain ⟨B, hB, hBA⟩ : ∃ B ∈ σ.parts, B ≠ A :=
        if hXA : X = A then ⟨Y, hY, fun heq ↦ hXY (hXA.trans heq.symm)⟩ else ⟨X, hX, hXA⟩
      obtain ⟨σ', hσ'parts, hσ'lt⟩ := merge_finpartition_exists σ hA hB hBA.symm
      have hσ'ℱ : σ' ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C hC ↦ by
        rw [hσ'parts, Finset.mem_insert] at hC
        rcases hC with rfl | hC
        · simpa [Finset.coe_union] using fun hABdom ↦
            hnone B hB ⟨Finset.disjoint_coe.mpr (σ.disjoint hA hB hBA.symm),
              hσnondom A hA, hσnondom B hB, hABdom⟩
        · exact hσnondom C (Finset.erase_subset _ _ (Finset.erase_subset _ _ hC))⟩
      exact Nat.not_lt_of_ge (hσmin σ' hσ'ℱ) hσ'lt
    let partOf : Bool → Finset V | true => R | false => U
    let POf : ∀ b : Bool, Finpartition (partOf b) | true => σ | false => ⊥
    let π : Finpartition (Finset.univ : Finset V) :=
      (Finpartition.combine (I := (Finset.univ : Finset Bool)) POf (by
        rw [Finset.supIndep_iff_pairwiseDisjoint]
        intro b₁ _ b₂ _ hb
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · exact disjoint_sdiff_self_left.symm
        · exact disjoint_sdiff_self_left
        · exact absurd rfl hb)).copy (by
        rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
          Finset.sup_insert, Finset.sup_singleton]
        simp [partOf, R])
    have hπmem : ∀ C : Finset V, C ∈ π.parts ↔ C ∈ σ.parts ∨ ∃ u ∈ U, {u} = C := by
      intro C
      simp only [π, Finpartition.copy_parts, Finpartition.combine_parts, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Bool.exists_bool, POf, Finpartition.mem_bot_iff, or_comm]
      exact Iff.rfl
    refine ⟨π, fun C hC hnC ↦ ?_, fun C hC hdomC ↦ ?_⟩
    · rcases (hπmem C).mp hC with hCσ | ⟨u, huU, rfl⟩
      · obtain ⟨B, hB, hcoal⟩ := hσcoal C hCσ; exact ⟨B, (hπmem B).mpr (Or.inl hB), hcoal⟩
      · exact absurd (Finset.mem_filter.mp huU).2 (by simpa using hnC)
    · rcases (hπmem C).mp hC with hCσ | ⟨_, _, rfl⟩
      · exact absurd hdomC (hσnondom C hCσ)
      · simp

/-- Any coalition partition of a graph on at least `2` vertices has at least `2` parts. -/
theorem two_le_card_parts_of_isCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hV : 2 ≤ Fintype.card V) (hπ : G.IsCoalitionPartition π) : 2 ≤ π.parts.card := by
  have hne : (Finset.univ : Finset V) ≠ ∅ := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  have hpos : 0 < π.parts.card := Finset.card_pos.mpr (π.parts_nonempty hne)
  by_contra hlt
  obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (by omega : π.parts.card = 1)
  have hAuniv : A = Finset.univ := by simpa [hA] using π.sup_parts
  have hcard1 : A.card = 1 := hπ.2 A (by simp [hA]) (by simp [hAuniv])
  rw [hAuniv, Finset.card_univ] at hcard1; omega

/-- The **coalition number** $C(G)$ of a finite graph `G`: the maximum cardinality of a coalition
partition of `G`. -/
noncomputable def coalitionNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k | ∃ π : Finpartition (Finset.univ : Finset V),
    G.IsCoalitionPartition π ∧ π.parts.card = k}

lemma coalitionNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.coalitionNumber =
      sSup {k | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsCoalitionPartition π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {k | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsCoalitionPartition V _ inst G π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

private lemma bddAbove_coalitionPartition_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ π.parts.card = k} :=
  ⟨Fintype.card V, fun _ ⟨π, _, hk⟩ ↦ hk ▸ π.card_parts_le_card.trans_eq Finset.card_univ⟩

/-- Every finite graph admits a coalition partition whose number of parts equals
`G.coalitionNumber`. -/
theorem exists_isCoalitionPartition_card_eq_coalitionNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ π.parts.card = G.coalitionNumber := by
  rw [coalitionNumber_def]
  obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
  exact Nat.sSup_mem
    (s := {k | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsCoalitionPartition π ∧ π.parts.card = k})
    ⟨π.parts.card, π, hπ, rfl⟩ (bddAbove_coalitionPartition_card G)

lemma card_le_coalitionNumber_of_isCoalitionPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsCoalitionPartition π) : π.parts.card ≤ G.coalitionNumber := by
  rw [coalitionNumber_def]
  exact le_csSup (bddAbove_coalitionPartition_card G) ⟨π, hπ, rfl⟩

lemma coalitionNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.coalitionNumber ≤ Fintype.card V := by
  classical
  obtain ⟨π, _, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  exact hcard ▸ π.card_parts_le_card.trans_eq Finset.card_univ

/-- Any graph on at least `2` vertices has coalition number at least `2`. -/
lemma two_le_coalitionNumber_of_two_le_card [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) : 2 ≤ G.coalitionNumber := by
  classical
  obtain ⟨π, hπ⟩ := G.exists_isCoalitionPartition
  exact (two_le_card_parts_of_isCoalitionPartition hV hπ).trans
    (card_le_coalitionNumber_of_isCoalitionPartition hπ)

/-- The coalition number of the complete graph $K_V$ equals $|V|$. -/
@[simp]
lemma coalitionNumber_top [Fintype V] : (⊤ : SimpleGraph V).coalitionNumber = Fintype.card V := by
  classical
  refine le_antisymm (⊤ : SimpleGraph V).coalitionNumber_le_card ?_
  have hbot : (⊤ : SimpleGraph V).IsCoalitionPartition ⊥ := by
    refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      refine absurd (isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ ?_) hnA
      exact ⟨u, by simp, by simpa using (show w ≠ u from by simpa using hw)⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hbot

lemma Iso.coalitionNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.coalitionNumber = H.coalitionNumber := by
  classical
  rw [coalitionNumber_def, coalitionNumber_def]; congr 1; ext k
  refine ⟨fun ⟨π, hπ, hk⟩ ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (e.isCoalitionPartition_map_iff π).mpr hπ, by simp [hk]⟩
  · exact ⟨e.symm.mapFinpartition σ, (e.symm.isCoalitionPartition_map_iff σ).mpr hσ, by simp [hk]⟩

/-- The **coalition graph** $CG(G, \pi)$ of a partition `π` of `G`: vertices are parts of `π`,
and two parts are adjacent iff they form a dominating coalition in `G`. -/
def coalitionGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : SimpleGraph π.parts where
  Adj A B := G.IsCoalition (A.1 : Set V) (B.1 : Set V)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =]
lemma coalitionGraph_adj_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) (A B : π.parts) :
    (G.coalitionGraph π).Adj A B ↔ G.IsCoalition (A.1 : Set V) (B.1 : Set V) := Iff.rfl

/-- Graph isomorphism induces an isomorphism of coalition graphs. -/
def Iso.coalitionGraphIso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.coalitionGraph π ≃g H.coalitionGraph (e.mapFinpartition π) where
  toFun A := ⟨A.1.map e.toEquiv.toEmbedding,
    (e.mem_parts_mapFinpartition_iff π _).mpr ⟨A.1, A.2, rfl⟩⟩
  invFun B := ⟨B.1.map e.symm.toEquiv.toEmbedding, by
    obtain ⟨A, hA, hAB⟩ := (e.mem_parts_mapFinpartition_iff π B.1).mp B.2
    have heq : B.1.map e.symm.toEquiv.toEmbedding = A := by
      rw [← hAB, Finset.map_map]; ext v; simp
    rw [heq]; exact hA⟩
  left_inv A := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext v; simp
  right_inv B := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext w; simp
  map_rel_iff' {A B} := by
    simp only [coalitionGraph_adj_iff, Equiv.coe_fn_mk, Finset.coe_map, Equiv.coe_toEmbedding]
    exact e.isCoalition_image_iff (A.1 : Set V) (B.1 : Set V)

lemma Iso.coalitionGraphIso_apply [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) (A : π.parts) :
    ((e.coalitionGraphIso π A : (e.mapFinpartition π).parts) : Finset W) =
      A.1.map e.toEquiv.toEmbedding := rfl

private noncomputable def closedNeighborParts [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) (v : V) : Finset π.parts := by
  classical
  exact Finset.univ.filter fun Q : π.parts ↦ ¬ Disjoint Q.1 (G.closedNeighborFinset v)

private lemma mem_closedNeighborParts_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) (v : V) (Q : π.parts) :
    Q ∈ closedNeighborParts G π v ↔ ¬ Disjoint Q.1 (G.closedNeighborFinset v) := by
  classical simp [closedNeighborParts]

private lemma card_closedNeighborParts_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) (v : V) :
    (closedNeighborParts G π v).card ≤ (G.closedNeighborFinset v).card := by
  classical
  let f : G.closedNeighborFinset v → π.parts :=
    fun x ↦ ⟨π.part x.1, π.part_mem.mpr (Finset.mem_univ x.1)⟩
  have hsub : closedNeighborParts G π v ⊆ (G.closedNeighborFinset v).attach.image f := by
    intro Q hQ
    rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff] at hQ
    obtain ⟨x, hxQ, hxv⟩ := hQ
    exact Finset.mem_image.mpr ⟨⟨x, hxv⟩, Finset.mem_attach _ _,
      Subtype.ext (π.part_eq_of_mem Q.2 hxQ)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_attach)

private lemma card_closedNeighborFinset_le_three [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) (v : V) :
    (G.closedNeighborFinset v).card ≤ 3 := by
  rw [G.closedNeighborFinset_def v]
  have h1 := Finset.card_insert_le v (G.neighborFinset v)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h1
  have h2 := G.degree_le_maxDegree v
  omega

private lemma adj_mem_closedNeighborParts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} {v : V} {P Q : π.parts}
    (hdisj : Disjoint P.1 (G.closedNeighborFinset v))
    (hadj : (G.coalitionGraph π).Adj P Q) : Q ∈ closedNeighborParts G π v := by
  rw [coalitionGraph_adj_iff, isCoalition_iff] at hadj
  rw [mem_closedNeighborParts_iff, Finset.not_disjoint_iff]
  by_cases hv : v ∈ (P.1 : Set V) ∪ (Q.1 : Set V)
  · rcases hv with hvP | hvQ
    · exact absurd (Finset.disjoint_left.mp hdisj hvP (G.self_mem_closedNeighborFinset v)) id
    · exact ⟨v, hvQ, G.self_mem_closedNeighborFinset v⟩
  · obtain ⟨w, hw, hadjvw⟩ := (isDominatingSet_iff.mp hadj.2.2.2 v).resolve_left hv
    have hwN : w ∈ G.closedNeighborFinset v := (G.mem_closedNeighborFinset v w).mpr (Or.inr hadjvw)
    rcases hw with hwP | hwQ
    · exact absurd (Finset.disjoint_left.mp hdisj hwP hwN) id
    · exact ⟨w, hwQ, hwN⟩

private lemma coalition_mem_closedNeighborParts [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {π : Finpartition (Finset.univ : Finset V)} (v : V) {R₁ R₂ : π.parts}
    (hadj : (G.coalitionGraph π).Adj R₁ R₂) :
    R₁ ∈ closedNeighborParts G π v ∨ R₂ ∈ closedNeighborParts G π v := by
  by_cases h1 : Disjoint R₁.1 (G.closedNeighborFinset v)
  · exact Or.inr (adj_mem_closedNeighborParts h1 hadj)
  · exact Or.inl ((mem_closedNeighborParts_iff G π v R₁).mpr h1)

private lemma exists_disjoint_closedNeighborFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {D : Finset V} (hD : ¬ G.IsDominatingSet (D : Set V)) :
    ∃ v : V, Disjoint D (G.closedNeighborFinset v) := by
  rw [isDominatingSet_iff] at hD; push Not at hD
  obtain ⟨v, hvD, hvn⟩ := hD
  refine ⟨v, Finset.disjoint_right.mpr fun w hw hmem ↦ ?_⟩
  rcases (G.mem_closedNeighborFinset v w).mp hw with rfl | hadj
  · exact hvD hmem
  · exact hvn w hmem hadj

private lemma neighborFinset_subset_closedNeighborParts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    [DecidableRel (G.coalitionGraph π).Adj] {v : V} {P : π.parts}
    (hdisj : Disjoint P.1 (G.closedNeighborFinset v)) :
    (G.coalitionGraph π).neighborFinset P ⊆ closedNeighborParts G π v := fun _ hQ ↦
  adj_mem_closedNeighborParts hdisj ((mem_neighborFinset _ _ _).mp hQ)

private lemma sum_card_inter_neighborFinset_eq {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (S T : Finset α) :
    ∑ x ∈ T, (H.neighborFinset x ∩ S).card = ∑ q ∈ S, (H.neighborFinset q ∩ T).card := by
  have hlhs : ∀ x, (H.neighborFinset x ∩ S).card = ∑ q ∈ S, if H.Adj x q then 1 else 0 := by
    intro x
    have hfilt : S.filter (fun q ↦ H.Adj x q) = H.neighborFinset x ∩ S := by
      ext q; simp [mem_neighborFinset, and_comm]
    rw [← hfilt, Finset.card_filter]
  have hrhs : ∀ q, (H.neighborFinset q ∩ T).card = ∑ x ∈ T, if H.Adj x q then 1 else 0 := by
    intro q
    have hfilt : T.filter (fun x ↦ H.Adj x q) = H.neighborFinset q ∩ T := by
      ext x; simp [mem_neighborFinset, and_comm, H.adj_comm]
    rw [← hfilt, Finset.card_filter]
  simp_rw [hlhs, hrhs]; exact Finset.sum_comm

private lemma card_sdiff_le_of_inter_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (S U : Finset α)
    (hU_sub : ∀ X ∈ U, H.neighborFinset X ⊆ S)
    (hdeg_pos : ∀ X, 1 ≤ (H.neighborFinset X).card)
    (hQ_le : ∀ Q ∈ S, (H.neighborFinset Q ∩ U).card ≤ 1) : U.card ≤ S.card := by
  calc U.card = ∑ _ ∈ U, 1 := by simp
    _ ≤ ∑ X ∈ U, (H.neighborFinset X ∩ S).card := Finset.sum_le_sum fun X hX ↦ by
          rw [Finset.inter_eq_left.mpr (hU_sub X hX)]; exact hdeg_pos X
    _ = ∑ Q ∈ S, (H.neighborFinset Q ∩ U).card := sum_card_inter_neighborFinset_eq H S U
    _ ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum hQ_le
    _ = S.card := by simp

private lemma card_inter_erase_add_one {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] {P Q : α} {T : Finset α}
    (hPQ : H.Adj P Q) (hPT : P ∈ T) :
    (H.neighborFinset Q ∩ T.erase P).card + 1 = (H.neighborFinset Q ∩ T).card := by
  have hP_in : P ∈ H.neighborFinset Q ∩ T :=
    Finset.mem_inter.mpr ⟨(mem_neighborFinset H Q P).mpr hPQ.symm, hPT⟩
  have herase : (H.neighborFinset Q ∩ T).erase P = H.neighborFinset Q ∩ T.erase P := by
    ext Z; simp [and_left_comm]
  rw [← herase]; exact Finset.card_erase_add_one hP_in

private lemma card_inter_closedNeighborParts_union_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2)
    {π : Finpartition (Finset.univ : Finset V)} [DecidableRel (G.coalitionGraph π).Adj]
    (hnondom : ∀ X : π.parts, ¬ G.IsDominatingSet (X.1 : Set V))
    {X Q : π.parts} (hnadj : ¬ (G.coalitionGraph π).Adj X Q)
    {A B : Finset π.parts} (hA : A ⊆ (G.coalitionGraph π).neighborFinset X)
    (hB : B ⊆ (G.coalitionGraph π).neighborFinset Q) (hdisj : Disjoint A B) :
    A.card + B.card ≤ 3 := by
  have hn_XQ : ¬ G.IsDominatingSet ((X.1 ∪ Q.1 : Finset V) : Set V) := by
    intro hdom; rw [Finset.coe_union] at hdom
    exact hnadj ⟨Finset.disjoint_coe.mpr (π.disjoint X.2 Q.2 fun hXQ ↦
      hnondom X (by simpa [hXQ] using hdom)), hnondom X, hnondom Q, hdom⟩
  obtain ⟨w, hw⟩ := exists_disjoint_closedNeighborFinset hn_XQ
  have hsubX := neighborFinset_subset_closedNeighborParts (G := G) (π := π)
    (hw.mono_left Finset.subset_union_left)
  have hsubQ := neighborFinset_subset_closedNeighborParts (G := G) (π := π)
    (hw.mono_left Finset.subset_union_right)
  have hu := (Finset.card_le_card (Finset.union_subset (hA.trans hsubX) (hB.trans hsubQ))).trans
    ((card_closedNeighborParts_le G π w).trans (card_closedNeighborFinset_le_three G hΔ w))
  rwa [Finset.card_union_of_disjoint hdisj] at hu

private lemma card_sdiff_erase_le_two_of_three_parts [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2)
    {π : Finpartition (Finset.univ : Finset V)} [DecidableRel (G.coalitionGraph π).Adj]
    (S : Finset π.parts) (hScard : S.card = 3) (P₀ : π.parts) (hP₀ : P₀ ∉ S)
    (hT_sub : ∀ X ∈ Finset.univ \ S, (G.coalitionGraph π).neighborFinset X ⊆ S)
    (hdeg_pos : ∀ X : π.parts, 1 ≤ ((G.coalitionGraph π).neighborFinset X).card)
    (hnondom : ∀ X : π.parts, ¬ G.IsDominatingSet (X.1 : Set V))
    (hQ_le : ∀ Q ∈ S,
      ((G.coalitionGraph π).neighborFinset Q ∩ ((Finset.univ \ S).erase P₀)).card ≤ 1)
    {Q₁ Q₂ Q₃ : π.parts} (hQ₁ : Q₁ ∈ S) (hQ₂ : Q₂ ∈ S) (hQ₃ : Q₃ ∈ S)
    (h12 : Q₁ ≠ Q₂) (h13 : Q₁ ≠ Q₃) (h23 : Q₂ ≠ Q₃)
    (hP₀Q₁ : (G.coalitionGraph π).Adj P₀ Q₁) :
    ((Finset.univ \ S).erase P₀).card ≤ 2 := by
  let CG := G.coalitionGraph π
  let T := Finset.univ \ S
  let T' := T.erase P₀
  change T'.card ≤ 2
  by_contra hlt
  have hT'ge : 3 ≤ T'.card := by omega
  have hsum_eq := sum_card_inter_neighborFinset_eq CG S T'
  have hXge : ∀ X ∈ T', 1 ≤ (CG.neighborFinset X ∩ S).card := fun X hX ↦ by
    rw [Finset.inter_eq_left.mpr (hT_sub X (Finset.erase_subset _ _ hX))]; exact hdeg_pos X
  have hlhs_ge : T'.card ≤ ∑ X ∈ T', (CG.neighborFinset X ∩ S).card :=
    (Finset.card_eq_sum_ones T').symm ▸ Finset.sum_le_sum hXge |> fun h ↦ by simpa using h
  have hQ_eq1 : ∀ Q ∈ S, (CG.neighborFinset Q ∩ T').card = 1 := fun Q hQ ↦ by
    by_contra hne
    have hlt_sum := Finset.sum_lt_sum hQ_le ⟨Q, hQ, Nat.lt_of_le_of_ne (hQ_le Q hQ) hne⟩
    dsimp only [CG, T', T] at hlt_sum hsum_eq hlhs_ge hT'ge
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hScard] at hlt_sum; omega
  have hX_eq1 : ∀ X ∈ T', (CG.neighborFinset X ∩ S).card = 1 := fun X hX ↦ by
    by_contra hne
    have hlt_sum := Finset.sum_lt_sum hXge ⟨X, hX, Nat.lt_of_le_of_ne (hXge X hX) (Ne.symm hne)⟩
    have hrhs_le : ∑ Q ∈ S, (CG.neighborFinset Q ∩ T').card ≤ 3 :=
      (Finset.sum_le_sum hQ_le).trans (by simp [hScard])
    dsimp only [CG, T', T] at *
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt_sum; omega
  obtain ⟨X₁, hX₁_mem⟩ := Finset.card_eq_one.mp (hQ_eq1 Q₁ hQ₁)
  obtain ⟨X₂, hX₂_mem⟩ := Finset.card_eq_one.mp (hQ_eq1 Q₂ hQ₂)
  obtain ⟨X₃, hX₃_mem⟩ := Finset.card_eq_one.mp (hQ_eq1 Q₃ hQ₃)
  have hX₁_in : X₁ ∈ CG.neighborFinset Q₁ ∩ T' := by simp [hX₁_mem]
  have hX₂_in : X₂ ∈ CG.neighborFinset Q₂ ∩ T' := by simp [hX₂_mem]
  have hX₃_in : X₃ ∈ CG.neighborFinset Q₃ ∩ T' := by simp [hX₃_mem]
  have hX₁_T' : X₁ ∈ T' := (Finset.mem_inter.mp hX₁_in).2
  have hX₂_T' : X₂ ∈ T' := (Finset.mem_inter.mp hX₂_in).2
  have hX₃_T' : X₃ ∈ T' := (Finset.mem_inter.mp hX₃_in).2
  have hX₁_Q₁ : CG.Adj X₁ Q₁ :=
    ((mem_neighborFinset CG _ _).mp (Finset.mem_inter.mp hX₁_in).1).symm
  have hX₂_Q₂ : CG.Adj X₂ Q₂ :=
    ((mem_neighborFinset CG _ _).mp (Finset.mem_inter.mp hX₂_in).1).symm
  have hX₃_Q₃ : CG.Adj X₃ Q₃ :=
    ((mem_neighborFinset CG _ _).mp (Finset.mem_inter.mp hX₃_in).1).symm
  have h_inj : ∀ {A B X : π.parts},
      X ∈ T' → A ∈ S → B ∈ S → CG.Adj X A → CG.Adj X B → A = B := by
    intro A B X hX hA hB hXA hXB
    obtain ⟨U, hU⟩ := Finset.card_eq_one.mp (hX_eq1 X hX)
    have hAU := Finset.mem_singleton.mp (hU ▸ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset CG _ _).mpr hXA, hA⟩)
    have hBU := Finset.mem_singleton.mp (hU ▸ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset CG _ _).mpr hXB, hB⟩)
    exact hAU.trans hBU.symm
  have hX₁₂ : X₁ ≠ X₂ := fun h ↦ h12 (h_inj hX₁_T' hQ₁ hQ₂ hX₁_Q₁ (h ▸ hX₂_Q₂))
  have hX₃Q₁_not : ¬ CG.Adj X₃ Q₁ := fun h ↦ h13 (h_inj hX₃_T' hQ₁ hQ₃ h hX₃_Q₃)
  have hn_X₃Q₁ : ¬ G.IsDominatingSet ((X₃.1 ∪ Q₁.1 : Finset V) : Set V) := by
    intro hdom; rw [Finset.coe_union] at hdom
    exact hX₃Q₁_not ⟨Finset.disjoint_coe.mpr (π.disjoint X₃.2 Q₁.2 fun h ↦
      (Finset.mem_sdiff.mp (Finset.erase_subset _ _ hX₃_T')).2 (Subtype.ext h ▸ hQ₁)),
      hnondom X₃, hnondom Q₁, hdom⟩
  obtain ⟨w, hw⟩ := exists_disjoint_closedNeighborFinset hn_X₃Q₁
  have hwX₃ := hw.mono_left Finset.subset_union_left
  have hwQ₁ := hw.mono_left Finset.subset_union_right
  have hQ₃_W := adj_mem_closedNeighborParts hwX₃ hX₃_Q₃
  have hP₀_W := adj_mem_closedNeighborParts hwQ₁ hP₀Q₁.symm
  have hX₁_W := adj_mem_closedNeighborParts hwQ₁ hX₁_Q₁.symm
  have hsub3 : ({Q₃, P₀, X₁} : Finset π.parts) ⊆ closedNeighborParts G π w := fun Z hZ ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
    rcases hZ with rfl | rfl | rfl <;> assumption
  have hcardW :=
    (card_closedNeighborParts_le G π w).trans (card_closedNeighborFinset_le_three G hΔ w)
  have hQ₃P₀ : Q₃ ≠ P₀ := fun h ↦ hP₀ (h ▸ hQ₃)
  have hQ₃X₁ : Q₃ ≠ X₁ := fun h ↦
    (Finset.mem_sdiff.mp (Finset.erase_subset _ _ hX₁_T')).2 (h ▸ hQ₃)
  have hcard3 : ({Q₃, P₀, X₁} : Finset π.parts).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hQ₃P₀, hQ₃X₁]),
      Finset.card_pair (Finset.mem_erase.mp hX₁_T').1.symm]
  have hWeq := (Finset.eq_of_subset_of_card_le hsub3 (hcard3 ▸ hcardW)).symm
  rcases coalition_mem_closedNeighborParts w hX₂_Q₂ with hX₂W | hQ₂W <;>
    rw [hWeq] at * <;> simp only [Finset.mem_insert, Finset.mem_singleton] at *
  · rcases hX₂W with h | h | h
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset _ _ hX₂_T')).2 (h ▸ hQ₃)
    · exact (Finset.mem_erase.mp hX₂_T').1 h
    · exact hX₁₂ h.symm
  · rcases hQ₂W with h | h | h
    · exact h23 h
    · exact hP₀ (h ▸ hQ₂)
    · exact (Finset.mem_sdiff.mp (Finset.erase_subset _ _ hX₁_T')).2 (h ▸ hQ₂)

private lemma card_parts_le_six_of_maxDegree_le_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsCoalitionPartition π) :
    π.parts.card ≤ 6 := by
  classical
  by_cases hsing : ∃ u : V, G.IsDominatingSet ({u} : Set V)
  · obtain ⟨u, hu⟩ := hsing
    have huniv : Finset.univ = G.closedNeighborFinset u := by
      ext v; simp only [Finset.mem_univ, G.mem_closedNeighborFinset, true_iff]
      by_cases hvu : v = u
      · exact Or.inl hvu
      · obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hu v).resolve_left (by simpa using hvu)
        exact Or.inr ((by simpa using hw : w = u) ▸ hadj.symm)
    have hcardV : Fintype.card V ≤ 3 := by
      rw [← Finset.card_univ, huniv]; exact card_closedNeighborFinset_le_three G hΔ u
    exact π.card_parts_le_card.trans (by rw [Finset.card_univ]; omega)
  · push Not at hsing
    by_cases hV : IsEmpty V
    · exact π.card_parts_le_card.trans (by simp)
    have : Nonempty V := not_isEmpty_iff.mp hV
    have : Nonempty π.parts :=
      Finset.Nonempty.coe_sort (π.parts_nonempty Finset.univ_nonempty.ne_empty)
    have hnondom : ∀ A : π.parts, ¬ G.IsDominatingSet (A.1 : Set V) := fun A hdom ↦ by
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hπ.2 A.1 A.2 hdom)
      exact hsing u (by simpa [hu] using hdom)
    let CG := G.coalitionGraph π
    have hdeg_pos : ∀ A : π.parts, 1 ≤ CG.degree A := fun A ↦ by
      obtain ⟨B, hB, hcoal⟩ := hπ.1 A.1 A.2 (hnondom A)
      exact Finset.card_pos.mpr ⟨⟨B, hB⟩, (mem_neighborFinset CG A ⟨B, hB⟩).mpr hcoal⟩
    have hdeg_le_three : ∀ A : π.parts, CG.degree A ≤ 3 := fun A ↦ by
      obtain ⟨v, hv⟩ := exists_disjoint_closedNeighborFinset (D := A.1) (hnondom A)
      exact (Finset.card_le_card (neighborFinset_subset_closedNeighborParts hv)).trans
        ((card_closedNeighborParts_le G π v).trans (card_closedNeighborFinset_le_three G hΔ v))
    obtain ⟨P₀, hP₀_max⟩ := CG.exists_maximal_degree_vertex
    have hdeg_le_P₀ : ∀ A : π.parts, CG.degree A ≤ CG.degree P₀ := fun A ↦
      hP₀_max ▸ CG.degree_le_maxDegree A
    obtain ⟨v₀, hv₀⟩ := exists_disjoint_closedNeighborFinset (D := P₀.1) (hnondom P₀)
    let S := closedNeighborParts G π v₀
    let T := Finset.univ \ S
    have hScard_le : S.card ≤ 3 :=
      (card_closedNeighborParts_le G π v₀).trans (card_closedNeighborFinset_le_three G hΔ v₀)
    have hP₀_notS : P₀ ∉ S := by rw [mem_closedNeighborParts_iff]; exact not_not.mpr hv₀
    have hT_sub : ∀ X ∈ T, CG.neighborFinset X ⊆ S := fun X hX ↦ by
      have hXnotS : X ∉ S := (Finset.mem_sdiff.mp hX).2
      rw [mem_closedNeighborParts_iff, not_not] at hXnotS
      exact neighborFinset_subset_closedNeighborParts hXnotS
    have hP₀_sub : CG.neighborFinset P₀ ⊆ S := neighborFinset_subset_closedNeighborParts hv₀
    have hd_ge : 1 ≤ CG.degree P₀ := hdeg_pos P₀
    have hd_le : CG.degree P₀ ≤ S.card := Finset.card_le_card hP₀_sub
    have hcard_split : π.parts.card = S.card + T.card := by
      rw [← Fintype.card_coe π.parts, ← Finset.card_univ,
        ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    rw [hcard_split]
    by_cases hd1 : CG.degree P₀ = 1
    · have hTle := card_sdiff_le_of_inter_le_one CG S T hT_sub hdeg_pos fun Q _ ↦
        (Finset.card_le_card Finset.inter_subset_left).trans
          (by rw [CG.card_neighborFinset_eq_degree]; exact (hdeg_le_P₀ Q).trans_eq hd1)
      omega
    · let T' := T.erase P₀
      have hP₀T : P₀ ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ P₀, hP₀_notS⟩
      have hTcard : T.card = T'.card + 1 := (Finset.card_erase_add_one hP₀T).symm
      by_cases hd2 : CG.degree P₀ = 2
      · have h_adj_le1 : ∀ Q, CG.Adj P₀ Q → (CG.neighborFinset Q ∩ T').card ≤ 1 := by
          intro Q hPQ
          have hc1 := card_inter_erase_add_one CG hPQ hP₀T
          have hc2 : (CG.neighborFinset Q ∩ T).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_left).trans
              (by rw [CG.card_neighborFinset_eq_degree]; exact (hdeg_le_P₀ Q).trans_eq hd2)
          dsimp only [T']; omega
        by_cases hS2 : S.card = 2
        · have hSeq := (Finset.eq_of_subset_of_card_le hP₀_sub
            (by rw [CG.card_neighborFinset_eq_degree, hd2, hS2])).symm
          have hT'le := card_sdiff_le_of_inter_le_one CG S T'
            (fun X hX ↦ hT_sub X (Finset.erase_subset _ _ hX)) hdeg_pos
            (fun Q hQ ↦ h_adj_le1 Q ((mem_neighborFinset CG _ _).mp (hSeq ▸ hQ)))
          omega
        · have hS3 : S.card = 3 := by omega
          have hNcard : (CG.neighborFinset P₀).card = 2 := by
            rw [CG.card_neighborFinset_eq_degree, hd2]
          obtain ⟨Q₁, Q₂, h12, hN_eq⟩ := Finset.card_eq_two.mp hNcard
          have hSrem : (S \ CG.neighborFinset P₀).card = 1 := by
            rw [Finset.card_sdiff_of_subset hP₀_sub, hS3, hNcard]
          obtain ⟨Q₃, hQ₃_eq⟩ := Finset.card_eq_one.mp hSrem
          have hQ₃_mem : Q₃ ∈ S \ CG.neighborFinset P₀ := by simp [hQ₃_eq]
          have hQ₃_notN := (Finset.mem_sdiff.mp hQ₃_mem).2
          have hQ₃_le : (CG.neighborFinset Q₃ ∩ T').card ≤ 1 := by
            have hdisj_NT : Disjoint (CG.neighborFinset P₀) (CG.neighborFinset Q₃ ∩ T') :=
              Finset.disjoint_left.mpr fun Z hZP hZQ ↦
                (Finset.mem_sdiff.mp (Finset.erase_subset _ _ (Finset.mem_inter.mp hZQ).2)).2
                  (hP₀_sub hZP)
            have hbound := card_inter_closedNeighborParts_union_le hΔ hnondom
              (fun h ↦ hQ₃_notN ((mem_neighborFinset CG _ _).mpr h))
              (Finset.Subset.rfl) Finset.inter_subset_left hdisj_NT
            dsimp only [CG, T', T] at hbound hNcard ⊢
            omega
          have hQ_le : ∀ Q ∈ S, (CG.neighborFinset Q ∩ T').card ≤ 1 := fun Q hQ ↦ by
            by_cases hqN : Q ∈ CG.neighborFinset P₀
            · exact h_adj_le1 Q ((mem_neighborFinset CG _ _).mp hqN)
            · have hqs : Q ∈ S \ CG.neighborFinset P₀ := Finset.mem_sdiff.mpr ⟨hQ, hqN⟩
              rw [hQ₃_eq, Finset.mem_singleton] at hqs; exact hqs ▸ hQ₃_le
          have hQ₁_in : Q₁ ∈ CG.neighborFinset P₀ := by simp [hN_eq]
          have hQ₂_in : Q₂ ∈ CG.neighborFinset P₀ := by simp [hN_eq]
          have hT'le2 : T'.card ≤ 2 := card_sdiff_erase_le_two_of_three_parts hΔ S hS3 P₀
            hP₀_notS hT_sub hdeg_pos hnondom hQ_le (hP₀_sub hQ₁_in) (hP₀_sub hQ₂_in)
            (Finset.mem_sdiff.mp hQ₃_mem).1 h12 (fun h ↦ hQ₃_notN (h ▸ hQ₁_in))
            (fun h ↦ hQ₃_notN (h ▸ hQ₂_in)) ((mem_neighborFinset CG _ _).mp hQ₁_in)
          omega
      · have hd3 : CG.degree P₀ = 3 := by have := hdeg_le_three P₀; omega
        have hS3 : S.card = 3 := by omega
        have hSeq := (Finset.eq_of_subset_of_card_le hP₀_sub
          (by rw [CG.card_neighborFinset_eq_degree, hd3, hS3])).symm
        by_cases hTge4 : 4 ≤ T.card
        · have hQ_le : ∀ Q ∈ S, (CG.neighborFinset Q ∩ T').card ≤ 1 := by
            intro Q hQ
            have hXnot : ∃ X ∈ T, ¬ CG.Adj X Q := by
              by_contra hall; push Not at hall
              have hle := Finset.card_le_card fun X hX ↦
                (mem_neighborFinset CG _ _).mpr (hall X hX).symm
              rw [CG.card_neighborFinset_eq_degree] at hle; have := hdeg_le_three Q; omega
            obtain ⟨X, hXT, hXQ⟩ := hXnot
            have hdisj_XT : Disjoint (CG.neighborFinset X) (CG.neighborFinset Q ∩ T) :=
              Finset.disjoint_left.mpr fun Z hZX hZQ ↦
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp hZQ).2).2 (hT_sub X hXT hZX)
            have hbound := card_inter_closedNeighborParts_union_le hΔ hnondom hXQ
              Finset.Subset.rfl Finset.inter_subset_left hdisj_XT
            have hXpos : 1 ≤ (CG.neighborFinset X).card := by
              rw [CG.card_neighborFinset_eq_degree]; exact hdeg_pos X
            have hc1 := card_inter_erase_add_one CG
              ((mem_neighborFinset CG _ _).mp (hSeq ▸ hQ)) hP₀T
            dsimp only [CG, T', T] at hbound hXpos hc1 ⊢; omega
          obtain ⟨Q₁, Q₂, Q₃, h12, h13, h23, hSeq3⟩ := Finset.card_eq_three.mp hS3
          have hQ₁S : Q₁ ∈ S := by simp [hSeq3]
          have hT'le2 : T'.card ≤ 2 := card_sdiff_erase_le_two_of_three_parts hΔ S hS3 P₀
            hP₀_notS hT_sub hdeg_pos hnondom hQ_le hQ₁S (by simp [hSeq3]) (by simp [hSeq3])
            h12 h13 h23 ((mem_neighborFinset CG _ _).mp (hSeq ▸ hQ₁S))
          omega
        · omega

/-- Every finite graph of maximum degree at most `2` has coalition number at most `6`. -/
theorem coalitionNumber_le_six_of_maxDegree_le_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hΔ : G.maxDegree ≤ 2) : G.coalitionNumber ≤ 6 := by
  classical
  obtain ⟨π, hπ, hcard⟩ := G.exists_isCoalitionPartition_card_eq_coalitionNumber
  exact hcard ▸ card_parts_le_six_of_maxDegree_le_two hΔ hπ

end Coalitions

/-! ### 2. Restrained Dominating Sets, RD-Coalitions, and RD-Partitions -/

section RestrainedDomination

variable {V W : Type*}

/-- A set `D` of vertices is a **restrained dominating set** of `G` if `D` dominates `G` and
every vertex outside `D` has at least one neighbor outside `D`. -/
def IsRestrainedDominatingSet (G : SimpleGraph V) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∀ v, v ∉ D → ∃ u, u ∉ D ∧ G.Adj v u

lemma isRestrainedDominatingSet_def (G : SimpleGraph V) (D : Set V) :
    G.IsRestrainedDominatingSet D =
      (G.IsDominatingSet D ∧ ∀ v, v ∉ D → ∃ u, u ∉ D ∧ G.Adj v u) := rfl

@[simp, grind =]
lemma isRestrainedDominatingSet_iff (G : SimpleGraph V) (D : Set V) :
    G.IsRestrainedDominatingSet D ↔
      G.IsDominatingSet D ∧ ∀ v, v ∉ D → ∃ u, u ∉ D ∧ G.Adj v u := Iff.rfl

lemma IsRestrainedDominatingSet.isDominatingSet {G : SimpleGraph V} {D : Set V}
    (h : G.IsRestrainedDominatingSet D) : G.IsDominatingSet D := h.1

lemma isRestrainedDominatingSet_univ (G : SimpleGraph V) :
    G.IsRestrainedDominatingSet Set.univ :=
  ⟨G.isDominatingSet_univ, fun _ hv ↦ absurd (Set.mem_univ _) hv⟩

lemma isRestrainedDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsRestrainedDominatingSet ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ (G.isDominatingSet_empty_iff).mp h.1, fun _ ↦
    ⟨(G.isDominatingSet_empty_iff).mpr inferInstance, fun v _ ↦ isEmptyElim v⟩⟩

lemma IsRestrainedDominatingSet.of_le {G H : SimpleGraph V} {D : Set V}
    (h : G.IsRestrainedDominatingSet D) (hGH : G ≤ H) : H.IsRestrainedDominatingSet D :=
  ⟨h.1.of_le hGH, fun v hv ↦ let ⟨u, hu, hadj⟩ := h.2 v hv; ⟨u, hu, hGH hadj⟩⟩

lemma Iso.isRestrainedDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (D : Set V) :
    H.IsRestrainedDominatingSet (e '' D) ↔ G.IsRestrainedDominatingSet D := by
  rw [isRestrainedDominatingSet_iff, isRestrainedDominatingSet_iff, e.isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h w hw ↦ ?_⟩
  · obtain ⟨y, hy, hadj⟩ := h (e v) fun ⟨a, ha, hea⟩ ↦ hv (e.injective hea ▸ ha)
    exact ⟨e.symm y, fun hm ↦ hy ⟨e.symm y, hm, e.apply_symm_apply y⟩,
      e.map_adj_iff.mp (by simpa using hadj)⟩
  · obtain ⟨u, hu, hadj⟩ := h (e.symm w) fun hm ↦ hw ⟨e.symm w, hm, e.apply_symm_apply w⟩
    exact ⟨e u, fun ⟨a, ha, hea⟩ ↦ hu (e.injective hea ▸ ha), by simpa using e.map_adj_iff.mpr hadj⟩

/-- Decidability of the restrained dominating set predicate for a finset. -/
instance decidableIsRestrainedDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Decidable (G.IsRestrainedDominatingSet (D : Set V)) :=
  decidable_of_iff'
    (G.IsDominatingSet (D : Set V) ∧ ∀ v : V, v ∉ D → ∃ u : V, u ∉ D ∧ G.Adj v u)
    (by simp [isRestrainedDominatingSet_iff])

/-- Any pendant vertex (degree `1`) belongs to every restrained dominating set of `G`. -/
theorem mem_of_degree_eq_one_of_isRestrainedDominatingSet {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] {D : Set V}
    (hdeg : G.degree v = 1) (hD : G.IsRestrainedDominatingSet D) : v ∈ D := by
  classical
  by_contra hvD
  obtain ⟨x, hxD, hadj_x⟩ := (isDominatingSet_iff.mp hD.1 v).resolve_left hvD
  obtain ⟨u, huD, hadj_u⟩ := hD.2 v hvD
  have htwo : 2 ≤ (G.neighborFinset v).card := Finset.one_lt_card.mpr
    ⟨x, (G.mem_neighborFinset v x).mpr hadj_x, u, (G.mem_neighborFinset v u).mpr hadj_u,
      fun heq ↦ huD (heq ▸ hxD)⟩
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg] at htwo; omega

/-- The **restrained domination number** $\gamma_r(G)$ of a finite graph `G`. -/
noncomputable def restrainedDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ D : Finset V, G.IsRestrainedDominatingSet (D : Set V) ∧ D.card = k}

lemma restrainedDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.restrainedDominationNumber =
      sInf {k | ∃ D : Finset V, G.IsRestrainedDominatingSet (D : Set V) ∧ D.card = k} := by
  rw [restrainedDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Every finite graph admits a restrained dominating finset achieving
`G.restrainedDominationNumber`. -/
theorem exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ D : Finset V, G.IsRestrainedDominatingSet (D : Set V) ∧
      D.card = G.restrainedDominationNumber := by
  rw [restrainedDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ D : Finset V, G.IsRestrainedDominatingSet (D : Set V) ∧ D.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma restrainedDominationNumber_le_of_isRestrainedDominatingSet [Fintype V]
    {G : SimpleGraph V} {D : Finset V} (hD : G.IsRestrainedDominatingSet (D : Set V)) :
    G.restrainedDominationNumber ≤ D.card := by
  rw [restrainedDominationNumber_def]; exact Nat.sInf_le ⟨D, hD, rfl⟩

lemma restrainedDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.restrainedDominationNumber ≤ Fintype.card V :=
  (G.restrainedDominationNumber_le_of_isRestrainedDominatingSet
    (D := Finset.univ) (by simp)).trans_eq Finset.card_univ

lemma one_le_restrainedDominationNumber_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : 1 ≤ G.restrainedDominationNumber := by
  obtain ⟨D, hD, hc⟩ := G.exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber
  rw [← hc]; exact Nat.pos_of_ne_zero fun h0 ↦ by simp [Finset.card_eq_zero.mp h0] at hD

/-- The domination number of a finite graph never exceeds its restrained domination number. -/
theorem dominationNumber_le_restrainedDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.restrainedDominationNumber := by
  obtain ⟨D, hD, hc⟩ := G.exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber
  exact (G.dominationNumber_le_of_isDominatingSet hD.isDominatingSet).trans_eq hc

lemma Iso.restrainedDominationNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.restrainedDominationNumber = H.restrainedDominationNumber := by
  rw [restrainedDominationNumber_def, restrainedDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨E, hE, hc⟩ ↦ ⟨E.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isRestrainedDominatingSet_image_iff (D : Set V)).mpr hD
  · simpa [Finset.coe_map] using (e.symm.isRestrainedDominatingSet_image_iff (E : Set W)).mpr hE

/-- Two disjoint vertex sets `A` and `B` form a **restrained dominating coalition** (RD-coalition)
in `G` if neither is a restrained dominating set individually while `A ∪ B` is. -/
def IsRDCoalition (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ¬ G.IsRestrainedDominatingSet A ∧ ¬ G.IsRestrainedDominatingSet B ∧
    G.IsRestrainedDominatingSet (A ∪ B)

lemma isRDCoalition_def (G : SimpleGraph V) (A B : Set V) :
    G.IsRDCoalition A B =
      (Disjoint A B ∧ ¬ G.IsRestrainedDominatingSet A ∧ ¬ G.IsRestrainedDominatingSet B ∧
        G.IsRestrainedDominatingSet (A ∪ B)) := rfl

@[simp, grind =]
lemma isRDCoalition_iff (G : SimpleGraph V) (A B : Set V) :
    G.IsRDCoalition A B ↔
      Disjoint A B ∧ ¬ G.IsRestrainedDominatingSet A ∧ ¬ G.IsRestrainedDominatingSet B ∧
        G.IsRestrainedDominatingSet (A ∪ B) := Iff.rfl

lemma IsRDCoalition.disjoint_sets {G : SimpleGraph V} {A B : Set V} (h : G.IsRDCoalition A B) :
    Disjoint A B := h.1

lemma IsRDCoalition.not_isRestrainedDominatingSet_left {G : SimpleGraph V} {A B : Set V}
    (h : G.IsRDCoalition A B) : ¬ G.IsRestrainedDominatingSet A := h.2.1

lemma IsRDCoalition.not_isRestrainedDominatingSet_right {G : SimpleGraph V} {A B : Set V}
    (h : G.IsRDCoalition A B) : ¬ G.IsRestrainedDominatingSet B := h.2.2.1

lemma IsRDCoalition.isRestrainedDominatingSet_union {G : SimpleGraph V} {A B : Set V}
    (h : G.IsRDCoalition A B) : G.IsRestrainedDominatingSet (A ∪ B) := h.2.2.2

lemma IsRDCoalition.symm {G : SimpleGraph V} {A B : Set V} (h : G.IsRDCoalition A B) :
    G.IsRDCoalition B A := ⟨h.1.symm, h.2.2.1, h.2.1, Set.union_comm A B ▸ h.2.2.2⟩

lemma IsRDCoalition.ne {G : SimpleGraph V} {A B : Set V} (h : G.IsRDCoalition A B) : A ≠ B := by
  intro heq; subst heq; exact h.2.1 (by simpa using h.2.2.2)

/-- Finite vertex sets forming an RD-coalition in `G` are disjoint. -/
lemma IsRDCoalition.disjoint {G : SimpleGraph V} {A B : Finset V}
    (h : G.IsRDCoalition (A : Set V) (B : Set V)) : Disjoint A B :=
  Finset.disjoint_coe.mp h.1

lemma Iso.isRDCoalition_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (A B : Set V) : H.IsRDCoalition (e '' A) (e '' B) ↔ G.IsRDCoalition A B := by
  simp only [isRDCoalition_iff, ← Set.image_union, e.isRestrainedDominatingSet_image_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h ↦ Set.disjoint_left.mpr fun x hxA hxB ↦
      Set.disjoint_left.mp h (Set.mem_image_of_mem e hxA) (Set.mem_image_of_mem e hxB),
    fun h ↦ Set.disjoint_left.mpr fun _ ⟨x, hxA, hxEq⟩ ⟨y, hxB, heq⟩ ↦
      Set.disjoint_left.mp h hxA (e.injective (heq.trans hxEq.symm) ▸ hxB)⟩

/-- Decidability of the RD-coalition predicate on finsets of a finite decidable graph. -/
instance decidableIsRDCoalitionCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) : Decidable (G.IsRDCoalition (A : Set V) (B : Set V)) :=
  decidable_of_iff'
    (Disjoint A B ∧ ¬ G.IsRestrainedDominatingSet (A : Set V) ∧
      ¬ G.IsRestrainedDominatingSet (B : Set V) ∧
      G.IsRestrainedDominatingSet ((A ∪ B : Finset V) : Set V))
    (by simp [isRDCoalition_iff, Finset.coe_union])

/-- A finite vertex partition `π` of `G` is a **restrained coalition partition** (RD-partition)
if every non-RD part forms an RD-coalition with some part of `π` and every RD-part is a
singleton. -/
def IsRDPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : Prop :=
  (∀ A ∈ π.parts, ¬ G.IsRestrainedDominatingSet (A : Set V) →
      ∃ B ∈ π.parts, G.IsRDCoalition (A : Set V) (B : Set V)) ∧
    (∀ A ∈ π.parts, G.IsRestrainedDominatingSet (A : Set V) → A.card = 1)

lemma isRDPartition_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsRDPartition π =
      ((∀ A ∈ π.parts, ¬ G.IsRestrainedDominatingSet (A : Set V) →
          ∃ B ∈ π.parts, G.IsRDCoalition (A : Set V) (B : Set V)) ∧
        (∀ A ∈ π.parts, G.IsRestrainedDominatingSet (A : Set V) → A.card = 1)) := rfl

@[simp, grind =]
lemma isRDPartition_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.IsRDPartition π ↔
      (∀ A ∈ π.parts, ¬ G.IsRestrainedDominatingSet (A : Set V) →
          ∃ B ∈ π.parts, G.IsRDCoalition (A : Set V) (B : Set V)) ∧
        (∀ A ∈ π.parts, G.IsRestrainedDominatingSet (A : Set V) → A.card = 1) := Iff.rfl

private lemma isRDPartition_map_imp [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {π : Finpartition (Finset.univ : Finset V)} (hπ : G.IsRDPartition π) :
    H.IsRDPartition (e.mapFinpartition π) := by
  rw [isRDPartition_iff]
  refine ⟨fun B hB hnB ↦ ?_, fun B hB hrdB ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.isRestrainedDominatingSet_image_iff] at hnB
    obtain ⟨C, hC, hcoal⟩ := hπ.1 A hA hnB
    refine ⟨C.map e.toEquiv.toEmbedding, (e.mem_parts_mapFinpartition_iff π _).mpr ⟨C, hC, rfl⟩, ?_⟩
    simpa [Finset.coe_map] using (e.isRDCoalition_image_iff (A : Set V) (C : Set V)).mpr hcoal
  · obtain ⟨A, hA, rfl⟩ := (e.mem_parts_mapFinpartition_iff π B).mp hB
    rw [Finset.coe_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv,
      e.isRestrainedDominatingSet_image_iff] at hrdB
    simpa using hπ.2 A hA hrdB

lemma Iso.isRDPartition_map_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    H.IsRDPartition (e.mapFinpartition π) ↔ G.IsRDPartition π :=
  ⟨fun h ↦ by simpa [e.symm_mapFinpartition] using isRDPartition_map_imp e.symm h,
    isRDPartition_map_imp e⟩

private lemma not_isRestrainedDominatingSet_erase [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (y : V) :
    ¬ G.IsRestrainedDominatingSet ((Finset.univ.erase y : Finset V) : Set V) := by
  intro hrd
  obtain ⟨u, hu, hadj⟩ := hrd.2 y (by simp)
  exact G.loopless.irrefl y ((by simpa using hu : u = y) ▸ hadj)

/-- Every finite simple graph admits a restrained coalition partition. -/
theorem exists_isRDPartition [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V), G.IsRDPartition π := by
  by_cases hall : ∀ y : V, G.IsRestrainedDominatingSet ({y} : Set V)
  · refine ⟨⊥, fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨y, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      exact absurd (by simpa using hall y) hnA
    · obtain ⟨y, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  · push Not at hall
    obtain ⟨y, hy⟩ := hall
    let A : Finset V := Finset.univ.erase y
    let B : Finset V := {y}
    have hAne : A.Nonempty := by
      by_contra hAempty; rw [Finset.not_nonempty_iff_eq_empty] at hAempty
      have huniv : ({y} : Set V) = Set.univ := by
        ext z; simp only [Set.mem_singleton_iff, Set.mem_univ, iff_true]
        by_contra hzy
        exact Finset.notMem_empty z (hAempty ▸ Finset.mem_erase.mpr ⟨hzy, Finset.mem_univ z⟩)
      exact hy (huniv ▸ G.isRestrainedDominatingSet_univ)
    have hABdisj : Disjoint A B := by simp [A, B]
    have hABuniv : A ⊔ B = Finset.univ := by simp [A, B]
    let π : Finpartition (Finset.univ : Finset V) :=
      (Finpartition.indiscrete hAne.ne_empty).extend (Finset.singleton_ne_empty y) hABdisj hABuniv
    have hπparts : π.parts = {B, A} := by
      rw [Finpartition.extend_parts, Finpartition.indiscrete_parts]
    have hnA : ¬ G.IsRestrainedDominatingSet (A : Set V) := not_isRestrainedDominatingSet_erase G y
    have hnB : ¬ G.IsRestrainedDominatingSet (B : Set V) := by simpa [B] using hy
    have hABrd : G.IsRestrainedDominatingSet ((A : Set V) ∪ (B : Set V)) := by
      have hun : (A : Set V) ∪ (B : Set V) = Set.univ := by
        rw [← Finset.coe_union]; exact Finset.coe_eq_univ.mpr hABuniv
      exact hun ▸ G.isRestrainedDominatingSet_univ
    have hcoalAB : G.IsRDCoalition (A : Set V) (B : Set V) :=
      ⟨Finset.disjoint_coe.mpr hABdisj, hnA, hnB, hABrd⟩
    refine ⟨π, fun C hC _ ↦ ?_, fun C hC hrdC ↦ ?_⟩
    · rw [hπparts, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact ⟨A, by simp [hπparts], hcoalAB.symm⟩
      · exact ⟨B, by simp [hπparts], hcoalAB⟩
    · rw [hπparts, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact absurd hrdC hnB
      · exact absurd hrdC hnA

/-- The **restrained coalition number** $C_r(G)$ of a finite graph `G`. -/
noncomputable def restrainedCoalitionNumber [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact sSup {k | ∃ π : Finpartition (Finset.univ : Finset V),
    G.IsRDPartition π ∧ π.parts.card = k}

lemma restrainedCoalitionNumber_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.restrainedCoalitionNumber =
      sSup {k | ∃ π : Finpartition (Finset.univ : Finset V),
        G.IsRDPartition π ∧ π.parts.card = k} := by
  let f : DecidableEq V → ℕ := fun inst ↦
    @sSup ℕ _ {k | ∃ π : @Finpartition (Finset V) (@Finset.instLattice V inst) _ Finset.univ,
      @IsRDPartition V _ inst G π ∧ π.parts.card = k}
  exact congrArg f (Subsingleton.elim _ ‹DecidableEq V›)

private lemma bddAbove_rdPartition_card [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddAbove {k | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsRDPartition π ∧ π.parts.card = k} :=
  ⟨Fintype.card V, fun _ ⟨π, _, hk⟩ ↦ hk ▸ π.card_parts_le_card.trans_eq Finset.card_univ⟩

/-- Every finite graph admits an RD-partition whose number of parts equals
`G.restrainedCoalitionNumber`. -/
theorem exists_isRDPartition_card_eq_restrainedCoalitionNumber [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsRDPartition π ∧ π.parts.card = G.restrainedCoalitionNumber := by
  rw [restrainedCoalitionNumber_def]
  obtain ⟨π, hπ⟩ := G.exists_isRDPartition
  exact Nat.sSup_mem
    (s := {k | ∃ π : Finpartition (Finset.univ : Finset V),
      G.IsRDPartition π ∧ π.parts.card = k})
    ⟨π.parts.card, π, hπ, rfl⟩ (bddAbove_rdPartition_card G)

lemma card_le_restrainedCoalitionNumber_of_isRDPartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {π : Finpartition (Finset.univ : Finset V)}
    (hπ : G.IsRDPartition π) : π.parts.card ≤ G.restrainedCoalitionNumber := by
  rw [restrainedCoalitionNumber_def]
  exact le_csSup (bddAbove_rdPartition_card G) ⟨π, hπ, rfl⟩

lemma restrainedCoalitionNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.restrainedCoalitionNumber ≤ Fintype.card V := by
  classical
  obtain ⟨π, _, hcard⟩ := G.exists_isRDPartition_card_eq_restrainedCoalitionNumber
  exact hcard ▸ π.card_parts_le_card.trans_eq Finset.card_univ

/-- Any graph on at least `2` vertices has restrained coalition number at least `2`. -/
theorem two_le_restrainedCoalitionNumber_of_two_le_card [Fintype V] (G : SimpleGraph V)
    (hV : 2 ≤ Fintype.card V) : 2 ≤ G.restrainedCoalitionNumber := by
  classical
  obtain ⟨π, hπ⟩ := G.exists_isRDPartition
  have hne : (Finset.univ : Finset V) ≠ ∅ := by
    intro h; have := congrArg Finset.card h; simp at this; omega
  have hpos : 0 < π.parts.card := Finset.card_pos.mpr (π.parts_nonempty hne)
  have htwo : 2 ≤ π.parts.card := by
    by_contra hlt
    obtain ⟨A, hA⟩ := Finset.card_eq_one.mp (by omega : π.parts.card = 1)
    have hAuniv : A = Finset.univ := by simpa [hA] using π.sup_parts
    have hcard1 : A.card = 1 := hπ.2 A (by simp [hA]) (by simp [hAuniv])
    rw [hAuniv, Finset.card_univ] at hcard1; omega
  exact htwo.trans (card_le_restrainedCoalitionNumber_of_isRDPartition hπ)

/-- The restrained coalition number of the complete graph $K_V$ equals $|V|$. -/
@[simp]
lemma restrainedCoalitionNumber_top [Fintype V] :
    (⊤ : SimpleGraph V).restrainedCoalitionNumber = Fintype.card V := by
  classical
  refine le_antisymm (⊤ : SimpleGraph V).restrainedCoalitionNumber_le_card ?_
  have hbot : (⊤ : SimpleGraph V).IsRDPartition ⊥ := by
    refine ⟨fun A hA hnA ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      by_cases hcard : Fintype.card V ≤ 2
      · have hle : Fintype.card V = 2 := by
          by_contra hne
          have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          have huniv : (({u} : Finset V) : Set V) = Set.univ := by
            ext w; simp [Subsingleton.elim w u]
          exact hnA (huniv ▸ (⊤ : SimpleGraph V).isRestrainedDominatingSet_univ)
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v, hvu⟩ := exists_ne u
        have hpair_fin : ({u, v} : Finset V) = Finset.univ := Finset.eq_univ_of_card _
          (by rw [Finset.card_pair hvu.symm, hle])
        have hpair : (({u} : Finset V) : Set V) ∪ ({v} : Finset V) = Set.univ := by
          rw [← Finset.coe_union]; change (({u, v} : Finset V) : Set V) = Set.univ
          rw [hpair_fin, Finset.coe_univ]
        have hn_v : ¬ (⊤ : SimpleGraph V).IsRestrainedDominatingSet (({v} : Finset V) : Set V) := by
          intro hrv
          obtain ⟨w, hw, hadj⟩ := hrv.2 u (by simpa using hvu.symm)
          have hmem : w ∈ ({u, v} : Finset V) := hpair_fin ▸ Finset.mem_univ w
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          · exact (⊤ : SimpleGraph V).loopless.irrefl w hadj
          · exact hw (by simp)
        exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩,
          ⟨Finset.disjoint_coe.mpr (Finset.disjoint_singleton.mpr hvu.symm), hnA, hn_v,
            hpair ▸ (⊤ : SimpleGraph V).isRestrainedDominatingSet_univ⟩⟩
      · have h3 : 3 ≤ Fintype.card V := by omega
        have hrd : (⊤ : SimpleGraph V).IsRestrainedDominatingSet (({u} : Finset V) : Set V) := by
          refine ⟨isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦
              ⟨u, by simp, by simpa using (show w ≠ u from by simpa using hw)⟩,
            fun w hw ↦ ?_⟩
          have hcard2 : 2 ≤ (Finset.univ.erase u).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard2
          rcases eq_or_ne a w with rfl | haw
          · exact ⟨b, by simpa using (Finset.mem_erase.mp hb).1, by simpa using hab⟩
          · exact ⟨a, by simpa using (Finset.mem_erase.mp ha).1, by simpa using haw.symm⟩
        exact absurd hrd hnA
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_restrainedCoalitionNumber_of_isRDPartition hbot

lemma Iso.restrainedCoalitionNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.restrainedCoalitionNumber = H.restrainedCoalitionNumber := by
  classical
  rw [restrainedCoalitionNumber_def, restrainedCoalitionNumber_def]; congr 1; ext k
  refine ⟨fun ⟨π, hπ, hk⟩ ↦ ?_, fun ⟨σ, hσ, hk⟩ ↦ ?_⟩
  · exact ⟨e.mapFinpartition π, (e.isRDPartition_map_iff π).mpr hπ, by simp [hk]⟩
  · exact ⟨e.symm.mapFinpartition σ, (e.symm.isRDPartition_map_iff σ).mpr hσ, by simp [hk]⟩

/-- The **restrained coalition graph** $RCG(G, \pi)$ of a partition `π` of `G`: vertices are parts
of `π`, and two parts are adjacent iff they form an RD-coalition in `G`. -/
def restrainedCoalitionGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) : SimpleGraph π.parts where
  Adj A B := G.IsRDCoalition (A.1 : Set V) (B.1 : Set V)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

@[simp, grind =]
lemma restrainedCoalitionGraph_adj_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (π : Finpartition (Finset.univ : Finset V)) (A B : π.parts) :
    (G.restrainedCoalitionGraph π).Adj A B ↔ G.IsRDCoalition (A.1 : Set V) (B.1 : Set V) :=
  Iff.rfl

/-- Graph isomorphism induces an isomorphism of restrained coalition graphs. -/
def Iso.restrainedCoalitionGraphIso [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.restrainedCoalitionGraph π ≃g H.restrainedCoalitionGraph (e.mapFinpartition π) where
  toFun A := ⟨A.1.map e.toEquiv.toEmbedding,
    (e.mem_parts_mapFinpartition_iff π _).mpr ⟨A.1, A.2, rfl⟩⟩
  invFun B := ⟨B.1.map e.symm.toEquiv.toEmbedding, by
    obtain ⟨A, hA, hAB⟩ := (e.mem_parts_mapFinpartition_iff π B.1).mp B.2
    have heq : B.1.map e.symm.toEquiv.toEmbedding = A := by
      rw [← hAB, Finset.map_map]; ext v; simp
    rw [heq]; exact hA⟩
  left_inv A := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext v; simp
  right_inv B := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext w; simp
  map_rel_iff' {A B} := by
    simp only [restrainedCoalitionGraph_adj_iff, Equiv.coe_fn_mk, Finset.coe_map,
      Equiv.coe_toEmbedding]
    exact e.isRDCoalition_image_iff (A.1 : Set V) (B.1 : Set V)

lemma Iso.restrainedCoalitionGraphIso_apply [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (π : Finpartition (Finset.univ : Finset V)) (A : π.parts) :
    ((e.restrainedCoalitionGraphIso π A : (e.mapFinpartition π).parts) : Finset W) =
      A.1.map e.toEquiv.toEmbedding := rfl

end RestrainedDomination

/-! ### 3. Nontrivial Witnesses -/

section Witnesses

/-- On $K_2$, `{0}` is a dominating set. -/
theorem isDominatingSet_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).IsDominatingSet ({(0 : Fin 2)} : Set (Fin 2)) :=
  isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
    ⟨0, rfl, by simpa using (show u ≠ 0 from by simpa using hu)⟩

/-- On $K_2$, `{0}` is not a restrained dominating set because `1` has no neighbor outside `{0}`. -/
theorem not_isRestrainedDominatingSet_top_fin_two_zero :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsRestrainedDominatingSet ({(0 : Fin 2)} : Set (Fin 2)) := by
  rw [← Finset.coe_singleton]; decide

/-- The restrained domination number of $K_2$ is `2` (strictly exceeding $\gamma(K_2) = 1$). -/
theorem restrainedDominationNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).restrainedDominationNumber = 2 := by
  refine le_antisymm ((⊤ : SimpleGraph (Fin 2)).restrainedDominationNumber_le_card.trans_eq
    (by simp)) ?_
  obtain ⟨D, hD, hcard⟩ :=
    (⊤ : SimpleGraph (Fin 2)).exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber
  have hall : ∀ S : Finset (Fin 2),
      (⊤ : SimpleGraph (Fin 2)).IsRestrainedDominatingSet (S : Set (Fin 2)) → S.card = 2 := by
    decide
  rw [← hcard, hall D hD]

/-- The coalition number of $K_2$ is `2`. -/
theorem coalitionNumber_top_fin_two : (⊤ : SimpleGraph (Fin 2)).coalitionNumber = 2 := by simp

/-- The restrained coalition number of $K_2$ is `2`. -/
theorem restrainedCoalitionNumber_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).restrainedCoalitionNumber = 2 := by simp

/-- On $K_3$, `{0}` is already a restrained dominating set. -/
theorem isRestrainedDominatingSet_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).IsRestrainedDominatingSet ({(0 : Fin 3)} : Set (Fin 3)) := by
  rw [← Finset.coe_singleton]; decide

/-- The restrained domination number of $K_3$ is `1`. -/
theorem restrainedDominationNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).restrainedDominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph (Fin 3)).one_le_restrainedDominationNumber_of_nonempty
  simpa using (⊤ : SimpleGraph (Fin 3)).restrainedDominationNumber_le_of_isRestrainedDominatingSet
    (D := {0}) (by simpa using isRestrainedDominatingSet_top_fin_three_zero)

/-- The coalition number of $K_3$ is `3`. -/
theorem coalitionNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).coalitionNumber = 3 := by simp

/-- The restrained coalition number of $K_3$ is `3`. -/
theorem restrainedCoalitionNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).restrainedCoalitionNumber = 3 := by simp

/-- The restrained domination number of $C_4$ is `2`. -/
theorem restrainedDominationNumber_cycleGraph_four :
    (cycleGraph 4).restrainedDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hrd :
        (cycleGraph 4).IsRestrainedDominatingSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
      decide
    simpa using (cycleGraph 4).restrainedDominationNumber_le_of_isRestrainedDominatingSet hrd
  · obtain ⟨D, hD, hcard⟩ :=
      (cycleGraph 4).exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber
    rw [← hcard]; by_contra hlt
    have hbad : ∀ S : Finset (Fin 4), S.card ≤ 1 →
        ¬ (cycleGraph 4).IsRestrainedDominatingSet (S : Set (Fin 4)) := by decide
    exact hbad D (by omega) hD

/-- On $C_4$, opposite vertices `{0}` and `{2}` form a dominating coalition. -/
theorem isCoalition_cycleGraph_four_zero_two :
    (cycleGraph 4).IsCoalition ({(0 : Fin 4)} : Set (Fin 4)) {(2 : Fin 4)} := by
  rw [← Finset.coe_singleton (0 : Fin 4), ← Finset.coe_singleton (2 : Fin 4)]; decide

/-- On $C_6$, overlapping sets `{0, 1}` and `{1, 3}` do not form a dominating coalition despite
neither dominating alone and their union `{0, 1, 3}` dominating. -/
theorem not_isCoalition_cycleGraph_six_overlap :
    ¬ (cycleGraph 6).IsCoalition ({(0 : Fin 6), 1} : Set (Fin 6)) {1, 3} := by
  have h : ¬ (cycleGraph 6).IsCoalition
      (({(0 : Fin 6), 1} : Finset (Fin 6)) : Set (Fin 6))
      (({(1 : Fin 6), 3} : Finset (Fin 6)) : Set (Fin 6)) := by decide
  simp only [Finset.coe_insert, Finset.coe_singleton] at h
  exact h

/-- On $C_4$, opposite vertices `{0}` and `{2}` do not form an RD-coalition because `{0, 2}`
leaves `1` with no neighbor outside `{0, 2}`. -/
theorem not_isRDCoalition_cycleGraph_four_zero_two :
    ¬ (cycleGraph 4).IsRDCoalition ({(0 : Fin 4)} : Set (Fin 4)) {(2 : Fin 4)} := by
  rw [← Finset.coe_singleton (0 : Fin 4), ← Finset.coe_singleton (2 : Fin 4)]; decide

/-- On $K_3$, overlapping sets `{0, 1}` and `{1, 2}` do not form an RD-coalition despite their
union being a restrained dominating set. -/
theorem not_isRDCoalition_top_fin_three_overlap :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsRDCoalition ({(0 : Fin 3), 1} : Set (Fin 3)) {1, 2} := by
  have h : ¬ (⊤ : SimpleGraph (Fin 3)).IsRDCoalition
      (({(0 : Fin 3), 1} : Finset (Fin 3)) : Set (Fin 3))
      (({(1 : Fin 3), 2} : Finset (Fin 3)) : Set (Fin 3)) := by decide
  simp only [Finset.coe_insert, Finset.coe_singleton] at h
  exact h

/-- On $C_4$, adjacent vertices `{0}` and `{1}` form an RD-coalition. -/
theorem isRDCoalition_cycleGraph_four_zero_one :
    (cycleGraph 4).IsRDCoalition ({(0 : Fin 4)} : Set (Fin 4)) {(1 : Fin 4)} := by
  rw [← Finset.coe_singleton (0 : Fin 4), ← Finset.coe_singleton (1 : Fin 4)]; decide

/-- The coalition number of $C_4$ is `4`. -/
theorem coalitionNumber_cycleGraph_four : (cycleGraph 4).coalitionNumber = 4 := by
  refine le_antisymm ((cycleGraph 4).coalitionNumber_le_card.trans_eq (by simp)) ?_
  have hpart :
      (cycleGraph 4).IsCoalitionPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) := by
    refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∀ x : Fin 4, ∃ y : Fin 4,
          (cycleGraph 4).IsCoalition (({x} : Finset (Fin 4)) : Set (Fin 4))
            (({y} : Finset (Fin 4)) : Set (Fin 4)) := by decide
      obtain ⟨v, hv⟩ := hex u
      exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_coalitionNumber_of_isCoalitionPartition hpart

/-- The restrained coalition number of $C_4$ is `4`. -/
theorem restrainedCoalitionNumber_cycleGraph_four :
    (cycleGraph 4).restrainedCoalitionNumber = 4 := by
  refine le_antisymm ((cycleGraph 4).restrainedCoalitionNumber_le_card.trans_eq (by simp)) ?_
  have hpart :
      (cycleGraph 4).IsRDPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) := by
    refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∀ x : Fin 4, ∃ y : Fin 4,
          (cycleGraph 4).IsRDCoalition (({x} : Finset (Fin 4)) : Set (Fin 4))
            (({y} : Finset (Fin 4)) : Set (Fin 4)) := by decide
      obtain ⟨v, hv⟩ := hex u
      exact ⟨{v}, Finpartition.mem_bot_iff.mpr ⟨v, Finset.mem_univ v, rfl⟩, hv⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA; simp
  simpa [Finpartition.card_bot] using card_le_restrainedCoalitionNumber_of_isRDPartition hpart

end Witnesses

end SimpleGraph
