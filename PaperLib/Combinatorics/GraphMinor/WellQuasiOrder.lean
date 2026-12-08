module

public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Order.WellFoundedSet

import PaperLib.Combinatorics.GraphMinor.Contraction
import PaperLib.Combinatorics.GraphMinor.Treewidth
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graph Minor Well-Quasi-Ordering Framework

This module develops the order-theoretic framework for finite simple graphs on the canonical sigma
carrier `Σ n : ℕ, SimpleGraph (Fin n)` strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): the graph minor and strict minor relations, minor-closed
classes, well-foundedness of the strict minor order, partially well-ordered base classes,
forbidden-minor characterizations of edgeless graphs and finite forests, infinite-antichain
sharpness counterexamples separating minors from subgraph copies, induced embeddings, and
topological minors, and an infinite counterexample to minor antisymmetry up to isomorphism.

The Robertson–Seymour Graph Minor Theorem (`PaperLib.SimpleGraph.wellQuasiOrdered_finMinorRel`)
and its `@[megatheorem_corollary]` consequences live downstream in
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour` (building on the standard-axioms equivalences
in `PaperLib.Combinatorics.GraphMinor.ObstructionSet`) and
`PaperLib.Combinatorics.GraphMinor.TanglesGridMinor`.

## Main declarations

* `SimpleGraph.finMinorRel`, `SimpleGraph.instIsPreorderFinMinorRel`,
  `SimpleGraph.strictFinMinorRel`, `SimpleGraph.IsMinorClosed`, `SimpleGraph.finEmbeddingRel`,
  `SimpleGraph.finCopyRel`, `SimpleGraph.finTopologicalMinorRel`
* `SimpleGraph.nonempty_iso_of_isMinor_of_card_eq_of_ncard_edgeSet_eq`,
  `SimpleGraph.wellFounded_strictFinMinorRel`, `SimpleGraph.partiallyWellOrderedOn_bounded_card`,
  `SimpleGraph.partiallyWellOrderedOn_edgeless`, `SimpleGraph.partiallyWellOrderedOn_complete`,
  `SimpleGraph.isMinorClosed_edgeless`, `SimpleGraph.eq_bot_iff_not_isMinor_completeGraph_fin2`,
  `SimpleGraph.isMinorClosed_isAcyclic`,
  `SimpleGraph.mem_isAcyclic_iff_not_isMinor_completeGraph_fin3`
* `SimpleGraph.isEmpty_copy_cycleGraph_of_ne`, `SimpleGraph.isEmpty_embedding_cycleGraph_of_ne`,
  `SimpleGraph.isAntichain_cycleGraph_finEmbeddingRel`,
  `SimpleGraph.not_wellQuasiOrdered_finEmbeddingRel`,
  `SimpleGraph.isAntichain_cycleGraph_finCopyRel`, `SimpleGraph.not_wellQuasiOrdered_finCopyRel`
* `SimpleGraph.necklaceGraph`, `SimpleGraph.degree_necklaceGraph_inl`,
  `SimpleGraph.degree_necklaceGraph_inr`, `SimpleGraph.not_isTopologicalMinor_necklaceGraph_of_ne`,
  `SimpleGraph.not_wellQuasiOrdered_finTopologicalMinorRel`
* `SimpleGraph.isMinor_completeGraph_nat_sum_bot_unit`,
  `SimpleGraph.isMinor_sum_bot_unit_completeGraph_nat`,
  `SimpleGraph.isEmpty_iso_completeGraph_nat_sum_bot_unit`
-/

@[expose] public section

namespace SimpleGraph

section RelationsAndMinorClosed

/-- The graph minor relation on finite simple graphs indexed by `Σ n : ℕ, SimpleGraph (Fin n)`. -/
def finMinorRel (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop := IsMinor G.2 H.2

/-- Definitional expansion of `SimpleGraph.finMinorRel`. -/
lemma finMinorRel_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    finMinorRel G H = IsMinor G.2 H.2 := rfl

/-- Characterization of `SimpleGraph.finMinorRel` as `IsMinor G.2 H.2`. -/
@[simp, grind =] lemma finMinorRel_iff {G H : Σ n : ℕ, SimpleGraph (Fin n)} :
    finMinorRel G H ↔ IsMinor G.2 H.2 := Iff.rfl

/-- `SimpleGraph.finMinorRel` is a preorder on `Σ n : ℕ, SimpleGraph (Fin n)`. -/
instance instIsPreorderFinMinorRel :
    IsPreorder (Σ n : ℕ, SimpleGraph (Fin n)) finMinorRel where
  refl G := IsMinor.refl G.2
  trans _ _ _ h₁ h₂ := h₁.trans h₂

/-- The strict minor relation on `Σ n : ℕ, SimpleGraph (Fin n)`: `G` is a minor of `H` while `H`
is not a minor of `G`. -/
def strictFinMinorRel (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop :=
  finMinorRel G H ∧ ¬ finMinorRel H G

/-- Definitional expansion of `SimpleGraph.strictFinMinorRel`. -/
lemma strictFinMinorRel_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    strictFinMinorRel G H = (finMinorRel G H ∧ ¬ finMinorRel H G) := rfl

/-- Characterization of `SimpleGraph.strictFinMinorRel` as `IsMinor G.2 H.2 ∧ ¬ IsMinor H.2 G.2`.
-/
@[simp, grind =] lemma strictFinMinorRel_iff {G H : Σ n : ℕ, SimpleGraph (Fin n)} :
    strictFinMinorRel G H ↔ IsMinor G.2 H.2 ∧ ¬ IsMinor H.2 G.2 := Iff.rfl

/-- A class `ℱ` of finite simple graphs on `Σ n : ℕ, SimpleGraph (Fin n)` is *minor-closed* if
every minor of a graph in `ℱ` also belongs to `ℱ`. -/
def IsMinorClosed (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃G H : Σ n : ℕ, SimpleGraph (Fin n)⦄, H ∈ ℱ → IsMinor G.2 H.2 → G ∈ ℱ

/-- Definitional expansion of `SimpleGraph.IsMinorClosed`. -/
lemma isMinorClosed_def (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))) :
    IsMinorClosed ℱ =
      ∀ ⦃G H : Σ n : ℕ, SimpleGraph (Fin n)⦄, H ∈ ℱ → IsMinor G.2 H.2 → G ∈ ℱ := rfl

/-- Characterization of `SimpleGraph.IsMinorClosed`: `ℱ` is closed downward under minors. -/
@[grind =] lemma isMinorClosed_iff {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))} :
    IsMinorClosed ℱ ↔
      ∀ ⦃G H : Σ n : ℕ, SimpleGraph (Fin n)⦄, H ∈ ℱ → IsMinor G.2 H.2 → G ∈ ℱ := Iff.rfl

/-- The empty class of finite simple graphs is minor-closed. -/
@[simp] theorem isMinorClosed_empty : IsMinorClosed ∅ := fun _ _ hH _ ↦ hH.elim

/-- The universal class of all finite simple graphs is minor-closed. -/
@[simp] theorem isMinorClosed_univ : IsMinorClosed Set.univ := fun _ _ _ _ ↦ Set.mem_univ _

/-- The intersection of two minor-closed classes is minor-closed. -/
theorem IsMinorClosed.inter {ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h₁ : IsMinorClosed ℱ₁) (h₂ : IsMinorClosed ℱ₂) : IsMinorClosed (ℱ₁ ∩ ℱ₂) :=
  fun _ _ hH hGH ↦ ⟨h₁ hH.1 hGH, h₂ hH.2 hGH⟩

/-- The union of two minor-closed classes is minor-closed. -/
theorem IsMinorClosed.union {ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h₁ : IsMinorClosed ℱ₁) (h₂ : IsMinorClosed ℱ₂) : IsMinorClosed (ℱ₁ ∪ ℱ₂) :=
  fun _ _ hH hGH ↦ hH.imp (fun h ↦ h₁ h hGH) (fun h ↦ h₂ h hGH)

/-- An arbitrary intersection of minor-closed classes is minor-closed. -/
theorem isMinorClosed_iInter {ι : Type*} {ℱ : ι → Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h : ∀ i, IsMinorClosed (ℱ i)) : IsMinorClosed (⋂ i, ℱ i) :=
  fun _ _ hH hGH ↦ Set.mem_iInter.mpr fun i ↦ h i (Set.mem_iInter.mp hH i) hGH

/-- An arbitrary union of minor-closed classes is minor-closed. -/
theorem isMinorClosed_iUnion {ι : Type*} {ℱ : ι → Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (h : ∀ i, IsMinorClosed (ℱ i)) : IsMinorClosed (⋃ i, ℱ i) :=
  fun _ _ hH hGH ↦ let ⟨i, hi⟩ := Set.mem_iUnion.mp hH; Set.mem_iUnion.mpr ⟨i, h i hi hGH⟩

/-- The class of finite simple graphs excluding a fixed graph `H` as a minor is minor-closed. -/
theorem isMinorClosed_not_isMinor {W : Type*} (H : SimpleGraph W) :
    IsMinorClosed {G : Σ n : ℕ, SimpleGraph (Fin n) | ¬ IsMinor H G.2} :=
  fun _ _ hH hGH hmin ↦ hH (hmin.trans hGH)

/-- The class of finite simple graphs excluding every graph in a family `H` as a minor is
minor-closed. -/
theorem isMinorClosed_forall_not_isMinor {ι : Type*} {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) :
    IsMinorClosed {G : Σ n : ℕ, SimpleGraph (Fin n) | ∀ i, ¬ IsMinor (H i) G.2} :=
  fun _ _ hH hGH i hmin ↦ hH i (hmin.trans hGH)

/-- The induced-subgraph embedding relation on `Σ n : ℕ, SimpleGraph (Fin n)`. -/
def finEmbeddingRel (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop := Nonempty (G.2 ↪g H.2)

/-- Definitional expansion of `SimpleGraph.finEmbeddingRel`. -/
lemma finEmbeddingRel_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    finEmbeddingRel G H = Nonempty (G.2 ↪g H.2) := rfl

/-- Characterization of `SimpleGraph.finEmbeddingRel` as `Nonempty (G.2 ↪g H.2)`. -/
@[simp, grind =] lemma finEmbeddingRel_iff {G H : Σ n : ℕ, SimpleGraph (Fin n)} :
    finEmbeddingRel G H ↔ Nonempty (G.2 ↪g H.2) := Iff.rfl

/-- The subgraph-copy relation on `Σ n : ℕ, SimpleGraph (Fin n)`. -/
def finCopyRel (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop := Nonempty (Copy G.2 H.2)

/-- Definitional expansion of `SimpleGraph.finCopyRel`. -/
lemma finCopyRel_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    finCopyRel G H = Nonempty (Copy G.2 H.2) := rfl

/-- Characterization of `SimpleGraph.finCopyRel` as `Nonempty (Copy G.2 H.2)`. -/
@[simp, grind =] lemma finCopyRel_iff {G H : Σ n : ℕ, SimpleGraph (Fin n)} :
    finCopyRel G H ↔ Nonempty (Copy G.2 H.2) := Iff.rfl

/-- The topological minor relation on `Σ n : ℕ, SimpleGraph (Fin n)`. -/
def finTopologicalMinorRel (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop := IsTopologicalMinor G.2 H.2

/-- Definitional expansion of `SimpleGraph.finTopologicalMinorRel`. -/
lemma finTopologicalMinorRel_def (G H : Σ n : ℕ, SimpleGraph (Fin n)) :
    finTopologicalMinorRel G H = IsTopologicalMinor G.2 H.2 := rfl

/-- Characterization of `SimpleGraph.finTopologicalMinorRel` as `IsTopologicalMinor G.2 H.2`. -/
@[simp, grind =] lemma finTopologicalMinorRel_iff {G H : Σ n : ℕ, SimpleGraph (Fin n)} :
    finTopologicalMinorRel G H ↔ IsTopologicalMinor G.2 H.2 := Iff.rfl

end RelationsAndMinorClosed

section StandardAxiomsBaseCases

/-- A minor `H ⪯ G` between finite simple graphs with the same vertex and edge counts is
isomorphic to `G`. -/
theorem nonempty_iso_of_isMinor_of_card_eq_of_ncard_edgeSet_eq
    {W V : Type*} [Fintype W] [Fintype V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hHG : IsMinor H G) (hcard : Fintype.card W = Fintype.card V)
    (hedge : H.edgeSet.ncard = G.edgeSet.ncard) : Nonempty (H ≃g G) := by
  classical
  obtain ⟨B, hB⟩ := (isMinor_iff H G).mp hHG
  have hexcess : ∑ w : W, ((B w).ncard - 1) = 0 := by
    have hle := hB.ncard_edgeSet_add_sum_branch_excess_le; omega
  have hncard_one : ∀ w : W, (B w).ncard = 1 := fun w ↦ by
    have hzero := (Finset.sum_eq_zero_iff.mp hexcess) w (Finset.mem_univ w)
    have hpos : 0 < (B w).ncard := (Set.ncard_pos (Set.toFinite _)).mpr (hB.nonempty w)
    omega
  let f : W → V := fun w ↦ (hB.nonempty w).some
  have hf_mem : ∀ w : W, f w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
  have hB_eq : ∀ w : W, B w = {f w} := fun w ↦
    (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr (hf_mem w))
      (by rw [hncard_one w, Set.ncard_singleton])).symm
  have hf_inj : Function.Injective f := fun u v huv ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hf_mem u) (huv ▸ hf_mem v)
  have hf_adj : ∀ ⦃u v : W⦄, H.Adj u v → G.Adj (f u) (f v) := fun u v huv ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
    rw [hB_eq u, Set.mem_singleton_iff] at hx
    rw [hB_eq v, Set.mem_singleton_iff] at hy
    rwa [← hx, ← hy]
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let φ : H →g G := { toFun := f, map_rel' := fun h ↦ hf_adj h }
  have hmap_card : (Sym2.map φ '' H.edgeSet).ncard = H.edgeSet.ncard :=
    Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective hf_inj)
  have hmap_eq : Sym2.map φ '' H.edgeSet = G.edgeSet :=
    Set.eq_of_subset_of_ncard_le φ.image_edgeSet_subset (by omega)
  refine ⟨{ toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := fun {u v} ↦ ?_ }⟩
  change G.Adj (f u) (f v) ↔ H.Adj u v
  refine ⟨fun hg ↦ ?_, fun hh ↦ hf_adj hh⟩
  have hmem : Sym2.map φ s(u, v) ∈ G.edgeSet := by rw [Sym2.map_mk]; exact G.mem_edgeSet.mpr hg
  rw [← hmap_eq] at hmem
  rcases hmem with ⟨e', he', heq⟩
  have he'eq : e' = s(u, v) := Sym2.map.injective hf_inj heq
  subst he'eq; exact H.mem_edgeSet.mp he'

/-- Unconditional (under standard Lean axioms) well-foundedness of the strict graph minor relation
  on
finite simple
graphs `Σ n : ℕ, SimpleGraph (Fin n)`. -/
theorem wellFounded_strictFinMinorRel : WellFounded strictFinMinorRel := by
  let meas : (Σ n : ℕ, SimpleGraph (Fin n)) → ℕ × ℕ := fun G ↦ (G.1, G.2.edgeSet.ncard)
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) meas) ?_
    (InvImage.wf meas (wellFounded_lt.prod_lex wellFounded_lt))
  rintro ⟨m, G⟩ ⟨n, H⟩ hGH
  rcases strictFinMinorRel_iff.mp hGH with ⟨hmin, hnmin⟩
  have hcard_le : m ≤ n := by simpa using hmin.card_le
  rcases hcard_le.lt_or_eq with hlt | rfl
  · exact Prod.Lex.left _ _ hlt
  · have hedge_le : G.edgeSet.ncard ≤ H.edgeSet.ncard := hmin.ncard_edgeSet_le
    rcases hedge_le.lt_or_eq with hlt_e | hedge_eq
    · exact Prod.Lex.right _ hlt_e
    · obtain ⟨e⟩ := nonempty_iso_of_isMinor_of_card_eq_of_ncard_edgeSet_eq hmin rfl hedge_eq
      exact False.elim (hnmin e.symm.toCopy.isMinor)

/-- Base case (under standard Lean axioms): for every bound `N : ℕ`, the set of finite simple graphs
on at most `N`
vertices is partially well-ordered under `SimpleGraph.finMinorRel`. -/
theorem partiallyWellOrderedOn_bounded_card (N : ℕ) :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.1 ≤ N}.PartiallyWellOrderedOn finMinorRel := by
  have hfin : {G : Σ n : ℕ, SimpleGraph (Fin n) | G.1 ≤ N}.Finite := by
    have hsub : {G : Σ n : ℕ, SimpleGraph (Fin n) | G.1 ≤ N} ⊆
        ⋃ n ∈ Set.Iic N, Sigma.mk n '' (Set.univ : Set (SimpleGraph (Fin n))) := by
      rintro ⟨n, G⟩ hn; exact Set.mem_biUnion hn ⟨G, Set.mem_univ G, rfl⟩
    refine ((Set.finite_Iic N).biUnion fun n _ ↦ ?_).subset hsub
    exact Set.finite_univ.image _
  exact hfin.partiallyWellOrderedOn

/-- Base case (under standard Lean axioms): the class of edgeless finite simple graphs is partially
well-ordered under
`SimpleGraph.finMinorRel`. -/
theorem partiallyWellOrderedOn_edgeless :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2 = ⊥}.PartiallyWellOrderedOn finMinorRel := by
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := ℕ) (fun k ↦ (f k).1)
  refine ⟨i, j, hij, ?_⟩
  rw [finMinorRel_iff, hf i, hf j]
  exact IsMinor.of_injective_of_adj (Fin.castLE_injective hle) fun _ _ h ↦ h.elim

/-- Base case (under standard Lean axioms): the class of complete finite simple graphs is partially
well-ordered under
`SimpleGraph.finMinorRel`. -/
theorem partiallyWellOrderedOn_complete :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2 = ⊤}.PartiallyWellOrderedOn finMinorRel := by
  rw [Set.partiallyWellOrderedOn_iff_exists_lt]
  intro f hf
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le (α := ℕ) (fun k ↦ (f k).1)
  refine ⟨i, j, hij, ?_⟩
  rw [finMinorRel_iff, hf i, hf j]
  exact IsMinor.of_injective_of_adj (Fin.castLE_injective hle) fun _ _ hne ↦
    (Fin.castLE_injective hle).ne hne

/-- The class of edgeless finite simple graphs is minor-closed. -/
theorem isMinorClosed_edgeless :
    IsMinorClosed {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2 = ⊥} :=
  fun _ _ hH hGH ↦ hGH.eq_bot_of_eq_bot hH

/-- Under standard Lean axioms, finite forbidden-minor characterization of edgeless graphs: a
simple graph `G` is
edgeless if and only if it excludes $K_2$ (`completeGraph (Fin 2)`) as a minor. -/
theorem eq_bot_iff_not_isMinor_completeGraph_fin2 {V : Type*} {G : SimpleGraph V} :
    G = ⊥ ↔ ¬ IsMinor (completeGraph (Fin 2)) G := by
  refine ⟨fun hG hmin ↦ ?_, fun hnot ↦ ?_⟩
  · have hbot : completeGraph (Fin 2) = ⊥ := hmin.eq_bot_of_eq_bot hG
    have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj
  · ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    let f : Fin 2 → V := fun | 0 => u | 1 => v
    have hfinj : Function.Injective f := fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [rfl, False.elim (hadj.ne hij), False.elim (hadj.ne hij.symm), rfl]
    have hfadj : ∀ ⦃i j : Fin 2⦄, (completeGraph (Fin 2)).Adj i j → G.Adj (f i) (f j) := by
      intro i j hij; fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hadj, hadj.symm, absurd rfl hij]
    exact hnot (IsMinor.of_injective_of_adj hfinj hfadj)

/-- The class of finite acyclic simple graphs (forests) is minor-closed. -/
theorem isMinorClosed_isAcyclic :
    IsMinorClosed {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsAcyclic} := fun _ _ hH hGH ↦
  isAcyclic_iff_not_isMinor_completeGraph_fin3.mpr fun hmin ↦
    isAcyclic_iff_not_isMinor_completeGraph_fin3.mp hH (hmin.trans hGH)

/-- Under standard Lean axioms, finite forbidden-minor characterization of finite forests in
`Σ n : ℕ, SimpleGraph (Fin n)`: membership in the acyclic class is equivalent to excluding $K_3$
(`completeGraph (Fin 3)`) as a minor. -/
theorem mem_isAcyclic_iff_not_isMinor_completeGraph_fin3 (G : Σ n : ℕ, SimpleGraph (Fin n)) :
    G ∈ {H : Σ n : ℕ, SimpleGraph (Fin n) | H.2.IsAcyclic} ↔
      ¬ IsMinor (completeGraph (Fin 3)) G.2 :=
  isAcyclic_iff_not_isMinor_completeGraph_fin3

/-- Non-vacuity witness on `Fin 2`: the singleton `{⟨2, completeGraph (Fin 2)⟩}` is not
minor-closed because its edgeless spanning subgraph `⟨2, ⊥⟩` is a proper minor outside it. -/
theorem not_isMinorClosed_singleton_completeGraph_fin2 :
    ¬ IsMinorClosed ({⟨2, completeGraph (Fin 2)⟩} : Set (Σ n : ℕ, SimpleGraph (Fin n))) := by
  intro hclosed
  have hmem : (⟨2, (⊥ : SimpleGraph (Fin 2))⟩ : Σ n : ℕ, SimpleGraph (Fin n)) ∈
      ({⟨2, completeGraph (Fin 2)⟩} : Set (Σ n : ℕ, SimpleGraph (Fin n))) :=
    hclosed (Set.mem_singleton _) (IsMinor.of_le bot_le)
  rw [Set.mem_singleton_iff, Sigma.mk.inj_iff] at hmem
  have heq : (⊥ : SimpleGraph (Fin 2)) = completeGraph (Fin 2) := eq_of_heq hmem.2
  have hadj : (completeGraph (Fin 2)).Adj 0 1 := by decide
  rw [← heq] at hadj; exact hadj

end StandardAxiomsBaseCases

section CycleAntichain

/-- No cycle graph $C_m$ (`m ≥ 3`) embeds as a subgraph copy into any cycle graph $C_n$ with
`m ≠ n`. -/
theorem isEmpty_copy_cycleGraph_of_ne {m n : ℕ} (hm : 3 ≤ m) (hne : m ≠ n) :
    IsEmpty (Copy (cycleGraph m) (cycleGraph n)) := by
  refine ⟨fun f ↦ ?_⟩
  have hm_nz : NeZero m := ⟨by omega⟩
  have hclosed : ∀ ⦃x y : Fin n⦄, x ∈ Set.range f → (cycleGraph n).Adj x y → y ∈ Set.range f := by
    rintro _ y ⟨u, rfl⟩ hxy
    have hadj_plus : (cycleGraph m).Adj u (u + 1) := TauCeti.cycleGraph_adj_add_one hm u
    have hadj_minus : (cycleGraph m).Adj u (u - 1) := by
      simpa [sub_add_cancel] using (TauCeti.cycleGraph_adj_add_one hm (u - 1)).symm
    have hne_pm : u + 1 ≠ u - 1 := fun heq ↦ by
      have h1 : u + (1 + 1) = u + 0 := by
        rw [add_zero, ← add_assoc, (sub_eq_iff_eq_add.mp heq.symm).symm]
      have h2 : ((1 : Fin m) + 1).val = 0 := congrArg Fin.val (add_left_cancel h1)
      simp only [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m),
        Nat.mod_eq_of_lt (by omega : 1 + 1 < m)] at h2
      omega
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj (f.toHom.map_adj hadj_plus)
        (f.toHom.map_adj hadj_minus) hxy with h | h | h
    · exact False.elim (hne_pm (f.injective h))
    · exact ⟨u - 1, h⟩
    · exact ⟨u + 1, h.symm⟩
  have hreach : ∀ {a b : Fin n}, a ∈ Set.range f → (cycleGraph n).Reachable a b →
      b ∈ Set.range f := by
    rintro a b ha ⟨p⟩
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih => exact ih (hclosed ha hxy)
  have hsurj : Function.Surjective f := fun v ↦
    hreach ⟨0, rfl⟩ ((preconnected_cycleGraph (n := n)) (f 0) v)
  have hcard : Fintype.card (Fin m) = Fintype.card (Fin n) :=
    Fintype.card_of_bijective ⟨f.injective, hsurj⟩
  simp only [Fintype.card_fin] at hcard
  exact hne hcard

/-- No cycle graph $C_m$ (`m ≥ 3`) embeds as an induced subgraph into any cycle graph $C_n$ with
`m ≠ n`. -/
theorem isEmpty_embedding_cycleGraph_of_ne {m n : ℕ} (hm : 3 ≤ m) (hne : m ≠ n) :
    IsEmpty (cycleGraph m ↪g cycleGraph n) :=
  ⟨fun e ↦ (isEmpty_copy_cycleGraph_of_ne hm hne).false e.toCopy⟩

/-- The family `{⟨k + 3, cycleGraph (k + 3)⟩ | k : ℕ}` forms an infinite antichain under the
induced-subgraph relation `SimpleGraph.finEmbeddingRel`. -/
theorem isAntichain_cycleGraph_finEmbeddingRel :
    IsAntichain finEmbeddingRel
      (Set.range fun k : ℕ ↦ (⟨k + 3, cycleGraph (k + 3)⟩ : Σ n : ℕ, SimpleGraph (Fin n))) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij ⟨e⟩
  have hne : i + 3 ≠ j + 3 := fun h ↦ by
    have : i = j := by omega
    subst this; exact hij rfl
  exact (isEmpty_embedding_cycleGraph_of_ne (by omega) hne).false e

/-- Sharpness counterexample: the induced-subgraph relation `SimpleGraph.finEmbeddingRel` is not a
well-quasi-order on finite simple graphs. -/
theorem not_wellQuasiOrdered_finEmbeddingRel : ¬ WellQuasiOrdered finEmbeddingRel := fun hwqo ↦ by
  obtain ⟨i, j, hij, ⟨e⟩⟩ := hwqo fun k ↦ ⟨k + 3, cycleGraph (k + 3)⟩
  exact (isEmpty_embedding_cycleGraph_of_ne (by omega) (by omega)).false e

/-- The family `{⟨k + 3, cycleGraph (k + 3)⟩ | k : ℕ}` forms an infinite antichain under the
subgraph-copy relation `SimpleGraph.finCopyRel`. -/
theorem isAntichain_cycleGraph_finCopyRel :
    IsAntichain finCopyRel
      (Set.range fun k : ℕ ↦ (⟨k + 3, cycleGraph (k + 3)⟩ : Σ n : ℕ, SimpleGraph (Fin n))) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij ⟨f⟩
  have hne : i + 3 ≠ j + 3 := fun h ↦ by
    have : i = j := by omega
    subst this; exact hij rfl
  exact (isEmpty_copy_cycleGraph_of_ne (by omega) hne).false f

/-- Sharpness counterexample: the subgraph-copy relation `SimpleGraph.finCopyRel` is not a
well-quasi-order on finite simple graphs. -/
theorem not_wellQuasiOrdered_finCopyRel : ¬ WellQuasiOrdered finCopyRel := fun hwqo ↦ by
  obtain ⟨i, j, hij, ⟨f⟩⟩ := hwqo fun k ↦ ⟨k + 3, cycleGraph (k + 3)⟩
  exact (isEmpty_copy_cycleGraph_of_ne (by omega) (by omega)).false f

end CycleAntichain

section NecklaceAntichain

/-- The $n$-bead **necklace graph** on `Fin n ⊕ (Fin n × Bool)` ($3n$ vertices): each hub
`Sum.inl i` is joined by two parallel length-$2$ paths (with midpoints `Sum.inr (i, false)` and
`Sum.inr (i, true)`) to the next hub `Sum.inl (i + 1)`. For `n ≥ 3`, every hub has degree `4` and
every midpoint has degree `2`. -/
def necklaceGraph (n : ℕ) : SimpleGraph (Fin n ⊕ (Fin n × Bool)) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr (j, _) => j.val = i.val ∨ (j.val + 1) % n = i.val
    | Sum.inr (j, _), Sum.inl i => j.val = i.val ∨ (j.val + 1) % n = i.val
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

/-- Decidable adjacency instance for `SimpleGraph.necklaceGraph`. -/
instance instDecidableRelNecklaceGraphAdj (n : ℕ) : DecidableRel (necklaceGraph n).Adj :=
  fun u v ↦ by cases u <;> cases v <;> dsimp [necklaceGraph] <;> infer_instance

/-- Definitional expansion of adjacency in `SimpleGraph.necklaceGraph`. -/
lemma necklaceGraph_def (n : ℕ) (u v : Fin n ⊕ (Fin n × Bool)) :
    (necklaceGraph n).Adj u v =
      match u, v with
      | Sum.inl i, Sum.inr (j, _) => j.val = i.val ∨ (j.val + 1) % n = i.val
      | Sum.inr (j, _), Sum.inl i => j.val = i.val ∨ (j.val + 1) % n = i.val
      | _, _ => False := rfl

/-- No two cycle vertices (`Sum.inl`) are adjacent in `SimpleGraph.necklaceGraph`. -/
@[simp]
lemma not_necklaceGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    ¬ (necklaceGraph n).Adj (Sum.inl i) (Sum.inl j) := id

/-- No two midpoint vertices (`Sum.inr`) are adjacent in `SimpleGraph.necklaceGraph`. -/
@[simp]
lemma not_necklaceGraph_adj_inr_inr (n : ℕ) (p q : Fin n × Bool) :
    ¬ (necklaceGraph n).Adj (Sum.inr p) (Sum.inr q) := id

/-- Adjacency characterization between a cycle vertex `Sum.inl i` and a midpoint `Sum.inr (j, b)`
in `SimpleGraph.necklaceGraph`. -/
@[simp, grind =]
lemma necklaceGraph_adj_inl_inr (n : ℕ) (i j : Fin n) (b : Bool) :
    (necklaceGraph n).Adj (Sum.inl i) (Sum.inr (j, b)) ↔
      j.val = i.val ∨ (j.val + 1) % n = i.val := Iff.rfl

/-- Adjacency characterization between a midpoint `Sum.inr (j, b)` and a cycle vertex `Sum.inl i`
in `SimpleGraph.necklaceGraph`. -/
@[simp, grind =]
lemma necklaceGraph_adj_inr_inl (n : ℕ) (j : Fin n) (b : Bool) (i : Fin n) :
    (necklaceGraph n).Adj (Sum.inr (j, b)) (Sum.inl i) ↔
      j.val = i.val ∨ (j.val + 1) % n = i.val := Iff.rfl

private lemma fin_val_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one' n, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_one_val_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : Fin n) :
    (j + 1).val = (j.val + 1) % n := by
  rw [Fin.val_add, fin_val_one_of_two_le hn]

private lemma necklaceGraph_adj_inl_inr_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {i j : Fin n} {b : Bool} :
    (necklaceGraph n).Adj (Sum.inl i) (Sum.inr (j, b)) ↔ j = i ∨ j + 1 = i := by
  rw [necklaceGraph_adj_inl_inr, ← fin_add_one_val_eq hn j]
  simp only [Fin.ext_iff]

private lemma fin_ne_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i ≠ i + 1 := fun h ↦ by
  have h01 : (0 : Fin n) = 1 := add_left_cancel (a := i) (by rw [add_zero]; exact h)
  have hval : (0 : Fin n).val = (1 : Fin n).val := congrArg Fin.val h01
  rw [Fin.val_zero, fin_val_one_of_two_le hn] at hval; omega

/-- Every hub `Sum.inl i` of `necklaceGraph n` (`n ≥ 3`) has degree `4`. -/
theorem degree_necklaceGraph_inl {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (necklaceGraph n).degree (Sum.inl i) = 4 := by
  have hn_nz : NeZero n := ⟨by omega⟩
  have hne : i - 1 ≠ i := fun h ↦ fin_ne_add_one (by omega) i (sub_eq_iff_eq_add.mp h)
  have hnf : (necklaceGraph n).neighborFinset (Sum.inl i) =
      {Sum.inr (i, false), Sum.inr (i, true),
       Sum.inr (i - 1, false), Sum.inr (i - 1, true)} := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases v with k | ⟨j, b⟩
    · simp
    · rw [necklaceGraph_adj_inl_inr_iff (by omega)]
      cases b <;> simp [eq_sub_iff_add_eq]
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp [hne.symm]
  · simp [hne.symm]

/-- Every midpoint `Sum.inr p` of `necklaceGraph n` (`n ≥ 3`) has degree `2`. -/
theorem degree_necklaceGraph_inr {n : ℕ} (hn : 3 ≤ n) (p : Fin n × Bool) :
    (necklaceGraph n).degree (Sum.inr p) = 2 := by
  have hn_nz : NeZero n := ⟨by omega⟩
  rcases p with ⟨j, b⟩
  have hnf : (necklaceGraph n).neighborFinset (Sum.inr (j, b)) =
      {Sum.inl j, Sum.inl (j + 1)} := by
    ext v
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rcases v with i | ⟨k, b'⟩
    · rw [adj_comm, necklaceGraph_adj_inl_inr_iff (by omega)]; simp [eq_comm]
    · simp
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_pair]
  exact fun h ↦ fin_ne_add_one (by omega) j (Sum.inl.inj h)

private def necklaceSide {n : ℕ} (u₀ c : Fin n) :
    Fin n ⊕ (Fin n × Bool) → Bool
  | Sum.inl x => decide ((x - u₀).val < (c - u₀).val)
  | Sum.inr (j, _) => decide ((j - u₀).val < (c - u₀).val)

private lemma necklaceSide_eq_of_adj {n : ℕ} [NeZero n] (hn : 2 ≤ n) {u₀ c : Fin n}
    {v w : Fin n ⊕ (Fin n × Bool)} (hadj : (necklaceGraph n).Adj v w)
    (hv_u₀ : v ≠ Sum.inl u₀) (hv_c : v ≠ Sum.inl c)
    (hw_u₀ : w ≠ Sum.inl u₀) (hw_c : w ≠ Sum.inl c) :
    necklaceSide u₀ c v = necklaceSide u₀ c w := by
  have step : ∀ {x j : Fin n} {b : Bool}, (necklaceGraph n).Adj (Sum.inl x) (Sum.inr (j, b)) →
      x ≠ u₀ → x ≠ c → necklaceSide u₀ c (Sum.inl x) = necklaceSide u₀ c (Sum.inr (j, b)) := by
    intro x j b h hxu hxc
    rw [necklaceGraph_adj_inl_inr_iff hn] at h
    dsimp [necklaceSide]
    rcases h with rfl | rfl
    · rfl
    · have hjx : j - u₀ = j + 1 - u₀ - 1 := by rw [add_sub_right_comm, add_sub_cancel_right]
      have hpos : 1 ≤ (j + 1 - u₀).val :=
        Nat.pos_of_ne_zero (Fin.val_ne_of_ne (sub_ne_zero.mpr hxu))
      have hsub : ((j + 1 - u₀) - 1).val = (j + 1 - u₀).val - 1 := by
        rw [Fin.sub_val_of_le (by rw [Fin.le_iff_val_le_val, fin_val_one_of_two_le hn]; exact hpos),
          fin_val_one_of_two_le hn]
      have hne_val : (j + 1 - u₀).val ≠ (c - u₀).val :=
        Fin.val_ne_of_ne fun heq ↦ hxc (sub_left_inj.mp heq)
      rw [hjx, hsub]
      exact decide_eq_decide.mpr (by omega)
  rcases v with x | ⟨j, b⟩ <;> rcases w with y | ⟨k, b'⟩
  · exact False.elim hadj
  · exact step hadj (fun h ↦ hv_u₀ (congrArg Sum.inl h)) (fun h ↦ hv_c (congrArg Sum.inl h))
  · exact (step hadj.symm (fun h ↦ hw_u₀ (congrArg Sum.inl h))
      (fun h ↦ hw_c (congrArg Sum.inl h))).symm
  · exact False.elim hadj

private lemma exists_hub_mem_support_of_necklaceSide_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {u₀ c : Fin n} {v w : Fin n ⊕ (Fin n × Bool)} (p : (necklaceGraph n).Walk v w)
    (hne : necklaceSide u₀ c v ≠ necklaceSide u₀ c w) :
    Sum.inl u₀ ∈ p.support ∨ Sum.inl c ∈ p.support := by
  induction p with
  | nil => exact False.elim (hne rfl)
  | @cons a b d hab q ih =>
    by_cases ha : a = Sum.inl u₀ ∨ a = Sum.inl c
    · rcases ha with rfl | rfl
      exacts [Or.inl (Walk.start_mem_support _), Or.inr (Walk.start_mem_support _)]
    · by_cases hb : b = Sum.inl u₀ ∨ b = Sum.inl c
      · rcases hb with rfl | rfl
        exacts [Or.inl (List.mem_cons_of_mem _ (Walk.start_mem_support _)),
          Or.inr (List.mem_cons_of_mem _ (Walk.start_mem_support _))]
      · push Not at ha hb
        have heq := necklaceSide_eq_of_adj hn hab ha.1 ha.2 hb.1 hb.2
        rcases ih (heq ▸ hne) with hu | hc
        exacts [Or.inl (List.mem_cons_of_mem _ hu), Or.inr (List.mem_cons_of_mem _ hc)]

private lemma exists_bool_step_ne (B : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) (hne : B s ≠ B t) :
    ∃ r : ℕ, s ≤ r ∧ r < t ∧ B r ≠ B (r + 1) := by
  induction t with
  | zero =>
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hst
    subst hs0; exact False.elim (hne rfl)
  | succ t ih =>
    rcases hst.lt_or_eq with hlt | rfl
    · have hle : s ≤ t := Nat.le_of_lt_succ hlt
      by_cases hBt : B t = B (t + 1)
      · obtain ⟨r, hrs, hrt, hr⟩ := ih hle (hBt ▸ hne)
        exact ⟨r, hrs, Nat.lt_succ_of_lt hrt, hr⟩
      · exact ⟨t, hle, Nat.lt_succ_self t, hBt⟩
    · exact False.elim (hne rfl)

private lemma exists_crossing_edge_fin {m : ℕ} [NeZero m] (hm : 3 ≤ m) {ρ : Fin m → ℕ}
    (hρ : Function.Injective ρ) :
    ∃ k e : Fin m, k ≠ e ∧ k ≠ e + 1 ∧
      decide (ρ e < ρ k) ≠ decide (ρ (e + 1) < ρ k) := by
  obtain ⟨a, _, ha_min⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  obtain ⟨b, _, hb_max⟩ := Finset.exists_max_image Finset.univ ρ Finset.univ_nonempty
  have hcard_ab : ({a, b} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
    have hle2 : ({a, b} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_ab
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_not
  have hka : k ≠ a := hk_not.1
  have hkb : k ≠ b := hk_not.2
  have hρa_lt : ρ a < ρ k := lt_of_le_of_ne (ha_min k (Finset.mem_univ k)) (hρ.ne hka.symm)
  have hρk_lt : ρ k < ρ b := lt_of_le_of_ne (hb_max k (Finset.mem_univ k)) (hρ.ne hkb)
  let v : ℕ → Fin m := fun t ↦ k + Fin.ofNat m t
  let t₁ : ℕ := (a - k).val
  let t₂ : ℕ := (b - k).val
  have ht₁_pos : 1 ≤ t₁ := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (sub_ne_zero.mpr hka.symm))
  have ht₂_pos : 1 ≤ t₂ := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (sub_ne_zero.mpr hkb.symm))
  have hv_self : ∀ x : Fin m, v (x - k).val = x := fun x ↦ by simp [v, add_sub_cancel]
  have hv_succ : ∀ t : ℕ, v t + 1 = v (t + 1) := fun t ↦ by
    have hof : Fin.ofNat m t + 1 = Fin.ofNat m (t + 1) := Fin.ext (by
      rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, fin_val_one_of_two_le (by omega),
        Nat.mod_add_mod])
    exact (add_assoc k (Fin.ofNat m t) 1).trans (congrArg (k + ·) hof)
  let B : ℕ → Bool := fun t ↦ decide (ρ (v t) < ρ k)
  have hB₁ : B t₁ = true := by dsimp [B]; rw [hv_self a]; exact decide_eq_true hρa_lt
  have hB₂ : B t₂ = false := by
    dsimp [B]; rw [hv_self b]; exact decide_eq_false (not_lt_of_gt hρk_lt)
  have hstep : ∃ r : ℕ, 1 ≤ r ∧ r + 1 < m ∧ B r ≠ B (r + 1) := by
    rcases le_total t₁ t₂ with hle | hle
    · obtain ⟨r, hr1, hr2, hne⟩ := exists_bool_step_ne B hle (by rw [hB₁, hB₂]; decide)
      exact ⟨r, le_trans ht₁_pos hr1, lt_of_le_of_lt hr2 (b - k).isLt, hne⟩
    · obtain ⟨r, hr1, hr2, hne⟩ := exists_bool_step_ne B hle (by rw [hB₁, hB₂]; decide)
      exact ⟨r, le_trans ht₂_pos hr1, lt_of_le_of_lt hr2 (a - k).isLt, hne⟩
  obtain ⟨r, hr1, hr2, hne⟩ := hstep
  have hv_ne_k : ∀ s : ℕ, 1 ≤ s → s < m → k ≠ v s := fun s hs1 hs2 hk_eq ↦ by
    have hzero : Fin.ofNat m s = 0 := add_left_cancel (a := k) (by rw [add_zero]; exact hk_eq.symm)
    have hval : (Fin.ofNat m s).val = 0 := congrArg Fin.val hzero
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt hs2] at hval; omega
  refine ⟨k, v r, hv_ne_k r hr1 (by omega), ?_, ?_⟩
  · rw [hv_succ r]; exact hv_ne_k (r + 1) (by omega) hr2
  · simpa [B, hv_succ r] using hne

/-- Sharpness theorem: no necklace graph `necklaceGraph m` (`m ≥ 3`) is a topological minor of a
distinct necklace graph `necklaceGraph n` (`n ≥ 3`, `m ≠ n`). -/
theorem not_isTopologicalMinor_necklaceGraph_of_ne {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hne : m ≠ n) : ¬ IsTopologicalMinor (necklaceGraph m) (necklaceGraph n) := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have hn_nz : NeZero n := ⟨by omega⟩
  rintro ⟨f, hf⟩
  have hhub : ∀ i : Fin m, ∃ j : Fin n, f (Sum.inl i) = Sum.inl j := fun i ↦ by
    have hdeg : 4 ≤ (necklaceGraph n).degree (f (Sum.inl i)) := by
      rw [← degree_necklaceGraph_inl hm i]; exact hf.degree_le (Sum.inl i)
    cases hfi : f (Sum.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr p => rw [hfi, degree_necklaceGraph_inr hn p] at hdeg; omega
  choose g hg using hhub
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦
    Sum.inl.inj (hf.injective (by rw [hg i₁, hg i₂, h]))
  have hmn : m < n := by
    have hle := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hle; omega
  have hu₀_ex : ∃ u₀ : Fin n, ∀ i : Fin m, g i ≠ u₀ := by
    have hcard_lt : (Finset.univ.image g).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
      exact hmn
    obtain ⟨u₀, _, hu₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
    exact ⟨u₀, fun i hi ↦ hu₀ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)⟩
  obtain ⟨u₀, hu₀⟩ := hu₀_ex
  let ρ : Fin m → ℕ := fun i ↦ (g i - u₀).val
  have hρ_inj : Function.Injective ρ := fun i₁ i₂ h ↦ hg_inj (sub_left_inj.mp (Fin.ext h))
  obtain ⟨k, e, hke, hke1, hcross⟩ := exists_crossing_edge_fin hm hρ_inj
  rcases hf with ⟨hf_inj, P, _, _, hP_avoid, hP_disj⟩
  have hadjL : ∀ b : Bool, (necklaceGraph m).Adj (Sum.inl e) (Sum.inr (e, b)) := fun b ↦
    (necklaceGraph_adj_inl_inr_iff (by omega)).mpr (Or.inl rfl)
  have hadjR : ∀ b : Bool, (necklaceGraph m).Adj (Sum.inr (e, b)) (Sum.inl (e + 1)) := fun b ↦ by
    rw [adj_comm, necklaceGraph_adj_inl_inr_iff (by omega)]; exact Or.inr rfl
  let Q : Bool → (necklaceGraph n).Walk (f (Sum.inl e)) (f (Sum.inl (e + 1))) :=
    fun b ↦ (P (hadjL b)).append (P (hadjR b))
  have hu₀_mem : ∀ b : Bool, Sum.inl u₀ ∈ (P (hadjL b)).support ∨
      Sum.inl u₀ ∈ (P (hadjR b)).support := fun b ↦ by
    have hside_ne : necklaceSide u₀ (g k) (f (Sum.inl e)) ≠
        necklaceSide u₀ (g k) (f (Sum.inl (e + 1))) := by
      rw [hg e, hg (e + 1)]; exact hcross
    rcases exists_hub_mem_support_of_necklaceSide_ne (by omega) (Q b) hside_ne with hu | hc
    · exact (Walk.mem_support_append_iff _ _).mp hu
    · rw [← hg k, Walk.mem_support_append_iff] at hc
      rcases hc with hcL | hcR
      · rcases hP_avoid (hadjL b) (Sum.inl k) hcL with h1 | h2
        · exact False.elim (hke (Sum.inl.inj h1))
        · cases h2
      · rcases hP_avoid (hadjR b) (Sum.inl k) hcR with h1 | h2
        · cases h1
        · exact False.elim (hke1 (Sum.inl.inj h2))
  have hcontra : ∀ {u₁ v₁ u₂ v₂ : Fin m ⊕ (Fin m × Bool)}
      (h₁ : (necklaceGraph m).Adj u₁ v₁) (h₂ : (necklaceGraph m).Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) →
      (u₁ = Sum.inl e ∨ u₁ = Sum.inr (e, false)) →
      (v₁ = Sum.inr (e, false) ∨ v₁ = Sum.inl (e + 1)) →
      (u₂ = Sum.inl e ∨ u₂ = Sum.inr (e, true)) →
      (v₂ = Sum.inr (e, true) ∨ v₂ = Sum.inl (e + 1)) →
      Sum.inl u₀ ∈ (P h₁).support → Sum.inl u₀ ∈ (P h₂).support → False := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hedge hu₁ hv₁ hu₂ hv₂ hs₁ hs₂
    obtain ⟨h1, h2⟩ := hP_disj h₁ h₂ hedge (Sum.inl u₀) hs₁ hs₂
    have hne_e : Sum.inl u₀ ≠ f (Sum.inl e) := by
      rw [hg e]; exact fun h ↦ hu₀ e (Sum.inl.inj h).symm
    have hne_e1 : Sum.inl u₀ ≠ f (Sum.inl (e + 1)) := by
      rw [hg (e + 1)]; exact fun h ↦ hu₀ (e + 1) (Sum.inl.inj h).symm
    have h1_mid : Sum.inl u₀ = f (Sum.inr (e, false)) := by
      rcases h1 with h | h
      · rcases hu₁ with rfl | rfl; exacts [False.elim (hne_e h), h]
      · rcases hv₁ with rfl | rfl; exacts [h, False.elim (hne_e1 h)]
    have h2_mid : Sum.inl u₀ = f (Sum.inr (e, true)) := by
      rcases h2 with h | h
      · rcases hu₂ with rfl | rfl; exacts [False.elim (hne_e h), h]
      · rcases hv₂ with rfl | rfl; exacts [h, False.elim (hne_e1 h)]
    cases hf_inj (h1_mid.symm.trans h2_mid)
  rcases hu₀_mem false with hfL | hfR <;> rcases hu₀_mem true with htL | htR
  · exact hcontra (hadjL false) (hadjL true)
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfL htL
  · exact hcontra (hadjL false) (hadjR true)
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
      (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) hfL htR
  · exact hcontra (hadjR false) (hadjL true)
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
      (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) hfR htL
  · exact hcontra (hadjR false) (hadjR true)
      (fun h ↦ by rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2)
      (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) hfR htR

/-- Sharpness counterexample: the topological minor relation `SimpleGraph.finTopologicalMinorRel`
is not a well-quasi-order on finite simple graphs, as witnessed by the infinite necklace
antichain. -/
theorem not_wellQuasiOrdered_finTopologicalMinorRel :
    ¬ WellQuasiOrdered finTopologicalMinorRel := by
  intro hwqo
  have hcard : ∀ k : ℕ, Fintype.card (Fin (k + 3) ⊕ (Fin (k + 3) × Bool)) = 3 * (k + 3) := fun k ↦
    by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  let e : ∀ k : ℕ, (Fin (k + 3) ⊕ (Fin (k + 3) × Bool)) ≃ Fin (3 * (k + 3)) :=
    fun k ↦ Fintype.equivFinOfCardEq (hcard k)
  let G : ∀ k : ℕ, SimpleGraph (Fin (3 * (k + 3))) :=
    fun k ↦ (necklaceGraph (k + 3)).comap (e k).symm
  have hiso : ∀ k : ℕ, necklaceGraph (k + 3) ≃g G k := fun k ↦
    { toEquiv := e k
      map_rel_iff' := fun {u v} ↦ by
        change (necklaceGraph (k + 3)).Adj ((e k).symm (e k u)) ((e k).symm (e k v)) ↔
          (necklaceGraph (k + 3)).Adj u v
        simp }
  obtain ⟨i, j, hij, htm⟩ := hwqo fun k ↦ ⟨3 * (k + 3), G k⟩
  rw [finTopologicalMinorRel_iff] at htm
  have htm' : IsTopologicalMinor (necklaceGraph (i + 3)) (necklaceGraph (j + 3)) :=
    (hiso i).isTopologicalMinor_congr_left.mpr ((hiso j).isTopologicalMinor_congr_right.mpr htm)
  exact not_isTopologicalMinor_necklaceGraph_of_ne (by omega) (by omega) (by omega) htm'

end NecklaceAntichain

section InfiniteAntisymmetrySharpness

/-- The infinite complete graph $K_\infty$ on `ℕ` is a minor of $K_\infty \oplus_g K_1$. -/
theorem isMinor_completeGraph_nat_sum_bot_unit :
    IsMinor (completeGraph ℕ) (completeGraph ℕ ⊕g (⊥ : SimpleGraph Unit)) :=
  IsMinor.of_injective_of_adj Sum.inl_injective fun _ _ h ↦ sum_adj_inl.mpr h

/-- The disjoint sum $K_\infty \oplus_g K_1$ is a minor of $K_\infty$ on `ℕ`. -/
theorem isMinor_sum_bot_unit_completeGraph_nat :
    IsMinor (completeGraph ℕ ⊕g (⊥ : SimpleGraph Unit)) (completeGraph ℕ) := by
  let f : ℕ ⊕ Unit → ℕ := Sum.elim (· + 1) (fun _ ↦ 0)
  have hfinj : Function.Injective f := by
    rintro (m | ⟨⟩) (n | ⟨⟩) h
    · exact congrArg Sum.inl (Nat.succ.inj h)
    · exact False.elim (Nat.succ_ne_zero m h)
    · exact False.elim (Nat.succ_ne_zero n h.symm)
    · rfl
  exact IsMinor.of_injective_of_adj hfinj fun _ _ h ↦ hfinj.ne h.ne

/-- Sharpness of finiteness in minor antisymmetry: $K_\infty$ and $K_\infty \oplus_g K_1$ are
mutually minors yet non-isomorphic. -/
theorem isEmpty_iso_completeGraph_nat_sum_bot_unit :
    IsEmpty (completeGraph ℕ ≃g (completeGraph ℕ ⊕g (⊥ : SimpleGraph Unit))) := by
  refine ⟨fun e ↦ ?_⟩
  let u : ℕ := e.symm (Sum.inr ())
  have hadj : (completeGraph ℕ).Adj u (u + 1) := Nat.ne_of_lt (Nat.lt_succ_self u)
  have hsum : (completeGraph ℕ ⊕g (⊥ : SimpleGraph Unit)).Adj (Sum.inr ()) (e (u + 1)) := by
    simpa [u] using e.map_rel_iff.mpr hadj
  cases h : e (u + 1) with
  | inl k => rw [h] at hsum; exact not_adj_sum_inl_inr k () hsum.symm
  | inr x => rw [h] at hsum; exact sum_adj_inr.mp hsum

end InfiniteAntisymmetrySharpness

end SimpleGraph
