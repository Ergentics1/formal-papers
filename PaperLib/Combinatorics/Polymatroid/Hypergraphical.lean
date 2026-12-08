module

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Polymatroid.Geometry

/-!
# Hypergraphical Polymatroids

Hypergraphical polymatroids associated with edge-indexed finite multi-hypergraphs
`MultiHypergraph V E`, their rank identities, edge deletion and contraction realization on
multi-hypergraphs, closure of the class `Polymatroid.IsHypergraphical` under isomorphism and
polymatroid minors, and a three-line rank-four obstruction showing that the uniform
`(2, 4)`-polymatroid on three elements is not hypergraphical.

## Main declarations

- `MultiHypergraph.toHypergraph`, `MultiHypergraph.edgeSub`, `MultiHypergraph.edgeCompCount`,
  `MultiHypergraph.toPolymatroid`, `MultiHypergraph.toPolymatroid_ground`,
  `MultiHypergraph.toPolymatroid_rk`, `MultiHypergraph.toPolymatroid_rk_add_edgeCompCount`,
  `MultiHypergraph.toPolymatroid_r`, `MultiHypergraph.toPolymatroid_rk_singleton_of_mem`,
  `MultiHypergraph.toPolymatroid_rk_singleton_add_one`,
  `MultiHypergraph.contract_toPolymatroid_of_injOn`: the hypergraphical polymatroid
  `H.toPolymatroid` with rank `|V(H)| - c(H[S])` and its vertex-relabeling invariance.
- `MultiHypergraph.deleteEdgeSet`, `MultiHypergraph.deleteEdge`, `MultiHypergraph.contractRel`,
  `MultiHypergraph.contractEdge`, `MultiHypergraph.deleteEdgeSet_toPolymatroid`,
  `MultiHypergraph.deleteEdge_toPolymatroid`, `MultiHypergraph.contractEdge_toPolymatroid`: edge
  deletion and hyperedge vertex-identification contraction realizing polymatroid deletion and
  single-element contraction.
- `Polymatroid.IsHypergraphical`, `Polymatroid.isHypergraphical_toPolymatroid`,
  `Polymatroid.Iso.isHypergraphical_iff`, `Polymatroid.IsIso.isHypergraphical_iff`,
  `Polymatroid.IsHypergraphical.delete`, `Polymatroid.IsHypergraphical.contract_singleton`,
  `Polymatroid.IsHypergraphical.contract`, `Polymatroid.IsHypergraphical.isMinor`: the class of
  hypergraphical polymatroids, its invariance under isomorphism and vertex-type transfer, and its
  closure under polymatroid minors.
- `Polymatroid.not_isHypergraphical_of_three_lines`,
  `Polymatroid.exists_toPolymatroid_connected`,
  `Polymatroid.exists_not_isHypergraphical_of_three_ne`,
  `Polymatroid.exists_three_elem_not_isHypergraphical`: three-line obstruction and non-vacuity /
  non-tautology witnesses.
-/

@[expose] public section

open Set Function
open scoped Finset

namespace MultiHypergraph

/-! ### 1. Associated Set Hypergraph, Edge Subhypergraphs, and Component Count -/

section Hypergraphical

variable {V E W : Type*}

/-- The simple set-based `Hypergraph V` associated with `H : MultiHypergraph V E`, forgetting
hyperedge multiplicity while keeping `H.verts` as vertex set and the image of `H.edges` under
`H.inc` as hyperedge set. -/
def toHypergraph (H : MultiHypergraph V E) : Hypergraph V where
  vertexSet := (H.verts : Set V)
  edgeSet := (fun e : E ↦ (H.inc e : Set V)) '' (H.edges : Set E)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact Finset.coe_subset.mpr (H.inc_subset_verts he)

/-- Definitional unfolding of `MultiHypergraph.toHypergraph`. -/
lemma toHypergraph_def (H : MultiHypergraph V E) :
    H.toHypergraph.vertexSet = (H.verts : Set V) ∧
      H.toHypergraph.edgeSet = (fun e : E ↦ (H.inc e : Set V)) '' (H.edges : Set E) :=
  ⟨rfl, rfl⟩

/-- The vertex set of `H.toHypergraph` is `(H.verts : Set V)`. -/
@[simp, grind =] lemma toHypergraph_vertexSet (H : MultiHypergraph V E) :
    H.toHypergraph.vertexSet = (H.verts : Set V) := rfl

/-- The edge set of `H.toHypergraph` is the image of `(H.edges : Set E)` under `H.inc`. -/
@[simp, grind =] lemma toHypergraph_edgeSet (H : MultiHypergraph V E) :
    H.toHypergraph.edgeSet = (fun e : E ↦ (H.inc e : Set V)) '' (H.edges : Set E) := rfl

/-- The spanning subhypergraph `H.edgeSub S` of `H.toHypergraph` induced by an edge-index subset
`S : Set E`, retaining all vertices `H.verts` and the hyperedges indexed by `S ∩ H.edges`. -/
def edgeSub (H : MultiHypergraph V E) (S : Set E) : Hypergraph V :=
  H.toHypergraph.spanningSub ((fun e : E ↦ (H.inc e : Set V)) '' (S ∩ (H.edges : Set E)))

/-- Definitional unfolding of `MultiHypergraph.edgeSub`. -/
lemma edgeSub_def (H : MultiHypergraph V E) (S : Set E) :
    H.edgeSub S =
      H.toHypergraph.spanningSub ((fun e : E ↦ (H.inc e : Set V)) '' (S ∩ (H.edges : Set E))) :=
  rfl

/-- The vertex set of `H.edgeSub S` is `(H.verts : Set V)`. -/
@[simp, grind =] lemma edgeSub_vertexSet (H : MultiHypergraph V E) (S : Set E) :
    (H.edgeSub S).vertexSet = (H.verts : Set V) := rfl

/-- The edge set of `H.edgeSub S` is the image of `S ∩ (H.edges : Set E)` under `H.inc`. -/
lemma edgeSub_edgeSet (H : MultiHypergraph V E) (S : Set E) :
    (H.edgeSub S).edgeSet = (fun e : E ↦ (H.inc e : Set V)) '' (S ∩ (H.edges : Set E)) := by
  rw [edgeSub_def]
  exact Hypergraph.spanningSub_eq_of_subset
    (Set.image_mono Set.inter_subset_right)

/-- `H.edgeSub ∅` is the edgeless hypergraph on `(H.verts : Set V)`. -/
lemma edgeSub_empty (H : MultiHypergraph V E) :
    H.edgeSub ∅ = Hypergraph.trivialOn (H.verts : Set V) := by
  rw [edgeSub_def, Set.empty_inter, Set.image_empty, Hypergraph.spanningSub_empty,
    toHypergraph_vertexSet]

/-- `H.edgeSub` depends only on `S ∩ (H.edges : Set E)`. -/
lemma edgeSub_inter_edges (H : MultiHypergraph V E) (S : Set E) :
    H.edgeSub (S ∩ (H.edges : Set E)) = H.edgeSub S := by
  rw [edgeSub_def, edgeSub_def, Set.inter_assoc, Set.inter_self]

/-- The number `c(H[S])` of connected components of the spanning subhypergraph `H.edgeSub S`. -/
noncomputable def edgeCompCount (H : MultiHypergraph V E) (S : Set E) : ℕ :=
  (H.edgeSub S).componentCount

/-- Definitional unfolding of `MultiHypergraph.edgeCompCount`. -/
lemma edgeCompCount_def (H : MultiHypergraph V E) (S : Set E) :
    H.edgeCompCount S = (H.edgeSub S).componentCount := rfl

/-- With no active hyperedges, `H.edgeCompCount ∅` equals `#H.verts`. -/
@[simp, grind =] lemma edgeCompCount_empty (H : MultiHypergraph V E) :
    H.edgeCompCount ∅ = #H.verts := by
  rw [edgeCompCount_def, edgeSub_empty, Hypergraph.trivialOn_componentCount,
    Set.ncard_coe_finset]

/-- `H.edgeCompCount` depends only on `S ∩ (H.edges : Set E)`. -/
lemma edgeCompCount_inter_edges (H : MultiHypergraph V E) (S : Set E) :
    H.edgeCompCount (S ∩ (H.edges : Set E)) = H.edgeCompCount S := by
  rw [edgeCompCount_def, edgeSub_inter_edges, ← edgeCompCount_def]

private lemma componentCount_le_of_edgeSet_subset {G₁ G₂ : Hypergraph V}
    (hV₁ : G₁.vertexSet.Finite) (hV : G₁.vertexSet = G₂.vertexSet)
    (hE : G₁.edgeSet ⊆ G₂.edgeSet) : G₂.componentCount ≤ G₁.componentCount := by
  let φ : Set V → Set V := fun C ↦ ⋃ x ∈ C, G₂.componentOf x
  have hφ : ∀ u ∈ G₁.vertexSet, φ (G₁.componentOf u) = G₂.componentOf u := by
    intro u hu
    have hu₂ : u ∈ G₂.vertexSet := hV ▸ hu
    refine Set.Subset.antisymm ?_ ?_
    · refine Set.iUnion₂_subset fun x hx ↦ ?_
      have hreach : G₂.VertReachable u x :=
        (Hypergraph.mem_componentOf_iff.mp hx).mono_edgeSet hV hE
      exact ((G₂.componentOf_eq_componentOf_iff hu₂).mpr hreach).symm.subset
    · exact Set.subset_biUnion_of_mem (G₁.mem_componentOf_self hu)
  have himg : G₂.components = φ '' G₁.components := by
    ext D
    simp only [Hypergraph.mem_components_iff, Set.mem_image]
    refine ⟨fun ⟨u, hu, hD⟩ ↦ ⟨G₁.componentOf u, ⟨u, hV ▸ hu, rfl⟩,
        (hφ u (hV ▸ hu)).trans hD⟩, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, hD⟩
    exact ⟨u, hV ▸ hu, (hφ u hu).symm.trans hD⟩
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, himg]
  exact Set.ncard_image_le (G₁.finite_components hV₁)

/-- Adding hyperedges never increases the component count `H.edgeCompCount`. -/
theorem edgeCompCount_antitone (H : MultiHypergraph V E) {X Y : Set E} (hXY : X ⊆ Y) :
    H.edgeCompCount Y ≤ H.edgeCompCount X := by
  refine componentCount_le_of_edgeSet_subset ?_ rfl ?_
  · rw [edgeSub_vertexSet]
    exact H.verts.finite_toSet
  · rw [edgeSub_edgeSet, edgeSub_edgeSet]
    exact Set.image_mono (Set.inter_subset_inter_left _ hXY)

/-- Every `H.edgeCompCount S` is at most `#H.verts`. -/
theorem edgeCompCount_le_card_verts (H : MultiHypergraph V E) (S : Set E) :
    H.edgeCompCount S ≤ #H.verts := by
  simpa using H.edgeCompCount_antitone (Set.empty_subset S)

/-- If `H.verts` is nonempty, every `H.edgeCompCount S` is at least `1`. -/
lemma one_le_edgeCompCount_of_nonempty {H : MultiHypergraph V E} (hne : H.verts.Nonempty)
    (S : Set E) : 1 ≤ H.edgeCompCount S := by
  obtain ⟨v, hv⟩ := hne
  have hv' : v ∈ (H.edgeSub S).vertexSet := by simpa using Finset.mem_coe.mpr hv
  have hfin : (H.edgeSub S).components.Finite :=
    Hypergraph.finite_components (by rw [edgeSub_vertexSet]; exact H.verts.finite_toSet)
  exact (Set.ncard_pos hfin).mpr ⟨_, (H.edgeSub S).componentOf_mem_components hv'⟩

private lemma edgeSub_insert_eq (H : MultiHypergraph V E) (S : Set E) {e : E} (he : e ∈ H.edges) :
    H.edgeSub (insert e S) =
      H.toHypergraph.spanningSub
        (((fun x : E ↦ (H.inc x : Set V)) '' (S ∩ (H.edges : Set E))) ∪
          {(H.inc e : Set V)}) := by
  rw [edgeSub_def, Set.insert_inter_of_mem (Finset.mem_coe.mpr he), Set.insert_eq,
    Set.union_comm {e}, Set.image_union, Set.image_singleton]

private lemma edgeCompCount_insert_eq_self_of_inc_empty {H : MultiHypergraph V E} (S : Set E)
    {e : E} (he : e ∈ H.edges) (h0 : H.inc e = ∅) :
    H.edgeCompCount (insert e S) = H.edgeCompCount S := by
  have hadj : (H.edgeSub (insert e S)).Adj = (H.edgeSub S).Adj := by
    ext x y
    simp only [Hypergraph.Adj, edgeSub_edgeSet, Set.mem_image, Set.mem_inter_iff,
      Set.mem_insert_iff, Finset.mem_coe]
    refine ⟨?_, fun ⟨_, ⟨a, ⟨haS, haE⟩, rfl⟩, hx, hy⟩ ↦
        ⟨(H.inc a : Set V), ⟨a, ⟨Or.inr haS, haE⟩, rfl⟩, hx, hy⟩⟩
    rintro ⟨_, ⟨a, ⟨rfl | haS, haE⟩, rfl⟩, hx, hy⟩
    · simp [h0] at hx
    · exact ⟨H.inc a, ⟨a, ⟨haS, haE⟩, rfl⟩, hx, hy⟩
  have hcomp : (H.edgeSub (insert e S)).components = (H.edgeSub S).components := by
    ext C
    simp only [Hypergraph.mem_components_iff, edgeSub_vertexSet]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hc : (H.edgeSub (insert e S)).componentOf u = (H.edgeSub S).componentOf u := by
      ext v
      simp only [Hypergraph.mem_componentOf_iff, Hypergraph.vertReachable_def, edgeSub_vertexSet]
      rw [hadj]
    rw [hc]
  rw [edgeCompCount_def, edgeCompCount_def, Hypergraph.componentCount_def,
    Hypergraph.componentCount_def, hcomp]

private lemma components_inter_nonempty_eq_image (H : MultiHypergraph V E) (S : Set E)
    {e : E} (he : e ∈ H.edges) :
    {C ∈ (H.edgeSub S).components | (C ∩ (H.inc e : Set V)).Nonempty} =
      (H.edgeSub S).componentOf '' (H.inc e : Set V) := by
  ext C
  simp only [Set.mem_sep_iff, Set.mem_image]
  refine ⟨fun ⟨hC, x, hxC, hxe⟩ ↦
      ⟨x, hxe, (H.edgeSub S).componentOf_eq_of_mem_components hC hxC⟩, ?_⟩
  rintro ⟨x, hxe, rfl⟩
  have hxV : x ∈ (H.edgeSub S).vertexSet := by
    rw [edgeSub_vertexSet]
    exact Finset.mem_coe.mpr (H.inc_subset_verts he hxe)
  exact ⟨(H.edgeSub S).componentOf_mem_components hxV, x,
    (H.edgeSub S).mem_componentOf_self hxV, hxe⟩

private lemma edgeCompCount_insert_add_ncard (H : MultiHypergraph V E) (S : Set E)
    {e : E} (he : e ∈ H.edges) (hne : (H.inc e).Nonempty) :
    H.edgeCompCount (insert e S) + ((H.edgeSub S).componentOf '' (H.inc e : Set V)).ncard =
      H.edgeCompCount S + 1 := by
  have hV : H.toHypergraph.vertexSet.Finite := by
    rw [toHypergraph_vertexSet]
    exact H.verts.finite_toSet
  have heE : (H.inc e : Set V) ∈ H.toHypergraph.edgeSet := ⟨e, he, rfl⟩
  have hlaw := H.toHypergraph.componentCount_spanningSub_union_singleton_add_ncard hV
    ((fun x : E ↦ (H.inc x : Set V)) '' (S ∩ (H.edges : Set E))) heE
    (Finset.coe_nonempty.mpr hne)
  rw [← edgeSub_insert_eq H S he, ← edgeSub_def, components_inter_nonempty_eq_image H S he] at hlaw
  exact hlaw

private lemma ncard_componentOf_image_le_of_subset (H : MultiHypergraph V E) {A B : Set E}
    (hAB : A ⊆ B) (e : E) :
    ((H.edgeSub B).componentOf '' (H.inc e : Set V)).ncard ≤
      ((H.edgeSub A).componentOf '' (H.inc e : Set V)).ncard := by
  let φ : Set V → Set V := fun C ↦ ⋃ x ∈ C, (H.edgeSub B).componentOf x
  have himg : (H.edgeSub B).componentOf '' (H.inc e : Set V) =
      φ '' ((H.edgeSub A).componentOf '' (H.inc e : Set V)) := by
    rw [Set.image_image]
    refine Set.image_congr fun u hu ↦ ?_
    have huV : u ∈ H.verts := H.mem_verts_of_mem_inc hu
    have huA : u ∈ (H.edgeSub A).vertexSet := by simpa using Finset.mem_coe.mpr huV
    have huB : u ∈ (H.edgeSub B).vertexSet := by simpa using Finset.mem_coe.mpr huV
    symm
    refine Set.Subset.antisymm ?_
      (Set.subset_biUnion_of_mem ((H.edgeSub A).mem_componentOf_self huA))
    refine Set.iUnion₂_subset fun x hx ↦ ?_
    have hV_eq : (H.edgeSub A).vertexSet = (H.edgeSub B).vertexSet := by
      rw [edgeSub_vertexSet, edgeSub_vertexSet]
    have hE_sub : (H.edgeSub A).edgeSet ⊆ (H.edgeSub B).edgeSet := by
      rw [edgeSub_edgeSet, edgeSub_edgeSet]
      exact Set.image_mono (Set.inter_subset_inter_left _ hAB)
    have hreach : (H.edgeSub B).VertReachable u x :=
      (Hypergraph.mem_componentOf_iff.mp hx).mono_edgeSet hV_eq hE_sub
    exact (((H.edgeSub B).componentOf_eq_componentOf_iff huB).mpr hreach).symm.subset
  rw [himg]
  exact Set.ncard_image_le ((H.inc e).finite_toSet.image _)

private lemma diminishing_returns (H : MultiHypergraph V E) {A B : Set E} (hAB : A ⊆ B)
    {e : E} (he : e ∈ H.edges) :
    (#H.verts - H.edgeCompCount (insert e B)) + (#H.verts - H.edgeCompCount A) ≤
      (#H.verts - H.edgeCompCount B) + (#H.verts - H.edgeCompCount (insert e A)) := by
  rcases (H.inc e).eq_empty_or_nonempty with h0 | hne
  · rw [edgeCompCount_insert_eq_self_of_inc_empty A he h0,
      edgeCompCount_insert_eq_self_of_inc_empty B he h0]
  · have hA := edgeCompCount_insert_add_ncard H A he hne
    have hB := edgeCompCount_insert_add_ncard H B he hne
    have hm := ncard_componentOf_image_le_of_subset H hAB e
    have hl1 := H.edgeCompCount_le_card_verts (insert e B)
    have hl2 := H.edgeCompCount_le_card_verts A
    have hl3 := H.edgeCompCount_le_card_verts B
    have hl4 := H.edgeCompCount_le_card_verts (insert e A)
    have hpos : 1 ≤ ((H.edgeSub B).componentOf '' (H.inc e : Set V)).ncard :=
      (Set.ncard_pos ((H.inc e).finite_toSet.image _)).mpr
        ((Finset.coe_nonempty.mpr hne).image _)
    omega

private lemma rank_submod_aux (H : MultiHypergraph V E) {X Y : Set E}
    (hXE : X ⊆ (H.edges : Set E)) :
    (#H.verts - H.edgeCompCount (X ∩ Y)) + (#H.verts - H.edgeCompCount (X ∪ Y)) ≤
      (#H.verts - H.edgeCompCount X) + (#H.verts - H.edgeCompCount Y) := by
  have hD : ∀ D : Set E, D.Finite → D ⊆ (H.edges : Set E) → ∀ A B : Set E, A ⊆ B →
      (#H.verts - H.edgeCompCount (B ∪ D)) + (#H.verts - H.edgeCompCount A) ≤
        (#H.verts - H.edgeCompCount B) + (#H.verts - H.edgeCompCount (A ∪ D)) := by
    intro D hDfin
    induction D, hDfin using Set.Finite.induction_on with
    | empty =>
      intro _ A B _
      simp
    | @insert e s _ _ ih =>
      intro hes A B hAB
      have he : e ∈ H.edges := Finset.mem_coe.mp (hes (Set.mem_insert e s))
      have hs : s ⊆ (H.edges : Set E) := fun x hx ↦ hes (Set.mem_insert_of_mem e hx)
      have ih1 := ih hs A B hAB
      have hdim := diminishing_returns H (Set.union_subset_union_left s hAB) he
      rw [Set.union_insert, Set.union_insert]
      omega
  have hfin : (X \ Y).Finite := (H.edges.finite_toSet.subset hXE).subset Set.sdiff_subset
  have hstep := hD (X \ Y) hfin (Set.sdiff_subset.trans hXE) (X ∩ Y) Y Set.inter_subset_right
  have h1 : (X ∩ Y) ∪ (X \ Y) = X := Set.inter_union_sdiff X Y
  have h2 : Y ∪ (X \ Y) = X ∪ Y := by
    ext e
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [h1, h2] at hstep
  omega

/-- The **hypergraphical polymatroid** `H.toPolymatroid` associated with `H : MultiHypergraph V E`,
with ground set `H.edges` and rank `S ↦ #H.verts - H.edgeCompCount S`. -/
noncomputable def toPolymatroid (H : MultiHypergraph V E) : Polymatroid E :=
  Polymatroid.ofSetRank (H.edges : Set E) H.edges.finite_toSet
    (fun S ↦ #H.verts - H.edgeCompCount S)
    (by simp)
    (fun _ _ hXY _ ↦ Nat.sub_le_sub_left (H.edgeCompCount_antitone hXY) _)
    (fun _ _ hXE _ ↦ by exact rank_submod_aux H hXE)

/-- The ground set of `H.toPolymatroid` is `(H.edges : Set E)`. -/
@[simp, grind =] lemma toPolymatroid_ground (H : MultiHypergraph V E) :
    H.toPolymatroid.E = (H.edges : Set E) := rfl

/-- Unconditional rank formula for `H.toPolymatroid`: `H.toPolymatroid.rk S` equals
`#H.verts - H.edgeCompCount S`. -/
lemma toPolymatroid_rk (H : MultiHypergraph V E) (S : Set E) :
    H.toPolymatroid.rk S = #H.verts - H.edgeCompCount S := by
  rw [toPolymatroid, Polymatroid.ofSetRank_rk, edgeCompCount_inter_edges]

/-- Subtraction-free rank-component identity for `H.toPolymatroid`. -/
lemma toPolymatroid_rk_add_edgeCompCount (H : MultiHypergraph V E) (S : Set E) :
    H.toPolymatroid.rk S + H.edgeCompCount S = #H.verts := by
  rw [toPolymatroid_rk]
  exact Nat.sub_add_cancel (H.edgeCompCount_le_card_verts S)

/-- Total rank of `H.toPolymatroid`. -/
lemma toPolymatroid_r (H : MultiHypergraph V E) :
    H.toPolymatroid.r = #H.verts - H.edgeCompCount (H.edges : Set E) := by
  rw [Polymatroid.r_def, toPolymatroid_ground, toPolymatroid_rk]

/-- Singleton rank in `H.toPolymatroid` for an active hyperedge `e ∈ H.edges`. -/
lemma toPolymatroid_rk_singleton_of_mem {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges) :
    H.toPolymatroid.rk {e} = #(H.inc e) - 1 := by
  rcases (H.inc e).eq_empty_or_nonempty with h0 | hne
  · have hcc : H.edgeCompCount {e} = #H.verts := by
      simpa using edgeCompCount_insert_eq_self_of_inc_empty (H := H) ∅ he h0
    rw [toPolymatroid_rk, hcc, h0]
    simp
  · have hlaw := edgeCompCount_insert_add_ncard H ∅ he hne
    rw [Set.insert_eq, Set.union_empty, edgeCompCount_empty] at hlaw
    have himg : (H.edgeSub ∅).componentOf '' (H.inc e : Set V) =
        (fun x : V ↦ ({x} : Set V)) '' (H.inc e : Set V) := by
      rw [edgeSub_empty]
      refine Set.image_congr fun x hx ↦ ?_
      exact Hypergraph.trivialOn_componentOf (Finset.mem_coe.mpr (H.inc_subset_verts he hx))
    rw [himg, Set.ncard_image_of_injective _ Set.singleton_injective, Set.ncard_coe_finset]
      at hlaw
    have hadd := H.toPolymatroid_rk_add_edgeCompCount {e}
    have hpos : 1 ≤ #(H.inc e) := Finset.card_pos.mpr hne
    omega

/-- Subtraction-free singleton rank identity for a nonempty active hyperedge `e ∈ H.edges`. -/
lemma toPolymatroid_rk_singleton_add_one {H : MultiHypergraph V E} {e : E} (he : e ∈ H.edges)
    (hne : (H.inc e).Nonempty) : H.toPolymatroid.rk {e} + 1 = #(H.inc e) := by
  rw [toPolymatroid_rk_singleton_of_mem he]
  exact Nat.sub_add_cancel (Finset.card_pos.mpr hne)

private lemma coe_contract_verts (H : MultiHypergraph V E) (φ : V → W) :
    ((H.contract φ).verts : Set W) = φ '' (H.verts : Set V) := by
  ext w
  simp

private lemma coe_contract_inc (H : MultiHypergraph V E) (φ : V → W) (e : E) :
    ((H.contract φ).inc e : Set W) = φ '' (H.inc e : Set V) := by
  ext w
  simp

private lemma contract_edgeSub_eq_image (H : MultiHypergraph V E) (φ : V → W) (S : Set E) :
    (H.contract φ).edgeSub S = (H.edgeSub S).image φ := by
  apply Hypergraph.ext
  · rw [edgeSub_vertexSet, Hypergraph.image_vertexSet, edgeSub_vertexSet, coe_contract_verts]
  · simp only [edgeSub_edgeSet, Hypergraph.image_edgeSet, contract_edges]
    ext a
    simp only [Set.mem_image, Set.mem_inter_iff, Finset.mem_coe]
    constructor
    · rintro ⟨e, ⟨heS, heE⟩, rfl⟩
      exact ⟨(H.inc e : Set V), ⟨e, ⟨heS, heE⟩, rfl⟩, (coe_contract_inc H φ e).symm⟩
    · rintro ⟨_, ⟨e, ⟨heS, heE⟩, rfl⟩, rfl⟩
      exact ⟨e, ⟨heS, heE⟩, coe_contract_inc H φ e⟩

private lemma image_vertReachable_iff {G : Hypergraph V} {φ : V → W}
    (hinj : Set.InjOn φ G.vertexSet) {u v : V} (hu : u ∈ G.vertexSet) (hv : v ∈ G.vertexSet) :
    (G.image φ).VertReachable (φ u) (φ v) ↔ G.VertReachable u v := by
  constructor
  · rintro ⟨-, -, hrel⟩
    have hback : ∀ {a b : W}, Relation.ReflTransGen (G.image φ).Adj a b →
        ∀ x ∈ G.vertexSet, φ x = a → ∀ y ∈ G.vertexSet, φ y = b → G.VertReachable x y := by
      intro a b hrel
      induction hrel with
      | refl =>
        intro x hx hxa y hy hyb
        obtain rfl : x = y := hinj hx hy (hxa.trans hyb.symm)
        exact Hypergraph.VertReachable.refl hx
      | @tail z w _ hadj ih =>
        intro x hx hxa y hy hyb
        obtain ⟨_, ⟨e, he, rfl⟩, ⟨z₀, hz₀e, rfl⟩, ⟨w₀, hw₀e, hwy⟩⟩ := hadj
        have hz₀V : z₀ ∈ G.vertexSet := G.mem_vertexSet_of_mem_edgeSet he hz₀e
        have hw₀V : w₀ ∈ G.vertexSet := G.mem_vertexSet_of_mem_edgeSet he hw₀e
        obtain rfl : y = w₀ := hinj hy hw₀V (hyb.trans hwy.symm)
        exact (ih x hx hxa z₀ hz₀V rfl).trans (Hypergraph.VertReachable.of_mem_edgeSet he hz₀e hw₀e)
    exact hback hrel u hu rfl v hv rfl
  · rintro ⟨-, -, hrel⟩
    refine ⟨Set.mem_image_of_mem φ hu, Set.mem_image_of_mem φ hv, ?_⟩
    clear hv
    induction hrel with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      obtain ⟨e, he, hx, hy⟩ := hadj
      exact ih.tail ⟨φ '' e, G.image_mem_edgeSet_image he, Set.mem_image_of_mem φ hx,
        Set.mem_image_of_mem φ hy⟩

private lemma image_componentCount_eq {G : Hypergraph V} {φ : V → W}
    (hinj : Set.InjOn φ G.vertexSet) : (G.image φ).componentCount = G.componentCount := by
  have himg_comp : ∀ u ∈ G.vertexSet, φ '' G.componentOf u = (G.image φ).componentOf (φ u) := by
    intro u hu
    ext w
    simp only [Set.mem_image, Hypergraph.mem_componentOf_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (image_vertReachable_iff hinj hu hv.mem_right).mpr hv
    · intro hreach
      have hw : w ∈ (G.image φ).vertexSet := hreach.mem_right
      obtain ⟨v, hv, rfl⟩ := hw
      exact ⟨v, (image_vertReachable_iff hinj hu hv).mp hreach, rfl⟩
  have hcomp : (G.image φ).components = (fun C : Set V ↦ φ '' C) '' G.components := by
    ext D
    simp only [Hypergraph.mem_components_iff, Hypergraph.image_vertexSet, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨G.componentOf u, ⟨u, hu, rfl⟩, himg_comp u hu⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨φ u, ⟨u, hu, rfl⟩, (himg_comp u hu).symm⟩
  have hinj_comp : Set.InjOn (fun C : Set V ↦ φ '' C) G.components := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    dsimp only at heq
    rw [himg_comp u₁ hu₁, himg_comp u₂ hu₂] at heq
    have hreach := ((G.image φ).componentOf_eq_componentOf_iff
      (Set.mem_image_of_mem φ hu₁)).mp heq
    exact (G.componentOf_eq_componentOf_iff hu₁).mpr
      ((image_vertReachable_iff hinj hu₁ hu₂).mp hreach)
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, hcomp, hinj_comp.ncard_image]

/-- Vertex contraction along a map injective on `H.verts` preserves `H.toPolymatroid`. -/
theorem contract_toPolymatroid_of_injOn {H : MultiHypergraph V E} {φ : V → W}
    (hinj : Set.InjOn φ (H.verts : Set V)) : (H.contract φ).toPolymatroid = H.toPolymatroid := by
  refine Polymatroid.ext (by simp) fun S hS ↦ ?_
  rw [toPolymatroid_rk, toPolymatroid_rk]
  have hcards : #(H.contract φ).verts = #H.verts := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, coe_contract_verts,
      hinj.ncard_image]
  have hcomp : (H.contract φ).edgeCompCount S = H.edgeCompCount S := by
    rw [edgeCompCount_def, edgeCompCount_def, contract_edgeSub_eq_image]
    exact image_componentCount_eq (by simpa [edgeSub_vertexSet] using hinj)
  rw [hcards, hcomp]

end Hypergraphical

/-! ### 2. Edge Deletion and Contraction on Multi-Hypergraphs -/

section DeletionAndContraction

variable {V E : Type*}

/-- Edge-set deletion `H.deleteEdgeSet D` on `MultiHypergraph V E`, keeping `H.verts` and removing
all edge indices in `D` from `H.edges` (setting their incidence sets to `∅`). -/
noncomputable def deleteEdgeSet (H : MultiHypergraph V E) (D : Set E) : MultiHypergraph V E where
  verts := H.verts
  edges := @Finset.filter E (· ∉ D) (Classical.decPred _) H.edges
  inc e := @ite _ (e ∈ D) (Classical.dec _) ∅ (H.inc e)
  inc_subset_verts e he := by
    classical
    have he' : e ∈ H.edges ∧ e ∉ D :=
      (@Finset.mem_filter E (· ∉ D) (Classical.decPred _) H.edges e).mp he
    rw [Subsingleton.elim (Classical.dec (e ∈ D)) inferInstance,
      ite_eq_right_iff.mpr fun h ↦ (he'.2 h).elim]
    exact H.inc_subset_verts he'.1
  inc_eq_empty_of_notMem e he := by
    classical
    rw [Subsingleton.elim (Classical.dec (e ∈ D)) inferInstance]
    split_ifs with heD
    · rfl
    · exact H.inc_eq_empty_of_notMem fun h ↦
        he ((@Finset.mem_filter E (· ∉ D) (Classical.decPred _) H.edges e).mpr ⟨h, heD⟩)

/-- Definitional unfolding of `MultiHypergraph.deleteEdgeSet`. -/
lemma deleteEdgeSet_def (H : MultiHypergraph V E) (D : Set E) :
    (H.deleteEdgeSet D).verts = H.verts ∧
      (H.deleteEdgeSet D).edges = @Finset.filter E (· ∉ D) (Classical.decPred _) H.edges ∧
      ∀ e : E, (H.deleteEdgeSet D).inc e = @ite _ (e ∈ D) (Classical.dec _) ∅ (H.inc e) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

/-- Edge-set deletion preserves the vertex set `H.verts`. -/
@[simp, grind =] lemma deleteEdgeSet_verts (H : MultiHypergraph V E) (D : Set E) :
    (H.deleteEdgeSet D).verts = H.verts := rfl

/-- The edge-index finset of `H.deleteEdgeSet D`. -/
lemma deleteEdgeSet_edges (H : MultiHypergraph V E) (D : Set E) :
    (H.deleteEdgeSet D).edges = @Finset.filter E (· ∉ D) (Classical.decPred _) H.edges := rfl

/-- Membership characterization of `(H.deleteEdgeSet D).edges`. -/
@[simp, grind =] lemma mem_deleteEdgeSet_edges_iff {H : MultiHypergraph V E} {D : Set E} {e : E} :
    e ∈ (H.deleteEdgeSet D).edges ↔ e ∈ H.edges ∧ e ∉ D :=
  @Finset.mem_filter E (· ∉ D) (Classical.decPred _) H.edges e

/-- Coerced edge set of `H.deleteEdgeSet D`. -/
@[simp] lemma coe_deleteEdgeSet_edges (H : MultiHypergraph V E) (D : Set E) :
    ((H.deleteEdgeSet D).edges : Set E) = (H.edges : Set E) \ D := by
  ext e
  simp

/-- Definitional formula for `(H.deleteEdgeSet D).inc e`. -/
lemma deleteEdgeSet_inc (H : MultiHypergraph V E) (D : Set E) (e : E) :
    (H.deleteEdgeSet D).inc e = @ite _ (e ∈ D) (Classical.dec _) ∅ (H.inc e) := rfl

/-- Deleted edge indices have empty incidence set in `H.deleteEdgeSet D`. -/
lemma deleteEdgeSet_inc_of_mem {H : MultiHypergraph V E} {D : Set E} {e : E} (he : e ∈ D) :
    (H.deleteEdgeSet D).inc e = ∅ := by
  classical
  rw [deleteEdgeSet_inc, Subsingleton.elim (Classical.dec (e ∈ D)) inferInstance,
    ite_eq_left_iff.mpr fun h ↦ (h he).elim]

/-- Surviving edge indices keep their original incidence set in `H.deleteEdgeSet D`. -/
lemma deleteEdgeSet_inc_of_notMem {H : MultiHypergraph V E} {D : Set E} {e : E} (he : e ∉ D) :
    (H.deleteEdgeSet D).inc e = H.inc e := by
  classical
  rw [deleteEdgeSet_inc, Subsingleton.elim (Classical.dec (e ∈ D)) inferInstance,
    ite_eq_right_iff.mpr fun h ↦ (he h).elim]

/-- Edge-set deletion in `MultiHypergraph V E` realizes polymatroid deletion. -/
theorem deleteEdgeSet_toPolymatroid (H : MultiHypergraph V E) (D : Set E) :
    (H.deleteEdgeSet D).toPolymatroid = H.toPolymatroid.delete D := by
  refine Polymatroid.ext (by simp) fun X hX ↦ ?_
  rw [toPolymatroid_ground, coe_deleteEdgeSet_edges] at hX
  have hsub : (H.deleteEdgeSet D).edgeSub X = H.edgeSub X := by
    apply Hypergraph.ext
    · simp
    · ext f
      simp only [edgeSub_edgeSet, coe_deleteEdgeSet_edges, Set.mem_image, Set.mem_inter_iff,
        Set.mem_sdiff, Finset.mem_coe]
      refine exists_congr fun e ↦ ?_
      constructor
      · rintro ⟨⟨heX, heE, heD⟩, rfl⟩
        exact ⟨⟨heX, heE⟩, by rw [deleteEdgeSet_inc_of_notMem heD]⟩
      · rintro ⟨⟨heX, heE⟩, rfl⟩
        have heD : e ∉ D := (hX heX).2
        exact ⟨⟨heX, heE, heD⟩, by rw [deleteEdgeSet_inc_of_notMem heD]⟩
  have hcomp : (H.deleteEdgeSet D).edgeCompCount X = H.edgeCompCount X := by
    rw [edgeCompCount_def, edgeCompCount_def, hsub]
  rw [toPolymatroid_rk, deleteEdgeSet_verts, hcomp, ← toPolymatroid_rk,
    Polymatroid.delete_rk_of_subset H.toPolymatroid hX]

/-- Single-edge deletion `H.deleteEdge t := H.deleteEdgeSet {t}` on `MultiHypergraph V E`. -/
noncomputable def deleteEdge (H : MultiHypergraph V E) (t : E) : MultiHypergraph V E :=
  H.deleteEdgeSet {t}

/-- Definitional unfolding of `MultiHypergraph.deleteEdge`. -/
lemma deleteEdge_def (H : MultiHypergraph V E) (t : E) :
    H.deleteEdge t = H.deleteEdgeSet {t} := rfl

/-- Single-edge deletion preserves the vertex set `H.verts`. -/
@[simp, grind =] lemma deleteEdge_verts (H : MultiHypergraph V E) (t : E) :
    (H.deleteEdge t).verts = H.verts := rfl

/-- The edge-index finset of `H.deleteEdge t`. -/
lemma deleteEdge_edges (H : MultiHypergraph V E) (t : E) :
    (H.deleteEdge t).edges = @Finset.filter E (· ∉ ({t} : Set E)) (Classical.decPred _) H.edges :=
  rfl

/-- Coerced edge set of `H.deleteEdge t`. -/
@[simp] lemma coe_deleteEdge_edges (H : MultiHypergraph V E) (t : E) :
    ((H.deleteEdge t).edges : Set E) = (H.edges : Set E) \ {t} := by
  rw [deleteEdge_def, coe_deleteEdgeSet_edges]

/-- Definitional formula for `(H.deleteEdge t).inc e`. -/
lemma deleteEdge_inc (H : MultiHypergraph V E) (t e : E) :
    (H.deleteEdge t).inc e = @ite _ (e ∈ ({t} : Set E)) (Classical.dec _) ∅ (H.inc e) := rfl

/-- Single-edge deletion in `MultiHypergraph V E` realizes single-element polymatroid deletion. -/
theorem deleteEdge_toPolymatroid (H : MultiHypergraph V E) (t : E) :
    (H.deleteEdge t).toPolymatroid = H.toPolymatroid.delete {t} :=
  H.deleteEdgeSet_toPolymatroid {t}

/-- The vertex-identification equivalence relation identifying all vertices incident to hyperedge
`t` in `H`. -/
def contractRel (H : MultiHypergraph V E) (t : E) (u v : V) : Prop :=
  u = v ∨ (u ∈ H.inc t ∧ v ∈ H.inc t)

/-- Definitional unfolding of `MultiHypergraph.contractRel`. -/
lemma contractRel_def (H : MultiHypergraph V E) (t : E) (u v : V) :
    H.contractRel t u v ↔ u = v ∨ (u ∈ H.inc t ∧ v ∈ H.inc t) := Iff.rfl

/-- Single-edge contraction `H.contractEdge t` of `t` in `H`: identify all vertices incident to `t`
via `Quot (H.contractRel t)` and delete edge index `t`. -/
noncomputable def contractEdge (H : MultiHypergraph V E) (t : E) :
    MultiHypergraph (Quot (contractRel H t)) E :=
  (H.contract (Quot.mk (contractRel H t))).deleteEdge t

/-- Definitional unfolding of `MultiHypergraph.contractEdge`. -/
lemma contractEdge_def (H : MultiHypergraph V E) (t : E) :
    H.contractEdge t = (H.contract (Quot.mk (contractRel H t))).deleteEdge t := rfl

/-- Coerced vertex set of `H.contractEdge t`. -/
@[simp, grind =] lemma contractEdge_verts (H : MultiHypergraph V E) (t : E) :
    (H.contractEdge t).verts = (H.contract (Quot.mk (contractRel H t))).verts := rfl

/-- Coerced edge set of `H.contractEdge t`. -/
@[simp] lemma coe_contractEdge_edges (H : MultiHypergraph V E) (t : E) :
    ((H.contractEdge t).edges : Set E) = (H.edges : Set E) \ {t} := by
  rw [contractEdge_def, coe_deleteEdge_edges, contract_edges]

private lemma coe_contractEdge_verts (H : MultiHypergraph V E) (t : E) :
    ((H.contractEdge t).verts : Set (Quot (contractRel H t))) =
      Quot.mk (contractRel H t) '' (H.verts : Set V) := by
  rw [contractEdge_verts, coe_contract_verts]

private lemma quot_mk_contractRel_eq_iff {H : MultiHypergraph V E} {t : E} {u v : V} :
    Quot.mk (contractRel H t) u = Quot.mk (contractRel H t) v ↔ contractRel H t u v := by
  constructor
  · intro h
    have heqv := Quot.eq.mp h
    clear h
    induction heqv with
    | rel _ _ hrel => exact hrel
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with rfl | ⟨hu, hv⟩ <;> [exact Or.inl rfl; exact Or.inr ⟨hv, hu⟩]
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨hu, hv⟩
      · exact ih₂
      · rcases ih₂ with rfl | ⟨_, hw⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hw⟩
  · exact Quot.sound

private lemma card_verts_contractEdge_add_rk (H : MultiHypergraph V E) (t : E) :
    #(H.contractEdge t).verts + H.toPolymatroid.rk {t} = #H.verts := by
  let π : V → Quot (contractRel H t) := Quot.mk (contractRel H t)
  have hverts := coe_contractEdge_verts H t
  by_cases ht : t ∈ H.edges
  · rcases (H.inc t).eq_empty_or_nonempty with h0 | hne
    · have hinj : Function.Injective π := fun u v h ↦ by
        rcases quot_mk_contractRel_eq_iff.mp h with rfl | ⟨hu, _⟩
        · rfl
        · rw [h0] at hu; exact (Finset.notMem_empty _ hu).elim
      have hcard : #(H.contractEdge t).verts = #H.verts := by
        rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hverts,
          Set.ncard_image_of_injective _ hinj]
      have hrk0 : H.toPolymatroid.rk {t} = 0 := by
        rw [toPolymatroid_rk_singleton_of_mem ht, h0, Finset.card_empty]
      omega
    · obtain ⟨v₀, hv₀⟩ := hne
      have himg : π '' (H.verts : Set V) =
          insert (π v₀) (π '' ((H.verts : Set V) \ (H.inc t : Set V))) := by
        ext z
        simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe]
        constructor
        · rintro ⟨v, hv, rfl⟩
          by_cases hvt : v ∈ H.inc t
          · exact Or.inl (Quot.sound (Or.inr ⟨hvt, hv₀⟩))
          · exact Or.inr ⟨v, ⟨hv, hvt⟩, rfl⟩
        · rintro (rfl | ⟨v, ⟨hv, _⟩, rfl⟩)
          · exact ⟨v₀, H.inc_subset_verts ht hv₀, rfl⟩
          · exact ⟨v, hv, rfl⟩
      have hnotMem : π v₀ ∉ π '' ((H.verts : Set V) \ (H.inc t : Set V)) := by
        rintro ⟨v, ⟨_, hvt⟩, h⟩
        rcases quot_mk_contractRel_eq_iff.mp h with rfl | ⟨hvt', _⟩
        · exact hvt hv₀
        · exact hvt hvt'
      have hinj_diff : Set.InjOn π ((H.verts : Set V) \ (H.inc t : Set V)) := by
        rintro u ⟨_, hut⟩ v _ h
        rcases quot_mk_contractRel_eq_iff.mp h with rfl | ⟨hut', _⟩
        · rfl
        · exact (hut hut').elim
      have hcard_diff :
          ((H.verts : Set V) \ (H.inc t : Set V)).ncard + (H.inc t : Set V).ncard =
            (H.verts : Set V).ncard := by
        have hsub : (H.inc t : Set V) ⊆ (H.verts : Set V) :=
          Finset.coe_subset.mpr (H.inc_subset_verts ht)
        rw [Set.ncard_sdiff hsub, Nat.sub_add_cancel (Set.ncard_le_ncard hsub H.verts.finite_toSet)]
      have hcard_c : #(H.contractEdge t).verts + #(H.inc t) = #H.verts + 1 := by
        rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset,
          hverts, himg, Set.ncard_insert_of_notMem hnotMem
            ((H.verts.finite_toSet.subset Set.sdiff_subset).image π),
          hinj_diff.ncard_image]
        omega
      have hrk := toPolymatroid_rk_singleton_add_one ht ⟨v₀, hv₀⟩
      omega
  · have h0 : H.inc t = ∅ := H.inc_eq_empty_of_notMem ht
    have hinj : Function.Injective π := fun u v h ↦ by
      rcases quot_mk_contractRel_eq_iff.mp h with rfl | ⟨hu, _⟩
      · rfl
      · rw [h0] at hu; exact (Finset.notMem_empty _ hu).elim
    have hcard : #(H.contractEdge t).verts = #H.verts := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hverts,
        Set.ncard_image_of_injective _ hinj]
    have hrk0 : H.toPolymatroid.rk {t} = 0 :=
      H.toPolymatroid.rk_singleton_eq_zero_of_notMem (by simpa using ht)
    omega

private lemma contractEdge_vertReachable_iff (H : MultiHypergraph V E) (t : E)
    {S : Set E} (hS : S ⊆ (H.edges : Set E) \ {t}) {u v : V} (hu : u ∈ H.verts)
    (hv : v ∈ H.verts) :
    ((H.contractEdge t).edgeSub S).VertReachable
        (Quot.mk (contractRel H t) u) (Quot.mk (contractRel H t) v) ↔
      (H.edgeSub (S ∪ {t})).VertReachable u v := by
  let π : V → Quot (contractRel H t) := Quot.mk (contractRel H t)
  let G := H.edgeSub (S ∪ {t})
  let G' := (H.contractEdge t).edgeSub S
  have hfiber : ∀ {x y : V}, x ∈ H.verts → y ∈ H.verts → π x = π y → G.VertReachable x y := by
    intro x y hx hy hxy
    rcases quot_mk_contractRel_eq_iff.mp hxy with rfl | ⟨hxt, hyt⟩
    · exact Hypergraph.VertReachable.refl (by simpa [G] using hx)
    · have htE : t ∈ H.edges := H.mem_edges_of_mem_inc hxt
      have htG : (H.inc t : Set V) ∈ G.edgeSet := by
        rw [edgeSub_edgeSet]
        exact ⟨t, ⟨Or.inr rfl, htE⟩, rfl⟩
      exact Hypergraph.VertReachable.of_mem_edgeSet htG hxt hyt
  constructor
  · rintro ⟨-, -, hrel⟩
    have hback : ∀ {a b : Quot (contractRel H t)}, Relation.ReflTransGen G'.Adj a b →
        ∀ x ∈ H.verts, π x = a → ∀ y ∈ H.verts, π y = b → G.VertReachable x y := by
      intro a b hrel
      induction hrel with
      | refl => exact fun x hx hxa y hy hyb ↦ hfiber hx hy (hxa.trans hyb.symm)
      | @tail z w _ hadj ih =>
        intro x hx hxa y hy hyb
        rw [Hypergraph.Adj, edgeSub_edgeSet] at hadj
        obtain ⟨_, ⟨e, ⟨heS, heE'⟩, rfl⟩, hzw, hww⟩ := hadj
        rw [coe_contractEdge_edges] at heE'
        have hene : e ∉ ({t} : Set E) := heE'.2
        have hinc : ((H.contractEdge t).inc e : Set (Quot (contractRel H t))) =
            π '' (H.inc e : Set V) := by
          rw [contractEdge_def, deleteEdge_def, deleteEdgeSet_inc_of_notMem hene,
            coe_contract_inc]
        dsimp only at hzw hww
        rw [hinc] at hzw hww
        obtain ⟨z₀, hz₀e, rfl⟩ := hzw
        obtain ⟨w₀, hw₀e, hwy⟩ := hww
        have hz₀V : z₀ ∈ H.verts := H.inc_subset_verts heE'.1 hz₀e
        have hw₀V : w₀ ∈ H.verts := H.inc_subset_verts heE'.1 hw₀e
        have heG : (H.inc e : Set V) ∈ G.edgeSet := by
          rw [edgeSub_edgeSet]
          exact ⟨e, ⟨Or.inl heS, heE'.1⟩, rfl⟩
        exact (ih x hx hxa z₀ hz₀V rfl).trans
          ((Hypergraph.VertReachable.of_mem_edgeSet heG hz₀e hw₀e).trans
            (hfiber hw₀V hy (hwy.trans hyb.symm)))
    exact hback hrel u hu rfl v hv rfl
  · rintro ⟨-, -, hrel⟩
    have hu' : π u ∈ G'.vertexSet := by
      rw [edgeSub_vertexSet, coe_contractEdge_verts]
      exact Set.mem_image_of_mem π hu
    have hv' : π v ∈ G'.vertexSet := by
      rw [edgeSub_vertexSet, coe_contractEdge_verts]
      exact Set.mem_image_of_mem π hv
    refine ⟨hu', hv', ?_⟩
    clear hv hv'
    induction hrel with
    | refl => exact .refl
    | @tail x y _ hadj ih =>
      rw [Hypergraph.Adj, edgeSub_edgeSet] at hadj
      obtain ⟨_, ⟨e, ⟨heSt, heE⟩, rfl⟩, hx, hy⟩ := hadj
      rcases heSt with heS | het
      · have hene : e ∉ ({t} : Set E) := (hS heS).2
        have heG' : (π '' (H.inc e : Set V)) ∈ G'.edgeSet := by
          rw [edgeSub_edgeSet]
          refine ⟨e, ⟨heS, ?_⟩, ?_⟩
          · rw [coe_contractEdge_edges]
            exact ⟨heE, hene⟩
          · dsimp only
            rw [contractEdge_def, deleteEdge_def, deleteEdgeSet_inc_of_notMem hene,
              coe_contract_inc]
        exact ih.tail ⟨π '' (H.inc e : Set V), heG', Set.mem_image_of_mem π hx,
          Set.mem_image_of_mem π hy⟩
      · have hpi : Quot.mk (contractRel H t) x = Quot.mk (contractRel H t) y :=
          Quot.sound (Or.inr ⟨het ▸ hx, het ▸ hy⟩)
        exact hpi ▸ ih

/-- Single-edge contraction in `MultiHypergraph V E` realizes single-element polymatroid
contraction. -/
theorem contractEdge_toPolymatroid (H : MultiHypergraph V E) (t : E) :
    (H.contractEdge t).toPolymatroid = H.toPolymatroid.contract {t} := by
  refine Polymatroid.ext (by simp) fun S hS ↦ ?_
  rw [toPolymatroid_ground, coe_contractEdge_edges] at hS
  let π : V → Quot (contractRel H t) := Quot.mk (contractRel H t)
  let G := H.edgeSub (S ∪ {t})
  let G' := (H.contractEdge t).edgeSub S
  have himg_comp : ∀ u ∈ H.verts, π '' G.componentOf u = G'.componentOf (π u) := by
    intro u hu
    ext z
    simp only [Set.mem_image, Hypergraph.mem_componentOf_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvV : v ∈ H.verts := by simpa [G] using hv.mem_right
      exact (contractEdge_vertReachable_iff H t hS hu hvV).mpr hv
    · intro hreach
      have hz : z ∈ G'.vertexSet := hreach.mem_right
      rw [edgeSub_vertexSet, coe_contractEdge_verts] at hz
      obtain ⟨v, hvV, rfl⟩ := hz
      exact ⟨v, (contractEdge_vertReachable_iff H t hS hu hvV).mp hreach, rfl⟩
  have hcomp_eq : G'.components = (fun C : Set V ↦ π '' C) '' G.components := by
    ext D
    simp only [Hypergraph.mem_components_iff, Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [edgeSub_vertexSet, coe_contractEdge_verts] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨G.componentOf u, ⟨u, by simpa [G] using hu, rfl⟩, himg_comp u hu⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have huV : u ∈ H.verts := by simpa [G] using hu
      have hu' : π u ∈ G'.vertexSet := by
        rw [edgeSub_vertexSet, coe_contractEdge_verts]
        exact Set.mem_image_of_mem π huV
      exact ⟨π u, hu', (himg_comp u huV).symm⟩
  have hinj_comp : Set.InjOn (fun C : Set V ↦ π '' C) G.components := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ heq
    have hu₁G : u₁ ∈ G.vertexSet := by simpa [G] using hu₁
    have hu₂G : u₂ ∈ G.vertexSet := by simpa [G] using hu₂
    have hu₁V : u₁ ∈ H.verts := by simpa [G] using hu₁
    have hu₂V : u₂ ∈ H.verts := by simpa [G] using hu₂
    have hu₁' : π u₁ ∈ G'.vertexSet := by
      rw [edgeSub_vertexSet, coe_contractEdge_verts]
      exact Set.mem_image_of_mem π hu₁V
    dsimp only at heq
    rw [himg_comp u₁ hu₁V, himg_comp u₂ hu₂V] at heq
    have hreach := (G'.componentOf_eq_componentOf_iff hu₁').mp heq
    exact (G.componentOf_eq_componentOf_iff hu₁G).mpr
      ((contractEdge_vertReachable_iff H t hS hu₁V hu₂V).mp hreach)
  have hcc : (H.contractEdge t).edgeCompCount S = H.edgeCompCount (S ∪ {t}) := by
    rw [edgeCompCount_def, edgeCompCount_def, Hypergraph.componentCount_def,
      Hypergraph.componentCount_def, hcomp_eq, hinj_comp.ncard_image]
  have hcard := card_verts_contractEdge_add_rk H t
  have hl1 := (H.contractEdge t).edgeCompCount_le_card_verts S
  have hl2 := H.edgeCompCount_le_card_verts (S ∪ {t})
  have hmono : H.toPolymatroid.rk {t} ≤ H.toPolymatroid.rk (S ∪ {t}) :=
    H.toPolymatroid.rk_mono Set.subset_union_right
  rw [toPolymatroid_rk, Polymatroid.contract_rk, toPolymatroid_rk, toPolymatroid_rk, hcc] at *
  omega

end DeletionAndContraction

end MultiHypergraph

namespace Polymatroid

/-! ### 3. Hypergraphical Polymatroids, Minor Closure, and the Three-Line Obstruction -/

section Hypergraphical

variable {α β : Type*}

/-- A polymatroid `P : Polymatroid α` is *hypergraphical* if it arises as `H.toPolymatroid` for
some finite edge-indexed multi-hypergraph `H : MultiHypergraph ℕ α`. -/
def IsHypergraphical (P : Polymatroid α) : Prop :=
  ∃ H : MultiHypergraph ℕ α, H.toPolymatroid = P

/-- Definitional unfolding of `Polymatroid.IsHypergraphical`. -/
lemma isHypergraphical_def (P : Polymatroid α) :
    P.IsHypergraphical ↔ ∃ H : MultiHypergraph ℕ α, H.toPolymatroid = P := Iff.rfl

/-- Every `H.toPolymatroid` over an arbitrary vertex type `V` is hypergraphical (via vertex
transfer along `H.verts ≃ Fin #H.verts` into `ℕ`). -/
theorem isHypergraphical_toPolymatroid {V : Type*} (H : MultiHypergraph V α) :
    H.toPolymatroid.IsHypergraphical := by
  classical
  let e : H.verts ≃ Fin #H.verts := H.verts.equivFin
  let φ : V → ℕ := fun v ↦ if hv : v ∈ H.verts then (e ⟨v, hv⟩).1 else 0
  have hinj : Set.InjOn φ (H.verts : Set V) := by
    intro u hu v hv huv
    have hu' : u ∈ H.verts := Finset.mem_coe.mp hu
    have hv' : v ∈ H.verts := Finset.mem_coe.mp hv
    simp only [φ, hu', hv', ↓reduceDIte] at huv
    exact congr_arg Subtype.val (e.injective (Fin.ext huv))
  exact ⟨H.contract φ, H.contract_toPolymatroid_of_injOn hinj⟩

private lemma Iso.isHypergraphical_mp {P : Polymatroid α} {Q : Polymatroid β} (iso : P.Iso Q)
    (hP : P.IsHypergraphical) : Q.IsHypergraphical := by
  classical
  obtain ⟨H, rfl⟩ := hP
  let H' : MultiHypergraph ℕ β :=
    { verts := H.verts
      edges := Q.finite_ground.toFinset
      inc b := if hb : b ∈ Q.E then H.inc (iso.symm.toEquiv ⟨b, hb⟩ : α) else ∅
      inc_subset_verts := fun b hb ↦ by
        have hbQ : b ∈ Q.E := Q.finite_ground.mem_toFinset.mp hb
        simp only [hbQ, ↓reduceDIte]
        exact H.inc_subset_verts (iso.symm.toEquiv ⟨b, hbQ⟩).2
      inc_eq_empty_of_notMem := fun b hb ↦ by
        have hbQ : b ∉ Q.E := fun h ↦ hb (Q.finite_ground.mem_toFinset.mpr h)
        simp only [hbQ, ↓reduceDIte] }
  refine ⟨H', Polymatroid.ext (by ext b; simp [H']) fun Y hY ↦ ?_⟩
  rw [MultiHypergraph.toPolymatroid_ground] at hY
  have hYQ : Y ⊆ Q.E := by simpa [H'] using hY
  let X : Set α := iso.symm.image Y
  have hXE : X ⊆ H.toPolymatroid.E := iso.symm.image_subset_ground Y
  have hsub : H'.edgeSub Y = H.edgeSub X := by
    ext v
    · rfl
    · simp only [MultiHypergraph.edgeSub_edgeSet, Set.mem_image, Set.mem_inter_iff,
        Finset.mem_coe]
      constructor
      · rintro ⟨b, ⟨hbY, hbE⟩, rfl⟩
        have hbQ : b ∈ Q.E := hYQ hbY
        let a : α := (iso.symm.toEquiv ⟨b, hbQ⟩ : α)
        have haX : a ∈ X := ⟨iso.symm.toEquiv ⟨b, hbQ⟩, ⟨⟨b, hbQ⟩, hbY, rfl⟩, rfl⟩
        have haE : a ∈ H.edges := (iso.symm.toEquiv ⟨b, hbQ⟩).2
        refine ⟨a, ⟨haX, haE⟩, ?_⟩
        dsimp only [a, H']
        simp only [hbQ, ↓reduceDIte]
      · rintro ⟨a, ⟨haX, _⟩, rfl⟩
        obtain ⟨_, ⟨⟨b, hbQ⟩, hbY, rfl⟩, rfl⟩ := haX
        refine ⟨b, ⟨hbY, Q.finite_ground.mem_toFinset.mpr hbQ⟩, ?_⟩
        dsimp only [H']
        simp only [hbQ, ↓reduceDIte]
  have hcomp : H'.edgeCompCount Y = H.edgeCompCount X := by
    rw [MultiHypergraph.edgeCompCount_def, MultiHypergraph.edgeCompCount_def, hsub]
  rw [MultiHypergraph.toPolymatroid_rk, hcomp]
  change #H.verts - H.edgeCompCount X = Q.rk Y
  rw [← MultiHypergraph.toPolymatroid_rk, ← iso.symm.rk_image Y]

/-- Hypergraphicality is invariant under polymatroid isomorphism. -/
theorem Iso.isHypergraphical_iff {P : Polymatroid α} {Q : Polymatroid β} (iso : P.Iso Q) :
    P.IsHypergraphical ↔ Q.IsHypergraphical :=
  ⟨iso.isHypergraphical_mp, iso.symm.isHypergraphical_mp⟩

/-- Hypergraphicality is invariant under `Polymatroid.IsIso`. -/
theorem IsIso.isHypergraphical_iff {P : Polymatroid α} {Q : Polymatroid β} (h : P.IsIso Q) :
    P.IsHypergraphical ↔ Q.IsHypergraphical :=
  let ⟨iso⟩ := h
  iso.isHypergraphical_iff

/-- Deleting any subset preserves hypergraphicality. -/
theorem IsHypergraphical.delete {P : Polymatroid α} (hP : P.IsHypergraphical) (D : Set α) :
    (P.delete D).IsHypergraphical := by
  obtain ⟨H, rfl⟩ := hP
  exact ⟨H.deleteEdgeSet D, H.deleteEdgeSet_toPolymatroid D⟩

/-- Contracting a single element preserves hypergraphicality. -/
theorem IsHypergraphical.contract_singleton {P : Polymatroid α} (hP : P.IsHypergraphical)
    (e : α) : (P.contract {e}).IsHypergraphical := by
  obtain ⟨H, rfl⟩ := hP
  rw [← H.contractEdge_toPolymatroid e]
  exact isHypergraphical_toPolymatroid (H.contractEdge e)

/-- Contracting any subset preserves hypergraphicality. -/
theorem IsHypergraphical.contract {P : Polymatroid α} (hP : P.IsHypergraphical) (C : Set α) :
    (P.contract C).IsHypergraphical := by
  rw [← P.contract_inter_ground C]
  suffices ∀ S : Set α, S.Finite → (P.contract S).IsHypergraphical from
    this (C ∩ P.E) (P.finite_ground.subset Set.inter_subset_right)
  intro S hfin
  induction S, hfin using Set.Finite.induction_on with
  | empty => simpa using hP
  | @insert a s _ _ ih =>
    rw [← Set.union_singleton, ← P.contract_contract]
    exact ih.contract_singleton a

/-- The class of hypergraphical polymatroids is closed under polymatroid minors. -/
theorem IsHypergraphical.isMinor {P Q : Polymatroid α} (hP : P.IsHypergraphical)
    (hQ : Q.IsMinor P) : Q.IsHypergraphical := by
  obtain ⟨C, D, _, _, _, rfl⟩ := hQ
  exact (hP.delete D).contract C

private lemma card_inc_eq_three_of_rk_eq_two {H : MultiHypergraph ℕ α} {e : α} (he : e ∈ H.edges)
    (hrk : H.toPolymatroid.rk {e} = 2) : #(H.inc e) = 3 := by
  have h := H.toPolymatroid_rk_singleton_of_mem he
  rw [hrk] at h
  omega

private lemma card_inc_inter_le_one_of_rk_pair_eq_four {H : MultiHypergraph ℕ α} {x y : α}
    (hx : x ∈ H.edges) (hy : y ∈ H.edges) (hcy : #(H.inc y) = 3)
    (hrkx : H.toPolymatroid.rk {x} = 2) (hrkxy : H.toPolymatroid.rk {x, y} = 4) :
    #(H.inc x ∩ H.inc y) ≤ 1 := by
  classical
  by_contra hgt
  have h2 : 2 ≤ #(H.inc x ∩ H.inc y) := by omega
  have h1lt : 1 < #(H.inc x ∩ H.inc y) := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  rw [Finset.mem_inter] at hu hv
  have hne_y : (H.inc y).Nonempty := Finset.card_pos.mp (by omega)
  have he_x : (H.inc x : Set ℕ) ∈ (H.edgeSub {x}).edgeSet := by
    rw [MultiHypergraph.edgeSub_edgeSet]
    exact ⟨x, ⟨rfl, hx⟩, rfl⟩
  have hlaw := MultiHypergraph.edgeCompCount_insert_add_ncard H {x} hy hne_y
  rw [← Set.pair_comm x y] at hlaw
  have hrx := H.toPolymatroid_rk_add_edgeCompCount {x}
  have hrxy := H.toPolymatroid_rk_add_edgeCompCount {x, y}
  rw [hrkx] at hrx
  rw [hrkxy] at hrxy
  have hnc3 : ((H.edgeSub {x}).componentOf '' (H.inc y : Set ℕ)).ncard = 3 := by omega
  have hcomp_uv : (H.edgeSub {x}).componentOf u = (H.edgeSub {x}).componentOf v := by
    have huV : u ∈ (H.edgeSub {x}).vertexSet := by
      rw [MultiHypergraph.edgeSub_vertexSet]
      exact Finset.mem_coe.mpr (H.inc_subset_verts hx hu.1)
    exact ((H.edgeSub {x}).componentOf_eq_componentOf_iff huV).mpr
      (Hypergraph.VertReachable.of_mem_edgeSet he_x hu.1 hv.1)
  have himg_sdiff : (H.edgeSub {x}).componentOf '' (H.inc y : Set ℕ) =
      (H.edgeSub {x}).componentOf '' ((H.inc y : Set ℕ) \ {u}) := by
    ext C
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
    constructor
    · rintro ⟨w, hwy, rfl⟩
      by_cases hwu : w = u
      · refine ⟨v, ⟨hv.2, huv.symm⟩, ?_⟩
        subst hwu
        exact hcomp_uv.symm
      · exact ⟨w, ⟨hwy, hwu⟩, rfl⟩
    · rintro ⟨w, ⟨hwy, _⟩, rfl⟩
      exact ⟨w, hwy, rfl⟩
  have hle2 : ((H.edgeSub {x}).componentOf '' ((H.inc y : Set ℕ) \ {u})).ncard ≤ 2 := by
    refine (Set.ncard_image_le ((H.inc y).finite_toSet.subset Set.sdiff_subset)).trans ?_
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr hu.2)),
      Set.ncard_singleton, Set.ncard_coe_finset, hcy]
  rw [himg_sdiff] at hnc3
  omega

/-- **Three-line obstruction to hypergraphicality.** If a polymatroid contains three lines `a, b, c`
whose pairwise ranks and triple rank all equal `4`, then it is not hypergraphical. -/
theorem not_isHypergraphical_of_three_lines {P : Polymatroid α} {a b c : α}
    (ha : a ∈ P.E) (hb : b ∈ P.E) (hc : c ∈ P.E)
    (hrka : P.rk {a} = 2) (hrkb : P.rk {b} = 2) (hrkc : P.rk {c} = 2)
    (hrkab : P.rk {a, b} = 4) (hrkac : P.rk {a, c} = 4) (hrkbc : P.rk {b, c} = 4)
    (hrkabc : P.rk {a, b, c} = 4) : ¬ P.IsHypergraphical := by
  classical
  rintro ⟨H, rfl⟩
  rw [MultiHypergraph.toPolymatroid_ground, Finset.mem_coe] at ha hb hc
  have hcc := card_inc_eq_three_of_rk_eq_two hc hrkc
  have hac_le := card_inc_inter_le_one_of_rk_pair_eq_four ha hc hcc hrka hrkac
  have hbc_le := card_inc_inter_le_one_of_rk_pair_eq_four hb hc hcc hrkb hrkbc
  have hne_c : (H.inc c).Nonempty := Finset.card_pos.mp (by omega)
  have he_c : (H.inc c : Set ℕ) ∈ H.toHypergraph.edgeSet := ⟨c, hc, rfl⟩
  have hV : H.toHypergraph.vertexSet.Finite := by
    rw [MultiHypergraph.toHypergraph_vertexSet]
    exact H.verts.finite_toSet
  have hcc_eq :
      (H.toHypergraph.spanningSub
        (((fun z : α ↦ (H.inc z : Set ℕ)) '' ({a, b} ∩ (H.edges : Set α))) ∪
          {(H.inc c : Set ℕ)})).componentCount =
      (H.toHypergraph.spanningSub
        ((fun z : α ↦ (H.inc z : Set ℕ)) '' ({a, b} ∩ (H.edges : Set α)))).componentCount := by
    have hsub_eq : H.edgeSub {a, b, c} =
        H.toHypergraph.spanningSub
          (((fun z : α ↦ (H.inc z : Set ℕ)) '' ({a, b} ∩ (H.edges : Set α))) ∪
            {(H.inc c : Set ℕ)}) := by
      have habc : ({a, b, c} : Set α) = insert c {a, b} := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [habc, MultiHypergraph.edgeSub_insert_eq H {a, b} hc]
    have hr1 := H.toPolymatroid_rk_add_edgeCompCount {a, b}
    have hr2 := H.toPolymatroid_rk_add_edgeCompCount {a, b, c}
    rw [hrkab] at hr1
    rw [hrkabc] at hr2
    rw [← hsub_eq, ← MultiHypergraph.edgeCompCount_def, ← MultiHypergraph.edgeSub_def,
      ← MultiHypergraph.edgeCompCount_def]
    omega
  obtain ⟨K, hK, hcK⟩ :=
    (H.toHypergraph.componentCount_spanningSub_union_singleton_eq_iff hV
      ((fun z : α ↦ (H.inc z : Set ℕ)) '' ({a, b} ∩ (H.edges : Set α)))
      he_c (Finset.coe_nonempty.mpr hne_c)).mp hcc_eq
  rw [← MultiHypergraph.edgeSub_def] at hK
  have hKsub : K ⊆ (H.inc a : Set ℕ) ∪ (H.inc b : Set ℕ) := by
    intro v hvK
    by_contra hvab
    have hiso : ∀ e ∈ (H.edgeSub {a, b}).edgeSet, v ∉ e := by
      intro e he hve
      rw [MultiHypergraph.edgeSub_edgeSet] at he
      rcases he with ⟨z, ⟨hzab, _⟩, rfl⟩
      rcases hzab with rfl | rfl
      · exact hvab (Or.inl hve)
      · exact hvab (Or.inr hve)
    have hKv : K = {v} := by
      rw [← (H.edgeSub {a, b}).componentOf_eq_of_mem_components hK hvK]
      ext w
      simp only [Hypergraph.mem_componentOf_iff, Hypergraph.vertReachable_def,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hright, hr⟩
        clear hright
        induction hr with
        | refl => rfl
        | tail _ hadj ih =>
          subst ih
          obtain ⟨e, he, hvx, _⟩ := hadj
          exact (hiso e he hvx).elim
      · rintro rfl
        have hvV := (H.edgeSub {a, b}).subset_vertexSet_of_mem_components hK hvK
        exact ⟨hvV, hvV, .refl⟩
    have hKfin : K.Finite :=
      (H.verts.finite_toSet).subset (by
        simpa [MultiHypergraph.edgeSub_vertexSet] using
          (H.edgeSub {a, b}).subset_vertexSet_of_mem_components hK)
    have hle : (H.inc c : Set ℕ).ncard ≤ K.ncard := Set.ncard_le_ncard hcK hKfin
    rw [Set.ncard_coe_finset, hcc, hKv, Set.ncard_singleton] at hle
    omega
  have hc_sub : H.inc c ⊆ (H.inc a ∩ H.inc c) ∪ (H.inc b ∩ H.inc c) := by
    intro v hvc
    rcases hKsub (hcK hvc) with hva | hvb
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hva, hvc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvb, hvc⟩)
  have hcard_le := (Finset.card_le_card hc_sub).trans (Finset.card_union_le _ _)
  omega

end Hypergraphical

/-! ### 4. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Non-vacuity witness for connected hypergraphical polymatroids: on any nontrivial carrier `α`,
two parallel hyperedges on `{0, 1}` in `Fin 2` yield a connected hypergraphical polymatroid with
at least two ground elements. -/
theorem exists_toPolymatroid_connected (α : Type*) [Nontrivial α] :
    ∃ P : Polymatroid α, P.IsHypergraphical ∧ 2 ≤ P.E.ncard ∧ P.Connected := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let H : MultiHypergraph (Fin 2) α :=
    { verts := Finset.univ
      edges := {a, b}
      inc e := if e = a ∨ e = b then Finset.univ else ∅
      inc_subset_verts := fun _ _ _ _ ↦ Finset.mem_univ _
      inc_eq_empty_of_notMem := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp [he] }
  let P : Polymatroid α := H.toPolymatroid
  have hE : P.E = {a, b} := by
    ext x
    simp [P, H]
  have haH : a ∈ H.edges := Finset.mem_insert_self a {b}
  have hbH : b ∈ H.edges := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hrka : P.rk {a} = 1 := by
    rw [H.toPolymatroid_rk_singleton_of_mem haH]
    simp [H]
  have hrkb : P.rk {b} = 1 := by
    rw [H.toPolymatroid_rk_singleton_of_mem hbH]
    simp [H]
  have hrP : P.r = 1 := by
    have hge : 1 ≤ P.r := hrka ▸ P.rk_le_r {a}
    have hle : P.r ≤ 1 := by
      rw [Polymatroid.r_def, hE, MultiHypergraph.toPolymatroid_rk]
      have hpos : 1 ≤ H.edgeCompCount {a, b} :=
        H.one_le_edgeCompCount_of_nonempty ⟨0, Finset.mem_univ 0⟩ {a, b}
      have hv : #H.verts = 2 := by simp [H]
      omega
    omega
  refine ⟨P, isHypergraphical_toPolymatroid H, ?_, ?_⟩
  · rw [hE, Set.ncard_pair hab]
  · rw [connected_iff_forall_r_lt_rk_add_rk_compl]
    intro X hXE ⟨x, hxX⟩ hXne
    have hxab : x = a ∨ x = b := by simpa [hE] using hXE hxX
    have hex_compl : ∃ y ∈ P.E, y ∉ X := by
      by_contra hall
      push Not at hall
      exact hXne (Set.Subset.antisymm hXE hall)
    obtain ⟨y, hyE, hyX⟩ := hex_compl
    have hyab : y = a ∨ y = b := by simpa [hE] using hyE
    have hrX : 1 ≤ P.rk X := by
      have hs : {x} ⊆ X := Set.singleton_subset_iff.mpr hxX
      rcases hxab with rfl | rfl
      · exact hrka ▸ P.rk_mono hs
      · exact hrkb ▸ P.rk_mono hs
    have hrC : 1 ≤ P.rk (P.E \ X) := by
      have hs : {y} ⊆ P.E \ X := Set.singleton_subset_iff.mpr ⟨hyE, hyX⟩
      rcases hyab with rfl | rfl
      · exact hrka ▸ P.rk_mono hs
      · exact hrkb ▸ P.rk_mono hs
    omega

private lemma uniformOn_two_four_rk_of_ncard {α : Type*} {E X : Set α} (hE : E.Finite)
    (hX : X ⊆ E) {k : ℕ} (hk : 2 * k ≤ 4) (hc : X.ncard = k) :
    (uniformOn E hE 2 4).rk X = 2 * k := by
  rw [uniformOn_rk_of_subset hE 2 4 hX, hc]
  omega

/-- Parametric non-tautology witness: for any three distinct elements `a, b, c : α`,
`uniformOn {a, b, c} _ 2 4` is a `2`-polymatroid on `{a, b, c}` that is not hypergraphical. -/
theorem exists_not_isHypergraphical_of_three_ne {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ P : Polymatroid α, P.E = {a, b, c} ∧ P.IsKPolymatroid 2 ∧ ¬ P.IsHypergraphical := by
  let E : Set α := {a, b, c}
  have hfin : E.Finite := ((Set.finite_singleton c).insert b).insert a
  let P : Polymatroid α := uniformOn E hfin 2 4
  have haE : a ∈ P.E := Set.mem_insert a {b, c}
  have hbE : b ∈ P.E := Set.mem_insert_of_mem a (Set.mem_insert b {c})
  have hcE : c ∈ P.E := Set.mem_insert_of_mem a (Set.mem_insert_of_mem b (Set.mem_singleton c))
  have hrka : P.rk {a} = 2 :=
    uniformOn_two_four_rk_of_ncard hfin (Set.singleton_subset_iff.mpr haE) (by omega)
      (Set.ncard_singleton a)
  have hrkb : P.rk {b} = 2 :=
    uniformOn_two_four_rk_of_ncard hfin (Set.singleton_subset_iff.mpr hbE) (by omega)
      (Set.ncard_singleton b)
  have hrkc : P.rk {c} = 2 :=
    uniformOn_two_four_rk_of_ncard hfin (Set.singleton_subset_iff.mpr hcE) (by omega)
      (Set.ncard_singleton c)
  have hrkab : P.rk {a, b} = 4 :=
    uniformOn_two_four_rk_of_ncard hfin (Set.pair_subset haE hbE) (by omega) (Set.ncard_pair hab)
  have hrkac : P.rk {a, c} = 4 :=
    uniformOn_two_four_rk_of_ncard hfin (Set.pair_subset haE hcE) (by omega) (Set.ncard_pair hac)
  have hrkbc : P.rk {b, c} = 4 :=
    uniformOn_two_four_rk_of_ncard hfin (Set.pair_subset hbE hcE) (by omega) (Set.ncard_pair hbc)
  have hrkabc : P.rk {a, b, c} = 4 := by
    rw [uniformOn_rk_of_subset hfin 2 4 Set.Subset.rfl]
    have hc3 : ({a, b, c} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hab, hac])
        ((Set.finite_singleton c).insert b), Set.ncard_pair hbc]
    rw [hc3]
    decide
  exact ⟨P, rfl, uniformOn_isKPolymatroid E hfin 2 4,
    not_isHypergraphical_of_three_lines haE hbE hcE hrka hrkb hrkc hrkab hrkac hrkbc hrkabc⟩

/-- Non-tautology witness on `Fin 3`: there exists a `2`-polymatroid on `Fin 3` with full
ground set `Set.univ` that is not hypergraphical. -/
theorem exists_three_elem_not_isHypergraphical :
    ∃ P : Polymatroid (Fin 3),
      P.E = Set.univ ∧ P.E.ncard = 3 ∧ P.IsKPolymatroid 2 ∧ ¬ P.IsHypergraphical := by
  obtain ⟨P, hE, hk, hnot⟩ := exists_not_isHypergraphical_of_three_ne
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  have huniv : P.E = Set.univ := by
    rw [hE]
    ext x
    fin_cases x <;> simp
  refine ⟨P, huniv, ?_, hk, hnot⟩
  rw [huniv, Set.ncard_univ, Nat.card_fin]

end Witnesses

end Polymatroid
