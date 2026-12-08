/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.Graph.Lattice
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.SparsityMatroid
public import TauCeti.Combinatorics.Graph.Union

/-!
# `(k, l)`-Tight and `(2, l)`-Sparse Multigraph Combinatorics

This module extends `PaperLib.Combinatorics.RigiditySymmetricFrameworks.SparsityMatroid` using
`Mathlib.Combinatorics.Graph.Lattice` and compatible graph unions, developing general
subgraph-level `(k, l)`-sparsity, `(k, l)`-tightness, connectivity, lattice closure,
graph-isomorphism invariance, union-sparsity, and `(2, 1)`-tight degree combinatorics on Mathlib
multigraphs `G : Graph α β`.

## Main declarations

* `Graph.IsKLSparse.mono_le`, `Graph.IsKLSparse.ncard_edgeSet_add_le_of_nonempty`,
  `Graph.isKLSparse_iff_forall_subgraph`, `Graph.IsKLSparse.ncard_edgeSet_add_le_of_one_le`,
  `Graph.IsKLSparse.ncard_edgeSet_add_le_of_two_le`,
  `Graph.IsKLSparse.edgeSet_eq_empty_of_ncard_vertexSet_eq_one`: subgraph monotonicity,
  characterization, and unconditional edge bounds for `(k, l)`-sparse multigraphs.
* `Graph.Compatible.ncard_edgeSet_union_add_inter`,
  `Graph.Compatible.ncard_vertexSet_union_add_inter`,
  `Graph.Compatible.ncard_edgeSet_union_add_inter_add_eq`: union/intersection inclusion--exclusion
  count identities for compatible finite multigraphs.
* `Graph.connected_of_ncard_vertexSet_eq_one`, `Graph.IsKLTight.connected_of_edgeSet_nonempty`,
  `Graph.IsKLTight.connected_two_one`, `Graph.IsKLTight.connected_two_two`,
  `Graph.IsKLTight.connected_two_three`, `Graph.IsKLTight.union_and_inf_isKLTight`,
  `Graph.IsKLTight.union_and_inf_isKLTight_of_two_le`: Lee--Streinu connectivity and lattice
  closure of `(k, l)`-tight multigraphs.
* `Graph.Iso.isKLSparse_iff`, `Graph.Iso.isKLTight_iff`: invariance of `(k, l)`-sparsity and
  `(k, l)`-tightness under multigraph isomorphisms.
* `Graph.connected_or_two_isolated_of_isKLSparse_two_three`: connectivity dichotomy for near-tight
  `(2, 3)`-sparse multigraphs satisfying `|E(H)| + 4 = 2 * |V(H)|`.
* `Graph.isKLSparse_two_three_union_of_ncard_inter_le_one`,
  `Graph.isKLSparse_two_three_union_of_ncard_inter_eq_one`,
  `Graph.isKLSparse_two_two_union_of_ncard_inter_le_two`,
  `Graph.isKLSparse_two_two_union_of_ncard_inter_eq_two`: sparsity preservation under unions of
  `(2, 3)`-sparse multigraphs meeting in at most one or two vertices.
* `Graph.ncard_vertexSet_deleteVerts_singleton`,
  `Graph.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount`,
  `Graph.IsKLTight.one_le_ncard_vertexSet_of_two_one`,
  `Graph.IsKLTight.two_le_degree_of_two_one`,
  `Graph.IsKLTight.exists_degree_two_or_three_of_two_one`,
  `Graph.IsKLTight.not_isLoopAt_of_degree_two_of_two_one`,
  `Graph.IsKLTight.bouquet_of_ncard_eq_one_of_two_one`: single-vertex deletion counts, degree
  bounds, looplessness of degree-`2` vertices, and single-vertex classification for `(2, 1)`-tight
  multigraphs.
* `Graph.isKLTight_two_one_bouquet_singleton`, `Graph.connected_bouquet_singleton`,
  `Graph.isKLTight_two_one_banana_three`, `Graph.not_isKLSparse_two_one_banana_four`: concrete
  examples on `Fin 1`, `Fin 2`, `Fin 3`, and `Fin 4`.
-/

public section

open Set
open scoped Graph

universe u v u' v'

namespace Graph

/-! ### Subgraph Characterization and Monotonicity of `(k, l)`-Sparsity -/

section SubgraphSparsity

variable {α : Type u} {β : Type v} {H G : Graph α β} {k l : ℕ}

private lemma edgeVertexSpan_eq_of_le (hHG : H ≤ G) {F : Set β} (hFE : F ⊆ E(H)) :
    H.edgeVertexSpan F = G.edgeVertexSpan F := by
  ext x
  simp only [mem_edgeVertexSpan_iff_exists_inc]
  exact ⟨fun ⟨e, heF, hex⟩ ↦ ⟨e, heF, hex.mono hHG⟩,
    fun ⟨e, heF, hex⟩ ↦ ⟨e, heF, (hHG.inc_congr (hFE heF)).mpr hex⟩⟩

/-- `(k, l)`-sparsity is hereditary under the subgraph relation `H ≤ G`. -/
theorem IsKLSparse.mono_le (hHG : H ≤ G) (hG : G.IsKLSparse k l) : H.IsKLSparse k l := by
  rw [isKLSparse_iff, isKLSparseSet_iff]
  refine ⟨hG.finite_vertexSet.subset hHG.vertexSet_mono, Subset.rfl,
    hG.finite_edgeSet.subset hHG.edgeSet_mono, fun F' hF' hne ↦ ?_⟩
  rw [edgeVertexSpan_eq_of_le hHG hF']
  exact hG.isKLSparseSet_edgeSet.ncard_add_le (hF'.trans hHG.edgeSet_mono) hne

/-- Every `(k, l)`-sparse multigraph with at least one edge satisfies
`|E(G)| + l ≤ k * |V(G)|`. -/
theorem IsKLSparse.ncard_edgeSet_add_le_of_nonempty (hG : G.IsKLSparse k l) (hE : E(G).Nonempty) :
    E(G).ncard + l ≤ k * V(G).ncard :=
  (hG.isKLSparseSet_edgeSet.self_ncard_add_le hE).trans
    (Nat.mul_le_mul_left k
      (ncard_le_ncard (G.edgeVertexSpan_subset_vertexSet _) hG.finite_vertexSet))

/-- Subgraph characterization of `(k, l)`-sparsity: a finite multigraph `G` is `(k, l)`-sparse if
and only if every subgraph `H ≤ G` with `E(H).Nonempty` satisfies `|E(H)| + l ≤ k * |V(H)|`. -/
theorem isKLSparse_iff_forall_subgraph (hV : V(G).Finite) (hE : E(G).Finite) :
    G.IsKLSparse k l ↔ ∀ H ≤ G, E(H).Nonempty → E(H).ncard + l ≤ k * V(H).ncard := by
  refine ⟨fun hG H hHG hHE ↦ (hG.mono_le hHG).ncard_edgeSet_add_le_of_nonempty hHE, fun hall ↦ ?_⟩
  rw [isKLSparse_iff, isKLSparseSet_iff]
  refine ⟨hV, Subset.rfl, hE, fun F' hF' hne ↦ ?_⟩
  let H : Graph α β := (G.restrict F').induce (G.edgeVertexSpan F')
  have hHG : H ≤ G :=
    ((G.restrict F').induce_le (G.edgeVertexSpan_subset_vertexSet F')).trans restrict_le
  have hEH : E(H) = F' := by
    ext e
    simp only [H, edgeSet_induce, restrict_isLink, mem_ofPred_eq]
    refine ⟨fun ⟨_, _, ⟨heF', _⟩, _, _⟩ ↦ heF', fun heF' ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hF' heF')
    exact ⟨x, y, ⟨heF', hxy⟩,
      mem_edgeVertexSpan_iff.mpr ⟨hxy.left_mem, e, heF', hxy.inc_left⟩,
      mem_edgeVertexSpan_iff.mpr ⟨hxy.right_mem, e, heF', hxy.inc_right⟩⟩
  simpa only [H, hEH, vertexSet_induce] using hall H hHG (hEH ▸ hne)

/-- Unconditional edge bound for `(k, l)`-sparse multigraphs when `l ≤ k` and `1 ≤ |V(G)|`. -/
theorem IsKLSparse.ncard_edgeSet_add_le_of_one_le (hG : G.IsKLSparse k l) (hlk : l ≤ k)
    (hV : 1 ≤ V(G).ncard) : E(G).ncard + l ≤ k * V(G).ncard := by
  rcases E(G).eq_empty_or_nonempty with h0 | hne
  · rw [h0, ncard_empty, zero_add]
    exact hlk.trans (by simpa only [mul_one] using Nat.mul_le_mul_left k hV)
  · exact hG.ncard_edgeSet_add_le_of_nonempty hne

/-- Unconditional edge bound for `(k, l)`-sparse multigraphs when `l ≤ 2 * k` and `2 ≤ |V(G)|`. -/
theorem IsKLSparse.ncard_edgeSet_add_le_of_two_le (hG : G.IsKLSparse k l) (hl2k : l ≤ 2 * k)
    (hV : 2 ≤ V(G).ncard) : E(G).ncard + l ≤ k * V(G).ncard := by
  rcases E(G).eq_empty_or_nonempty with h0 | hne
  · rw [h0, ncard_empty, zero_add]
    exact hl2k.trans (by simpa only [mul_comm 2 k] using Nat.mul_le_mul_left k hV)
  · exact hG.ncard_edgeSet_add_le_of_nonempty hne

/-- Any `(k, l)`-sparse multigraph with `k ≤ l` and `|V(G)| = 1` has no edges. -/
theorem IsKLSparse.edgeSet_eq_empty_of_ncard_vertexSet_eq_one (hG : G.IsKLSparse k l) (hkl : k ≤ l)
    (hV : V(G).ncard = 1) : E(G) = ∅ := by
  by_contra hne
  have hEne : E(G).Nonempty := nonempty_iff_ne_empty.mpr hne
  have hle := hG.ncard_edgeSet_add_le_of_nonempty hEne
  have hpos : 1 ≤ E(G).ncard := (ncard_pos hG.finite_edgeSet).mpr hEne
  rw [hV, mul_one] at hle
  omega

end SubgraphSparsity

/-! ### Inclusion--Exclusion Count Identities for Compatible Multigraphs -/

section InclusionExclusion

variable {α : Type u} {β : Type v} {H₁ H₂ : Graph α β}

/-- Edge-count inclusion--exclusion identity for two compatible finite-edge multigraphs. -/
theorem Compatible.ncard_edgeSet_union_add_inter (h : H₁.Compatible H₂) (hE₁ : E(H₁).Finite)
    (hE₂ : E(H₂).Finite) : E(h.union).ncard + E(H₁ ⊓ H₂).ncard = E(H₁).ncard + E(H₂).ncard := by
  rw [h.edgeSet_union, h.edgeSet_inf]
  exact ncard_union_add_ncard_inter E(H₁) E(H₂) hE₁ hE₂

/-- Vertex-count inclusion--exclusion identity for two compatible finite-vertex multigraphs. -/
theorem Compatible.ncard_vertexSet_union_add_inter (h : H₁.Compatible H₂) (hV₁ : V(H₁).Finite)
    (hV₂ : V(H₂).Finite) : V(h.union).ncard + V(H₁ ⊓ H₂).ncard = V(H₁).ncard + V(H₂).ncard := by
  rw [h.vertexSet_union, vertexSet_inf]
  exact ncard_union_add_ncard_inter V(H₁) V(H₂) hV₁ hV₂

/-- Combined `(k, l)` inclusion--exclusion count identity for compatible finite multigraphs:
if `|E(H₁)| + l₁ = k * |V(H₁)|` and `|E(H₂)| + l₂ = k * |V(H₂)|`, then
`|E(H₁ ∪ H₂)| + |E(H₁ ⊓ H₂)| + l₁ + l₂ = k * |V(H₁ ∪ H₂)| + k * |V(H₁ ⊓ H₂)|`. -/
theorem Compatible.ncard_edgeSet_union_add_inter_add_eq (h : H₁.Compatible H₂)
    (hV₁ : V(H₁).Finite) (hV₂ : V(H₂).Finite) (hE₁ : E(H₁).Finite) (hE₂ : E(H₂).Finite)
    {k l₁ l₂ : ℕ} (hc₁ : E(H₁).ncard + l₁ = k * V(H₁).ncard)
    (hc₂ : E(H₂).ncard + l₂ = k * V(H₂).ncard) :
    E(h.union).ncard + E(H₁ ⊓ H₂).ncard + l₁ + l₂ =
      k * V(h.union).ncard + k * V(H₁ ⊓ H₂).ncard := by
  have hE := h.ncard_edgeSet_union_add_inter hE₁ hE₂
  have hV := h.ncard_vertexSet_union_add_inter hV₁ hV₂
  calc
    E(h.union).ncard + E(H₁ ⊓ H₂).ncard + l₁ + l₂
        = (E(H₁).ncard + l₁) + (E(H₂).ncard + l₂) := by omega
    _ = k * V(H₁).ncard + k * V(H₂).ncard := by rw [hc₁, hc₂]
    _ = k * (V(H₁).ncard + V(H₂).ncard) := (Nat.mul_add k _ _).symm
    _ = k * (V(h.union).ncard + V(H₁ ⊓ H₂).ncard) := by rw [hV]
    _ = k * V(h.union).ncard + k * V(H₁ ⊓ H₂).ncard := Nat.mul_add k _ _

end InclusionExclusion

/-! ### Connectivity and Lattice Closure of `(k, l)`-Tight Multigraphs -/

section ConnectedAndLattice

variable {α : Type u} {β : Type v}

/-- Every multigraph with `|V(G)| = 1` is connected. -/
theorem connected_of_ncard_vertexSet_eq_one {G : Graph α β} (hV : V(G).ncard = 1) :
    G.Connected := by
  obtain ⟨v, hv⟩ := ncard_eq_one.mp hV
  exact connected_of_vertexSet_eq_singleton hv

private lemma closedSubgraph_complement_counts {G H : Graph α β} (hH : H ≤c G)
    (hVfin : V(G).Finite) (hEfin : E(G).Finite) :
    V(H).ncard + V(G.deleteVerts V(H)).ncard = V(G).ncard ∧
      E(H).ncard + E(G.deleteVerts V(H)).ncard = E(G).ncard := by
  have hV : V(H).ncard + V(G.deleteVerts V(H)).ncard = V(G).ncard := by
    rw [vertexSet_deleteVerts, add_comm]
    exact ncard_sdiff_add_ncard_of_subset hH.le.vertexSet_mono hVfin
  have hE_eq : E(G.deleteVerts V(H)) = E(G) \ E(H) := by
    ext e
    simp only [edgeSet_deleteVerts, mem_ofPred_eq, mem_sdiff]
    refine ⟨fun ⟨x, y, hxy, hxH, _⟩ ↦ ⟨hxy.edge_mem, fun heH ↦
      hxH ((hH.mem_tfae_of_isLink hxy).out 3 1 |>.mp heH)⟩, fun ⟨heG, heH⟩ ↦ ?_⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
    exact ⟨x, y, hxy, fun hxH ↦ heH ((hH.mem_tfae_of_isLink hxy).out 1 3 |>.mp hxH),
      fun hyH ↦ heH ((hH.mem_tfae_of_isLink hxy).out 2 3 |>.mp hyH)⟩
  have hE : E(H).ncard + E(G.deleteVerts V(H)).ncard = E(G).ncard := by
    rw [hE_eq, add_comm]
    exact ncard_sdiff_add_ncard_of_subset hH.le.edgeSet_mono hEfin
  exact ⟨hV, hE⟩

/-- **Lee--Streinu Connectivity**: for `0 < k` and `0 < l`, every `(k, l)`-tight multigraph with
at least one edge is connected. -/
theorem IsKLTight.connected_of_edgeSet_nonempty {G : Graph α β} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hG : G.IsKLTight k l) (hE : E(G).Nonempty) : G.Connected := by
  have hVfin := hG.isKLSparse.finite_vertexSet
  have hEfin := hG.isKLSparse.finite_edgeSet
  have hGne : V(G).Nonempty := by
    obtain ⟨e, he⟩ := hE
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact ⟨x, hxy.left_mem⟩
  rw [connected_iff_forall_closed hGne]
  intro H hHG hHne
  by_contra hne
  let K : Graph α β := G.deleteVerts V(H)
  have hKG : K ≤ G := deleteVerts_le
  have hKne : V(K).Nonempty := by
    rw [vertexSet_deleteVerts, sdiff_nonempty]
    intro hsub
    exact hne (hHG.isInducedSubgraph.ext_of_vertexSet (Subset.antisymm hHG.le.vertexSet_mono hsub))
  obtain ⟨hVsum, hEsum⟩ := closedSubgraph_complement_counts hHG hVfin hEfin
  change V(H).ncard + V(K).ncard = V(G).ncard at hVsum
  change E(H).ncard + E(K).ncard = E(G).ncard at hEsum
  have hHsp : H.IsKLSparse k l := hG.isKLSparse.mono_le hHG.le
  have hKsp : K.IsKLSparse k l := hG.isKLSparse.mono_le hKG
  have hHVpos : 1 ≤ V(H).ncard := (ncard_pos (hVfin.subset hHG.le.vertexSet_mono)).mpr hHne
  have hKVpos : 1 ≤ V(K).ncard := (ncard_pos (hVfin.subset hKG.vertexSet_mono)).mpr hKne
  have htight := hG.ncard_edgeSet_add_eq
  have hH_or : E(H).ncard + l ≤ k * V(H).ncard ∨ E(H).ncard = 0 := by
    rcases E(H).eq_empty_or_nonempty with h0 | hneE
    · exact Or.inr (by rw [h0, ncard_empty])
    · exact Or.inl (hHsp.ncard_edgeSet_add_le_of_nonempty hneE)
  have hK_or : E(K).ncard + l ≤ k * V(K).ncard ∨ E(K).ncard = 0 := by
    rcases E(K).eq_empty_or_nonempty with h0 | hneE
    · exact Or.inr (by rw [h0, ncard_empty])
    · exact Or.inl (hKsp.ncard_edgeSet_add_le_of_nonempty hneE)
  have hEpos : 1 ≤ E(G).ncard := (ncard_pos hEfin).mpr hE
  have hkHV : k ≤ k * V(H).ncard := by simpa only [mul_one] using Nat.mul_le_mul_left k hHVpos
  have hkKV : k ≤ k * V(K).ncard := by simpa only [mul_one] using Nat.mul_le_mul_left k hKVpos
  have hmul : k * V(G).ncard = k * V(H).ncard + k * V(K).ncard := by
    rw [← hVsum, Nat.mul_add]
  rcases hH_or with hHle | hH0 <;> rcases hK_or with hKle | hK0 <;> omega

/-- Every `(2, 1)`-tight multigraph is connected. -/
theorem IsKLTight.connected_two_one {G : Graph α β} (hG : G.IsKLTight 2 1) : G.Connected := by
  have htight := hG.ncard_edgeSet_add_eq
  have hEfin := hG.isKLSparse.finite_edgeSet
  have hEne : E(G).Nonempty := (ncard_pos hEfin).mp (by omega)
  exact hG.connected_of_edgeSet_nonempty (by omega) (by omega) hEne

/-- Every `(2, 2)`-tight multigraph is connected. -/
theorem IsKLTight.connected_two_two {G : Graph α β} (hG : G.IsKLTight 2 2) : G.Connected := by
  have htight := hG.ncard_edgeSet_add_eq
  rcases E(G).eq_empty_or_nonempty with h0 | hne
  · rw [h0, ncard_empty, zero_add] at htight
    exact connected_of_ncard_vertexSet_eq_one (by omega)
  · exact hG.connected_of_edgeSet_nonempty (by omega) (by omega) hne

/-- Every `(2, 3)`-tight multigraph is connected. -/
theorem IsKLTight.connected_two_three {G : Graph α β} (hG : G.IsKLTight 2 3) : G.Connected := by
  have htight := hG.ncard_edgeSet_add_eq
  have hEfin := hG.isKLSparse.finite_edgeSet
  have hEne : E(G).Nonempty := (ncard_pos hEfin).mp (by omega)
  exact hG.connected_of_edgeSet_nonempty (by omega) (by omega) hEne

/-- **Lee--Streinu Lattice Closure**: for `l ≤ k`, if `H₁, H₂ ≤ G` are `(k, l)`-tight subgraphs of
a `(k, l)`-sparse multigraph `G` with `(V(H₁) ∩ V(H₂)).Nonempty`, then both their union and their
intersection `H₁ ⊓ H₂` are `(k, l)`-tight. -/
theorem IsKLTight.union_and_inf_isKLTight {G H₁ H₂ : Graph α β} {k l : ℕ} (hlk : l ≤ k)
    (hG : G.IsKLSparse k l) (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G)
    (ht₁ : H₁.IsKLTight k l) (ht₂ : H₂.IsKLTight k l)
    (hinter : (V(H₁) ∩ V(H₂)).Nonempty) :
    (Compatible.of_le_le h₁ h₂).union.IsKLTight k l ∧ (H₁ ⊓ H₂).IsKLTight k l := by
  have hcompat : H₁.Compatible H₂ := Compatible.of_le_le h₁ h₂
  have hu_le : hcompat.union ≤ G := IsSubgraph.union_le h₁ h₂
  have hi_le : H₁ ⊓ H₂ ≤ G := inf_le_left.trans h₁
  have hu_sp : hcompat.union.IsKLSparse k l := hG.mono_le hu_le
  have hi_sp : (H₁ ⊓ H₂).IsKLSparse k l := hG.mono_le hi_le
  have hV₁ := ht₁.isKLSparse.finite_vertexSet
  have hV₂ := ht₂.isKLSparse.finite_vertexSet
  have hE₁ := ht₁.isKLSparse.finite_edgeSet
  have hE₂ := ht₂.isKLSparse.finite_edgeSet
  have hcnt := hcompat.ncard_edgeSet_union_add_inter_add_eq hV₁ hV₂ hE₁ hE₂
    ht₁.ncard_edgeSet_add_eq ht₂.ncard_edgeSet_add_eq
  have hi_pos : 1 ≤ V(H₁ ⊓ H₂).ncard := by
    rw [vertexSet_inf]
    exact (ncard_pos (hV₁.inter_of_left _)).mpr hinter
  have hu_pos : 1 ≤ V(hcompat.union).ncard := by
    rw [hcompat.vertexSet_union]
    exact (ncard_pos (hV₁.union hV₂)).mpr (hinter.mono (inter_subset_left.trans subset_union_left))
  have hu_bound : E(hcompat.union).ncard + l ≤ k * V(hcompat.union).ncard :=
    hu_sp.ncard_edgeSet_add_le_of_one_le hlk hu_pos
  have hi_bound : E(H₁ ⊓ H₂).ncard + l ≤ k * V(H₁ ⊓ H₂).ncard :=
    hi_sp.ncard_edgeSet_add_le_of_one_le hlk hi_pos
  exact ⟨isKLTight_iff.mpr ⟨hu_sp, by omega⟩, isKLTight_iff.mpr ⟨hi_sp, by omega⟩⟩

/-- **Lee--Streinu Lattice Closure (`l ≤ 2 * k`)**: for `l ≤ 2 * k`, if `H₁, H₂ ≤ G` are
`(k, l)`-tight subgraphs of a `(k, l)`-sparse multigraph `G` with `2 ≤ |V(H₁) ∩ V(H₂)|`, then both
their union and their intersection `H₁ ⊓ H₂` are `(k, l)`-tight. -/
theorem IsKLTight.union_and_inf_isKLTight_of_two_le {G H₁ H₂ : Graph α β} {k l : ℕ}
    (hl2k : l ≤ 2 * k) (hG : G.IsKLSparse k l) (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G)
    (ht₁ : H₁.IsKLTight k l) (ht₂ : H₂.IsKLTight k l)
    (hinter : 2 ≤ (V(H₁) ∩ V(H₂)).ncard) :
    (Compatible.of_le_le h₁ h₂).union.IsKLTight k l ∧ (H₁ ⊓ H₂).IsKLTight k l := by
  have hcompat : H₁.Compatible H₂ := Compatible.of_le_le h₁ h₂
  have hu_le : hcompat.union ≤ G := IsSubgraph.union_le h₁ h₂
  have hi_le : H₁ ⊓ H₂ ≤ G := inf_le_left.trans h₁
  have hu_sp : hcompat.union.IsKLSparse k l := hG.mono_le hu_le
  have hi_sp : (H₁ ⊓ H₂).IsKLSparse k l := hG.mono_le hi_le
  have hV₁ := ht₁.isKLSparse.finite_vertexSet
  have hV₂ := ht₂.isKLSparse.finite_vertexSet
  have hE₁ := ht₁.isKLSparse.finite_edgeSet
  have hE₂ := ht₂.isKLSparse.finite_edgeSet
  have hcnt := hcompat.ncard_edgeSet_union_add_inter_add_eq hV₁ hV₂ hE₁ hE₂
    ht₁.ncard_edgeSet_add_eq ht₂.ncard_edgeSet_add_eq
  have hi_ge : 2 ≤ V(H₁ ⊓ H₂).ncard := by
    rwa [vertexSet_inf]
  have hu_ge : 2 ≤ V(hcompat.union).ncard := by
    rw [hcompat.vertexSet_union]
    exact hinter.trans (ncard_le_ncard (inter_subset_left.trans subset_union_left) (hV₁.union hV₂))
  have hu_bound : E(hcompat.union).ncard + l ≤ k * V(hcompat.union).ncard :=
    hu_sp.ncard_edgeSet_add_le_of_two_le hl2k hu_ge
  have hi_bound : E(H₁ ⊓ H₂).ncard + l ≤ k * V(H₁ ⊓ H₂).ncard :=
    hi_sp.ncard_edgeSet_add_le_of_two_le hl2k hi_ge
  exact ⟨isKLTight_iff.mpr ⟨hu_sp, by omega⟩, isKLTight_iff.mpr ⟨hi_sp, by omega⟩⟩

end ConnectedAndLattice

/-! ### Graph Isomorphism Transfer for `(k, l)`-Sparsity and `(k, l)`-Tightness -/

section GraphIsoSparsity

variable {α₁ : Type u} {β₁ : Type v} {α₂ : Type u'} {β₂ : Type v'}
  {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}

private lemma Iso.finite_vertexSet_iff (Φ : G₁.Iso G₂) : V(G₁).Finite ↔ V(G₂).Finite :=
  ⟨fun h ↦ by have _ := h.to_subtype; have _ := Finite.of_equiv _ Φ.vertexEquiv; exact toFinite _,
    fun h ↦ by
      have _ := h.to_subtype; have _ := Finite.of_equiv _ Φ.vertexEquiv.symm; exact toFinite _⟩

private lemma Iso.finite_edgeSet_iff (Φ : G₁.Iso G₂) : E(G₁).Finite ↔ E(G₂).Finite :=
  ⟨fun h ↦ by have _ := h.to_subtype; have _ := Finite.of_equiv _ Φ.edgeEquiv; exact toFinite _,
    fun h ↦ by
      have _ := h.to_subtype; have _ := Finite.of_equiv _ Φ.edgeEquiv.symm; exact toFinite _⟩

private lemma Iso.ncard_vertexSet_eq (Φ : G₁.Iso G₂) : V(G₁).ncard = V(G₂).ncard := by
  by_cases hfin : V(G₁).Finite
  · have _ := hfin.fintype; have _ := (Φ.finite_vertexSet_iff.mp hfin).fintype
    rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr Φ.vertexEquiv
  · rw [Set.Infinite.ncard hfin, Set.Infinite.ncard (fun h ↦ hfin (Φ.finite_vertexSet_iff.mpr h))]

private lemma Iso.ncard_edgeSet_eq (Φ : G₁.Iso G₂) : E(G₁).ncard = E(G₂).ncard := by
  by_cases hfin : E(G₁).Finite
  · have _ := hfin.fintype; have _ := (Φ.finite_edgeSet_iff.mp hfin).fintype
    rw [← Set.fintypeCard_eq_ncard, ← Set.fintypeCard_eq_ncard]
    exact Fintype.card_congr Φ.edgeEquiv
  · rw [Set.Infinite.ncard hfin, Set.Infinite.ncard (fun h ↦ hfin (Φ.finite_edgeSet_iff.mpr h))]

private def Iso.mapSubgraph (Φ : G₁.Iso G₂) (H₁ : Graph α₁ β₁) : Graph α₂ β₂ :=
  (G₂.induce (Φ.mapVertexSet V(H₁))).restrict (Φ.mapEdgeSet E(H₁))

private lemma Iso.mapSubgraph_le (Φ : G₁.Iso G₂) (H₁ : Graph α₁ β₁) : Φ.mapSubgraph H₁ ≤ G₂ :=
  restrict_le.trans (induce_le (Φ.mapVertexSet_subset_vertexSet _))

private lemma Iso.vertexSet_mapSubgraph (Φ : G₁.Iso G₂) (H₁ : Graph α₁ β₁) :
    V(Φ.mapSubgraph H₁) = Φ.mapVertexSet V(H₁) := rfl

private lemma Iso.edgeSet_mapSubgraph (Φ : G₁.Iso G₂) {H₁ : Graph α₁ β₁} (hH₁ : H₁ ≤ G₁) :
    E(Φ.mapSubgraph H₁) = Φ.mapEdgeSet E(H₁) := by
  refine Subset.antisymm (by simp [Iso.mapSubgraph]) fun e₂ he₂ ↦ ?_
  have he₂G : e₂ ∈ E(G₂) := Φ.mapEdgeSet_subset_edgeSet _ he₂
  let e₁ := Φ.edgeEquiv.symm ⟨e₂, he₂G⟩
  obtain ⟨x, y, hxy⟩ := H₁.exists_isLink_of_mem_edgeSet
    ((Φ.mem_mapEdgeSet_iff E(H₁) ⟨e₂, he₂G⟩).mp he₂)
  have hxyG : G₁.IsLink e₁.1 x y := hxy.mono hH₁
  have he₂_eq : (Φ.edgeEquiv ⟨e₁.1, hxyG.edge_mem⟩).1 = e₂ :=
    congrArg Subtype.val (Equiv.apply_symm_apply Φ.edgeEquiv ⟨e₂, he₂G⟩)
  refine ⟨⟨(Φ.vertexEquiv ⟨x, hxyG.left_mem⟩).1, (Φ.vertexEquiv ⟨y, hxyG.right_mem⟩).1,
    by simpa [he₂_eq] using Φ.map_isLink hxyG,
    by rw [Φ.mem_mapVertexSet_iff]; simp [hxy.left_mem],
    by rw [Φ.mem_mapVertexSet_iff]; simp [hxy.right_mem]⟩, he₂⟩

private def Iso.restrictSubgraphIso (Φ : G₁.Iso G₂) {H₁ : Graph α₁ β₁} (hH₁ : H₁ ≤ G₁) :
    H₁.Iso (Φ.mapSubgraph H₁) where
  vertexEquiv :=
    { toFun := fun v ↦ ⟨(Φ.vertexEquiv ⟨v.1, hH₁.vertexSet_mono v.2⟩).1, by
        rw [Φ.vertexSet_mapSubgraph, Φ.mem_mapVertexSet_iff]; simp [v.2]⟩
      invFun := fun w ↦ ⟨(Φ.vertexEquiv.symm ⟨w.1, (Φ.mapSubgraph_le H₁).vertexSet_mono w.2⟩).1,
        (Φ.mem_mapVertexSet_iff V(H₁) ⟨w.1, (Φ.mapSubgraph_le H₁).vertexSet_mono w.2⟩).mp w.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨(Φ.edgeEquiv ⟨e.1, hH₁.edgeSet_mono e.2⟩).1, by
        rw [Φ.edgeSet_mapSubgraph hH₁, Φ.mem_mapEdgeSet_iff]; simp [e.2]⟩
      invFun := fun e' ↦ ⟨(Φ.edgeEquiv.symm ⟨e'.1, (Φ.mapSubgraph_le H₁).edgeSet_mono e'.2⟩).1,
        (Φ.mem_mapEdgeSet_iff E(H₁) ⟨e'.1, (Φ.mapSubgraph_le H₁).edgeSet_mono e'.2⟩).mp
          ((Φ.edgeSet_mapSubgraph hH₁) ▸ e'.2)⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  map_isLink_iff e x y := by
    let e' : E(G₂) := Φ.edgeEquiv ⟨e.1, hH₁.edgeSet_mono e.2⟩
    have he₂ : e'.1 ∈ E(Φ.mapSubgraph H₁) := by
      rw [Φ.edgeSet_mapSubgraph hH₁, Φ.mem_mapEdgeSet_iff]; simp [e', e.2]
    exact ((Φ.mapSubgraph_le H₁).isLink_iff he₂).trans
      ((Φ.map_isLink_iff ⟨e.1, hH₁.edgeSet_mono e.2⟩ ⟨x.1, hH₁.vertexSet_mono x.2⟩
        ⟨y.1, hH₁.vertexSet_mono y.2⟩).trans (hH₁.isLink_iff e.2).symm)

private lemma Iso.isKLSparse_imp (Φ : G₁.Iso G₂) {k l : ℕ} (h₁ : G₁.IsKLSparse k l) :
    G₂.IsKLSparse k l := by
  rw [isKLSparse_iff_forall_subgraph (Φ.finite_vertexSet_iff.mp h₁.finite_vertexSet)
    (Φ.finite_edgeSet_iff.mp h₁.finite_edgeSet)]
  intro H₂ hH₂ ⟨e, he⟩
  let Ψ := Φ.symm.restrictSubgraphIso hH₂
  rw [Ψ.ncard_edgeSet_eq, Ψ.ncard_vertexSet_eq]
  exact (h₁.mono_le (Φ.symm.mapSubgraph_le H₂)).ncard_edgeSet_add_le_of_nonempty
    ⟨(Ψ.edgeEquiv ⟨e, he⟩).1, (Ψ.edgeEquiv ⟨e, he⟩).2⟩

/-- Graph isomorphisms preserve `(k, l)`-sparsity. -/
theorem Iso.isKLSparse_iff (Φ : G₁.Iso G₂) {k l : ℕ} :
    G₁.IsKLSparse k l ↔ G₂.IsKLSparse k l := ⟨Φ.isKLSparse_imp, Φ.symm.isKLSparse_imp⟩

/-- Graph isomorphisms preserve `(k, l)`-tightness. -/
theorem Iso.isKLTight_iff (Φ : G₁.Iso G₂) {k l : ℕ} :
    G₁.IsKLTight k l ↔ G₂.IsKLTight k l := by
  rw [Graph.isKLTight_iff, Graph.isKLTight_iff, Φ.isKLSparse_iff, Φ.ncard_edgeSet_eq,
    Φ.ncard_vertexSet_eq]

end GraphIsoSparsity

/-! ### Near-Tight `(2, 3)`-Sparse Connectivity and Unions of `(2, 3)`-Sparse Multigraphs -/

section SparseTwoThree

variable {α : Type u} {β : Type v}

/-- Every `(2, 3)`-sparse multigraph `H` satisfying `|E(H)| + 4 = 2 * |V(H)|` is either connected
or consists of `2` vertices and no edges. -/
theorem connected_or_two_isolated_of_isKLSparse_two_three {H : Graph α β}
    (hsp : H.IsKLSparse 2 3) (hcnt : E(H).ncard + 4 = 2 * V(H).ncard) :
    H.Connected ∨ (V(H).ncard = 2 ∧ E(H) = ∅) := by
  by_cases hconn : H.Connected
  · exact Or.inl hconn
  · right
    have hVfin := hsp.finite_vertexSet
    have hEfin := hsp.finite_edgeSet
    have hEempty : E(H) = ∅ := by
      by_contra hEne'
      obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hEne'
      obtain ⟨x, _, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
      let C := H.connectedComponentOf x hxy.left_mem
      have hCclosed : C.1 ≤c H := C.property.isClosedSubgraph
      have hCneH : C.1 ≠ H := fun hEq ↦ hconn (hEq ▸ C.property.connected)
      have heC : e ∈ E(C.1) :=
        hCclosed.closed hxy.inc_left (mem_vertexSet_connectedComponentOf_self hxy.left_mem)
      let K : Graph α β := H.deleteVerts V(C.1)
      have hKne : V(K).Nonempty := by
        rw [vertexSet_deleteVerts, sdiff_nonempty]
        intro hsub
        exact hCneH (hCclosed.isInducedSubgraph.ext_of_vertexSet
          (Subset.antisymm hCclosed.le.vertexSet_mono hsub))
      obtain ⟨hVsum, hEsum⟩ := closedSubgraph_complement_counts hCclosed hVfin hEfin
      change V(C.1).ncard + V(K).ncard = V(H).ncard at hVsum
      change E(C.1).ncard + E(K).ncard = E(H).ncard at hEsum
      have hC_bound : E(C.1).ncard + 3 ≤ 2 * V(C.1).ncard :=
        (hsp.mono_le hCclosed.le).ncard_edgeSet_add_le_of_nonempty ⟨e, heC⟩
      have hKVpos : 1 ≤ V(K).ncard :=
        (ncard_pos (hVfin.subset deleteVerts_le.vertexSet_mono)).mpr hKne
      have hK_bound : E(K).ncard + 2 ≤ 2 * V(K).ncard := by
        rcases E(K).eq_empty_or_nonempty with h0 | hKEne
        · rw [h0, ncard_empty, zero_add]; omega
        · have hKle : K ≤ H := deleteVerts_le
          have := (hsp.mono_le hKle).ncard_edgeSet_add_le_of_nonempty hKEne
          omega
      omega
    rw [hEempty, ncard_empty, zero_add] at hcnt
    exact ⟨by omega, hEempty⟩

private lemma isKLSparse_union_of_two_three_aux {H₁ H₂ : Graph α β} (h : H₁.Compatible H₂)
    (h₁ : H₁.IsKLSparse 2 3) (h₂ : H₂.IsKLSparse 2 3) {l : ℕ} (hl : l ≤ 3)
    (hbound : ∀ G ≤ h.union, E(G ⊓ H₁).Nonempty → E(G ⊓ H₂).Nonempty →
      E(G).ncard + l ≤ 2 * V(G).ncard) : h.union.IsKLSparse 2 l := by
  have hVfin : V(h.union).Finite := by
    rw [h.vertexSet_union]
    exact h₁.finite_vertexSet.union h₂.finite_vertexSet
  have hEfin : E(h.union).Finite := by
    rw [h.edgeSet_union]
    exact h₁.finite_edgeSet.union h₂.finite_edgeSet
  rw [isKLSparse_iff_forall_subgraph hVfin hEfin]
  intro G hGu hGEne
  have hG1 : G ⊓ H₁ ≤ H₁ := inf_le_right
  have hG2 : G ⊓ H₂ ≤ H₂ := inf_le_right
  have hcompat1 : G.Compatible H₁ := Compatible.of_le_le hGu h.left_le_union
  have hcompat2 : G.Compatible H₂ := Compatible.of_le_le hGu h.right_le_union
  have hE_union : E(G) = E(G ⊓ H₁) ∪ E(G ⊓ H₂) := by
    rw [hcompat1.edgeSet_inf, hcompat2.edgeSet_inf, ← inter_union_distrib_left,
      ← h.edgeSet_union, inter_eq_left.mpr hGu.edgeSet_mono]
  rcases E(G ⊓ H₁).eq_empty_or_nonempty with hE1 | hE1ne
  · have hEG2 : E(G) = E(G ⊓ H₂) := by rw [hE_union, hE1, empty_union]
    have hV2 : V(G ⊓ H₂).ncard ≤ V(G).ncard :=
      ncard_le_ncard inter_subset_left (hVfin.subset hGu.vertexSet_mono)
    have h2le := (h₂.mono_le hG2).ncard_edgeSet_add_le_of_nonempty (hEG2 ▸ hGEne)
    rw [hEG2]
    omega
  · rcases E(G ⊓ H₂).eq_empty_or_nonempty with hE2 | hE2ne
    · have hEG1 : E(G) = E(G ⊓ H₁) := by rw [hE_union, hE2, union_empty]
      have hV1 : V(G ⊓ H₁).ncard ≤ V(G).ncard :=
        ncard_le_ncard inter_subset_left (hVfin.subset hGu.vertexSet_mono)
      have h1le := (h₁.mono_le hG1).ncard_edgeSet_add_le_of_nonempty (hEG1 ▸ hGEne)
      rw [hEG1]
      omega
    · exact hbound G hGu hE1ne hE2ne

private lemma isKLSparse_union_of_two_three_bound {H₁ H₂ : Graph α β} (h : H₁.Compatible H₂)
    (h₁ : H₁.IsKLSparse 2 3) (h₂ : H₂.IsKLSparse 2 3) {G : Graph α β} (hGu : G ≤ h.union)
    (hE1ne : E(G ⊓ H₁).Nonempty) (hE2ne : E(G ⊓ H₂).Nonempty)
    {m : ℕ} (hVinter : (V(H₁) ∩ V(H₂)).ncard ≤ m) :
    E(G).ncard + 6 ≤ 2 * V(G).ncard + 2 * m := by
  have h1le := (h₁.mono_le (inf_le_right : G ⊓ H₁ ≤ H₁)).ncard_edgeSet_add_le_of_nonempty hE1ne
  have h2le := (h₂.mono_le (inf_le_right : G ⊓ H₂ ≤ H₂)).ncard_edgeSet_add_le_of_nonempty hE2ne
  have hcompat1 : G.Compatible H₁ := Compatible.of_le_le hGu h.left_le_union
  have hcompat2 : G.Compatible H₂ := Compatible.of_le_le hGu h.right_le_union
  have hcompat12 : (G ⊓ H₁).Compatible (G ⊓ H₂) := Compatible.of_le_le inf_le_left inf_le_left
  have hVfin1 : V(G ⊓ H₁).Finite := h₁.finite_vertexSet.subset inter_subset_right
  have hVfin2 : V(G ⊓ H₂).Finite := h₂.finite_vertexSet.subset inter_subset_right
  have hEfin1 : E(G ⊓ H₁).Finite :=
    h₁.finite_edgeSet.subset (inf_le_right : G ⊓ H₁ ≤ H₁).edgeSet_mono
  have hEfin2 : E(G ⊓ H₂).Finite :=
    h₂.finite_edgeSet.subset (inf_le_right : G ⊓ H₂ ≤ H₂).edgeSet_mono
  have hEG_eq : E(G) = E(hcompat12.union) := by
    rw [hcompat12.edgeSet_union, hcompat1.edgeSet_inf, hcompat2.edgeSet_inf,
      ← inter_union_distrib_left, ← h.edgeSet_union, inter_eq_left.mpr hGu.edgeSet_mono]
  have hVfin_G : V(G).Finite :=
    (h.vertexSet_union ▸ h₁.finite_vertexSet.union h₂.finite_vertexSet).subset hGu.vertexSet_mono
  have hVunion_le : V(hcompat12.union).ncard ≤ V(G).ncard := by
    rw [hcompat12.vertexSet_union]
    exact ncard_le_ncard (union_subset inter_subset_left inter_subset_left) hVfin_G
  have hVinter_le : V((G ⊓ H₁) ⊓ (G ⊓ H₂)).ncard ≤ m := by
    have hsub : V((G ⊓ H₁) ⊓ (G ⊓ H₂)) ⊆ V(H₁) ∩ V(H₂) := by
      rw [vertexSet_inf, vertexSet_inf, vertexSet_inf]
      exact fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
    exact (ncard_le_ncard hsub (h₁.finite_vertexSet.inter_of_left _)).trans hVinter
  have hEsum := hcompat12.ncard_edgeSet_union_add_inter hEfin1 hEfin2
  have hVsum := hcompat12.ncard_vertexSet_union_add_inter hVfin1 hVfin2
  rw [hEG_eq]
  omega

/-- The union of two compatible `(2, 3)`-sparse multigraphs sharing at most one vertex is
`(2, 3)`-sparse. -/
theorem isKLSparse_two_three_union_of_ncard_inter_le_one {H₁ H₂ : Graph α β}
    (h : H₁.Compatible H₂) (h₁ : H₁.IsKLSparse 2 3) (h₂ : H₂.IsKLSparse 2 3)
    (hinter : (V(H₁) ∩ V(H₂)).ncard ≤ 1) : h.union.IsKLSparse 2 3 := by
  refine isKLSparse_union_of_two_three_aux h h₁ h₂ le_rfl fun G hGu hE1ne hE2ne ↦ ?_
  have hbd := isKLSparse_union_of_two_three_bound h h₁ h₂ hGu hE1ne hE2ne hinter
  omega

/-- The union of two compatible `(2, 3)`-sparse multigraphs sharing exactly one vertex is
`(2, 3)`-sparse. -/
theorem isKLSparse_two_three_union_of_ncard_inter_eq_one {H₁ H₂ : Graph α β}
    (h : H₁.Compatible H₂) (h₁ : H₁.IsKLSparse 2 3) (h₂ : H₂.IsKLSparse 2 3)
    (hinter : (V(H₁) ∩ V(H₂)).ncard = 1) : h.union.IsKLSparse 2 3 :=
  isKLSparse_two_three_union_of_ncard_inter_le_one h h₁ h₂ hinter.le

/-- The union of two compatible `(2, 3)`-sparse multigraphs sharing at most `2` vertices is
`(2, 2)`-sparse. -/
theorem isKLSparse_two_two_union_of_ncard_inter_le_two {H₁ H₂ : Graph α β}
    (h : H₁.Compatible H₂) (h₁ : H₁.IsKLSparse 2 3) (h₂ : H₂.IsKLSparse 2 3)
    (hinter : (V(H₁) ∩ V(H₂)).ncard ≤ 2) : h.union.IsKLSparse 2 2 := by
  refine isKLSparse_union_of_two_three_aux h h₁ h₂ (by omega) fun G hGu hE1ne hE2ne ↦ ?_
  have hbd := isKLSparse_union_of_two_three_bound h h₁ h₂ hGu hE1ne hE2ne hinter
  omega

/-- The union of two compatible `(2, 3)`-sparse multigraphs sharing `2` vertices and no edges is
`(2, 2)`-sparse. -/
theorem isKLSparse_two_two_union_of_ncard_inter_eq_two {H₁ H₂ : Graph α β}
    (h : H₁.Compatible H₂) (h₁ : H₁.IsKLSparse 2 3) (h₂ : H₂.IsKLSparse 2 3)
    (hinterV : (V(H₁) ∩ V(H₂)).ncard = 2) (_hinterE : E(H₁ ⊓ H₂) = ∅) :
    h.union.IsKLSparse 2 2 :=
  isKLSparse_two_two_union_of_ncard_inter_le_two h h₁ h₂ hinterV.le

end SparseTwoThree

/-! ### Single-Vertex Deletion Counts and `(2, 1)`-Tight Degree Bounds -/

section TightTwoOne

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- Deleting a single actual vertex `v ∈ V(G)` reduces the finite vertex count by `1`. -/
theorem ncard_vertexSet_deleteVerts_singleton {v : α} (hv : v ∈ V(G)) (hVfin : V(G).Finite) :
    V(G.deleteVerts {v}).ncard + 1 = V(G).ncard := by
  rw [vertexSet_deleteVerts]
  exact ncard_sdiff_singleton_add_one hv hVfin

/-- Deleting a single vertex `v` removes precisely the `G.incidenceCount v` edges incident to `v`.
-/
theorem ncard_edgeSet_deleteVerts_singleton_add_incidenceCount (G : Graph α β) (v : α)
    (hEfin : E(G).Finite) :
    E(G.deleteVerts {v}).ncard + G.incidenceCount v = E(G).ncard := by
  have hE_eq : E(G.deleteVerts {v}) = E(G) \ G.incidenceSet v := by
    ext e
    simp only [edgeSet_deleteVerts, mem_ofPred_eq, mem_singleton_iff, mem_sdiff, mem_incidenceSet]
    refine ⟨fun ⟨x, y, hxy, hxv, hyv⟩ ↦ ⟨hxy.edge_mem, fun hev ↦ ?_⟩, fun ⟨heG, hev⟩ ↦ ?_⟩
    · exact (hev.eq_or_eq_of_isLink hxy).elim (fun h ↦ hxv h.symm) (fun h ↦ hyv h.symm)
    · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet heG
      exact ⟨x, y, hxy, fun hxv ↦ hev (hxv ▸ hxy.inc_left), fun hyv ↦ hev (hyv ▸ hxy.inc_right)⟩
  rw [hE_eq, G.incidenceCount_def]
  exact ncard_sdiff_add_ncard_of_subset (G.incidenceSet_subset_edgeSet v) hEfin

/-- Every `(2, 1)`-tight multigraph has at least `1` vertex. -/
theorem IsKLTight.one_le_ncard_vertexSet_of_two_one (hG : G.IsKLTight 2 1) : 1 ≤ V(G).ncard := by
  have := hG.ncard_edgeSet_add_eq
  omega

/-- Every actual vertex of a `(2, 1)`-tight multigraph on at least `2` vertices has degree at
least `2`. -/
theorem IsKLTight.two_le_degree_of_two_one (hG : G.IsKLTight 2 1) (hV : 2 ≤ V(G).ncard)
    {v : α} (hv : v ∈ V(G)) : 2 ≤ G.degree v := by
  have hVfin := hG.isKLSparse.finite_vertexSet
  have hEfin := hG.isKLSparse.finite_edgeSet
  have hVdel := ncard_vertexSet_deleteVerts_singleton hv hVfin
  have hEdel := G.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v hEfin
  have hdel_sp : (G.deleteVerts {v}).IsKLSparse 2 1 := hG.isKLSparse.mono_le deleteVerts_le
  have hdel_le : E(G.deleteVerts {v}).ncard + 1 ≤ 2 * V(G.deleteVerts {v}).ncard :=
    hdel_sp.ncard_edgeSet_add_le_of_one_le (by omega) (by omega)
  have hdeg := G.degree_eq_incidenceCount_add_ncard_loopSet
    (hEfin.subset (G.incidenceSet_subset_edgeSet v))
  have htight := hG.ncard_edgeSet_add_eq
  omega

/-- Every `(2, 1)`-tight multigraph on at least `2` vertices has a vertex of degree `2` or `3`. -/
theorem IsKLTight.exists_degree_two_or_three_of_two_one (hG : G.IsKLTight 2 1)
    (hV : 2 ≤ V(G).ncard) : ∃ v ∈ V(G), G.degree v = 2 ∨ G.degree v = 3 := by
  by_contra hall
  push Not at hall
  have hfour : ∀ v ∈ V(G), 4 ≤ G.degree v := fun v hv ↦ by
    have h2 := hG.two_le_degree_of_two_one hV hv
    have hne := hall v hv
    omega
  have : Finite V(G) := hG.isKLSparse.finite_vertexSet.to_subtype
  have : Finite E(G) := hG.isKLSparse.finite_edgeSet.to_subtype
  let VF : Finset α := (toFinite V(G)).toFinset
  have hge : ∑ _ ∈ VF, 4 ≤ ∑ v ∈ VF, G.degree v :=
    Finset.sum_le_sum fun v hv ↦ hfour v ((toFinite V(G)).mem_toFinset.mp hv)
  rw [Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card V(G) (toFinite V(G)),
    G.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet] at hge
  have htight := hG.ncard_edgeSet_add_eq
  omega

/-- In a `(2, 1)`-tight multigraph on at least `2` vertices, no vertex of degree `2` is incident
with a loop. -/
theorem IsKLTight.not_isLoopAt_of_degree_two_of_two_one (hG : G.IsKLTight 2 1)
    (hV : 2 ≤ V(G).ncard) {v : α} (hv : v ∈ V(G)) (hd : G.degree v = 2) {e : β} :
    ¬ G.IsLoopAt e v := by
  intro hl
  have hVfin := hG.isKLSparse.finite_vertexSet
  have hEfin := hG.isKLSparse.finite_edgeSet
  have hinc_fin : (G.incidenceSet v).Finite := hEfin.subset (G.incidenceSet_subset_edgeSet v)
  have hloop_fin : (G.loopSet v).Finite := hinc_fin.subset (G.loopSet_subset_incidenceSet v)
  have hloop_pos : 1 ≤ (G.loopSet v).ncard := (ncard_pos hloop_fin).mpr ⟨e, hl⟩
  have hdeg := G.degree_eq_incidenceCount_add_ncard_loopSet hinc_fin
  have hVdel := ncard_vertexSet_deleteVerts_singleton hv hVfin
  have hEdel := G.ncard_edgeSet_deleteVerts_singleton_add_incidenceCount v hEfin
  have hdel_le : E(G.deleteVerts {v}).ncard + 1 ≤ 2 * V(G.deleteVerts {v}).ncard :=
    (hG.isKLSparse.mono_le deleteVerts_le).ncard_edgeSet_add_le_of_one_le (by omega) (by omega)
  have htight := hG.ncard_edgeSet_add_eq
  omega

/-- Every `(2, 1)`-tight multigraph on `1` vertex is a single-loop bouquet. -/
theorem IsKLTight.bouquet_of_ncard_eq_one_of_two_one (hG : G.IsKLTight 2 1) (hV : V(G).ncard = 1) :
    ∃ v e, V(G) = {v} ∧ E(G) = {e} ∧ G.IsLoopAt e v := by
  obtain ⟨v, hv⟩ := ncard_eq_one.mp hV
  have htight := hG.ncard_edgeSet_add_eq
  rw [hV] at htight
  obtain ⟨e, he⟩ := ncard_eq_one.mp (by omega : E(G).ncard = 1)
  have hbouq : G = Graph.bouquet v E(G) := eq_bouquet_iff.mpr hv
  refine ⟨v, e, hv, he, ?_⟩
  rw [hbouq, bouquet_isLoopAt, he]
  exact ⟨mem_singleton e, rfl⟩

end TightTwoOne

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `(2, 1)`-tight witness on `Fin 1`: the single-loop bouquet `Graph.bouquet 0 {0}` is
`(2, 1)`-tight. -/
theorem isKLTight_two_one_bouquet_singleton :
    (Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).IsKLTight 2 1 := by
  have hV : V(Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).ncard = 1 := by simp
  have hE : E(Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).ncard = 1 := by simp
  rw [isKLTight_iff, isKLSparse_iff, isKLSparseSet_iff]
  refine ⟨⟨toFinite _, Subset.rfl, toFinite _, fun F' hF' hne ↦ ?_⟩, by omega⟩
  have hF'_le : F'.ncard ≤ 1 := (ncard_le_ncard hF' (toFinite _)).trans_eq hE
  obtain ⟨e, heF'⟩ := hne
  have he : e = 0 := mem_singleton_iff.mp (by simpa using hF' heF')
  have h0_mem : (0 : Fin 1) ∈ (Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).edgeVertexSpan F' :=
    mem_edgeVertexSpan_iff.mpr ⟨by simp, e, heF', by simp [he]⟩
  have hspan_pos :
      1 ≤ ((Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).edgeVertexSpan F').ncard :=
    (ncard_pos (toFinite _)).mpr ⟨0, h0_mem⟩
  omega

/-- Concrete connectivity witness: the single-loop bouquet `Graph.bouquet 0 {0}` is connected. -/
theorem connected_bouquet_singleton :
    (Graph.bouquet (0 : Fin 1) ({0} : Set (Fin 1))).Connected :=
  isKLTight_two_one_bouquet_singleton.connected_two_one

/-- Concrete `(2, 1)`-tight witness on `Fin 2`: the `2`-vertex, `3`-parallel-edge banana
`Graph.banana 0 1 Set.univ` on `Fin 2` and `Fin 3` is `(2, 1)`-tight. -/
theorem isKLTight_two_one_banana_three :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).IsKLTight 2 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hV : V(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).ncard = 2 := by
    change ({(0 : Fin 2), 1} : Set (Fin 2)).ncard = 2
    exact ncard_pair h01
  have hE : E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).ncard = 3 := by simp
  rw [isKLTight_iff, isKLSparse_iff, isKLSparseSet_iff]
  refine ⟨⟨toFinite _, Subset.rfl, toFinite _, fun F' hF' hne ↦ ?_⟩, by omega⟩
  have hF'_le : F'.ncard ≤ 3 := (ncard_le_ncard hF' (toFinite _)).trans_eq hE
  obtain ⟨e, heF'⟩ := hne
  have hpair_sub : ({(0 : Fin 2), 1} : Set (Fin 2)) ⊆
      (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).edgeVertexSpan F' := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx'
    · exact mem_edgeVertexSpan_iff.mpr ⟨by simp, e, heF', by simp⟩
    · rw [mem_singleton_iff] at hx'
      subst hx'
      exact mem_edgeVertexSpan_iff.mpr ⟨by simp, e, heF', by simp⟩
  have hspan_ge :
      2 ≤ ((Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))).edgeVertexSpan F').ncard := by
    simpa only [ncard_pair h01] using ncard_le_ncard hpair_sub (toFinite _)
  omega

/-- Concrete sharpness witness on `Fin 2`: the `2`-vertex, `4`-parallel-edge banana
`Graph.banana 0 1 Set.univ` on `Fin 2` and `Fin 4` is not `(2, 1)`-sparse. -/
theorem not_isKLSparse_two_one_banana_four :
    ¬ (Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).IsKLSparse 2 1 := by
  intro hsp
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hV : V(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).ncard = 2 := by
    change ({(0 : Fin 2), 1} : Set (Fin 2)).ncard = 2
    exact ncard_pair h01
  have hE : E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).ncard = 4 := by simp
  have hne : E(Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))).Nonempty :=
    ⟨0, by simp⟩
  have hle := hsp.ncard_edgeSet_add_le_of_nonempty hne
  omega

end Witnesses

end Graph
