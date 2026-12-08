module

public import PaperLib.Combinatorics.Hypergraph.CartesianProduct
public import PaperLib.Combinatorics.Hypergraph.LooseForest

/-!
# Loose Paths, Loose Cycles, and Loose Hamiltonicity in Hypergraphs

This module develops $k$-uniform loose paths (`Hypergraph.LoosePath`), loose cycles
(`Hypergraph.LooseCycle`), loose Hamiltonicity (`Hypergraph.HasLooseHamiltonPath`,
`Hypergraph.HasLooseHamiltonCycle`, `Hypergraph.IsLooseHamiltonConnected`), isomorphism transport,
divisibility obstructions, bridges to `TauCeti.UniformHypergraph.loosePath`, and coordinate and
value-permutation automorphisms of cube-hypergraphs `Hypergraph.cubeHypergraph`.

## Main declarations

- `Hypergraph.loosePathVertIdx`, `Hypergraph.looseCycleVertIdx`: index maps for consecutive and
  cyclic vertex windows in loose paths and cycles.
- `Hypergraph.LoosePath`, `Hypergraph.LoosePath.ofVertices`, `Hypergraph.LoosePath.startVertex`,
  `Hypergraph.LoosePath.endVertex`, `Hypergraph.LoosePath.vertexSet`,
  `Hypergraph.LoosePath.edgeSet`, `Hypergraph.LoosePath.nil`, `Hypergraph.LoosePath.single`,
  `Hypergraph.LoosePath.reverse`, `Hypergraph.LoosePath.append`,
  `Hypergraph.LoosePath.consEdge`, `Hypergraph.LoosePath.snocEdge`,
  `Hypergraph.LoosePath.swapFirstEdgeVerts`, `Hypergraph.LoosePath.swapLastEdgeVerts`,
  `Hypergraph.LoosePath.ofSubhypergraph`, `Hypergraph.LoosePath.mapIso`,
  `Hypergraph.LoosePath.toSubhypergraph`, `Hypergraph.LoosePath.tauCetiLoosePath`,
  `Hypergraph.LoosePath.toTauCetiLoosePathIso`.
- `Hypergraph.LooseCycle`, `Hypergraph.LooseCycle.ofWrappedVertices`,
  `Hypergraph.LooseCycle.vertexSet`, `Hypergraph.LooseCycle.edgeSet`,
  `Hypergraph.LooseCycle.ncard_edge`, `Hypergraph.LooseCycle.edge_inter_next`,
  `Hypergraph.LooseCycle.disjoint_edges_of_not_adj`,
  `Hypergraph.LooseCycle.ncard_edge_inter_le_one`, `Hypergraph.LooseCycle.mapIso`.
- `Hypergraph.HasLooseHamiltonPath`, `Hypergraph.HasLooseHamiltonCycle`,
  `Hypergraph.IsLooseHamiltonConnected`, `Hypergraph.IsLooseHamiltonConnected.hasLooseHamiltonPath`,
  `Hypergraph.HasLooseHamiltonPath.dvd_order_sub_one`,
  `Hypergraph.HasLooseHamiltonCycle.dvd_order`,
  `Hypergraph.HasLooseHamiltonCycle.three_mul_le_order`,
  `Hypergraph.not_hasLooseHamiltonCycle_of_odd_order`,
  `Hypergraph.not_hasLooseHamiltonCycle_cubeHypergraph_three`.
- `Hypergraph.cubeHypergraphCoordPermIso`, `Hypergraph.cubeHypergraphCoordValuePermIso`:
  coordinate-permutation and coordinatewise value-permutation automorphisms of
  `Hypergraph.cubeHypergraph k n`.
- `Hypergraph.singleEdgeCube_three_isLooseHamiltonConnected`,
  `Hypergraph.not_hasLooseHamiltonCycle_singleEdgeCube_pred`,
  `Hypergraph.cubeHypergraph_two_two_hasLooseHamiltonCycle`: non-vacuity and sharpness witnesses.
-/

public section

namespace Hypergraph

section Indices

/-- Vertex index `(k - 1) * j + t` inside `Fin (1 + (k - 1) * ℓ)` for the `t`-th vertex of edge
`j` in a `k`-uniform loose path of length `ℓ`. -/
def loosePathVertIdx (k ℓ : ℕ) (j : Fin ℓ) (t : Fin k) : Fin (1 + (k - 1) * ℓ) :=
  ⟨(k - 1) * j.1 + t.1, by
    cases k with
    | zero => exact Fin.elim0 t
    | succ k' =>
      have hj : j.1 + 1 ≤ ℓ := j.isLt
      have ht : t.1 ≤ k' := Nat.lt_succ_iff.mp t.isLt
      have hmul : k' * j.1 + k' ≤ k' * ℓ := by
        calc k' * j.1 + k' = k' * (j.1 + 1) := by ring
          _ ≤ k' * ℓ := Nat.mul_le_mul_left k' hj
      simp only [Nat.add_sub_cancel]
      omega⟩

/-- Definitional value of `loosePathVertIdx`. -/
@[simp, grind =] theorem loosePathVertIdx_val (k ℓ : ℕ) (j : Fin ℓ) (t : Fin k) :
    (loosePathVertIdx k ℓ j t).1 = (k - 1) * j.1 + t.1 := by rfl

/-- Bounds `loosePathVertIdx k ℓ j t` within `[(k - 1) * j, (k - 1) * (j + 1)]`. -/
theorem loosePathVertIdx_le (k ℓ : ℕ) (hk : 1 ≤ k) (j : Fin ℓ) (t : Fin k) :
    (k - 1) * j.1 ≤ (loosePathVertIdx k ℓ j t).1 ∧
      (loosePathVertIdx k ℓ j t).1 ≤ (k - 1) * (j.1 + 1) := by
  have ht : t.1 ≤ k - 1 := Nat.lt_iff_le_pred hk |>.mp t.isLt
  simp only [loosePathVertIdx_val, Nat.mul_add, mul_one]
  omega

/-- Cyclic vertex index `((k - 1) * j + t) % ((k - 1) * ℓ)` inside `Fin ((k - 1) * ℓ)` for a
`k`-uniform loose cycle (`2 ≤ k`, `3 ≤ ℓ`). -/
def looseCycleVertIdx (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) (j : Fin ℓ) (t : Fin k) :
    Fin ((k - 1) * ℓ) :=
  ⟨((k - 1) * j.1 + t.1) % ((k - 1) * ℓ),
    Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))⟩

/-- Definitional value of `looseCycleVertIdx`. -/
@[simp, grind =] theorem looseCycleVertIdx_val (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ)
    (j : Fin ℓ) (t : Fin k) :
    (looseCycleVertIdx k ℓ hk hℓ j t).1 = ((k - 1) * j.1 + t.1) % ((k - 1) * ℓ) := by rfl

/-- For fixed edge `j : Fin ℓ`, the `k` cyclic vertex indices along edge `j` are distinct. -/
theorem looseCycleVertIdx_injective_right (k ℓ : ℕ) (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) (j : Fin ℓ) :
    Function.Injective (looseCycleVertIdx k ℓ hk hℓ j) := by
  intro t₁ t₂ h
  have hkm : k ≤ (k - 1) * ℓ := le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ ℓ))
  have hm : t₁.1 ≡ t₂.1 [MOD (k - 1) * ℓ] := Nat.ModEq.add_left_cancel' _ (congrArg Fin.val h)
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by have := t₁.isLt; omega),
    Nat.mod_eq_of_lt (by have := t₂.isLt; omega)] at hm
  exact Fin.ext hm

end Indices

section LoosePathDef

variable {V : Type*}

/-- A *$k$-uniform loose path of length `ℓ`* in a hypergraph `H : Hypergraph V` (`2 ≤ k`): an
injective sequence of `1 + (k - 1) * ℓ` vertices in `V(H)` and an injective sequence of `ℓ`
hyperedges in `E(H)` where the `j`-th edge consists of the `k` consecutive vertices indexed by
`(k - 1) * j + t` (`t : Fin k`). -/
@[ext]
structure LoosePath (H : Hypergraph V) (k ℓ : ℕ) where
  /-- Uniformity parameter satisfies `2 ≤ k`. -/
  two_le_k : 2 ≤ k
  /-- Ordered sequence of `1 + (k - 1) * ℓ` vertices along the loose path. -/
  vertices : Fin (1 + (k - 1) * ℓ) → V
  /-- Ordered sequence of `ℓ` hyperedges along the loose path. -/
  edges : Fin ℓ → Set V
  /-- All visited vertices are pairwise distinct. -/
  vertices_injective' : Function.Injective vertices
  /-- Every visited vertex belongs to `V(H)`. -/
  vertices_mem' : ∀ i, vertices i ∈ V(H)
  /-- All traversed hyperedges are pairwise distinct. -/
  edges_injective' : Function.Injective edges
  /-- Every traversed hyperedge belongs to `E(H)`. -/
  edges_mem' : ∀ j, edges j ∈ E(H)
  /-- Each traversed edge `edges j` equals the `j`-th `k`-element window of `vertices`. -/
  edge_eq' : ∀ j : Fin ℓ,
    edges j = Set.range (fun t : Fin k ↦ vertices (loosePathVertIdx k ℓ j t))

namespace LoosePath

variable {H : Hypergraph V} {k ℓ : ℕ}

theorem vertices_injective (P : H.LoosePath k ℓ) : Function.Injective P.vertices :=
  P.vertices_injective'

theorem vertices_mem (P : H.LoosePath k ℓ) (i : Fin (1 + (k - 1) * ℓ)) : P.vertices i ∈ V(H) :=
  P.vertices_mem' i

theorem edges_injective (P : H.LoosePath k ℓ) : Function.Injective P.edges :=
  P.edges_injective'

theorem edges_mem (P : H.LoosePath k ℓ) (j : Fin ℓ) : P.edges j ∈ E(H) :=
  P.edges_mem' j

theorem edge_eq (P : H.LoosePath k ℓ) (j : Fin ℓ) :
    P.edges j = Set.range (fun t : Fin k ↦ P.vertices (loosePathVertIdx k ℓ j t)) :=
  P.edge_eq' j

/-- Smart constructor for `Hypergraph.LoosePath` deriving edge injectivity automatically from
vertex injectivity and `2 ≤ k`. -/
def ofVertices (hk : 2 ≤ k) (vertices : Fin (1 + (k - 1) * ℓ) → V)
    (hv_inj : Function.Injective vertices) (hv_mem : ∀ i, vertices i ∈ V(H))
    (edges : Fin ℓ → Set V) (he_mem : ∀ j, edges j ∈ E(H))
    (he_eq : ∀ j : Fin ℓ,
      edges j = Set.range (fun t : Fin k ↦ vertices (loosePathVertIdx k ℓ j t))) :
    H.LoosePath k ℓ where
  two_le_k := hk
  vertices := vertices
  edges := edges
  vertices_injective' := hv_inj
  vertices_mem' := hv_mem
  edges_injective' := by
    have hlt_absurd : ∀ {a b : Fin ℓ}, a.1 < b.1 → edges a = edges b → False := by
      intro a b hab heq
      have hmem : vertices (loosePathVertIdx k ℓ b ⟨k - 1, by omega⟩) ∈ edges a := by
        rw [heq, he_eq b]; exact ⟨⟨k - 1, by omega⟩, rfl⟩
      rw [he_eq a] at hmem
      obtain ⟨t, ht⟩ := hmem
      have hidx := congrArg Fin.val (hv_inj ht)
      simp only [loosePathVertIdx_val] at hidx
      have hmul : (k - 1) * (a.1 + 1) ≤ (k - 1) * b.1 := Nat.mul_le_mul_left _ hab
      rw [Nat.mul_add, mul_one] at hmul
      have := t.isLt
      omega
    intro j₁ j₂ heq
    rcases Nat.lt_trichotomy j₁.1 j₂.1 with hlt | hval | hgt
    · exact (hlt_absurd hlt heq).elim
    · exact Fin.ext hval
    · exact (hlt_absurd hgt heq.symm).elim
  edges_mem' := he_mem
  edge_eq' := he_eq

/-- The starting vertex `v₀` of a loose path `P`. -/
def startVertex (P : H.LoosePath k ℓ) : V :=
  P.vertices ⟨0, by omega⟩

lemma startVertex_def (P : H.LoosePath k ℓ) :
    P.startVertex = P.vertices ⟨0, by omega⟩ := by rfl

/-- The ending vertex `v_{(k-1)ℓ}` of a loose path `P`. -/
def endVertex (P : H.LoosePath k ℓ) : V :=
  P.vertices ⟨(k - 1) * ℓ, by omega⟩

lemma endVertex_def (P : H.LoosePath k ℓ) :
    P.endVertex = P.vertices ⟨(k - 1) * ℓ, by omega⟩ := by rfl

/-- The set of vertices visited by `P`. -/
def vertexSet (P : H.LoosePath k ℓ) : Set V :=
  Set.range P.vertices

lemma vertexSet_def (P : H.LoosePath k ℓ) : P.vertexSet = Set.range P.vertices := by rfl

/-- The set of hyperedges traversed by `P`. -/
def edgeSet (P : H.LoosePath k ℓ) : Set (Set V) :=
  Set.range P.edges

lemma edgeSet_def (P : H.LoosePath k ℓ) : P.edgeSet = Set.range P.edges := by rfl

@[simp] theorem mem_vertexSet_iff (P : H.LoosePath k ℓ) {v : V} :
    v ∈ P.vertexSet ↔ ∃ i, P.vertices i = v := by rfl

@[simp] theorem mem_edgeSet_iff (P : H.LoosePath k ℓ) {e : Set V} :
    e ∈ P.edgeSet ↔ ∃ j, P.edges j = e := by rfl

theorem startVertex_mem (P : H.LoosePath k ℓ) : P.startVertex ∈ V(H) := by
  rw [startVertex_def]; exact P.vertices_mem _

theorem endVertex_mem (P : H.LoosePath k ℓ) : P.endVertex ∈ V(H) := by
  rw [endVertex_def]; exact P.vertices_mem _

theorem startVertex_mem_vertexSet (P : H.LoosePath k ℓ) : P.startVertex ∈ P.vertexSet := by
  rw [startVertex_def, vertexSet_def]; exact ⟨_, rfl⟩

theorem endVertex_mem_vertexSet (P : H.LoosePath k ℓ) : P.endVertex ∈ P.vertexSet := by
  rw [endVertex_def, vertexSet_def]; exact ⟨_, rfl⟩

theorem vertexSet_subset_vertexSet (P : H.LoosePath k ℓ) : P.vertexSet ⊆ V(H) := by
  rw [vertexSet_def]; rintro _ ⟨i, rfl⟩; exact P.vertices_mem i

theorem edgeSet_subset_edgeSet (P : H.LoosePath k ℓ) : P.edgeSet ⊆ E(H) := by
  rw [edgeSet_def]; rintro _ ⟨j, rfl⟩; exact P.edges_mem j

theorem vertexSet_finite (P : H.LoosePath k ℓ) : P.vertexSet.Finite := by
  rw [vertexSet_def]; exact Set.finite_range P.vertices

theorem edgeSet_finite (P : H.LoosePath k ℓ) : P.edgeSet.Finite := by
  rw [edgeSet_def]; exact Set.finite_range P.edges

@[simp] theorem ncard_vertexSet (P : H.LoosePath k ℓ) :
    P.vertexSet.ncard = 1 + (k - 1) * ℓ := by
  rw [vertexSet_def, ← Set.image_univ, Set.ncard_image_of_injective Set.univ P.vertices_injective]
  simp

@[simp] theorem ncard_edgeSet (P : H.LoosePath k ℓ) : P.edgeSet.ncard = ℓ := by
  rw [edgeSet_def, ← Set.image_univ, Set.ncard_image_of_injective Set.univ P.edges_injective]
  simp

theorem startVertex_ne_endVertex_of_pos (P : H.LoosePath k ℓ) (hℓ : 0 < ℓ) :
    P.startVertex ≠ P.endVertex := by
  intro h
  rw [startVertex_def, endVertex_def] at h
  have hidx := congrArg Fin.val (P.vertices_injective h)
  have hk := P.two_le_k
  have hm : 0 < (k - 1) * ℓ := Nat.mul_pos (by omega) hℓ
  simp at hidx
  omega

/-- The trivial loose path of length `0` at any vertex `v ∈ V(H)` (for `2 ≤ k`). -/
def nil (hk : 2 ≤ k) {v : V} (hv : v ∈ V(H)) : H.LoosePath k 0 :=
  ofVertices hk (fun _ ↦ v)
    (fun i j _ ↦ Fin.ext (by have := i.isLt; have := j.isLt; omega))
    (fun _ ↦ hv) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)

@[simp] theorem nil_startVertex (hk : 2 ≤ k) {v : V} (hv : v ∈ V(H)) :
    (nil hk hv).startVertex = v := by rfl

@[simp] theorem nil_endVertex (hk : 2 ≤ k) {v : V} (hv : v ∈ V(H)) :
    (nil hk hv).endVertex = v := by rfl

@[simp] theorem nil_vertexSet (hk : 2 ≤ k) {v : V} (hv : v ∈ V(H)) :
    (nil hk hv).vertexSet = {v} := by
  ext x; simp [vertexSet_def, nil, ofVertices]

/-- A single-edge loose path of length `1` traversing `e ∈ E(H)` along an injective vertex
enumeration `f : Fin k → V` with `Set.range f = e` (for `2 ≤ k`). -/
def single (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H)) (f : Fin k → V)
    (hf_inj : Function.Injective f) (hf_range : Set.range f = e) : H.LoosePath k 1 :=
  ofVertices hk
    (fun i ↦ f ⟨i.1, by have := i.isLt; simp only [mul_one] at this; omega⟩)
    (fun i₁ i₂ h ↦ Fin.ext (by
      have h' := congrArg Fin.val (hf_inj h)
      simpa using h'))
    (fun i ↦ H.mem_vertexSet_of_mem_edgeSet he (hf_range ▸ Set.mem_range_self _))
    (fun _ ↦ e) (fun _ ↦ he)
    (fun _ ↦ by
      rw [← hf_range]; ext x; simp only [Set.mem_range]
      exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by simpa [loosePathVertIdx] using ht⟩,
        fun ⟨t, ht⟩ ↦ ⟨t, by simpa [loosePathVertIdx] using ht⟩⟩)

@[simp] theorem single_startVertex (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H)) (f : Fin k → V)
    (hf_inj : Function.Injective f) (hf_range : Set.range f = e) :
    (single hk he f hf_inj hf_range).startVertex = f ⟨0, by omega⟩ := by rfl

@[simp] theorem single_endVertex (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H)) (f : Fin k → V)
    (hf_inj : Function.Injective f) (hf_range : Set.range f = e) :
    (single hk he f hf_inj hf_range).endVertex = f ⟨k - 1, by omega⟩ := by
  simp [endVertex_def, single, ofVertices]

@[simp] theorem single_vertexSet (hk : 2 ≤ k) {e : Set V} (he : e ∈ E(H)) (f : Fin k → V)
    (hf_inj : Function.Injective f) (hf_range : Set.range f = e) :
    (single hk he f hf_inj hf_range).vertexSet = e := by
  ext x; simp only [mem_vertexSet_iff, single, ofVertices]
  constructor
  · rintro ⟨i, rfl⟩; rw [← hf_range]; exact Set.mem_range_self _
  · intro hx; rw [← hf_range] at hx; obtain ⟨t, rfl⟩ := hx
    exact ⟨⟨t.1, by have := t.isLt; simp; omega⟩, rfl⟩

private def revVertIdx (k ℓ : ℕ) (i : Fin (1 + (k - 1) * ℓ)) : Fin (1 + (k - 1) * ℓ) :=
  ⟨(k - 1) * ℓ - i.1, by have := i.isLt; omega⟩

private lemma revVertIdx_inj (k ℓ : ℕ) : Function.Injective (revVertIdx k ℓ) := by
  intro i₁ i₂ h
  have hv := congrArg Fin.val h
  have hi₁ := i₁.isLt; have hi₂ := i₂.isLt
  simp only [revVertIdx] at hv
  exact Fin.ext (by omega)

private def revEdgeIdx (ℓ : ℕ) (j : Fin ℓ) : Fin ℓ :=
  ⟨ℓ - 1 - j.1, by have := j.isLt; omega⟩

private lemma revEdgeIdx_inj (ℓ : ℕ) : Function.Injective (revEdgeIdx ℓ) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  simp only [revEdgeIdx] at hv
  exact Fin.ext (by omega)

/-- Reversing a loose path `P` yields a loose path of the same length with endpoints swapped and the
same underlying vertex and edge sets. -/
def reverse (P : H.LoosePath k ℓ) : H.LoosePath k ℓ where
  two_le_k := P.two_le_k
  vertices i := P.vertices (revVertIdx k ℓ i)
  edges j := P.edges (revEdgeIdx ℓ j)
  vertices_injective' := P.vertices_injective.comp (revVertIdx_inj k ℓ)
  vertices_mem' i := P.vertices_mem _
  edges_injective' := P.edges_injective.comp (revEdgeIdx_inj ℓ)
  edges_mem' j := P.edges_mem _
  edge_eq' j := by
    rw [P.edge_eq (revEdgeIdx ℓ j)]
    have hk := P.two_le_k
    have hj := j.isLt
    have hmul : (k - 1) * ℓ = (k - 1) * (ℓ - 1 - j.1) + (k - 1) * j.1 + (k - 1) := by
      calc (k - 1) * ℓ = (k - 1) * ((ℓ - 1 - j.1) + j.1 + 1) := by congr 1; omega
        _ = (k - 1) * (ℓ - 1 - j.1) + (k - 1) * j.1 + (k - 1) := by ring
    ext x; simp only [Set.mem_range]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨⟨k - 1 - t.1, by omega⟩, ?_⟩
      rw [← ht]; exact congrArg P.vertices (Fin.ext (by
        have := t.isLt; simp only [revVertIdx, revEdgeIdx, loosePathVertIdx_val]; omega))
    · rintro ⟨t, ht⟩
      refine ⟨⟨k - 1 - t.1, by omega⟩, ?_⟩
      rw [← ht]; exact congrArg P.vertices (Fin.ext (by
        have := t.isLt; simp only [revVertIdx, revEdgeIdx, loosePathVertIdx_val]; omega))

@[simp] theorem reverse_startVertex (P : H.LoosePath k ℓ) :
    P.reverse.startVertex = P.endVertex := by
  simp [reverse, startVertex_def, endVertex_def, revVertIdx]

@[simp] theorem reverse_endVertex (P : H.LoosePath k ℓ) :
    P.reverse.endVertex = P.startVertex := by
  simp [reverse, startVertex_def, endVertex_def, revVertIdx]

@[simp] theorem reverse_vertexSet (P : H.LoosePath k ℓ) :
    P.reverse.vertexSet = P.vertexSet := by
  ext x; simp only [mem_vertexSet_iff, reverse]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨revVertIdx k ℓ i, ?_⟩⟩
  rw [← hi]; exact congrArg P.vertices (Fin.ext (by
    have := i.isLt; simp [revVertIdx]; omega))

@[simp] theorem reverse_edgeSet (P : H.LoosePath k ℓ) :
    P.reverse.edgeSet = P.edgeSet := by
  ext e; simp only [mem_edgeSet_iff, reverse]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨j, hj⟩ ↦ ⟨revEdgeIdx ℓ j, ?_⟩⟩
  rw [← hj]; exact congrArg P.edges (Fin.ext (by
    have := j.isLt; simp [revEdgeIdx]; omega))

@[simp] theorem reverse_reverse (P : H.LoosePath k ℓ) : P.reverse.reverse = P := by
  apply LoosePath.ext
  · funext i
    exact congrArg P.vertices (Fin.ext (by
      have hi : i.1 ≤ (k - 1) * ℓ := by have := i.isLt; omega
      change (k - 1) * ℓ - ((k - 1) * ℓ - i.1) = i.1
      omega))
  · funext j
    exact congrArg P.edges (Fin.ext (by
      have hj := j.isLt
      change ℓ - 1 - (ℓ - 1 - j.1) = j.1
      omega))

private noncomputable def appendVerts {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁)
    (P₂ : H.LoosePath k ℓ₂) (i : Fin (1 + (k - 1) * (ℓ₁ + ℓ₂))) : V :=
  if h : i.1 ≤ (k - 1) * ℓ₁ then
    P₁.vertices ⟨i.1, by omega⟩
  else
    P₂.vertices ⟨i.1 - (k - 1) * ℓ₁, by
      have hi := i.isLt; have := Nat.mul_add (k - 1) ℓ₁ ℓ₂; omega⟩

private lemma appendVerts_le {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁) (P₂ : H.LoosePath k ℓ₂)
    {i : Fin (1 + (k - 1) * (ℓ₁ + ℓ₂))} (hi : i.1 ≤ (k - 1) * ℓ₁) :
    appendVerts P₁ P₂ i = P₁.vertices ⟨i.1, by omega⟩ := by
  simp [appendVerts, hi]

private lemma appendVerts_ge {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁) (P₂ : H.LoosePath k ℓ₂)
    (hjoin : P₁.endVertex = P₂.startVertex) {i : Fin (1 + (k - 1) * (ℓ₁ + ℓ₂))}
    (hi : (k - 1) * ℓ₁ ≤ i.1) :
    appendVerts P₁ P₂ i = P₂.vertices ⟨i.1 - (k - 1) * ℓ₁, by
      have := i.isLt; have := Nat.mul_add (k - 1) ℓ₁ ℓ₂; omega⟩ := by
  by_cases hlt : i.1 ≤ (k - 1) * ℓ₁
  · have heq : i.1 = (k - 1) * ℓ₁ := Nat.le_antisymm hlt hi
    rw [appendVerts_le P₁ P₂ hlt]
    have hs : P₁.vertices ⟨i.1, by omega⟩ = P₁.endVertex := by
      rw [endVertex_def]; exact congrArg P₁.vertices (Fin.ext heq)
    rw [hs, hjoin, startVertex_def]
    exact congrArg P₂.vertices (Fin.ext (by simp; omega))
  · simp [appendVerts, hlt]

/-- Concatenation of two loose paths `P₁` and `P₂` with `P₁.endVertex = P₂.startVertex` whose
vertex sets intersect only inside `{P₁.endVertex}`. -/
noncomputable def append {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁) (P₂ : H.LoosePath k ℓ₂)
    (hjoin : P₁.endVertex = P₂.startVertex)
    (hdisj : P₁.vertexSet ∩ P₂.vertexSet ⊆ {P₁.endVertex}) :
    H.LoosePath k (ℓ₁ + ℓ₂) :=
  ofVertices P₁.two_le_k
    (appendVerts P₁ P₂)
    (by
      have hlt_absurd : ∀ {i₁ i₂ : Fin (1 + (k - 1) * (ℓ₁ + ℓ₂))},
          i₁.1 < i₂.1 → appendVerts P₁ P₂ i₁ = appendVerts P₁ P₂ i₂ → False := by
        intro i₁ i₂ hlt heq
        by_cases h2 : i₂.1 ≤ (k - 1) * ℓ₁
        · rw [appendVerts_le P₁ P₂ (by omega), appendVerts_le P₁ P₂ h2] at heq
          have hv := congrArg Fin.val (P₁.vertices_injective heq)
          simp at hv; omega
        · by_cases h1 : (k - 1) * ℓ₁ ≤ i₁.1
          · rw [appendVerts_ge P₁ P₂ hjoin h1, appendVerts_ge P₁ P₂ hjoin (by omega)] at heq
            have hv := congrArg Fin.val (P₂.vertices_injective heq)
            simp at hv; omega
          · rw [appendVerts_le P₁ P₂ (by omega), appendVerts_ge P₁ P₂ hjoin (by omega)] at heq
            have hmem : appendVerts P₁ P₂ i₁ ∈ P₁.vertexSet ∩ P₂.vertexSet := by
              refine ⟨?_, ?_⟩
              · rw [appendVerts_le P₁ P₂ (by omega)]; exact ⟨_, rfl⟩
              · rw [appendVerts_le P₁ P₂ (by omega), heq]; exact ⟨_, rfl⟩
            have hsing := hdisj hmem
            rw [Set.mem_singleton_iff, appendVerts_le P₁ P₂ (by omega), endVertex_def] at hsing
            have hidx := congrArg Fin.val (P₁.vertices_injective hsing)
            simp at hidx; omega
      intro i₁ i₂ heq
      rcases Nat.lt_trichotomy i₁.1 i₂.1 with hlt | hval | hgt
      · exact (hlt_absurd hlt heq).elim
      · exact Fin.ext hval
      · exact (hlt_absurd hgt heq.symm).elim)
    (fun i ↦ by
      by_cases hi : i.1 ≤ (k - 1) * ℓ₁
      · rw [appendVerts_le P₁ P₂ hi]; exact P₁.vertices_mem _
      · rw [appendVerts_ge P₁ P₂ hjoin (by omega)]; exact P₂.vertices_mem _)
    (fun j ↦ if hj : j.1 < ℓ₁ then P₁.edges ⟨j.1, hj⟩
      else P₂.edges ⟨j.1 - ℓ₁, by have := j.isLt; omega⟩)
    (fun j ↦ by split_ifs <;> [exact P₁.edges_mem _; exact P₂.edges_mem _])
    (fun j ↦ by
      have hk := P₁.two_le_k
      split_ifs with hj
      · rw [P₁.edge_eq ⟨j.1, hj⟩]
        have hle : ∀ t : Fin k, (loosePathVertIdx k (ℓ₁ + ℓ₂) j t).1 ≤ (k - 1) * ℓ₁ := fun t ↦ by
          have := (loosePathVertIdx_le k (ℓ₁ + ℓ₂) (by omega) j t).2
          have : (k - 1) * (j.1 + 1) ≤ (k - 1) * ℓ₁ := Nat.mul_le_mul_left _ hj
          omega
        ext x; simp only [Set.mem_range]
        refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
        · rw [appendVerts_le P₁ P₂ (hle t), ← ht]
          exact congrArg P₁.vertices (Fin.ext (by simp))
        · rw [appendVerts_le P₁ P₂ (hle t)] at ht
          exact ht ▸ congrArg P₁.vertices (Fin.ext (by simp))
      · rw [P₂.edge_eq ⟨j.1 - ℓ₁, by have := j.isLt; omega⟩]
        have hmul : (k - 1) * ℓ₁ ≤ (k - 1) * j.1 := Nat.mul_le_mul_left _ (by omega)
        have hge : ∀ t : Fin k, (k - 1) * ℓ₁ ≤ (loosePathVertIdx k (ℓ₁ + ℓ₂) j t).1 := fun t ↦ by
          have := (loosePathVertIdx_le k (ℓ₁ + ℓ₂) (by omega) j t).1; omega
        have hsub : (k - 1) * j.1 - (k - 1) * ℓ₁ = (k - 1) * (j.1 - ℓ₁) := (Nat.mul_sub _ _ _).symm
        ext x; simp only [Set.mem_range]
        refine ⟨fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t, ?_⟩⟩
        · rw [appendVerts_ge P₁ P₂ hjoin (hge t), ← ht]
          exact congrArg P₂.vertices (Fin.ext (by simp only [loosePathVertIdx_val]; omega))
        · rw [appendVerts_ge P₁ P₂ hjoin (hge t)] at ht; rw [← ht]
          exact congrArg P₂.vertices (Fin.ext (by simp only [loosePathVertIdx_val]; omega)))

@[simp] theorem append_startVertex {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁)
    (P₂ : H.LoosePath k ℓ₂) (hjoin : P₁.endVertex = P₂.startVertex)
    (hdisj : P₁.vertexSet ∩ P₂.vertexSet ⊆ {P₁.endVertex}) :
    (P₁.append P₂ hjoin hdisj).startVertex = P₁.startVertex := by
  simp only [startVertex_def, append, ofVertices]
  exact appendVerts_le P₁ P₂ (Nat.zero_le _)

@[simp] theorem append_endVertex {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁)
    (P₂ : H.LoosePath k ℓ₂) (hjoin : P₁.endVertex = P₂.startVertex)
    (hdisj : P₁.vertexSet ∩ P₂.vertexSet ⊆ {P₁.endVertex}) :
    (P₁.append P₂ hjoin hdisj).endVertex = P₂.endVertex := by
  have hge : (k - 1) * ℓ₁ ≤ (k - 1) * (ℓ₁ + ℓ₂) := by
    rw [Nat.mul_add]; exact Nat.le_add_right _ _
  simp only [endVertex_def, append, ofVertices]
  rw [appendVerts_ge P₁ P₂ hjoin hge]
  exact congrArg P₂.vertices (Fin.ext (by simp [Nat.mul_add]))

@[simp] theorem append_vertexSet {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁)
    (P₂ : H.LoosePath k ℓ₂) (hjoin : P₁.endVertex = P₂.startVertex)
    (hdisj : P₁.vertexSet ∩ P₂.vertexSet ⊆ {P₁.endVertex}) :
    (P₁.append P₂ hjoin hdisj).vertexSet = P₁.vertexSet ∪ P₂.vertexSet := by
  ext x; simp only [mem_vertexSet_iff, Set.mem_union, append, ofVertices]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.1 ≤ (k - 1) * ℓ₁
    · rw [appendVerts_le P₁ P₂ hi]; exact Or.inl ⟨_, rfl⟩
    · rw [appendVerts_ge P₁ P₂ hjoin (by omega)]; exact Or.inr ⟨_, rfl⟩
  · have hmul := Nat.mul_add (k - 1) ℓ₁ ℓ₂
    rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hi : i.1 ≤ (k - 1) * ℓ₁ := by have := i.isLt; omega
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      rw [appendVerts_le P₁ P₂ hi]
    · have := i.isLt
      refine ⟨⟨(k - 1) * ℓ₁ + i.1, by omega⟩, ?_⟩
      rw [appendVerts_ge P₁ P₂ hjoin (Nat.le_add_right _ _)]
      exact congrArg P₂.vertices (Fin.ext (by simp))

@[simp] theorem append_edgeSet {ℓ₁ ℓ₂ : ℕ} (P₁ : H.LoosePath k ℓ₁)
    (P₂ : H.LoosePath k ℓ₂) (hjoin : P₁.endVertex = P₂.startVertex)
    (hdisj : P₁.vertexSet ∩ P₂.vertexSet ⊆ {P₁.endVertex}) :
    (P₁.append P₂ hjoin hdisj).edgeSet = P₁.edgeSet ∪ P₂.edgeSet := by
  ext e; simp only [mem_edgeSet_iff, Set.mem_union, append, ofVertices]
  constructor
  · rintro ⟨j, rfl⟩; split_ifs <;> [exact Or.inl ⟨_, rfl⟩; exact Or.inr ⟨_, rfl⟩]
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · refine ⟨⟨j.1, by have := j.isLt; omega⟩, by simp [j.isLt]⟩
    · refine ⟨⟨ℓ₁ + j.1, by have := j.isLt; omega⟩, by simp⟩

/-- Prepend a single hyperedge `e ∈ E(H)` (enumerated by `f : Fin k → V`) before `P` at
`f (k - 1) = P.startVertex`. -/
noncomputable def consEdge (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H)) (f : Fin k → V)
    (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : f ⟨k - 1, by have := P.two_le_k; omega⟩ = P.startVertex)
    (hdisj : e ∩ P.vertexSet ⊆ {P.startVertex}) : H.LoosePath k (1 + ℓ) :=
  (single P.two_le_k he f hf_inj hf_range).append P
    (by simp [hjoin]) (by simpa [hjoin] using hdisj)

@[simp] theorem consEdge_startVertex (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H))
    (f : Fin k → V) (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : f ⟨k - 1, by have := P.two_le_k; omega⟩ = P.startVertex)
    (hdisj : e ∩ P.vertexSet ⊆ {P.startVertex}) :
    (P.consEdge he f hf_inj hf_range hjoin hdisj).startVertex =
      f ⟨0, by have := P.two_le_k; omega⟩ := by
  simp [consEdge]

@[simp] theorem consEdge_endVertex (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H))
    (f : Fin k → V) (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : f ⟨k - 1, by have := P.two_le_k; omega⟩ = P.startVertex)
    (hdisj : e ∩ P.vertexSet ⊆ {P.startVertex}) :
    (P.consEdge he f hf_inj hf_range hjoin hdisj).endVertex = P.endVertex := by
  simp [consEdge]

@[simp] theorem consEdge_vertexSet (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H))
    (f : Fin k → V) (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : f ⟨k - 1, by have := P.two_le_k; omega⟩ = P.startVertex)
    (hdisj : e ∩ P.vertexSet ⊆ {P.startVertex}) :
    (P.consEdge he f hf_inj hf_range hjoin hdisj).vertexSet = e ∪ P.vertexSet := by
  simp [consEdge]

/-- Append a single hyperedge `e ∈ E(H)` (enumerated by `f : Fin k → V`) after `P` at
`P.endVertex = f 0`. -/
noncomputable def snocEdge (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H)) (f : Fin k → V)
    (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : P.endVertex = f ⟨0, by have := P.two_le_k; omega⟩)
    (hdisj : P.vertexSet ∩ e ⊆ {P.endVertex}) : H.LoosePath k (ℓ + 1) :=
  P.append (single P.two_le_k he f hf_inj hf_range)
    (by simp [hjoin]) (by simpa using hdisj)

@[simp] theorem snocEdge_startVertex (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H))
    (f : Fin k → V) (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : P.endVertex = f ⟨0, by have := P.two_le_k; omega⟩)
    (hdisj : P.vertexSet ∩ e ⊆ {P.endVertex}) :
    (P.snocEdge he f hf_inj hf_range hjoin hdisj).startVertex = P.startVertex := by
  simp [snocEdge]

@[simp] theorem snocEdge_endVertex (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H))
    (f : Fin k → V) (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : P.endVertex = f ⟨0, by have := P.two_le_k; omega⟩)
    (hdisj : P.vertexSet ∩ e ⊆ {P.endVertex}) :
    (P.snocEdge he f hf_inj hf_range hjoin hdisj).endVertex =
      f ⟨k - 1, by have := P.two_le_k; omega⟩ := by
  simp [snocEdge]

@[simp] theorem snocEdge_vertexSet (P : H.LoosePath k ℓ) {e : Set V} (he : e ∈ E(H))
    (f : Fin k → V) (hf_inj : Function.Injective f) (hf_range : Set.range f = e)
    (hjoin : P.endVertex = f ⟨0, by have := P.two_le_k; omega⟩)
    (hdisj : P.vertexSet ∩ e ⊆ {P.endVertex}) :
    (P.snocEdge he f hf_inj hf_range hjoin hdisj).vertexSet = P.vertexSet ∪ e := by
  simp [snocEdge]

private def swapZeroOne (n : ℕ) (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if h0 : i.1 = 0 then ⟨1, hn⟩ else if h1 : i.1 = 1 then ⟨0, by omega⟩ else i

private lemma swapZeroOne_zero (n : ℕ) (hn : 2 ≤ n) :
    swapZeroOne n hn ⟨0, by omega⟩ = ⟨1, hn⟩ := by simp [swapZeroOne]

private lemma swapZeroOne_one (n : ℕ) (hn : 2 ≤ n) :
    swapZeroOne n hn ⟨1, hn⟩ = ⟨0, by omega⟩ := by simp [swapZeroOne]

private lemma swapZeroOne_two_le {n : ℕ} {hn : 2 ≤ n} {i : Fin n} (hi : 2 ≤ i.1) :
    swapZeroOne n hn i = i := by simp [swapZeroOne, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega]

private lemma swapZeroOne_invol (n : ℕ) (hn : 2 ≤ n) (i : Fin n) :
    swapZeroOne n hn (swapZeroOne n hn i) = i := by
  apply Fin.ext
  by_cases h0 : i.1 = 0
  · simp [swapZeroOne, h0]
  · by_cases h1 : i.1 = 1
    · simp [swapZeroOne, h1]
    · simp [swapZeroOne, h0, h1]

private lemma swapZeroOne_inj (n : ℕ) (hn : 2 ≤ n) : Function.Injective (swapZeroOne n hn) := by
  intro i₁ i₂ h
  have := congrArg (swapZeroOne n hn) h
  rwa [swapZeroOne_invol, swapZeroOne_invol] at this

/-- For a `3`-uniform loose path `P` of positive length `0 < ℓ`, swapping the first two vertices
`v₀` and `v₁` yields a loose path from `v₁` to `P.endVertex` traversing the exact same edge set
and covering the exact same vertex set. -/
def swapFirstEdgeVerts (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) : H.LoosePath 3 ℓ :=
  let σ : Fin (1 + (3 - 1) * ℓ) → Fin (1 + (3 - 1) * ℓ) :=
    swapZeroOne (1 + (3 - 1) * ℓ) (by omega)
  { two_le_k := P.two_le_k
    vertices := fun i ↦ P.vertices (σ i)
    edges := P.edges
    vertices_injective' := P.vertices_injective.comp (swapZeroOne_inj _ _)
    vertices_mem' := fun i ↦ P.vertices_mem (σ i)
    edges_injective' := P.edges_injective
    edges_mem' := P.edges_mem
    edge_eq' := fun j ↦ by
      rw [P.edge_eq j]
      by_cases hj : j.1 = 0
      · have hσ : ∀ t : Fin 3,
            σ (loosePathVertIdx 3 ℓ j t) =
              loosePathVertIdx 3 ℓ j (swapZeroOne 3 (by decide) t) := fun t ↦ by
          fin_cases t <;> exact Fin.ext (by simp [σ, swapZeroOne, loosePathVertIdx_val, hj])
        ext x; simp only [Set.mem_range]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨swapZeroOne 3 (by decide) t, by rw [hσ, swapZeroOne_invol, ← ht]⟩,
          fun ⟨t, ht⟩ ↦ ⟨swapZeroOne 3 (by decide) t, by rw [← hσ, ht]⟩⟩
      · have hfix : ∀ t : Fin 3, σ (loosePathVertIdx 3 ℓ j t) = loosePathVertIdx 3 ℓ j t :=
          fun t ↦ swapZeroOne_two_le (by simp [loosePathVertIdx_val]; omega)
        ext x; simp only [Set.mem_range, hfix] }

@[simp] theorem swapFirstEdgeVerts_startVertex (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapFirstEdgeVerts hℓ).startVertex = P.vertices ⟨1, by omega⟩ := by
  simp only [swapFirstEdgeVerts, startVertex_def]
  exact congrArg P.vertices (swapZeroOne_zero _ _)

@[simp] theorem swapFirstEdgeVerts_endVertex (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapFirstEdgeVerts hℓ).endVertex = P.endVertex := by
  simp only [swapFirstEdgeVerts, endVertex_def]
  exact congrArg P.vertices (swapZeroOne_two_le (by simp; omega))

@[simp] theorem swapFirstEdgeVerts_vertexSet (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapFirstEdgeVerts hℓ).vertexSet = P.vertexSet := by
  ext x; simp only [mem_vertexSet_iff, swapFirstEdgeVerts]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦
    ⟨swapZeroOne _ (by omega) i, by simp [swapZeroOne_invol, hi]⟩⟩

@[simp] theorem swapFirstEdgeVerts_edgeSet (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapFirstEdgeVerts hℓ).edgeSet = P.edgeSet := by
  simp [edgeSet_def, swapFirstEdgeVerts]

/-- For a `3`-uniform loose path `P` of positive length `0 < ℓ`, swapping the last two vertices
`v_{2ℓ-1}` and `v_{2ℓ}` yields a loose path from `P.startVertex` to `v_{2ℓ-1}` traversing the
exact same edge set and covering the exact same vertex set. -/
def swapLastEdgeVerts (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) : H.LoosePath 3 ℓ :=
  (P.reverse.swapFirstEdgeVerts hℓ).reverse

@[simp] theorem swapLastEdgeVerts_startVertex (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapLastEdgeVerts hℓ).startVertex = P.startVertex := by
  simp [swapLastEdgeVerts]

@[simp] theorem swapLastEdgeVerts_endVertex (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapLastEdgeVerts hℓ).endVertex = P.vertices ⟨2 * ℓ - 1, by omega⟩ := by
  rw [swapLastEdgeVerts, reverse_endVertex, swapFirstEdgeVerts_startVertex]
  simp [reverse, revVertIdx]

@[simp] theorem swapLastEdgeVerts_vertexSet (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapLastEdgeVerts hℓ).vertexSet = P.vertexSet := by
  simp [swapLastEdgeVerts]

@[simp] theorem swapLastEdgeVerts_edgeSet (P : H.LoosePath 3 ℓ) (hℓ : 0 < ℓ) :
    (P.swapLastEdgeVerts hℓ).edgeSet = P.edgeSet := by
  simp [swapLastEdgeVerts]

/-- Push a loose path along a subhypergraph inclusion `H.IsSubhypergraph H'`. -/
def ofSubhypergraph {H' : Hypergraph V} (hsub : H.IsSubhypergraph H')
    (P : H.LoosePath k ℓ) : H'.LoosePath k ℓ where
  two_le_k := P.two_le_k
  vertices := P.vertices
  edges := P.edges
  vertices_injective' := P.vertices_injective
  vertices_mem' i := hsub.1 (P.vertices_mem i)
  edges_injective' := P.edges_injective
  edges_mem' j := hsub.2 (P.edges_mem j)
  edge_eq' := P.edge_eq

@[simp] theorem ofSubhypergraph_startVertex {H' : Hypergraph V} (hsub : H.IsSubhypergraph H')
    (P : H.LoosePath k ℓ) : (P.ofSubhypergraph hsub).startVertex = P.startVertex := by
  simp [ofSubhypergraph, startVertex_def]

@[simp] theorem ofSubhypergraph_endVertex {H' : Hypergraph V} (hsub : H.IsSubhypergraph H')
    (P : H.LoosePath k ℓ) : (P.ofSubhypergraph hsub).endVertex = P.endVertex := by
  simp [ofSubhypergraph, endVertex_def]

@[simp] theorem ofSubhypergraph_vertexSet {H' : Hypergraph V} (hsub : H.IsSubhypergraph H')
    (P : H.LoosePath k ℓ) : (P.ofSubhypergraph hsub).vertexSet = P.vertexSet := by
  simp [ofSubhypergraph, vertexSet_def]

/-- The subhypergraph spanned by the vertices and hyperedges of a loose path `P`. -/
def toSubhypergraph (P : H.LoosePath k ℓ) : Hypergraph V where
  vertexSet := P.vertexSet
  edgeSet := P.edgeSet
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨j, rfl⟩ x hx
    rw [P.edge_eq j] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨_, rfl⟩

@[simp] theorem toSubhypergraph_vertexSet (P : H.LoosePath k ℓ) :
    V(P.toSubhypergraph) = P.vertexSet := by rfl

@[simp] theorem toSubhypergraph_edgeSet (P : H.LoosePath k ℓ) :
    E(P.toSubhypergraph) = P.edgeSet := by rfl

/-- The canonical loose path of length `ℓ` inside
`(TauCeti.UniformHypergraph.loosePath k ℓ).toHypergraph` for `2 ≤ k`. -/
def tauCetiLoosePath (hk : 2 ≤ k) (ℓ : ℕ) :
    ((TauCeti.UniformHypergraph.loosePath k ℓ).toHypergraph).LoosePath k ℓ :=
  ofVertices hk
    id
    Function.injective_id
    (fun i ↦ by rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet]; exact Set.mem_univ i)
    (fun j ↦ (TauCeti.UniformHypergraph.loosePathEdge k ℓ j : Set (Fin (1 + (k - 1) * ℓ))))
    (fun j ↦ TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
      (TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mpr ⟨j, rfl⟩))
    (fun j ↦ by
      ext x
      simp only [Finset.mem_coe, TauCeti.UniformHypergraph.mem_loosePathEdge_iff, Set.mem_range,
        id_eq]
      constructor
      · intro ⟨hlo, hhi⟩
        refine ⟨⟨x.1 - (k - 1) * j.1, by omega⟩, Fin.ext ?_⟩
        simp only [loosePathVertIdx_val]; omega
      · rintro ⟨t, rfl⟩
        have := t.isLt; simp only [loosePathVertIdx_val]; omega)

/-- Canonical hypergraph isomorphism from `(TauCeti.UniformHypergraph.loosePath k ℓ).toHypergraph`
to the subhypergraph `P.toSubhypergraph` spanned by any `P : H.LoosePath k ℓ`. -/
noncomputable def toTauCetiLoosePathIso (P : H.LoosePath k ℓ) :
    ((TauCeti.UniformHypergraph.loosePath k ℓ).toHypergraph).Iso P.toSubhypergraph :=
  let hv : ∀ i : Fin (1 + (k - 1) * ℓ),
      i ∈ V((TauCeti.UniformHypergraph.loosePath k ℓ).toHypergraph) := fun i ↦ by
    rw [TauCeti.UniformHypergraph.toHypergraph_vertexSet]; exact Set.mem_univ i
  let e : V((TauCeti.UniformHypergraph.loosePath k ℓ).toHypergraph) ≃ V(P.toSubhypergraph) :=
    Equiv.ofBijective
      (fun v ↦ ⟨P.vertices v.1, by rw [toSubhypergraph_vertexSet]; exact ⟨v.1, rfl⟩⟩)
      ⟨fun v₁ v₂ h ↦ Subtype.ext (P.vertices_injective (congrArg Subtype.val h)),
       fun ⟨_, ⟨i, rfl⟩⟩ ↦ ⟨⟨i, hv i⟩, rfl⟩⟩
  have hmap : ∀ j : Fin ℓ,
      mapSet e (TauCeti.UniformHypergraph.loosePathEdge k ℓ j : Set (Fin (1 + (k - 1) * ℓ))) =
        P.edges j := fun j ↦ by
    rw [P.edge_eq j]; ext x
    simp only [mem_mapSet_iff, Finset.mem_coe, TauCeti.UniformHypergraph.mem_loosePathEdge_iff,
      Set.mem_range]
    constructor
    · rintro ⟨v, ⟨hlo, hhi⟩, hvx⟩
      let i : Fin (1 + (k - 1) * ℓ) := v.1
      change (k - 1) * j.1 ≤ i.1 at hlo
      change i.1 < (k - 1) * j.1 + k at hhi
      refine ⟨⟨i.1 - (k - 1) * j.1, by omega⟩, ?_⟩
      have hi : loosePathVertIdx k ℓ j ⟨i.1 - (k - 1) * j.1, by omega⟩ = i :=
        Fin.ext (by simp only [loosePathVertIdx_val]; omega)
      rw [hi, ← hvx]; rfl
    · rintro ⟨t, rfl⟩
      have ht := t.isLt
      refine ⟨⟨loosePathVertIdx k ℓ j t, hv _⟩, ⟨?_, ?_⟩, rfl⟩ <;>
        simp only [loosePathVertIdx_val] <;> omega
  Iso.ofBijectiveEdges e
    (fun s hs ↦ by
      rw [TauCeti.UniformHypergraph.toHypergraph_edgeSet] at hs
      rcases hs with ⟨f, hf, rfl⟩
      obtain ⟨j, rfl⟩ := TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mp hf
      rw [toSubhypergraph_edgeSet]
      exact ⟨j, (hmap j).symm⟩)
    (fun s hs ↦ by
      rw [toSubhypergraph_edgeSet] at hs
      rcases hs with ⟨j, rfl⟩
      have hf : mapSet e.symm (P.edges j) =
          (TauCeti.UniformHypergraph.loosePathEdge k ℓ j : Set (Fin (1 + (k - 1) * ℓ))) := by
        rw [← hmap j, mapSet_symm_mapSet]
        intro v _
        exact hv v
      rw [hf]
      exact TauCeti.UniformHypergraph.coe_mem_toHypergraph_edgeSet.mpr
        (TauCeti.UniformHypergraph.mem_edges_loosePath_iff.mpr ⟨j, rfl⟩))

end LoosePath

section LoosePathIso

variable {V : Type*} {W : Type*} {H : Hypergraph V} {H' : Hypergraph W} {k ℓ : ℕ}

/-- Push a loose path `P : H.LoosePath k ℓ` forward along a hypergraph isomorphism
`φ : H.Iso H'`. -/
def LoosePath.mapIso (φ : H.Iso H') (P : H.LoosePath k ℓ) : H'.LoosePath k ℓ :=
  LoosePath.ofVertices P.two_le_k
    (fun i ↦ (φ.toEquiv ⟨P.vertices i, P.vertices_mem i⟩).1)
    (fun i₁ i₂ h ↦ P.vertices_injective (by
      have := φ.toEquiv.injective (Subtype.ext h)
      exact congrArg Subtype.val this))
    (fun i ↦ (φ.toEquiv ⟨P.vertices i, P.vertices_mem i⟩).2)
    (fun j ↦ mapSet φ.toEquiv (P.edges j))
    (fun j ↦ φ.mapSet_mem_edgeSet_iff (H.subset_vertexSet_of_mem_edgeSet (P.edges_mem j)) |>.mpr
      (P.edges_mem j))
    (fun j ↦ by
      rw [P.edge_eq j]
      ext y; simp only [mem_mapSet_iff, Set.mem_range]
      constructor
      · rintro ⟨v, ⟨t, ht⟩, rfl⟩
        exact ⟨t, congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) (Subtype.ext ht)⟩
      · rintro ⟨t, rfl⟩
        exact ⟨⟨P.vertices (loosePathVertIdx k ℓ j t),
          P.vertices_mem (loosePathVertIdx k ℓ j t)⟩, ⟨t, rfl⟩, rfl⟩)

@[simp] theorem LoosePath.mapIso_startVertex (φ : H.Iso H') (P : H.LoosePath k ℓ) :
    (P.mapIso φ).startVertex = (φ.toEquiv ⟨P.startVertex, P.startVertex_mem⟩).1 := by
  simp [LoosePath.mapIso, LoosePath.ofVertices, LoosePath.startVertex_def]

@[simp] theorem LoosePath.mapIso_endVertex (φ : H.Iso H') (P : H.LoosePath k ℓ) :
    (P.mapIso φ).endVertex = (φ.toEquiv ⟨P.endVertex, P.endVertex_mem⟩).1 := by
  simp [LoosePath.mapIso, LoosePath.ofVertices, LoosePath.endVertex_def]

@[simp] theorem LoosePath.mapIso_vertexSet (φ : H.Iso H') (P : H.LoosePath k ℓ) :
    (P.mapIso φ).vertexSet = mapSet φ.toEquiv P.vertexSet := by
  ext y
  simp only [LoosePath.mem_vertexSet_iff, mem_mapSet_iff, LoosePath.mapIso, LoosePath.ofVertices]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨P.vertices i, P.vertices_mem i⟩, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨i, hi⟩, rfl⟩
    exact ⟨i, congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) (Subtype.ext hi)⟩

end LoosePathIso

end LoosePathDef

section LooseCycleDef

variable {V : Type*}

/-- A *$k$-uniform loose cycle of length `ℓ`* in `H : Hypergraph V` (`2 ≤ k`, `3 ≤ ℓ`): an
injective cyclic sequence of `(k - 1) * ℓ` vertices in `V(H)` and an injective sequence of `ℓ`
hyperedges in `E(H)` where edge `j` covers the `k` consecutive cyclic indices
`((k - 1) * j + t) % ((k - 1) * ℓ)`. The condition `3 ≤ ℓ` ensures that every edge has
cardinality `k`, cyclically consecutive edges intersect in a single junction vertex, and
non-consecutive edges are disjoint. -/
@[ext]
structure LooseCycle (H : Hypergraph V) (k ℓ : ℕ) where
  /-- Uniformity parameter satisfies `2 ≤ k`. -/
  two_le_k : 2 ≤ k
  /-- A loose cycle must have length at least `3` (`3 ≤ ℓ`). -/
  three_le_length : 3 ≤ ℓ
  /-- Cyclic sequence of `(k - 1) * ℓ` vertices along the loose cycle. -/
  vertices : Fin ((k - 1) * ℓ) → V
  /-- All vertices visited by the loose cycle are pairwise distinct. -/
  vertices_injective' : Function.Injective vertices
  /-- Every visited vertex belongs to `V(H)`. -/
  vertices_mem' : ∀ i, vertices i ∈ V(H)
  /-- Cyclic sequence of `ℓ` hyperedges along the loose cycle. -/
  edges : Fin ℓ → Set V
  /-- All traversed hyperedges are pairwise distinct. -/
  edges_injective' : Function.Injective edges
  /-- Every traversed hyperedge belongs to `E(H)`. -/
  edges_mem' : ∀ j, edges j ∈ E(H)
  /-- Each traversed edge `edges j` equals the `j`-th cyclic `k`-element window. -/
  edge_eq' : ∀ j : Fin ℓ,
    edges j = Set.range (fun t : Fin k ↦
      vertices (looseCycleVertIdx k ℓ two_le_k three_le_length j t))

namespace LooseCycle

variable {H : Hypergraph V} {k ℓ : ℕ}

/-- Every loose cycle has positive length `0 < ℓ`. -/
theorem length_pos (C : H.LooseCycle k ℓ) : 0 < ℓ := by have := C.three_le_length; omega

theorem vertices_injective (C : H.LooseCycle k ℓ) : Function.Injective C.vertices :=
  C.vertices_injective'

theorem vertices_mem (C : H.LooseCycle k ℓ) (i : Fin ((k - 1) * ℓ)) : C.vertices i ∈ V(H) :=
  C.vertices_mem' i

theorem edges_injective (C : H.LooseCycle k ℓ) : Function.Injective C.edges := C.edges_injective'

theorem edges_mem (C : H.LooseCycle k ℓ) (j : Fin ℓ) : C.edges j ∈ E(H) := C.edges_mem' j

theorem edge_eq (C : H.LooseCycle k ℓ) (j : Fin ℓ) :
    C.edges j = Set.range (fun t : Fin k ↦
      C.vertices (looseCycleVertIdx k ℓ C.two_le_k C.three_le_length j t)) := C.edge_eq' j

/-- Every hyperedge traversed by a `k`-uniform loose cycle has cardinality `k`. -/
@[simp] theorem ncard_edge (C : H.LooseCycle k ℓ) (j : Fin ℓ) : (C.edges j).ncard = k := by
  have hi : Function.Injective (fun t ↦ C.vertices (looseCycleVertIdx k ℓ C.two_le_k
      C.three_le_length j t)) :=
    C.vertices_injective.comp (looseCycleVertIdx_injective_right k ℓ C.two_le_k C.three_le_length j)
  rw [C.edge_eq j, ← Set.image_univ, Set.ncard_image_of_injective Set.univ hi]; simp

private lemma looseCycleVertIdx_eq_of_lt {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ)
    {a b : Fin ℓ} {t₁ t₂ : Fin k} (hab : a.1 < b.1)
    (h : looseCycleVertIdx k ℓ hk hℓ a t₁ = looseCycleVertIdx k ℓ hk hℓ b t₂) :
    (b.1 = a.1 + 1 ∧ t₁.1 = k - 1 ∧ t₂.1 = 0) ∨
      (a.1 = 0 ∧ b.1 + 1 = ℓ ∧ t₁.1 = 0 ∧ t₂.1 = k - 1) := by
  have hv := congrArg Fin.val h; simp only [looseCycleVertIdx_val] at hv
  have h1 : (k - 1) * (a.1 + 1) < (k - 1) * ℓ :=
    Nat.mul_lt_mul_of_pos_left (by have := b.isLt; omega) (by omega)
  have h2 : (k - 1) * (b.1 + 1) ≤ (k - 1) * ℓ := Nat.mul_le_mul_left _ b.isLt
  rw [Nat.mul_add, mul_one] at h1 h2
  have ha : (k - 1) * a.1 + t₁.1 < (k - 1) * ℓ := by have := t₁.isLt; omega
  have hb : (k - 1) * b.1 + t₂.1 ≤ (k - 1) * ℓ := by have := t₂.isLt; omega
  rw [Nat.mod_eq_of_lt ha] at hv
  rcases Nat.lt_or_eq_of_le hb with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hv
    have hs : (k - 1) * (a.1 + 1) ≤ (k - 1) * b.1 := Nat.mul_le_mul_left _ hab
    have := t₁.isLt; rw [Nat.mul_add, mul_one] at hs
    have heq' : (k - 1) * (a.1 + 1) = (k - 1) * b.1 := by rw [Nat.mul_add, mul_one]; omega
    exact Or.inl ⟨(Nat.mul_left_cancel (by omega) heq').symm, by omega, by omega⟩
  · rw [heq, Nat.mod_self] at hv
    have ha0 : a.1 = 0 := by have := Nat.mul_eq_zero (n := k - 1) (m := a.1); omega
    have heq' : (k - 1) * (b.1 + 1) = (k - 1) * ℓ := by
      have := t₂.isLt; rw [Nat.mul_add, mul_one]; omega
    exact Or.inr ⟨ha0, Nat.mul_left_cancel (by omega) heq', by omega, by omega⟩

/-- Cyclically consecutive hyperedges `edges j` and `edges ((j + 1) % ℓ)` in a loose cycle
intersect in the single junction vertex at the end of `edges j`. -/
theorem edge_inter_next (C : H.LooseCycle k ℓ) (j : Fin ℓ) :
    C.edges j ∩ C.edges ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ C.length_pos⟩ =
      {C.vertices (looseCycleVertIdx k ℓ C.two_le_k C.three_le_length j
        ⟨k - 1, by have := C.two_le_k; omega⟩)} := by
  have hk := C.two_le_k; have hℓ := C.three_le_length
  set j' : Fin ℓ := ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ C.length_pos⟩
  ext x; rw [Set.mem_inter_iff, C.edge_eq j, C.edge_eq j', Set.mem_singleton_iff]
  simp only [Set.mem_range]; constructor
  · rintro ⟨⟨t₁, rfl⟩, ⟨t₂, ht₂⟩⟩
    have hidx := C.vertices_injective ht₂
    have ht₁_eq : t₁.1 = k - 1 := by
      by_cases hj : j.1 + 1 < ℓ
      · have hj' : j'.1 = j.1 + 1 := Nat.mod_eq_of_lt hj
        have h := looseCycleVertIdx_eq_of_lt hk hℓ (by omega) hidx.symm; omega
      · have hj_eq : j.1 + 1 = ℓ := by have := j.isLt; omega
        have hj' : j'.1 = 0 := by simp [j', hj_eq]
        have h := looseCycleVertIdx_eq_of_lt hk hℓ (by omega) hidx; omega
    exact congrArg (fun t ↦ C.vertices (looseCycleVertIdx k ℓ hk hℓ j t)) (Fin.ext ht₁_eq)
  · rintro rfl
    refine ⟨⟨⟨k - 1, by omega⟩, rfl⟩, ⟨⟨0, by omega⟩, congrArg C.vertices (Fin.ext ?_)⟩⟩
    simp only [looseCycleVertIdx_val, add_zero]
    by_cases hj : j.1 + 1 < ℓ
    · rw [show j'.1 = j.1 + 1 from Nat.mod_eq_of_lt hj, Nat.mul_add, mul_one]
    · have hj_eq : j.1 + 1 = ℓ := by have := j.isLt; omega
      rw [show j'.1 = 0 by simp [j', hj_eq], mul_zero, Nat.zero_mod,
        show (k - 1) * j.1 + (k - 1) = (k - 1) * ℓ by rw [← Nat.mul_add_one, hj_eq], Nat.mod_self]

/-- Non-consecutive distinct hyperedges in a loose cycle are disjoint. -/
theorem disjoint_edges_of_not_adj (C : H.LooseCycle k ℓ) {i j : Fin ℓ} (hne : i ≠ j)
    (h1 : j.1 ≠ (i.1 + 1) % ℓ) (h2 : i.1 ≠ (j.1 + 1) % ℓ) : Disjoint (C.edges i) (C.edges j) := by
  have haux : ∀ {a b : Fin ℓ}, a.1 < b.1 → b.1 ≠ (a.1 + 1) % ℓ → a.1 ≠ (b.1 + 1) % ℓ →
      Disjoint (C.edges a) (C.edges b) := fun {a b} hab h1' h2' ↦
    Set.disjoint_iff.mpr fun x ⟨hxa, hxb⟩ ↦ by
      rw [C.edge_eq a] at hxa; rw [C.edge_eq b] at hxb
      obtain ⟨t₁, rfl⟩ := hxa; obtain ⟨t₂, ht₂⟩ := hxb
      rcases looseCycleVertIdx_eq_of_lt C.two_le_k C.three_le_length hab
        (C.vertices_injective ht₂).symm with ⟨hb, _, _⟩ | ⟨ha, hb, _, _⟩
      · exact h1' (by rw [Nat.mod_eq_of_lt (by have := b.isLt; omega)]; exact hb)
      · exact h2' (by rw [ha, hb, Nat.mod_self])
  rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact haux hlt h1 h2
  · exact (hne (Fin.ext heq)).elim
  · exact (haux hgt h2 h1).symm

/-- Any two distinct hyperedges of a loose cycle intersect in at most one vertex. -/
theorem ncard_edge_inter_le_one (C : H.LooseCycle k ℓ) {i j : Fin ℓ} (hne : i ≠ j) :
    (C.edges i ∩ C.edges j).ncard ≤ 1 := by
  by_cases h1 : j.1 = (i.1 + 1) % ℓ
  · rw [show j = ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ C.length_pos⟩ from Fin.ext h1,
      C.edge_inter_next i, Set.ncard_singleton]
  · by_cases h2 : i.1 = (j.1 + 1) % ℓ
    · rw [Set.inter_comm, show i = ⟨(j.1 + 1) % ℓ, Nat.mod_lt _ C.length_pos⟩ from Fin.ext h2,
        C.edge_inter_next j, Set.ncard_singleton]
    · rw [(C.disjoint_edges_of_not_adj hne h1 h2).inter_eq, Set.ncard_empty]; exact Nat.zero_le 1

/-- The set of vertices visited by a loose cycle `C`. -/
def vertexSet (C : H.LooseCycle k ℓ) : Set V := Set.range C.vertices

lemma vertexSet_def (C : H.LooseCycle k ℓ) : C.vertexSet = Set.range C.vertices := by rfl

/-- The set of hyperedges traversed by a loose cycle `C`. -/
def edgeSet (C : H.LooseCycle k ℓ) : Set (Set V) := Set.range C.edges

lemma edgeSet_def (C : H.LooseCycle k ℓ) : C.edgeSet = Set.range C.edges := by rfl

@[simp] theorem mem_vertexSet_iff (C : H.LooseCycle k ℓ) {v : V} :
    v ∈ C.vertexSet ↔ ∃ i, C.vertices i = v := by rfl

@[simp] theorem mem_edgeSet_iff (C : H.LooseCycle k ℓ) {e : Set V} :
    e ∈ C.edgeSet ↔ ∃ j, C.edges j = e := by rfl

theorem vertexSet_subset_vertexSet (C : H.LooseCycle k ℓ) : C.vertexSet ⊆ V(H) := by
  rw [vertexSet_def]; rintro _ ⟨i, rfl⟩; exact C.vertices_mem i

theorem edgeSet_subset_edgeSet (C : H.LooseCycle k ℓ) : C.edgeSet ⊆ E(H) := by
  rw [edgeSet_def]; rintro _ ⟨j, rfl⟩; exact C.edges_mem j

theorem vertexSet_finite (C : H.LooseCycle k ℓ) : C.vertexSet.Finite := by
  rw [vertexSet_def]; exact Set.finite_range C.vertices

@[simp] theorem ncard_vertexSet (C : H.LooseCycle k ℓ) :
    C.vertexSet.ncard = (k - 1) * ℓ := by
  rw [vertexSet_def, ← Set.image_univ, Set.ncard_image_of_injective Set.univ C.vertices_injective]
  simp

@[simp] theorem ncard_edgeSet (C : H.LooseCycle k ℓ) : C.edgeSet.ncard = ℓ := by
  rw [edgeSet_def, ← Set.image_univ, Set.ncard_image_of_injective Set.univ C.edges_injective]
  simp

private lemma wrapped_idx_eq {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) (u : Fin (1 + (k - 1) * ℓ) → V)
    (hwrap : u ⟨0, by omega⟩ = u ⟨(k - 1) * ℓ, by omega⟩) (j : Fin ℓ) (t : Fin k) :
    u (loosePathVertIdx k ℓ j t) =
      u ⟨(looseCycleVertIdx k ℓ hk hℓ j t).1, by
        have := (looseCycleVertIdx k ℓ hk hℓ j t).isLt; omega⟩ := by
  have hle := (loosePathVertIdx_le k ℓ (by omega) j t).2
  have hmul : (k - 1) * (j.1 + 1) ≤ (k - 1) * ℓ := Nat.mul_le_mul_left _ j.isLt
  by_cases hlt : (loosePathVertIdx k ℓ j t).1 < (k - 1) * ℓ
  · have hmod : ((k - 1) * j.1 + t.1) % ((k - 1) * ℓ) = (k - 1) * j.1 + t.1 :=
      Nat.mod_eq_of_lt (by simpa [loosePathVertIdx_val] using hlt)
    congr 1; apply Fin.ext; simp [loosePathVertIdx_val, looseCycleVertIdx_val, hmod]
  · have heq : (loosePathVertIdx k ℓ j t).1 = (k - 1) * ℓ := by omega
    have hval : (k - 1) * j.1 + t.1 = (k - 1) * ℓ := by simpa [loosePathVertIdx_val] using heq
    have hmod : ((k - 1) * j.1 + t.1) % ((k - 1) * ℓ) = 0 := by rw [hval, Nat.mod_self]
    have hlhs : loosePathVertIdx k ℓ j t = ⟨(k - 1) * ℓ, by omega⟩ := Fin.ext heq
    have hrhs : (⟨(looseCycleVertIdx k ℓ hk hℓ j t).1, by
        have := (looseCycleVertIdx k ℓ hk hℓ j t).isLt; omega⟩ : Fin (1 + (k - 1) * ℓ)) =
        ⟨0, by omega⟩ := Fin.ext (by simp [looseCycleVertIdx_val, hmod])
    rw [hlhs, hrhs, hwrap]

/-- Construct a `LooseCycle` (`2 ≤ k`, `3 ≤ ℓ`) from a wrapped `(1 + (k - 1) * ℓ)`-vertex sequence
with `u 0 = u ((k - 1) * ℓ)` whose prefix of length `(k - 1) * ℓ` is injective. -/
def ofWrappedVertices (hk : 2 ≤ k) (hℓ : 3 ≤ ℓ) (u : Fin (1 + (k - 1) * ℓ) → V)
    (hwrap : u ⟨0, by omega⟩ = u ⟨(k - 1) * ℓ, by omega⟩)
    (hu_inj : Function.Injective (fun i : Fin ((k - 1) * ℓ) ↦ u ⟨i.1, by have := i.isLt; omega⟩))
    (hu_mem : ∀ i, u i ∈ V(H)) (edges : Fin ℓ → Set V) (he_inj : Function.Injective edges)
    (he_mem : ∀ j, edges j ∈ E(H))
    (he_eq : ∀ j : Fin ℓ,
      edges j = Set.range (fun t : Fin k ↦ u (loosePathVertIdx k ℓ j t))) :
    H.LooseCycle k ℓ where
  two_le_k := hk
  three_le_length := hℓ
  vertices i := u ⟨i.1, by have := i.isLt; omega⟩
  vertices_injective' := hu_inj
  vertices_mem' i := hu_mem _
  edges := edges
  edges_injective' := he_inj
  edges_mem' := he_mem
  edge_eq' j := by
    rw [he_eq j]; ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, (wrapped_idx_eq hk hℓ u hwrap j t).symm.trans ht⟩,
      fun ⟨t, ht⟩ ↦ ⟨t, (wrapped_idx_eq hk hℓ u hwrap j t).trans ht⟩⟩

end LooseCycle

section LooseCycleIso

variable {V : Type*} {W : Type*} {H : Hypergraph V} {H' : Hypergraph W} {k ℓ : ℕ}

/-- Push a loose cycle `C : H.LooseCycle k ℓ` forward along a hypergraph isomorphism
`φ : H.Iso H'`. -/
def LooseCycle.mapIso (φ : H.Iso H') (C : H.LooseCycle k ℓ) : H'.LooseCycle k ℓ where
  two_le_k := C.two_le_k
  three_le_length := C.three_le_length
  vertices i := (φ.toEquiv ⟨C.vertices i, C.vertices_mem i⟩).1
  vertices_injective' := fun i₁ i₂ h ↦ C.vertices_injective (by
    have := φ.toEquiv.injective (Subtype.ext h)
    exact congrArg Subtype.val this)
  vertices_mem' i := (φ.toEquiv ⟨C.vertices i, C.vertices_mem i⟩).2
  edges j := mapSet φ.toEquiv (C.edges j)
  edges_injective' := fun j₁ j₂ h ↦ C.edges_injective (by
    have hj₁ := H.subset_vertexSet_of_mem_edgeSet (C.edges_mem j₁)
    have hj₂ := H.subset_vertexSet_of_mem_edgeSet (C.edges_mem j₂)
    have h' : mapSet φ.toEquiv (C.edges j₁) = mapSet φ.toEquiv (C.edges j₂) := h
    rw [← mapSet_symm_mapSet φ.toEquiv hj₁, ← mapSet_symm_mapSet φ.toEquiv hj₂, h'])
  edges_mem' j :=
    φ.mapSet_mem_edgeSet_iff (H.subset_vertexSet_of_mem_edgeSet (C.edges_mem j)) |>.mpr
      (C.edges_mem j)
  edge_eq' j := by
    rw [C.edge_eq j]; ext y; simp only [mem_mapSet_iff, Set.mem_range]
    constructor
    · rintro ⟨v, ⟨t, ht⟩, rfl⟩
      exact ⟨t, congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) (Subtype.ext ht)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨C.vertices (looseCycleVertIdx k ℓ C.two_le_k C.three_le_length j t),
        C.vertices_mem _⟩, ⟨t, rfl⟩, rfl⟩

@[simp] theorem LooseCycle.mapIso_vertexSet (φ : H.Iso H') (C : H.LooseCycle k ℓ) :
    (C.mapIso φ).vertexSet = mapSet φ.toEquiv C.vertexSet := by
  ext y
  simp only [LooseCycle.mem_vertexSet_iff, mem_mapSet_iff, LooseCycle.mapIso]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨⟨C.vertices i, C.vertices_mem i⟩, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨v, ⟨i, hi⟩, rfl⟩
    exact ⟨i, congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) (Subtype.ext hi)⟩

end LooseCycleIso

end LooseCycleDef

section Hamiltonicity

variable {V : Type*}

/-- A hypergraph `H` *has a `k`-uniform loose Hamilton path* if there exists a loose path
`P : H.LoosePath k ℓ` covering all vertices `V(H)`. -/
def HasLooseHamiltonPath (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (P : H.LoosePath k ℓ), P.vertexSet = V(H)

lemma hasLooseHamiltonPath_def (H : Hypergraph V) (k : ℕ) :
    H.HasLooseHamiltonPath k ↔ ∃ (ℓ : ℕ) (P : H.LoosePath k ℓ), P.vertexSet = V(H) := by rfl

@[simp, grind =] theorem hasLooseHamiltonPath_iff {H : Hypergraph V} {k : ℕ} :
    H.HasLooseHamiltonPath k ↔ ∃ (ℓ : ℕ) (P : H.LoosePath k ℓ), P.vertexSet = V(H) := by rfl

/-- A hypergraph `H` *has a `k`-uniform loose Hamilton cycle* if there exists a loose cycle
`C : H.LooseCycle k ℓ` covering all vertices `V(H)`. -/
def HasLooseHamiltonCycle (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ (ℓ : ℕ) (C : H.LooseCycle k ℓ), C.vertexSet = V(H)

lemma hasLooseHamiltonCycle_def (H : Hypergraph V) (k : ℕ) :
    H.HasLooseHamiltonCycle k ↔ ∃ (ℓ : ℕ) (C : H.LooseCycle k ℓ), C.vertexSet = V(H) := by rfl

@[simp, grind =] theorem hasLooseHamiltonCycle_iff {H : Hypergraph V} {k : ℕ} :
    H.HasLooseHamiltonCycle k ↔ ∃ (ℓ : ℕ) (C : H.LooseCycle k ℓ), C.vertexSet = V(H) := by rfl

/-- A hypergraph `H` is *`k`-uniformly loose Hamilton connected* if for any two distinct vertices
`a, b ∈ V(H)`, there exists a `k`-uniform loose Hamilton path in `H` starting at `a` and ending
at `b`. -/
def IsLooseHamiltonConnected (H : Hypergraph V) (k : ℕ) : Prop :=
  ∀ a ∈ V(H), ∀ b ∈ V(H), a ≠ b →
    ∃ (ℓ : ℕ) (P : H.LoosePath k ℓ), P.startVertex = a ∧ P.endVertex = b ∧ P.vertexSet = V(H)

lemma isLooseHamiltonConnected_def (H : Hypergraph V) (k : ℕ) :
    H.IsLooseHamiltonConnected k ↔
      ∀ a ∈ V(H), ∀ b ∈ V(H), a ≠ b →
        ∃ (ℓ : ℕ) (P : H.LoosePath k ℓ),
          P.startVertex = a ∧ P.endVertex = b ∧ P.vertexSet = V(H) := by rfl

@[simp, grind =] theorem isLooseHamiltonConnected_iff {H : Hypergraph V} {k : ℕ} :
    H.IsLooseHamiltonConnected k ↔
      ∀ a ∈ V(H), ∀ b ∈ V(H), a ≠ b →
        ∃ (ℓ : ℕ) (P : H.LoosePath k ℓ),
          P.startVertex = a ∧ P.endVertex = b ∧ P.vertexSet = V(H) := by rfl

/-- Any loose Hamilton connected hypergraph with at least two distinct vertices has a loose Hamilton
path. -/
theorem IsLooseHamiltonConnected.hasLooseHamiltonPath {H : Hypergraph V} {k : ℕ}
    (h : H.IsLooseHamiltonConnected k) (hnt : ∃ a ∈ V(H), ∃ b ∈ V(H), a ≠ b) :
    H.HasLooseHamiltonPath k := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  obtain ⟨ℓ, P, -, -, hcov⟩ := h a ha b hb hab
  exact ⟨ℓ, P, hcov⟩

/-- Necessary divisibility condition for a finite hypergraph to contain a `k`-uniform loose
Hamilton path: `2 ≤ k` and `(k - 1) ∣ (H.order - 1)`. -/
theorem HasLooseHamiltonPath.dvd_order_sub_one {H : Hypergraph V} {k : ℕ}
    (h : H.HasLooseHamiltonPath k) : 2 ≤ k ∧ (k - 1) ∣ (H.order - 1) := by
  obtain ⟨ℓ, P, hcov⟩ := h
  refine ⟨P.two_le_k, ?_⟩
  rw [order_def, ← hcov, P.ncard_vertexSet]
  simp

/-- Necessary divisibility condition for a finite hypergraph to contain a `k`-uniform loose
Hamilton cycle: `2 ≤ k` and `(k - 1) ∣ H.order`. -/
theorem HasLooseHamiltonCycle.dvd_order {H : Hypergraph V} {k : ℕ}
    (h : H.HasLooseHamiltonCycle k) : 2 ≤ k ∧ (k - 1) ∣ H.order := by
  obtain ⟨ℓ, C, hcov⟩ := h
  refine ⟨C.two_le_k, ?_⟩
  rw [order_def, ← hcov, C.ncard_vertexSet]
  exact dvd_mul_right (k - 1) ℓ

/-- A hypergraph admitting a `k`-uniform loose Hamilton cycle has order at least `3 * (k - 1)`. -/
theorem HasLooseHamiltonCycle.three_mul_le_order {H : Hypergraph V} {k : ℕ}
    (h : H.HasLooseHamiltonCycle k) : 3 * (k - 1) ≤ H.order := by
  obtain ⟨ℓ, C, hcov⟩ := h
  rw [order_def, ← hcov, C.ncard_vertexSet, Nat.mul_comm 3]
  exact Nat.mul_le_mul_left (k - 1) C.three_le_length

/-- A hypergraph of odd order cannot contain a `3`-uniform loose Hamilton cycle. -/
theorem not_hasLooseHamiltonCycle_of_odd_order {H : Hypergraph V} (hodd : Odd H.order) :
    ¬ H.HasLooseHamiltonCycle 3 := by
  intro hc
  have hdvd : 2 ∣ H.order := hc.dvd_order.2
  exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hdvd)

/-- For every dimension `d`, the `3`-uniform cube-hypergraph `cubeHypergraph 3 d` has odd order
`3 ^ d` and therefore admits no `3`-uniform loose Hamilton cycle. -/
theorem not_hasLooseHamiltonCycle_cubeHypergraph_three (d : ℕ) :
    ¬ (cubeHypergraph 3 d).HasLooseHamiltonCycle 3 :=
  not_hasLooseHamiltonCycle_of_odd_order (by
    rw [cubeHypergraph_order]
    exact Odd.pow (by decide))

end Hamiltonicity

section HamiltonIso

variable {V : Type*} {W : Type*} {H : Hypergraph V} {H' : Hypergraph W} {k : ℕ}

private lemma mapSet_eq_vertexSet_of_iso (φ : H.Iso H') {s : Set V} (hs : s = V(H)) :
    mapSet φ.toEquiv s = V(H') := by
  subst hs
  ext y; simp only [mem_mapSet_iff]
  constructor
  · rintro ⟨y', -, rfl⟩; exact (φ.toEquiv y').2
  · intro hy
    exact ⟨φ.toEquiv.symm ⟨y, hy⟩, (φ.toEquiv.symm ⟨y, hy⟩).2,
      congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)⟩

theorem Iso.hasLooseHamiltonPath (φ : H.Iso H') (h : H.HasLooseHamiltonPath k) :
    H'.HasLooseHamiltonPath k := by
  obtain ⟨ℓ, P, hcov⟩ := h
  exact ⟨ℓ, P.mapIso φ, by rw [LoosePath.mapIso_vertexSet, mapSet_eq_vertexSet_of_iso φ hcov]⟩

theorem Iso.hasLooseHamiltonPath_iff (φ : H.Iso H') :
    H.HasLooseHamiltonPath k ↔ H'.HasLooseHamiltonPath k :=
  ⟨φ.hasLooseHamiltonPath, φ.symm.hasLooseHamiltonPath⟩

theorem Iso.hasLooseHamiltonCycle (φ : H.Iso H') (h : H.HasLooseHamiltonCycle k) :
    H'.HasLooseHamiltonCycle k := by
  obtain ⟨ℓ, C, hcov⟩ := h
  exact ⟨ℓ, C.mapIso φ, by rw [LooseCycle.mapIso_vertexSet, mapSet_eq_vertexSet_of_iso φ hcov]⟩

theorem Iso.hasLooseHamiltonCycle_iff (φ : H.Iso H') :
    H.HasLooseHamiltonCycle k ↔ H'.HasLooseHamiltonCycle k :=
  ⟨φ.hasLooseHamiltonCycle, φ.symm.hasLooseHamiltonCycle⟩

theorem Iso.isLooseHamiltonConnected (φ : H.Iso H') (h : H.IsLooseHamiltonConnected k) :
    H'.IsLooseHamiltonConnected k := by
  intro a ha b hb hab
  let a' := φ.toEquiv.symm ⟨a, ha⟩
  let b' := φ.toEquiv.symm ⟨b, hb⟩
  have hab' : a'.1 ≠ b'.1 := fun h' ↦ hab (by
    have := congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) (Subtype.ext h')
    simpa [a', b'] using this)
  obtain ⟨ℓ, P, hstart, hend, hcov⟩ := h a'.1 a'.2 b'.1 b'.2 hab'
  refine ⟨ℓ, P.mapIso φ, ?_, ?_, ?_⟩
  · rw [LoosePath.mapIso_startVertex]
    have hae : (⟨P.startVertex, P.startVertex_mem⟩ : V(H)) = a' := Subtype.ext hstart
    have h1 := (congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) hae)
    exact h1.trans (by simp [a'])
  · rw [LoosePath.mapIso_endVertex]
    have hbe : (⟨P.endVertex, P.endVertex_mem⟩ : V(H)) = b' := Subtype.ext hend
    have h2 := (congrArg (fun z : V(H) ↦ (φ.toEquiv z).1) hbe)
    exact h2.trans (by simp [b'])
  · rw [LoosePath.mapIso_vertexSet, mapSet_eq_vertexSet_of_iso φ hcov]

theorem Iso.isLooseHamiltonConnected_iff (φ : H.Iso H') :
    H.IsLooseHamiltonConnected k ↔ H'.IsLooseHamiltonConnected k :=
  ⟨φ.isLooseHamiltonConnected, φ.symm.isLooseHamiltonConnected⟩

end HamiltonIso

section CubeSymmetries

private lemma mem_cubeHypergraph_vertexSet (k n : ℕ) (v : Fin n → Fin k) :
    v ∈ V(cubeHypergraph k n) := by
  rw [cubeHypergraph_vertexSet]; exact Set.mem_univ _

private def coordPermEquiv (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    V(cubeHypergraph k n) ≃ V(cubeHypergraph k n) where
  toFun x := ⟨fun j ↦ x.1 (σ.symm j), mem_cubeHypergraph_vertexSet k n _⟩
  invFun y := ⟨fun i ↦ y.1 (σ i), mem_cubeHypergraph_vertexSet k n _⟩
  left_inv x := Subtype.ext (funext fun i ↦ by simp)
  right_inv y := Subtype.ext (funext fun j ↦ by simp)

private theorem mapSet_coordPermEquiv {k n : ℕ} (σ : Equiv.Perm (Fin n))
    {i : Fin n} {x : Fin n → Fin k} :
    mapSet (coordPermEquiv k n σ) (cubeLineEdge k n i x) =
      cubeLineEdge k n (σ i) (fun j ↦ x (σ.symm j)) := by
  ext y; simp only [mem_mapSet_iff, mem_cubeLineEdge_iff]
  constructor
  · rintro ⟨x', hx', rfl⟩ j hj
    have hne : σ.symm j ≠ i := fun h ↦ hj (by simpa [h] using (Equiv.apply_symm_apply σ j).symm)
    exact hx' (σ.symm j) hne
  · intro hy
    refine ⟨(coordPermEquiv k n σ).symm ⟨y, mem_cubeHypergraph_vertexSet k n y⟩, ?_, ?_⟩
    · intro j hj
      change y (σ j) = x j
      simpa using hy (σ j) (fun h ↦ hj (σ.injective h))
    · exact congrArg Subtype.val ((coordPermEquiv k n σ).apply_symm_apply _)

/-- Coordinate-permutation automorphism of `cubeHypergraph k n` sending `x` to `x ∘ σ.symm`. -/
def cubeHypergraphCoordPermIso (k n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (cubeHypergraph k n).Iso (cubeHypergraph k n) :=
  Iso.ofBijectiveEdges (coordPermEquiv k n σ)
    (fun e he ↦ by
      obtain ⟨hk, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
      rw [mapSet_coordPermEquiv]
      exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, σ i, fun j ↦ x (σ.symm j), rfl⟩)
    (fun e he ↦ by
      obtain ⟨hk, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
      have hsymm : (coordPermEquiv k n σ).symm = coordPermEquiv k n σ.symm := rfl
      rw [hsymm, mapSet_coordPermEquiv]
      exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, σ.symm i, fun j ↦ x (σ j), rfl⟩)

@[simp] theorem cubeHypergraphCoordPermIso_apply (k n : ℕ) (σ : Equiv.Perm (Fin n))
    (x : V(cubeHypergraph k n)) :
    (cubeHypergraphCoordPermIso k n σ).apply x = fun j ↦ x.1 (σ.symm j) := by
  rw [Iso.apply_def, cubeHypergraphCoordPermIso, Iso.ofBijectiveEdges_toEquiv]; rfl

@[simp] theorem cubeHypergraphCoordPermIso_symm_apply (k n : ℕ) (σ : Equiv.Perm (Fin n))
    (y : V(cubeHypergraph k n)) :
    (cubeHypergraphCoordPermIso k n σ).symm.apply y = fun i ↦ y.1 (σ i) := by
  rw [Iso.apply_def, Iso.symm_toEquiv, cubeHypergraphCoordPermIso, Iso.ofBijectiveEdges_toEquiv]
  rfl

private def valuePermEquiv (k n : ℕ) (τ : Fin n → Equiv.Perm (Fin k)) :
    V(cubeHypergraph k n) ≃ V(cubeHypergraph k n) where
  toFun x := ⟨fun j ↦ τ j (x.1 j), mem_cubeHypergraph_vertexSet k n _⟩
  invFun y := ⟨fun j ↦ (τ j).symm (y.1 j), mem_cubeHypergraph_vertexSet k n _⟩
  left_inv x := Subtype.ext (funext fun j ↦ by simp)
  right_inv y := Subtype.ext (funext fun j ↦ by simp)

private theorem mapSet_valuePermEquiv {k n : ℕ} (τ : Fin n → Equiv.Perm (Fin k))
    {i : Fin n} {x : Fin n → Fin k} :
    mapSet (valuePermEquiv k n τ) (cubeLineEdge k n i x) =
      cubeLineEdge k n i (fun j ↦ τ j (x j)) := by
  ext y; simp only [mem_mapSet_iff, mem_cubeLineEdge_iff]
  constructor
  · rintro ⟨x', hx', rfl⟩ j hj
    change τ j (x'.1 j) = τ j (x j)
    rw [hx' j hj]
  · intro hy
    refine ⟨(valuePermEquiv k n τ).symm ⟨y, mem_cubeHypergraph_vertexSet k n y⟩, ?_, ?_⟩
    · intro j hj
      exact (τ j).symm_apply_eq.mpr (hy j hj)
    · exact congrArg Subtype.val ((valuePermEquiv k n τ).apply_symm_apply _)

/-- Coordinatewise value-permutation automorphism of `cubeHypergraph k n` sending `x` to
`fun j ↦ τ j (x j)`. -/
def cubeHypergraphCoordValuePermIso (k n : ℕ) (τ : Fin n → Equiv.Perm (Fin k)) :
    (cubeHypergraph k n).Iso (cubeHypergraph k n) :=
  Iso.ofBijectiveEdges (valuePermEquiv k n τ)
    (fun e he ↦ by
      obtain ⟨hk, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
      rw [mapSet_valuePermEquiv]
      exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, i, fun j ↦ τ j (x j), rfl⟩)
    (fun e he ↦ by
      obtain ⟨hk, i, x, rfl⟩ := mem_cubeHypergraph_edgeSet_iff.mp he
      have hsymm : (valuePermEquiv k n τ).symm = valuePermEquiv k n (fun j ↦ (τ j).symm) := rfl
      rw [hsymm, mapSet_valuePermEquiv]
      exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨hk, i, fun j ↦ (τ j).symm (x j), rfl⟩)

@[simp] theorem cubeHypergraphCoordValuePermIso_apply (k n : ℕ) (τ : Fin n → Equiv.Perm (Fin k))
    (x : V(cubeHypergraph k n)) :
    (cubeHypergraphCoordValuePermIso k n τ).apply x = fun j ↦ τ j (x.1 j) := by
  rw [Iso.apply_def, cubeHypergraphCoordValuePermIso, Iso.ofBijectiveEdges_toEquiv]; rfl

@[simp] theorem cubeHypergraphCoordValuePermIso_symm_apply (k n : ℕ)
    (τ : Fin n → Equiv.Perm (Fin k)) (y : V(cubeHypergraph k n)) :
    (cubeHypergraphCoordValuePermIso k n τ).symm.apply y = fun j ↦ (τ j).symm (y.1 j) := by
  rw [Iso.apply_def, Iso.symm_toEquiv, cubeHypergraphCoordValuePermIso,
    Iso.ofBijectiveEdges_toEquiv]
  rfl

end CubeSymmetries

section Witnesses

/-- Non-vacuity and sharpness witness on `singleEdgeCube 3`: it is `3`-uniformly loose Hamilton
connected and admits a `3`-uniform loose Hamilton path of length `1`, yet admits no `3`-uniform
loose Hamilton cycle (since its order `3` is odd). -/
theorem singleEdgeCube_three_isLooseHamiltonConnected :
    (singleEdgeCube 3).IsLooseHamiltonConnected 3 ∧
      (singleEdgeCube 3).HasLooseHamiltonPath 3 ∧
      ¬ (singleEdgeCube 3).HasLooseHamiltonCycle 3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _ b _ hab
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd rfl hab
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    let f : Fin 3 → Fin 3 := ![a, c, b]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, hc.1.symm, hc.2.symm]
    have hfrange : Set.range f = Set.univ := by
      ext x
      simp only [Set.mem_range, Set.mem_univ, iff_true]
      by_cases hxa : x = a
      · exact ⟨0, by simp [f, hxa]⟩
      · by_cases hxc : x = c
        · exact ⟨1, by simp [f, hxc]⟩
        · have hxb : x = b := by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all
          exact ⟨2, by simp [f, hxb]⟩
    refine ⟨1, LoosePath.single (by decide)
      (mem_singleEdgeCube_edgeSet_iff.mpr ⟨by decide, rfl⟩) f hfinj hfrange, rfl, rfl, ?_⟩
    simp
  · refine ⟨1, LoosePath.single (by decide)
      (mem_singleEdgeCube_edgeSet_iff.mpr ⟨by decide, rfl⟩) id Function.injective_id
      Set.range_id, ?_⟩
    simp
  · exact not_hasLooseHamiltonCycle_of_odd_order (by rw [singleEdgeCube_order]; decide)

/-- Non-degeneracy witness: for any `2 ≤ k`, the single `(k - 1)`-edge hypergraph
`singleEdgeCube (k - 1)` on `k - 1` vertices admits no `k`-uniform loose Hamilton cycle. -/
theorem not_hasLooseHamiltonCycle_singleEdgeCube_pred {k : ℕ} (hk : 2 ≤ k) :
    ¬ (singleEdgeCube (k - 1)).HasLooseHamiltonCycle k := fun hc ↦ by
  have hle := hc.three_mul_le_order; rw [singleEdgeCube_order] at hle; omega

private lemma mem_cubeLineEdge_two_two_iff (i : Fin 2) (u v : Fin 2 → Fin 2)
    (hdiff : ∀ j, j ≠ i → u j = v j) (hne : u i ≠ v i) (x : Fin 2 → Fin 2) :
    x ∈ cubeLineEdge 2 2 i u ↔ u = x ∨ v = x := by
  rw [mem_cubeLineEdge_iff]
  refine ⟨fun hx ↦ ?_, fun h j hj ↦ h.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ (hdiff j hj).symm)⟩
  by_cases hxi : x i = u i
  · exact Or.inl (funext fun r ↦ if hr : r = i then hr ▸ hxi.symm else (hx r hr).symm)
  · have hxv : x i = v i := Fin.ext (by
      have h1 : (u i).1 ≠ (v i).1 := fun h ↦ hne (Fin.ext h)
      have h2 : (x i).1 ≠ (u i).1 := fun h ↦ hxi (Fin.ext h)
      omega)
    exact Or.inr (funext fun r ↦
      if hr : r = i then hr ▸ hxv.symm else (hdiff r hr).symm.trans (hx r hr).symm)

/-- Positive non-vacuity witness for `HasLooseHamiltonCycle`: `cubeHypergraph 2 2` (the `4`-cycle
hypergraph) admits a `2`-uniform loose Hamilton cycle of length `4`. -/
theorem cubeHypergraph_two_two_hasLooseHamiltonCycle :
    (cubeHypergraph 2 2).HasLooseHamiltonCycle 2 := by
  let v0 : Fin 2 → Fin 2 := ![0, 0]; let v1 : Fin 2 → Fin 2 := ![0, 1]
  let v2 : Fin 2 → Fin 2 := ![1, 1]; let v3 : Fin 2 → Fin 2 := ![1, 0]
  let vs : Fin 4 → (Fin 2 → Fin 2) := ![v0, v1, v2, v3]
  let es : Fin 4 → Set (Fin 2 → Fin 2) :=
    ![cubeLineEdge 2 2 1 v0, cubeLineEdge 2 2 0 v1, cubeLineEdge 2 2 1 v2, cubeLineEdge 2 2 0 v3]
  have hvinj : Function.Injective vs := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [vs] at h
    all_goals first | rfl | exact absurd (congrFun h 0) (by decide) |
      exact absurd (congrFun h 1) (by decide)
  have heinj : Function.Injective es := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp only [es] at h
    all_goals first | rfl |
      (have h' := (cubeLineEdge_eq_iff (k := 2) (by decide)).mp h;
        first | exact absurd h'.1 (by decide) | exact absurd (h'.2 0 (by decide)) (by decide) |
          exact absurd (h'.2 1 (by decide)) (by decide))
  refine ⟨4, {
    two_le_k := by decide, three_le_length := by decide
    vertices := vs, vertices_injective' := hvinj
    vertices_mem' := fun _ ↦ mem_cubeHypergraph_vertexSet 2 2 _
    edges := es, edges_injective' := heinj
    edges_mem' := fun j ↦ by
      fin_cases j <;> first
        | exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨by decide, 1, v0, rfl⟩
        | exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨by decide, 0, v1, rfl⟩
        | exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨by decide, 1, v2, rfl⟩
        | exact mem_cubeHypergraph_edgeSet_iff.mpr ⟨by decide, 0, v3, rfl⟩
    edge_eq' := fun j ↦ by
      fin_cases j <;> ext x <;> simp only [es, vs, Set.mem_range, Fin.exists_fin_two]
      · exact mem_cubeLineEdge_two_two_iff 1 v0 v1
          (fun r hr ↦ by fin_cases r <;> first | rfl | exact (hr rfl).elim) (by decide) x
      · exact mem_cubeLineEdge_two_two_iff 0 v1 v2
          (fun r hr ↦ by fin_cases r <;> first | rfl | exact (hr rfl).elim) (by decide) x
      · exact mem_cubeLineEdge_two_two_iff 1 v2 v3
          (fun r hr ↦ by fin_cases r <;> first | rfl | exact (hr rfl).elim) (by decide) x
      · exact mem_cubeLineEdge_two_two_iff 0 v3 v0
          (fun r hr ↦ by fin_cases r <;> first | rfl | exact (hr rfl).elim) (by decide) x
  }, ?_⟩
  ext x; simp only [LooseCycle.mem_vertexSet_iff, vs]; rw [cubeHypergraph_vertexSet]
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  rcases (show x 0 = 0 ∨ x 0 = 1 by omega) with h0 | h0 <;>
    rcases (show x 1 = 0 ∨ x 1 = 1 by omega) with h1 | h1
  · exact ⟨0, funext fun r ↦ by fin_cases r <;> simp [v0, h0, h1]⟩
  · exact ⟨1, funext fun r ↦ by fin_cases r <;> simp [v1, h0, h1]⟩
  · exact ⟨3, funext fun r ↦ by fin_cases r <;> simp [v3, h0, h1]⟩
  · exact ⟨2, funext fun r ↦ by fin_cases r <;> simp [v2, h0, h1]⟩

end Witnesses

end Hypergraph
