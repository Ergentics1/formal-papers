module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring

/-!
# Color Degrees, Punctured Stars, and Codegree Bounds in Linear Uniform Hypergraphs

Combinatorial degree, codegree, and neighborhood-growth estimates for list edge coloring on
`TauCeti.UniformHypergraph`:

1. **Color-incident hyperedges, color-vertex degrees, and conflict neighborhoods**:
   `colorIncEdges`, `colorDegree`, and `colorConflictNeighbors`, together with monotonicity in lists
   and edge sets, palette-support vanishing, and upper bounds `#(H.colorConflictNeighbors L e γ) ≤
   k * D` (sharpened to `k * (D - 1)` when `γ ∈ L e`).
2. **Linear hypergraph disjointness and intersection bounds**:
   pair-codegree bound `IsLinear.card_filter_both_mem_le_one`, punctured-star pairwise disjointness
   `IsLinear.pairwiseDisjoint_erase_incEdges`, neighbor-slice disjointness
   `IsLinear.pairwiseDisjoint_incEdges_erase_of_mem`, punctured-star external intersection bound
   `IsLinear.card_filter_incEdges_not_disjoint_erase_le`, common-neighbor bound
   `IsLinear.card_common_neighbors_le_mul` (`≤ k ^ 2` for disjoint edges), and finite union-defect
   subadditivity `sum_card_le_card_biUnion_add_mul`.
3. **Vertex-ball and edge-ball expansion bounds**:
   `setIncEdges` and `edgeVerts` with degree-controlled cardinality bounds for bounded-radius
   dependency neighborhoods, plus concrete evaluations on `fanoHypergraph`.

## Main declarations

- `TauCeti.UniformHypergraph.colorIncEdges`, `colorDegree`, `colorConflictNeighbors`,
  `card_colorConflictNeighbors_le`, `card_colorConflictNeighbors_le_mul_pred`.
- `TauCeti.UniformHypergraph.IsLinear.card_filter_both_mem_le_one`,
  `IsLinear.pairwiseDisjoint_erase_incEdges`,
  `IsLinear.pairwiseDisjoint_incEdges_erase_of_mem`,
  `IsLinear.card_filter_incEdges_not_disjoint_erase_le`,
  `IsLinear.card_filter_incEdges_not_disjoint_of_notMem_le`,
  `IsLinear.card_common_neighbors_le_mul`,
  `IsLinear.card_inter_colorConflictNeighbors_le`,
  `sum_card_le_card_biUnion_add_mul`.
- `TauCeti.UniformHypergraph.setIncEdges`, `edgeVerts`, `card_setIncEdges_le`, `card_edgeVerts_le`,
  `colorDegree_fanoHypergraph_const`.
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Color-Incident Hyperedges, Color Degrees, and Conflict Neighborhoods -/

section ColorDegreeAndConflicts

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- The finite set `{f ∈ H.incEdges v | γ ∈ L f}` of hyperedges of `H` incident to `v` whose list
`L f` contains color `γ`. -/
def colorIncEdges (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) :
    Finset (Finset V) :=
  (H.incEdges v).filter fun f ↦ γ ∈ L f

/-- Definitional unfolding of `TauCeti.UniformHypergraph.colorIncEdges`. -/
lemma colorIncEdges_def (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) :
    H.colorIncEdges L v γ = (H.incEdges v).filter fun f ↦ γ ∈ L f :=
  rfl

/-- Membership characterization of `H.colorIncEdges L v γ`. -/
@[simp, grind =]
theorem mem_colorIncEdges_iff {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {v : V} {γ : ℕ} {f : Finset V} :
    f ∈ H.colorIncEdges L v γ ↔ f ∈ H.edges ∧ v ∈ f ∧ γ ∈ L f := by
  rw [colorIncEdges_def, mem_filter, mem_incEdges_iff, and_assoc]

/-- Every color-incident hyperedge at `v` belongs to `H.incEdges v`. -/
theorem colorIncEdges_subset_incEdges (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (v : V) (γ : ℕ) : H.colorIncEdges L v γ ⊆ H.incEdges v :=
  filter_subset _ _

/-- Every color-incident hyperedge belongs to `H.edges`. -/
theorem colorIncEdges_subset_edges (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (v : V) (γ : ℕ) : H.colorIncEdges L v γ ⊆ H.edges := fun _ hf ↦
  (mem_colorIncEdges_iff.mp hf).1

/-- Monotonicity of `colorIncEdges` under pointwise list inclusion on `H.edges`. -/
theorem colorIncEdges_mono_list {H : UniformHypergraph k V} {L₁ L₂ : Finset V → Finset ℕ}
    (hL : ∀ f ∈ H.edges, L₁ f ⊆ L₂ f) (v : V) (γ : ℕ) :
    H.colorIncEdges L₁ v γ ⊆ H.colorIncEdges L₂ v γ := by
  intro f hf
  rcases mem_colorIncEdges_iff.mp hf with ⟨hfH, hvf, hγ⟩
  exact mem_colorIncEdges_iff.mpr ⟨hfH, hvf, hL f hfH hγ⟩

/-- Monotonicity of `colorIncEdges` under subhypergraph inclusion. -/
theorem colorIncEdges_mono_edges {H₁ H₂ : UniformHypergraph k V} (hH : H₁.edges ⊆ H₂.edges)
    (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) :
    H₁.colorIncEdges L v γ ⊆ H₂.colorIncEdges L v γ := by
  intro f hf
  rcases mem_colorIncEdges_iff.mp hf with ⟨hfH, hvf, hγ⟩
  exact mem_colorIncEdges_iff.mpr ⟨hH hfH, hvf, hγ⟩

/-- The color-vertex degree `d_{H, L}(v, γ) = #(H.colorIncEdges L v γ)`. -/
def colorDegree (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) : ℕ :=
  #(H.colorIncEdges L v γ)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.colorDegree`. -/
lemma colorDegree_def (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) :
    H.colorDegree L v γ = #(H.colorIncEdges L v γ) :=
  rfl

/-- `H.colorDegree L v γ` never exceeds the vertex degree `H.degree v`. -/
theorem colorDegree_le_degree (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (v : V) (γ : ℕ) : H.colorDegree L v γ ≤ H.degree v := by
  rw [colorDegree_def, degree_def]
  exact card_le_card (H.colorIncEdges_subset_incEdges L v γ)

/-- On a nonempty finite vertex type, `H.colorDegree L v γ ≤ H.maxDegree`. -/
theorem colorDegree_le_maxDegree [Fintype V] [Nonempty V] (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) : H.colorDegree L v γ ≤ H.maxDegree :=
  (H.colorDegree_le_degree L v γ).trans (H.degree_le_maxDegree v)

/-- Monotonicity of `colorDegree` under pointwise list inclusion on `H.edges`. -/
theorem colorDegree_mono_list {H : UniformHypergraph k V} {L₁ L₂ : Finset V → Finset ℕ}
    (hL : ∀ f ∈ H.edges, L₁ f ⊆ L₂ f) (v : V) (γ : ℕ) :
    H.colorDegree L₁ v γ ≤ H.colorDegree L₂ v γ :=
  card_le_card (colorIncEdges_mono_list hL v γ)

/-- Monotonicity of `colorDegree` under subhypergraph inclusion. -/
theorem colorDegree_mono_edges {H₁ H₂ : UniformHypergraph k V} (hH : H₁.edges ⊆ H₂.edges)
    (L : Finset V → Finset ℕ) (v : V) (γ : ℕ) :
    H₁.colorDegree L v γ ≤ H₂.colorDegree L v γ :=
  card_le_card (colorIncEdges_mono_edges hH L v γ)

/-- If `γ` does not appear in `(H.incEdges v).biUnion L`, then `H.colorDegree L v γ = 0`. -/
theorem colorDegree_eq_zero_of_notMem_biUnion {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {v : V} {γ : ℕ}
    (hγ : γ ∉ (H.incEdges v).biUnion L) : H.colorDegree L v γ = 0 := by
  rw [colorDegree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro f hf
  rcases mem_colorIncEdges_iff.mp hf with ⟨hfH, hvf, hγL⟩
  exact hγ (mem_biUnion.mpr ⟨f, mem_incEdges_iff.mpr ⟨hfH, hvf⟩, hγL⟩)

/-- The set `{f ∈ H.edges \ {e} | ¬ Disjoint e f ∧ γ ∈ L f}` of hyperedges conflicting with `e` on
color `γ`. -/
def colorConflictNeighbors (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (e : Finset V) (γ : ℕ) : Finset (Finset V) :=
  (H.edges.erase e).filter fun f ↦ ¬ Disjoint e f ∧ γ ∈ L f

/-- Definitional unfolding of `TauCeti.UniformHypergraph.colorConflictNeighbors`. -/
lemma colorConflictNeighbors_def (H : UniformHypergraph k V) (L : Finset V → Finset ℕ)
    (e : Finset V) (γ : ℕ) :
    H.colorConflictNeighbors L e γ =
      (H.edges.erase e).filter fun f ↦ ¬ Disjoint e f ∧ γ ∈ L f :=
  rfl

/-- Membership characterization of `H.colorConflictNeighbors L e γ`. -/
@[simp, grind =]
theorem mem_colorConflictNeighbors_iff {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {e f : Finset V} {γ : ℕ} :
    f ∈ H.colorConflictNeighbors L e γ ↔
      f ∈ H.edges ∧ f ≠ e ∧ ¬ Disjoint e f ∧ γ ∈ L f := by
  rw [colorConflictNeighbors_def, mem_filter, mem_erase]
  tauto

/-- An edge `e` never belongs to its own conflict neighborhood `H.colorConflictNeighbors L e γ`. -/
theorem notMem_colorConflictNeighbors_self (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (e : Finset V) (γ : ℕ) :
    e ∉ H.colorConflictNeighbors L e γ := by
  simp

/-- Decomposition of `H.colorConflictNeighbors L e γ` as the union over `v ∈ e` of punctured
color-incident stars `(H.colorIncEdges L v γ).erase e`. -/
theorem colorConflictNeighbors_eq_biUnion (H : UniformHypergraph k V)
    (L : Finset V → Finset ℕ) (e : Finset V) (γ : ℕ) :
    H.colorConflictNeighbors L e γ =
      e.biUnion fun v ↦ (H.colorIncEdges L v γ).erase e := by
  ext f
  simp only [mem_colorConflictNeighbors_iff, mem_biUnion, mem_erase, mem_colorIncEdges_iff,
    not_disjoint_iff]
  constructor
  · rintro ⟨hfH, hne, ⟨v, hve, hvf⟩, hγ⟩
    exact ⟨v, hve, hne, hfH, hvf, hγ⟩
  · rintro ⟨v, hve, hne, hfH, hvf, hγ⟩
    exact ⟨hfH, hne, ⟨v, hve, hvf⟩, hγ⟩

/-- If every vertex `v ∈ e` (`e ∈ H.edges`) has `H.colorDegree L v γ ≤ D`, then
`#(H.colorConflictNeighbors L e γ) ≤ k * D`. -/
theorem card_colorConflictNeighbors_le {H : UniformHypergraph k V} {L : Finset V → Finset ℕ}
    {e : Finset V} {γ D : ℕ} (he : e ∈ H.edges) (hD : ∀ v ∈ e, H.colorDegree L v γ ≤ D) :
    #(H.colorConflictNeighbors L e γ) ≤ k * D := by
  rw [colorConflictNeighbors_eq_biUnion]
  calc #(e.biUnion fun v ↦ (H.colorIncEdges L v γ).erase e)
      ≤ ∑ v ∈ e, #((H.colorIncEdges L v γ).erase e) := card_biUnion_le
    _ ≤ ∑ _v ∈ e, D := sum_le_sum fun v hv ↦
          (card_erase_le).trans (hD v hv)
    _ = k * D := by rw [sum_const, H.edge_card e he, smul_eq_mul]

/-- Sharpened conflict-neighbor bound when `γ ∈ L e`: removing `e` itself at each `v ∈ e` gives
`#(H.colorConflictNeighbors L e γ) ≤ k * (D - 1)`. -/
theorem card_colorConflictNeighbors_le_mul_pred {H : UniformHypergraph k V}
    {L : Finset V → Finset ℕ} {e : Finset V} {γ D : ℕ} (he : e ∈ H.edges) (hγ : γ ∈ L e)
    (hD : ∀ v ∈ e, H.colorDegree L v γ ≤ D) :
    #(H.colorConflictNeighbors L e γ) ≤ k * (D - 1) := by
  rw [colorConflictNeighbors_eq_biUnion]
  calc #(e.biUnion fun v ↦ (H.colorIncEdges L v γ).erase e)
      ≤ ∑ v ∈ e, #((H.colorIncEdges L v γ).erase e) := card_biUnion_le
    _ ≤ ∑ _v ∈ e, (D - 1) := sum_le_sum fun v hv ↦ by
          have he_mem : e ∈ H.colorIncEdges L v γ :=
            mem_colorIncEdges_iff.mpr ⟨he, hv, hγ⟩
          rw [card_erase_of_mem he_mem, ← colorDegree_def]
          exact Nat.sub_le_sub_right (hD v hv) 1
    _ = k * (D - 1) := by rw [sum_const, H.edge_card e he, smul_eq_mul]

end ColorDegreeAndConflicts

/-! ### 2. Linear Hypergraph Disjointness and Intersection Bounds -/

section LinearCodegreeBounds

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- In a linear hypergraph `H`, at most one hyperedge contains any pair of distinct vertices
`u ≠ v`. -/
theorem IsLinear.card_filter_both_mem_le_one {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {u v : V} (huv : u ≠ v) : #(H.edges.filter fun e ↦ u ∈ e ∧ v ∈ e) ≤ 1 := by
  refine card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
  by_contra hne
  rcases mem_filter.mp he₁ with ⟨he₁H, hu₁, hv₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂H, hu₂, hv₂⟩
  have hsub : ({u, v} : Finset V) ⊆ e₁ ∩ e₂ := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_inter.mpr ⟨hu₁, hu₂⟩
    · rw [mem_singleton.mp hx']
      exact mem_inter.mpr ⟨hv₁, hv₂⟩
  have h2 : 2 ≤ #(e₁ ∩ e₂) := by
    rw [← card_pair huv]
    exact card_le_card hsub
  have hle1 : #(e₁ ∩ e₂) ≤ 1 := hlin.card_inter_le_one he₁H he₂H hne
  omega

/-- **Punctured-star disjointness**: in a linear hypergraph `H`, the punctured hyperedges
`f.erase v` over `f ∈ H.incEdges v` are pairwise disjoint. -/
theorem IsLinear.pairwiseDisjoint_erase_incEdges {H : UniformHypergraph k V} (hlin : H.IsLinear)
    (v : V) : (H.incEdges v : Set (Finset V)).PairwiseDisjoint (fun f ↦ f.erase v) := by
  intro f₁ hf₁ f₂ hf₂ hne
  change Disjoint (f₁.erase v) (f₂.erase v)
  rw [disjoint_left]
  intro w hw₁ hw₂
  rcases mem_incEdges_iff.mp (mem_coe.mp hf₁) with ⟨hf₁H, hv₁⟩
  rcases mem_incEdges_iff.mp (mem_coe.mp hf₂) with ⟨hf₂H, hv₂⟩
  rcases mem_erase.mp hw₁ with ⟨hwv, hwf₁⟩
  have hwf₂ : w ∈ f₂ := (mem_erase.mp hw₂).2
  have hsub : ({v, w} : Finset V) ⊆ f₁ ∩ f₂ := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_inter.mpr ⟨hv₁, hv₂⟩
    · rw [mem_singleton.mp hx']
      exact mem_inter.mpr ⟨hwf₁, hwf₂⟩
  have h2 : 2 ≤ #(f₁ ∩ f₂) := by
    rw [← card_pair hwv.symm]
    exact card_le_card hsub
  have hle1 : #(f₁ ∩ f₂) ≤ 1 := hlin.card_inter_le_one hf₁H hf₂H hne
  omega

/-- **Neighbor-slice disjointness**: for any edge `e ∈ H.edges` of a linear hypergraph `H`, the
punctured incident slices `(H.incEdges u).erase e` over `u ∈ e` are pairwise disjoint. -/
theorem IsLinear.pairwiseDisjoint_incEdges_erase_of_mem {H : UniformHypergraph k V}
    (hlin : H.IsLinear) {e : Finset V} (he : e ∈ H.edges) :
    (e : Set V).PairwiseDisjoint (fun u ↦ (H.incEdges u).erase e) := by
  intro u₁ hu₁ u₂ hu₂ hne
  change Disjoint ((H.incEdges u₁).erase e) ((H.incEdges u₂).erase e)
  rw [disjoint_left]
  intro f hf₁ hf₂
  rcases mem_erase.mp hf₁ with ⟨hfe, hf₁_inc⟩
  have hf₂_inc : f ∈ H.incEdges u₂ := (mem_erase.mp hf₂).2
  rcases mem_incEdges_iff.mp hf₁_inc with ⟨hfH, hu₁f⟩
  have hu₂f : u₂ ∈ f := (mem_incEdges_iff.mp hf₂_inc).2
  have hsub : ({u₁, u₂} : Finset V) ⊆ e ∩ f := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_inter.mpr ⟨mem_coe.mp hu₁, hu₁f⟩
    · rw [mem_singleton.mp hx']
      exact mem_inter.mpr ⟨mem_coe.mp hu₂, hu₂f⟩
  have h2 : 2 ≤ #(e ∩ f) := by
    rw [← card_pair hne]
    exact card_le_card hsub
  have hle1 : #(e ∩ f) ≤ 1 := hlin.card_inter_le_one he hfH hfe.symm
  omega

/-- **Punctured-star external intersection bound**: for any vertex `v` in a linear hypergraph `H`
and any finite vertex subset `S : Finset V`, at most `#S` incident edges `f ∈ H.incEdges v` satisfy
`¬ Disjoint (f.erase v) S`. -/
theorem IsLinear.card_filter_incEdges_not_disjoint_erase_le {H : UniformHypergraph k V}
    (hlin : H.IsLinear) (v : V) (S : Finset V) :
    #((H.incEdges v).filter fun f ↦ ¬ Disjoint (f.erase v) S) ≤ #S := by
  let F := (H.incEdges v).filter fun f ↦ ¬ Disjoint (f.erase v) S
  have hpd : (F : Set (Finset V)).PairwiseDisjoint (fun f ↦ f.erase v ∩ S) := by
    intro f₁ hf₁ f₂ hf₂ hne
    have hdisj := hlin.pairwiseDisjoint_erase_incEdges v
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hf₁)).1)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hf₂)).1) hne
    exact Disjoint.mono inter_subset_left inter_subset_left hdisj
  have hsub : F.biUnion (fun f ↦ f.erase v ∩ S) ⊆ S := by
    intro x hx
    rcases mem_biUnion.mp hx with ⟨f, _, hxf⟩
    exact (mem_inter.mp hxf).2
  calc #F = ∑ _f ∈ F, 1 := by rw [sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ f ∈ F, #(f.erase v ∩ S) := by
          refine sum_le_sum fun f hf ↦ ?_
          obtain ⟨w, hw₁, hw₂⟩ := not_disjoint_iff.mp (mem_filter.mp hf).2
          exact card_pos.mpr ⟨w, mem_inter.mpr ⟨hw₁, hw₂⟩⟩
    _ = #(F.biUnion fun f ↦ f.erase v ∩ S) := (card_biUnion hpd).symm
    _ ≤ #S := card_le_card hsub

/-- When `v ∉ S`, at most `#S` edges incident to `v` in a linear hypergraph `H` intersect `S`. -/
theorem IsLinear.card_filter_incEdges_not_disjoint_of_notMem_le {H : UniformHypergraph k V}
    (hlin : H.IsLinear) {v : V} {S : Finset V} (hv : v ∉ S) :
    #((H.incEdges v).filter fun f ↦ ¬ Disjoint f S) ≤ #S := by
  refine (card_le_card fun f hf ↦ ?_).trans (hlin.card_filter_incEdges_not_disjoint_erase_le v S)
  rcases mem_filter.mp hf with ⟨hf_inc, hnd⟩
  obtain ⟨w, hwf, hwS⟩ := not_disjoint_iff.mp hnd
  have hwv : w ≠ v := fun hEq ↦ hv (hEq ▸ hwS)
  exact mem_filter.mpr ⟨hf_inc, not_disjoint_iff.mpr ⟨w, mem_erase.mpr ⟨hwv, hwf⟩, hwS⟩⟩

/-- **Common-neighbor bound for disjoint vertex sets**: in a linear hypergraph `H`, if
`Disjoint e₁ e₂`, at most `#e₁ * #e₂` hyperedges of `H` intersect both `e₁` and `e₂`. -/
theorem IsLinear.card_common_neighbors_le_mul {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {e₁ e₂ : Finset V} (hdisj : Disjoint e₁ e₂) :
    #(H.edges.filter fun h ↦ ¬ Disjoint e₁ h ∧ ¬ Disjoint e₂ h) ≤ #e₁ * #e₂ := by
  have hsub : (H.edges.filter fun h ↦ ¬ Disjoint e₁ h ∧ ¬ Disjoint e₂ h) ⊆
      (e₁ ×ˢ e₂).biUnion (fun p ↦ H.edges.filter fun h ↦ p.1 ∈ h ∧ p.2 ∈ h) := by
    intro h hh
    rcases mem_filter.mp hh with ⟨hhH, hnd₁, hnd₂⟩
    obtain ⟨u, hue₁, huh⟩ := not_disjoint_iff.mp hnd₁
    obtain ⟨w, hwe₂, hwh⟩ := not_disjoint_iff.mp hnd₂
    exact mem_biUnion.mpr ⟨(u, w), mem_product.mpr ⟨hue₁, hwe₂⟩,
      mem_filter.mpr ⟨hhH, huh, hwh⟩⟩
  calc #(H.edges.filter fun h ↦ ¬ Disjoint e₁ h ∧ ¬ Disjoint e₂ h)
      ≤ #((e₁ ×ˢ e₂).biUnion fun p ↦ H.edges.filter fun h ↦ p.1 ∈ h ∧ p.2 ∈ h) :=
          card_le_card hsub
    _ ≤ ∑ p ∈ e₁ ×ˢ e₂, #(H.edges.filter fun h ↦ p.1 ∈ h ∧ p.2 ∈ h) := card_biUnion_le
    _ ≤ ∑ _p ∈ e₁ ×ˢ e₂, 1 := by
          refine sum_le_sum fun p hp ↦ ?_
          rcases mem_product.mp hp with ⟨hp₁, hp₂⟩
          have hne : p.1 ≠ p.2 := fun hEq ↦ disjoint_left.mp hdisj hp₁ (hEq ▸ hp₂)
          exact hlin.card_filter_both_mem_le_one hne
    _ = #e₁ * #e₂ := by rw [sum_const, card_product, smul_eq_mul, mul_one]

/-- Two disjoint edges `e₁, e₂ ∈ H.edges` of a `k`-uniform linear hypergraph share at most `k ^ 2`
conflict neighbors on any color `γ`. -/
theorem IsLinear.card_inter_colorConflictNeighbors_le {H : UniformHypergraph k V}
    (hlin : H.IsLinear) {e₁ e₂ : Finset V} (he₁ : e₁ ∈ H.edges) (he₂ : e₂ ∈ H.edges)
    (hdisj : Disjoint e₁ e₂) (L : Finset V → Finset ℕ) (γ : ℕ) :
    #(H.colorConflictNeighbors L e₁ γ ∩ H.colorConflictNeighbors L e₂ γ) ≤ k ^ 2 := by
  have hsub : H.colorConflictNeighbors L e₁ γ ∩ H.colorConflictNeighbors L e₂ γ ⊆
      H.edges.filter (fun h ↦ ¬ Disjoint e₁ h ∧ ¬ Disjoint e₂ h) := by
    intro h hh
    rcases mem_inter.mp hh with ⟨hh₁, hh₂⟩
    rcases mem_colorConflictNeighbors_iff.mp hh₁ with ⟨hhH, _, hnd₁, _⟩
    rcases mem_colorConflictNeighbors_iff.mp hh₂ with ⟨_, _, hnd₂, _⟩
    exact mem_filter.mpr ⟨hhH, hnd₁, hnd₂⟩
  calc #(H.colorConflictNeighbors L e₁ γ ∩ H.colorConflictNeighbors L e₂ γ)
      ≤ #(H.edges.filter fun h ↦ ¬ Disjoint e₁ h ∧ ¬ Disjoint e₂ h) := card_le_card hsub
    _ ≤ #e₁ * #e₂ := hlin.card_common_neighbors_le_mul hdisj
    _ = k ^ 2 := by rw [H.edge_card e₁ he₁, H.edge_card e₂ he₂, sq]

/-- Finite union-defect subadditivity: if every pair of distinct indices `i ≠ j` in `S` satisfies
`#(A i ∩ A j) ≤ B`, then `∑ i ∈ S, #(A i) ≤ #(S.biUnion A) + #S * (#S - 1) * B`. -/
theorem sum_card_le_card_biUnion_add_mul {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (A : ι → Finset α) {B : ℕ}
    (hB : ∀ ⦃i⦄, i ∈ S → ∀ ⦃j⦄, j ∈ S → i ≠ j → #(A i ∩ A j) ≤ B) :
    ∑ i ∈ S, #(A i) ≤ #(S.biUnion A) + #S * (#S - 1) * B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T haT ih =>
    have hBT : ∀ ⦃i⦄, i ∈ T → ∀ ⦃j⦄, j ∈ T → i ≠ j → #(A i ∩ A j) ≤ B :=
      fun _ hi _ hj hne ↦ hB (mem_insert_of_mem hi) (mem_insert_of_mem hj) hne
    have hih := ih hBT
    rw [sum_insert haT, biUnion_insert, card_insert_of_notMem haT, Nat.add_sub_cancel]
    have hunion : #(A a ∩ T.biUnion A) + #(A a ∪ T.biUnion A) = #(A a) + #(T.biUnion A) :=
      card_inter_add_card_union (A a) (T.biUnion A)
    have hinter_le : #(A a ∩ T.biUnion A) ≤ #T * B := by
      rw [inter_biUnion]
      calc #(T.biUnion fun b ↦ A a ∩ A b)
          ≤ ∑ b ∈ T, #(A a ∩ A b) := card_biUnion_le
        _ ≤ ∑ _b ∈ T, B := sum_le_sum fun b hb ↦
              hB (mem_insert_self a T) (mem_insert_of_mem hb) (ne_of_mem_of_not_mem hb haT).symm
        _ = #T * B := by rw [sum_const, smul_eq_mul]
    have hmul : #T * (#T - 1) * B + #T * B ≤ (#T + 1) * #T * B := by
      have hnat : #T * (#T - 1) + #T ≤ (#T + 1) * #T := by
        rcases Nat.eq_zero_or_pos #T with h0 | hpos
        · simp [h0]
        · calc #T * (#T - 1) + #T
              ≤ #T * (#T - 1) + 2 * #T := by omega
            _ = #T * (#T - 1 + 2) := by ring
            _ = (#T + 1) * #T := by
                  have hsub : #T - 1 + 2 = #T + 1 := by omega
                  rw [hsub, mul_comm]
      calc #T * (#T - 1) * B + #T * B
          = (#T * (#T - 1) + #T) * B := by ring
        _ ≤ (#T + 1) * #T * B := Nat.mul_le_mul_right B hnat
    omega

end LinearCodegreeBounds

/-! ### 3. Vertex-Ball and Edge-Ball Expansion Bounds and Ground Checks -/

section BallBoundsAndWitnesses

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- The set `U.biUnion H.incEdges` of hyperedges of `H` incident to at least one vertex in `U`. -/
def setIncEdges (H : UniformHypergraph k V) (U : Finset V) : Finset (Finset V) :=
  U.biUnion H.incEdges

/-- Definitional unfolding of `TauCeti.UniformHypergraph.setIncEdges`. -/
lemma setIncEdges_def (H : UniformHypergraph k V) (U : Finset V) :
    H.setIncEdges U = U.biUnion H.incEdges :=
  rfl

/-- Membership characterization of `H.setIncEdges U`. -/
@[simp, grind =]
theorem mem_setIncEdges_iff {H : UniformHypergraph k V} {U e : Finset V} :
    e ∈ H.setIncEdges U ↔ e ∈ H.edges ∧ ¬ Disjoint U e := by
  rw [setIncEdges_def, mem_biUnion, not_disjoint_iff]
  simp only [mem_incEdges_iff]
  constructor
  · rintro ⟨u, huU, heH, hue⟩
    exact ⟨heH, u, huU, hue⟩
  · rintro ⟨heH, u, huU, hue⟩
    exact ⟨u, huU, heH, hue⟩

/-- Every hyperedge in `H.setIncEdges U` belongs to `H.edges`. -/
theorem setIncEdges_subset_edges (H : UniformHypergraph k V) (U : Finset V) :
    H.setIncEdges U ⊆ H.edges := fun _ he ↦ (mem_setIncEdges_iff.mp he).1

/-- Monotonicity of `H.setIncEdges U` in `U`. -/
theorem setIncEdges_mono {H : UniformHypergraph k V} {U₁ U₂ : Finset V} (h : U₁ ⊆ U₂) :
    H.setIncEdges U₁ ⊆ H.setIncEdges U₂ :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- Degree-controlled cardinality bound: `#(H.setIncEdges U) ≤ #U * H.maxDegree`. -/
theorem card_setIncEdges_le [Fintype V] [Nonempty V] (H : UniformHypergraph k V) (U : Finset V) :
    #(H.setIncEdges U) ≤ #U * H.maxDegree := by
  rw [setIncEdges_def]
  calc #(U.biUnion H.incEdges)
      ≤ ∑ u ∈ U, #(H.incEdges u) := card_biUnion_le
    _ ≤ ∑ _u ∈ U, H.maxDegree := sum_le_sum fun u _ ↦ by
          rw [← degree_def]
          exact H.degree_le_maxDegree u
    _ = #U * H.maxDegree := by rw [sum_const, smul_eq_mul]

/-- The union `E.biUnion id` of vertices covered by a finite set of hyperedges `E`. -/
def edgeVerts (E : Finset (Finset V)) : Finset V :=
  E.biUnion id

/-- Definitional unfolding of `TauCeti.UniformHypergraph.edgeVerts`. -/
lemma edgeVerts_def (E : Finset (Finset V)) : edgeVerts E = E.biUnion id :=
  rfl

/-- Membership characterization of `edgeVerts E`. -/
@[simp, grind =]
theorem mem_edgeVerts_iff {E : Finset (Finset V)} {v : V} :
    v ∈ edgeVerts E ↔ ∃ e ∈ E, v ∈ e := by
  simp [edgeVerts_def]

/-- Monotonicity of `edgeVerts` under hyperedge-set inclusion. -/
theorem edgeVerts_mono {E₁ E₂ : Finset (Finset V)} (h : E₁ ⊆ E₂) :
    edgeVerts E₁ ⊆ edgeVerts E₂ :=
  biUnion_subset_biUnion_of_subset_left _ h

/-- For `E ⊆ H.edges` in a `k`-uniform hypergraph, `#(edgeVerts E) ≤ #E * k`. -/
theorem card_edgeVerts_le {H : UniformHypergraph k V} {E : Finset (Finset V)}
    (hE : E ⊆ H.edges) : #(edgeVerts E) ≤ #E * k := by
  rw [edgeVerts_def]
  calc #(E.biUnion id)
      ≤ ∑ e ∈ E, #e := card_biUnion_le
    _ = ∑ _e ∈ E, k := sum_congr rfl fun e he ↦ H.edge_card e (hE he)
    _ = #E * k := by rw [sum_const, smul_eq_mul]

/-- Concrete witness on `fanoHypergraph`: under a constant list `range ℓ`, every vertex `v` and
color `γ < ℓ` has exact `colorDegree = 3`. -/
theorem colorDegree_fanoHypergraph_const {ℓ γ : ℕ} (hγ : γ < ℓ) (v : Fin 7) :
    fanoHypergraph.colorDegree (fun _ ↦ range ℓ) v γ = 3 := by
  have heq : fanoHypergraph.colorIncEdges (fun _ ↦ range ℓ) v γ = fanoHypergraph.incEdges v := by
    ext f
    simp [mem_range.mpr hγ]
  rw [colorDegree_def, heq, ← degree_def, degree_fanoHypergraph]

end BallBoundsAndWitnesses

end TauCeti.UniformHypergraph
