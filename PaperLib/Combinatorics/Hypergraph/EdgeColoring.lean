module

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import PaperLib.Combinatorics.Hypergraph.Defs
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.Uniform

import Mathlib.Algebra.Field.ZMod

/-!
# Linear Uniform Hypergraphs, Edge Colorings, List Chromatic Indices, and Affine Designs

Linearity, matching cardinality bounds, proper and list edge colorings, `chromaticIndex`,
`listChromaticIndex`, greedy and base bounds, line-graph bridges to `Hypergraph`, canonical
`d`-regular linear `k`-uniform hypergraphs `affineLineHypergraph`, and Fano / `K_3` witnesses.

## Main declarations

- `TauCeti.UniformHypergraph.isLinear_iff`, `IsLinear.subset`, `isLinear_mapEquiv_iff`,
  `isLinear_iff_toHypergraph`, `toHypergraph_isLinear_iff`,
  `card_biUnion_of_pairwiseDisjoint`, `card_sdiff_biUnion_of_pairwiseDisjoint`,
  `mul_card_le_card_of_pairwiseDisjoint`, `one_le_maxDegree`, `maxDegree_le_card_edges`.
- `TauCeti.UniformHypergraph.IsProperEdgeColoring`, `IsEdgeColorable`, `chromaticIndex`,
  `IsListEdgeColoring`, `IsEdgeListColorable`, `listChromaticIndex`,
  `exists_isEdgeMatching_card_ge_of_listChromaticIndex`,
  `listChromaticIndex_le_one_of_maxDegree_le_one`, `listChromaticIndex_le_one_of_k_le_one`,
  `listChromaticIndex_le_greedy`.
- `Hypergraph.IsProperEdgeColoring`, `Hypergraph.IsEdgeColorable`, `Hypergraph.chromaticIndex`,
  `Hypergraph.IsListEdgeColoring`, `Hypergraph.IsEdgeListColorable`,
  `Hypergraph.listChromaticIndex`, `TauCeti.UniformHypergraph.edgesEquivToHypergraph`,
  `TauCeti.UniformHypergraph.toHypergraph_chromaticIndex`,
  `TauCeti.UniformHypergraph.toHypergraph_listChromaticIndex`.
- `TauCeti.UniformHypergraph.affineLine`, `affineLineHypergraph`, `isLinear_affineLineHypergraph`,
  `degree_affineLineHypergraph`, `card_edges_affineLineHypergraph`,
  `exists_perfect_matching_affineLineHypergraph`, `exists_regular_linear_uniformHypergraph`.
- `TauCeti.UniformHypergraph.fanoHypergraph`, `chromaticIndex_fanoHypergraph`,
  `listChromaticIndex_fanoHypergraph`, `maxDegree_lt_listChromaticIndex_fanoHypergraph`,
  `chromaticIndex_complete_two_fin_three`, `listChromaticIndex_complete_two_fin_three`.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Linearity, Matching Cardinalities, and Degree Bounds -/

section LinearityAndMatchings

variable {k : ℕ} {U V : Type*}

/-- Characterization of `TauCeti.UniformHypergraph.IsLinear`. -/
@[simp, grind =] theorem isLinear_iff [DecidableEq V] {H : UniformHypergraph k V} :
    H.IsLinear ↔
      ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → #(e₁ ∩ e₂) ≤ 1 :=
  isLinear_iff_card_inter_le_one

/-- Any subhypergraph of a linear `k`-uniform hypergraph is linear. -/
theorem IsLinear.subset {H₁ H₂ : UniformHypergraph k V} (h : H₂.IsLinear)
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsLinear :=
  h.of_edges_subset hsub

/-- Equivalence pushforward preserves and reflects linearity. -/
theorem isLinear_mapEquiv_iff (φ : U ≃ V)
    (H : UniformHypergraph k U) : (H.mapEquiv φ).IsLinear ↔ H.IsLinear :=
  ⟨fun h ↦ by simpa using h.mapEquiv φ.symm, fun h ↦ h.mapEquiv φ⟩

/-- Linearity of `H` is equivalent to linearity of `H.toHypergraph`. -/
theorem isLinear_iff_toHypergraph (H : UniformHypergraph k V) :
    H.IsLinear ↔ H.toHypergraph.IsLinear := isLinear_toHypergraph_iff.symm

/-- Linearity of `H.toHypergraph` is equivalent to linearity of `H`. -/
theorem toHypergraph_isLinear_iff (H : UniformHypergraph k V) :
    H.toHypergraph.IsLinear ↔ H.IsLinear := isLinear_toHypergraph_iff

/-- A matching `M ⊆ H.edges` in a `k`-uniform hypergraph covers `k * #M` vertices. -/
theorem card_biUnion_of_pairwiseDisjoint [DecidableEq V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ⊆ H.edges)
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) : #(M.biUnion id) = k * #M := by
  rw [Finset.card_biUnion hdisj]; simp only [id_eq]
  rw [Finset.sum_congr rfl fun e he ↦ H.edge_card e (hM he), Finset.sum_const, smul_eq_mul,
    mul_comm]

/-- On a finite vertex type `V`, a matching `M ⊆ H.edges` leaves `Fintype.card V - k * #M`
vertices uncovered. -/
theorem card_sdiff_biUnion_of_pairwiseDisjoint [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {M : Finset (Finset V)} (hM : M ⊆ H.edges)
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) :
    #(Finset.univ \ M.biUnion id) = Fintype.card V - k * #M := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_biUnion_of_pairwiseDisjoint hM hdisj]

/-- On a finite vertex type `V`, any matching `M ⊆ H.edges` satisfies `k * #M ≤ Fintype.card V`. -/
theorem mul_card_le_card_of_pairwiseDisjoint [Fintype V] {H : UniformHypergraph k V}
    {M : Finset (Finset V)} (hM : M ⊆ H.edges)
    (hdisj : (M : Set (Finset V)).PairwiseDisjoint id) : k * #M ≤ Fintype.card V := by
  classical
  rw [← card_biUnion_of_pairwiseDisjoint hM hdisj]; exact Finset.card_le_univ _

/-- Any `k`-uniform hypergraph (`1 ≤ k`) with at least one edge on a nonempty finite vertex type
has `1 ≤ H.maxDegree`. -/
theorem one_le_maxDegree [Fintype V] [Nonempty V] [DecidableEq V] {H : UniformHypergraph k V}
    (hne : H.edges.Nonempty) (hk : 1 ≤ k) : 1 ≤ H.maxDegree := by
  obtain ⟨e, he⟩ := hne
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card e he]; omega)
  exact (show 1 ≤ H.degree v from
    by rw [degree_def]; exact Finset.card_pos.mpr ⟨e, mem_incEdges_iff.mpr ⟨he, hv⟩⟩).trans
    (H.degree_le_maxDegree v)

/-- On a nonempty finite vertex type `V`, `H.maxDegree ≤ #H.edges`. -/
theorem maxDegree_le_card_edges [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) : H.maxDegree ≤ #H.edges :=
  H.maxDegree_le_of_forall_degree_le fun v ↦ by
    rw [degree_def, incEdges_def]; exact Finset.card_le_card (Finset.filter_subset _ _)

end LinearityAndMatchings

/-! ### 2. Proper Edge Colorings, List Edge Colorings, and Chromatic Indices -/

section EdgeColoringDefs

variable {k : ℕ} {U V α β : Type*}

private lemma exists_listColoring_of_lt_nbrs {γ : Type*} {R : γ → γ → Prop}
    (hRsymm : ∀ ⦃x y⦄, R x y → R y x) (S : Finset γ) (L : γ → Finset ℕ)
    (hdeg : ∀ x ∈ S, ∃ N : Finset γ, (∀ y ∈ S, y ≠ x → R x y → y ∈ N) ∧ #N < #(L x)) :
    ∃ c : γ → ℕ, (∀ x ∈ S, c x ∈ L x) ∧
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, x₁ ≠ x₂ → R x₁ x₂ → c x₁ ≠ c x₂ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp, by simp⟩
  | @insert x S hxS ih =>
    obtain ⟨c, hcL, hcprop⟩ := ih fun y hy ↦
      let ⟨N, hN, hNlt⟩ := hdeg y (Finset.mem_insert_of_mem hy)
      ⟨N, fun z hz hzy hR ↦ hN z (Finset.mem_insert_of_mem hz) hzy hR, hNlt⟩
    obtain ⟨N, hN, hNlt⟩ := hdeg x (Finset.mem_insert_self x S)
    let bad : Finset ℕ := (S.filter fun y ↦ y ∈ N).image c
    have hbad_lt : #bad < #(L x) := (Finset.card_image_le.trans
      (Finset.card_le_card fun y hy ↦ (Finset.mem_filter.mp hy).2)).trans_lt hNlt
    obtain ⟨col, hcol⟩ : (L x \ bad).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨hcolL, hcol_bad⟩ := Finset.mem_sdiff.mp hcol
    refine ⟨Function.update c x col, fun y hy ↦ (Finset.mem_insert.mp hy).elim
      (fun h ↦ by simp [h, hcolL]) (fun hyS ↦ by simp [ne_of_mem_of_not_mem hyS hxS, hcL y hyS]),
      fun x₁ hx₁ x₂ hx₂ hne hR ↦ ?_⟩
    rcases Finset.mem_insert.mp hx₁ with rfl | hx₁S <;>
      rcases Finset.mem_insert.mp hx₂ with rfl | hx₂S
    · exact (hne rfl).elim
    · simp only [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hx₂S hxS)]
      exact fun hEq ↦ hcol_bad (Finset.mem_image.mpr ⟨x₂, Finset.mem_filter.mpr
        ⟨hx₂S, hN x₂ (Finset.mem_insert_of_mem hx₂S) hne.symm hR⟩, hEq.symm⟩)
    · simp only [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hx₁S hxS)]
      exact fun hEq ↦ hcol_bad (Finset.mem_image.mpr ⟨x₁, Finset.mem_filter.mpr
        ⟨hx₁S, hN x₁ (Finset.mem_insert_of_mem hx₁S) hne (hRsymm hR)⟩, hEq⟩)
    · simp only [Function.update_of_ne (ne_of_mem_of_not_mem hx₁S hxS),
        Function.update_of_ne (ne_of_mem_of_not_mem hx₂S hxS)]
      exact hcprop x₁ hx₁S x₂ hx₂S hne hR

/-- An edge map `c : Finset V → α` is a **proper edge coloring** of `H` if distinct intersecting
edges of `H` receive distinct colors. -/
def IsProperEdgeColoring (H : UniformHypergraph k V) (c : Finset V → α) : Prop :=
  ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → ¬ Disjoint e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsProperEdgeColoring`. -/
lemma isProperEdgeColoring_def (H : UniformHypergraph k V) (c : Finset V → α) :
    H.IsProperEdgeColoring c ↔
      ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → ¬ Disjoint e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsProperEdgeColoring`. -/
@[simp, grind =] theorem isProperEdgeColoring_iff {H : UniformHypergraph k V} {c : Finset V → α} :
    H.IsProperEdgeColoring c ↔
      ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → ¬ Disjoint e₁ e₂ → c e₁ ≠ c e₂ :=
  Iff.rfl

/-- Every edge map is a proper edge coloring of the empty hypergraph. -/
theorem isProperEdgeColoring_empty (c : Finset V → α) : (empty k V).IsProperEdgeColoring c := by
  simp

/-- Restricting a proper edge coloring to a subhypergraph preserves properness. -/
theorem IsProperEdgeColoring.subset {H₁ H₂ : UniformHypergraph k V} {c : Finset V → α}
    (hc : H₂.IsProperEdgeColoring c) (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.IsProperEdgeColoring c := fun _ he₁ _ he₂ hne hnd ↦ hc (hsub he₁) (hsub he₂) hne hnd

/-- Post-composing a proper edge coloring with an injective map preserves properness. -/
theorem IsProperEdgeColoring.comp_of_injective {H : UniformHypergraph k V} {c : Finset V → α}
    (hc : H.IsProperEdgeColoring c) {f : α → β} (hf : Function.Injective f) :
    H.IsProperEdgeColoring (f ∘ c) := fun _ he₁ _ he₂ hne hnd hEq ↦ hc he₁ he₂ hne hnd (hf hEq)

/-- Transporting a proper edge coloring along a vertex equivalence `φ : U ≃ V`. -/
theorem IsProperEdgeColoring.mapEquiv {H : UniformHypergraph k U} {c : Finset U → α}
    (hc : H.IsProperEdgeColoring c) (φ : U ≃ V) :
    (H.mapEquiv φ).IsProperEdgeColoring (fun e ↦ c (e.map φ.symm.toEmbedding)) := by
  intro e₁ he₁ e₂ he₂ hne hnd
  refine hc (mem_mapEquiv_edges_iff.mp he₁) (mem_mapEquiv_edges_iff.mp he₂)
    (fun h ↦ hne ((Finset.mapEmbedding φ.symm.toEmbedding).injective h)) ?_
  obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnd
  exact Finset.not_disjoint_iff.mpr
    ⟨φ.symm v, Finset.mem_map_of_mem _ hv₁, Finset.mem_map_of_mem _ hv₂⟩

/-- Every color class `H.edges.filter (fun e ↦ c e = i)` of a proper edge coloring is a
matching. -/
theorem IsProperEdgeColoring.pairwiseDisjoint_fiber [DecidableEq α] {H : UniformHypergraph k V}
    {c : Finset V → α} (hc : H.IsProperEdgeColoring c) (i : α) :
    ((H.edges.filter (fun e ↦ c e = i) : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      id := by
  intro e₁ he₁ e₂ he₂ hne
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp he₁) with ⟨he₁H, hc₁⟩
  rcases Finset.mem_filter.mp (Finset.mem_coe.mp he₂) with ⟨he₂H, hc₂⟩
  exact by_contra fun hnd ↦ hc he₁H he₂H hne hnd (hc₁.trans hc₂.symm)

/-- Pigeonhole matching lemma: every proper `ℓ`-edge coloring (`1 ≤ ℓ`) contains a color-class
matching `M ⊆ H.edges` satisfying `#H.edges ≤ ℓ * #M`. -/
theorem IsProperEdgeColoring.exists_pairwiseDisjoint_card_le {H : UniformHypergraph k V} {ℓ : ℕ}
    {c : Finset V → Fin ℓ} (hc : H.IsProperEdgeColoring c) (hℓ : 1 ≤ ℓ) :
    ∃ M ⊆ H.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧ #H.edges ≤ ℓ * #M := by
  by_contra! hlt
  have hsum_lt : ∑ i : Fin ℓ, ℓ * #(H.edges.filter fun e ↦ c e = i) < ∑ _i : Fin ℓ, #H.edges :=
    Finset.sum_lt_sum (fun i _ ↦ (hlt _ (Finset.filter_subset _ _)
      (hc.pairwiseDisjoint_fiber i)).le) ⟨⟨0, hℓ⟩, Finset.mem_univ _,
      hlt _ (Finset.filter_subset _ _) (hc.pairwiseDisjoint_fiber ⟨0, hℓ⟩)⟩
  have hfib : ∑ i : Fin ℓ, #(H.edges.filter fun e ↦ c e = i) = #H.edges := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using
      (Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [← Finset.mul_sum, hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_comm] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- A `k`-uniform hypergraph `H` is **`ℓ`-edge-colorable** if there is a proper edge coloring
`c : Finset V → ℕ` with `c e < ℓ` for all `e ∈ H.edges`. -/
def IsEdgeColorable (H : UniformHypergraph k V) (ℓ : ℕ) : Prop :=
  ∃ c : Finset V → ℕ, (∀ e ∈ H.edges, c e < ℓ) ∧ H.IsProperEdgeColoring c

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsEdgeColorable`. -/
lemma isEdgeColorable_def (H : UniformHypergraph k V) (ℓ : ℕ) :
    H.IsEdgeColorable ℓ ↔
      ∃ c : Finset V → ℕ, (∀ e ∈ H.edges, c e < ℓ) ∧ H.IsProperEdgeColoring c := Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsEdgeColorable`. -/
@[grind =] theorem isEdgeColorable_iff {H : UniformHypergraph k V} {ℓ : ℕ} :
    H.IsEdgeColorable ℓ ↔
      ∃ c : Finset V → ℕ, (∀ e ∈ H.edges, c e < ℓ) ∧ H.IsProperEdgeColoring c := Iff.rfl

/-- For `1 ≤ ℓ`, `H.IsEdgeColorable ℓ` iff `H` admits a proper edge coloring into `Fin ℓ`. -/
theorem isEdgeColorable_iff_exists_fin {H : UniformHypergraph k V} {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    H.IsEdgeColorable ℓ ↔ ∃ c : Finset V → Fin ℓ, H.IsProperEdgeColoring c := by
  classical
  refine ⟨fun ⟨c, hc_lt, hc⟩ ↦
      ⟨fun e ↦ if he : e ∈ H.edges then ⟨c e, hc_lt e he⟩ else ⟨0, hℓ⟩,
        fun e₁ he₁ e₂ he₂ hne hnd hEq ↦ ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨fun e ↦ (c e).1, fun e _ ↦ (c e).2,
      fun _ he₁ _ he₂ hne hnd hEq ↦ hc he₁ he₂ hne hnd (Fin.ext hEq)⟩⟩
  simp only [dite_eq_left he₁, dite_eq_left he₂] at hEq
  exact hc he₁ he₂ hne hnd (congrArg Fin.val hEq)

/-- Monotonicity of `IsEdgeColorable` in the number of colors. -/
theorem IsEdgeColorable.mono {H : UniformHypergraph k V} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hc : H.IsEdgeColorable ℓ₁) : H.IsEdgeColorable ℓ₂ :=
  let ⟨c, hlt, hp⟩ := hc; ⟨c, fun e he ↦ lt_of_lt_of_le (hlt e he) h, hp⟩

/-- Restricting an edge-colorable hypergraph to a subhypergraph preserves `IsEdgeColorable`. -/
theorem IsEdgeColorable.subset {H₁ H₂ : UniformHypergraph k V} {ℓ : ℕ}
    (hc : H₂.IsEdgeColorable ℓ) (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsEdgeColorable ℓ :=
  let ⟨c, hlt, hp⟩ := hc; ⟨c, fun e he ↦ hlt e (hsub he), hp.subset hsub⟩

/-- A `k`-uniform hypergraph is always `#H.edges`-edge-colorable. -/
theorem isEdgeColorable_card_edges (H : UniformHypergraph k V) : H.IsEdgeColorable #H.edges := by
  classical
  let φ := H.edges.equivFin
  refine ⟨fun e ↦ if he : e ∈ H.edges then (φ ⟨e, he⟩).1 else 0,
    fun e he ↦ by simp only [dite_eq_left he]; exact (φ ⟨e, he⟩).2,
    fun e₁ he₁ e₂ he₂ hne _ hEq ↦ ?_⟩
  simp only [dite_eq_left he₁, dite_eq_left he₂] at hEq
  exact hne (congrArg Subtype.val (φ.injective (Fin.ext hEq)))

private lemma isEdgeColorable_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) {ℓ : ℕ}
    (hc : H.IsEdgeColorable ℓ) : (H.mapEquiv φ).IsEdgeColorable ℓ :=
  let ⟨c, hlt, hp⟩ := hc
  ⟨fun e ↦ c (e.map φ.symm.toEmbedding), fun _ he ↦ hlt _ (mem_mapEquiv_edges_iff.mp he),
    hp.mapEquiv φ⟩

/-- The **chromatic index** `χ'(H)` of a `k`-uniform hypergraph `H`. -/
noncomputable def chromaticIndex (H : UniformHypergraph k V) : ℕ :=
  sInf {ℓ : ℕ | H.IsEdgeColorable ℓ}

/-- Definitional unfolding of `TauCeti.UniformHypergraph.chromaticIndex`. -/
lemma chromaticIndex_def (H : UniformHypergraph k V) :
    H.chromaticIndex = sInf {ℓ : ℕ | H.IsEdgeColorable ℓ} := rfl

/-- The chromatic index `H.chromaticIndex` is attained by `H.IsEdgeColorable`. -/
theorem isEdgeColorable_chromaticIndex (H : UniformHypergraph k V) :
    H.IsEdgeColorable H.chromaticIndex :=
  Nat.sInf_mem (s := {ℓ : ℕ | H.IsEdgeColorable ℓ}) ⟨#H.edges, H.isEdgeColorable_card_edges⟩

/-- `H.chromaticIndex ≤ ℓ` if and only if `H` is `ℓ`-edge-colorable. -/
theorem chromaticIndex_le_iff {H : UniformHypergraph k V} {ℓ : ℕ} :
    H.chromaticIndex ≤ ℓ ↔ H.IsEdgeColorable ℓ :=
  ⟨fun h ↦ H.isEdgeColorable_chromaticIndex.mono h, fun h ↦ Nat.sInf_le h⟩

/-- The chromatic index of `H` is at most `#H.edges`. -/
theorem chromaticIndex_le_card_edges (H : UniformHypergraph k V) : H.chromaticIndex ≤ #H.edges :=
  chromaticIndex_le_iff.mpr H.isEdgeColorable_card_edges

/-- The empty `k`-uniform hypergraph has chromatic index `0`. -/
@[simp] theorem chromaticIndex_empty (k : ℕ) (V : Type*) : (empty k V).chromaticIndex = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [edges_empty] using (empty k V).chromaticIndex_le_card_edges)

/-- Every nonempty-edge `k`-uniform hypergraph has `1 ≤ H.chromaticIndex`. -/
theorem one_le_chromaticIndex {H : UniformHypergraph k V} (hne : H.edges.Nonempty) :
    1 ≤ H.chromaticIndex := by
  by_contra! hlt
  obtain ⟨c, hlt0, -⟩ := (Nat.le_zero.mp (Nat.lt_one_iff.mp hlt).le) ▸
    H.isEdgeColorable_chromaticIndex
  exact absurd (hlt0 hne.choose hne.choose_spec) (Nat.not_lt_zero _)

/-- Monotonicity of `chromaticIndex` under hyperedge inclusion. -/
theorem chromaticIndex_mono_subset {H₁ H₂ : UniformHypergraph k V} (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.chromaticIndex ≤ H₂.chromaticIndex :=
  chromaticIndex_le_iff.mpr (H₂.isEdgeColorable_chromaticIndex.subset hsub)

/-- Equivalence pushforward preserves the chromatic index. -/
theorem chromaticIndex_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) :
    (H.mapEquiv φ).chromaticIndex = H.chromaticIndex := by
  refine le_antisymm
    (chromaticIndex_le_iff.mpr (isEdgeColorable_mapEquiv φ H H.isEdgeColorable_chromaticIndex)) ?_
  have hback := isEdgeColorable_mapEquiv φ.symm (H.mapEquiv φ)
    (H.mapEquiv φ).isEdgeColorable_chromaticIndex
  rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id] at hback
  exact chromaticIndex_le_iff.mpr hback

/-- An edge map `c : Finset V → α` is a **proper `L`-list edge coloring** of `H` if `c e ∈ L e`
for all `e ∈ H.edges` and `c` is a proper edge coloring of `H`. -/
def IsListEdgeColoring (H : UniformHypergraph k V) (L : Finset V → Finset α)
    (c : Finset V → α) : Prop := (∀ e ∈ H.edges, c e ∈ L e) ∧ H.IsProperEdgeColoring c

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsListEdgeColoring`. -/
lemma isListEdgeColoring_def (H : UniformHypergraph k V) (L : Finset V → Finset α)
    (c : Finset V → α) :
    H.IsListEdgeColoring L c ↔ (∀ e ∈ H.edges, c e ∈ L e) ∧ H.IsProperEdgeColoring c := Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsListEdgeColoring`. -/
@[simp, grind =] theorem isListEdgeColoring_iff {H : UniformHypergraph k V}
    {L : Finset V → Finset α} {c : Finset V → α} :
    H.IsListEdgeColoring L c ↔ (∀ e ∈ H.edges, c e ∈ L e) ∧ H.IsProperEdgeColoring c := Iff.rfl

/-- Enlarging every edge's color list preserves `IsListEdgeColoring`. -/
theorem IsListEdgeColoring.mono_list {H : UniformHypergraph k V} {L₁ L₂ : Finset V → Finset α}
    {c : Finset V → α} (hc : H.IsListEdgeColoring L₁ c)
    (hsub : ∀ e ∈ H.edges, L₁ e ⊆ L₂ e) : H.IsListEdgeColoring L₂ c :=
  ⟨fun e he ↦ hsub e he (hc.1 e he), hc.2⟩

/-- Restricting a list edge coloring to a subhypergraph preserves `IsListEdgeColoring`. -/
theorem IsListEdgeColoring.subset {H₁ H₂ : UniformHypergraph k V} {L : Finset V → Finset α}
    {c : Finset V → α} (hc : H₂.IsListEdgeColoring L c) (hsub : H₁.edges ⊆ H₂.edges) :
    H₁.IsListEdgeColoring L c := ⟨fun e he ↦ hc.1 e (hsub he), hc.2.subset hsub⟩

/-- A `k`-uniform hypergraph `H` is **`ℓ`-edge-list-colorable** if every `ℓ`-list assignment
`L : Finset V → Finset ℕ` on `H.edges` admits a proper `L`-list edge coloring. -/
def IsEdgeListColorable (H : UniformHypergraph k V) (ℓ : ℕ) : Prop :=
  ∀ L : Finset V → Finset ℕ, (∀ e ∈ H.edges, #(L e) = ℓ) → ∃ c : Finset V → ℕ,
    H.IsListEdgeColoring L c

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsEdgeListColorable`. -/
lemma isEdgeListColorable_def (H : UniformHypergraph k V) (ℓ : ℕ) :
    H.IsEdgeListColorable ℓ ↔ ∀ L : Finset V → Finset ℕ,
      (∀ e ∈ H.edges, #(L e) = ℓ) → ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c := Iff.rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsEdgeListColorable`. -/
@[grind =] theorem isEdgeListColorable_iff {H : UniformHypergraph k V} {ℓ : ℕ} :
    H.IsEdgeListColorable ℓ ↔ ∀ L : Finset V → Finset ℕ,
      (∀ e ∈ H.edges, #(L e) = ℓ) → ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c := Iff.rfl

/-- The empty `k`-uniform hypergraph is `ℓ`-edge-list-colorable for every `ℓ : ℕ`. -/
@[simp] theorem isEdgeListColorable_empty (k ℓ : ℕ) (V : Type*) :
    (empty k V).IsEdgeListColorable ℓ := fun _ _ ↦ ⟨fun _ ↦ 0, by simp⟩

/-- Universe-polymorphic palette equivalence for `IsEdgeListColorable`. -/
theorem isEdgeListColorable_iff_forall_type.{u} {H : UniformHypergraph k V} {ℓ : ℕ} :
    H.IsEdgeListColorable ℓ ↔ ∀ (γ : Type u) [Nonempty γ] (L : Finset V → Finset γ),
      (∀ e ∈ H.edges, #(L e) = ℓ) → ∃ c : Finset V → γ, H.IsListEdgeColoring L c := by
  classical
  constructor
  · intro hc γ hne L hL
    let U : Finset γ := H.edges.biUnion L
    let φ : ↥U ≃ Fin #U := U.equivFin
    let f : γ → ℕ := fun x ↦ if hx : x ∈ U then (φ ⟨x, hx⟩).1 else 0
    have hinjU : Set.InjOn f (U : Set γ) := fun x hx y hy hxy ↦ by
      dsimp only [f] at hxy
      rw [dite_eq_left (Finset.mem_coe.mp hx), dite_eq_left (Finset.mem_coe.mp hy)] at hxy
      exact congrArg Subtype.val (φ.injective (Fin.ext hxy))
    obtain ⟨c', hc'mem, hc'prop⟩ := hc (fun e ↦ (L e).image f) fun e he ↦
      Finset.card_image_of_injOn (hinjU.mono (Finset.coe_subset.mpr
        (Finset.subset_biUnion_of_mem L he))) |>.trans (hL e he)
    have hex : ∀ e, e ∈ H.edges → ∃ x ∈ L e, f x = c' e := fun e he ↦
      Finset.mem_image.mp (hc'mem e he)
    let c : Finset V → γ := fun e ↦
      if he : e ∈ H.edges then (hex e he).choose else Classical.choice hne
    refine ⟨c, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne' hnd hEq ↦ ?_⟩
    · simp only [c, dite_eq_left he]; exact (hex e he).choose_spec.1
    · simp only [c, dite_eq_left he₁, dite_eq_left he₂] at hEq
      exact hc'prop he₁ he₂ hne' hnd ((hex e₁ he₁).choose_spec.2.symm.trans
        (congrArg f hEq |>.trans (hex e₂ he₂).choose_spec.2))
  · intro hall L hL
    let emb : ℕ ↪ ULift.{u} ℕ := ⟨ULift.up, ULift.up_injective⟩
    obtain ⟨c, hcmem, hcprop⟩ := hall (ULift.{u} ℕ) (fun e ↦ (L e).map emb)
      (fun e he ↦ by simp [hL e he])
    refine ⟨fun e ↦ (c e).down, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne hnd hEq ↦ ?_⟩
    · obtain ⟨n, hn, hup⟩ := Finset.mem_map.mp (hcmem e he)
      dsimp only; rw [congrArg ULift.down hup.symm]; exact hn
    · exact hcprop he₁ he₂ hne hnd (ULift.ext hEq)

/-- If `H` is `ℓ`-edge-list-colorable, then any list assignment with `ℓ ≤ #(L e)` on `H.edges`
admits a proper `L`-list edge coloring. -/
theorem isEdgeListColorable_of_le {H : UniformHypergraph k V} {ℓ : ℕ}
    (hc : H.IsEdgeListColorable ℓ) (L : Finset V → Finset ℕ) (hL : ∀ e ∈ H.edges, ℓ ≤ #(L e)) :
    ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c := by
  classical
  have hex : ∀ e : Finset V, ∃ s : Finset ℕ, e ∈ H.edges → s ⊆ L e ∧ #s = ℓ := fun e ↦
    if he : e ∈ H.edges then let ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (hL e he)
      ⟨s, fun _ ↦ ⟨hs, hcard⟩⟩ else ⟨∅, fun he' ↦ (he he').elim⟩
  choose L₁ hL₁ using hex
  obtain ⟨c, hc₁⟩ := hc L₁ fun e he ↦ (hL₁ e he).2
  exact ⟨c, hc₁.mono_list fun e he ↦ (hL₁ e he).1⟩

/-- Monotonicity of `IsEdgeListColorable` in the list size `ℓ₁ ≤ ℓ₂`. -/
theorem IsEdgeListColorable.mono {H : UniformHypergraph k V} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hc : H.IsEdgeListColorable ℓ₁) : H.IsEdgeListColorable ℓ₂ :=
  fun L hL ↦ isEdgeListColorable_of_le hc L fun e he ↦ h.trans_eq (hL e he).symm

/-- Passing to a subhypergraph preserves `IsEdgeListColorable`. -/
theorem IsEdgeListColorable.subset {H₁ H₂ : UniformHypergraph k V} {ℓ : ℕ}
    (hc : H₂.IsEdgeListColorable ℓ) (hsub : H₁.edges ⊆ H₂.edges) : H₁.IsEdgeListColorable ℓ := by
  classical
  intro L hL
  let L' : Finset V → Finset ℕ := fun e ↦ if e ∈ H₁.edges then L e else Finset.range ℓ
  obtain ⟨c, hc'⟩ := hc L' fun e _ ↦ by
    dsimp only [L']; split_ifs with he₁ <;> [exact hL e he₁; exact Finset.card_range ℓ]
  exact ⟨c, fun e he₁ ↦ by simpa [L', he₁] using hc'.1 e (hsub he₁), hc'.2.subset hsub⟩

/-- Every `ℓ`-edge-list-colorable hypergraph is `ℓ`-edge-colorable. -/
theorem IsEdgeListColorable.isEdgeColorable {H : UniformHypergraph k V} {ℓ : ℕ}
    (hc : H.IsEdgeListColorable ℓ) : H.IsEdgeColorable ℓ := by
  obtain ⟨c, hmem, hprop⟩ := hc (fun _ ↦ Finset.range ℓ) fun _ _ ↦ Finset.card_range ℓ
  exact ⟨c, fun e he ↦ Finset.mem_range.mp (hmem e he), hprop⟩

/-- Every `k`-uniform hypergraph `H` is `#H.edges`-edge-list-colorable. -/
theorem isEdgeListColorable_card_edges (H : UniformHypergraph k V) :
    H.IsEdgeListColorable #H.edges := by
  classical
  intro L hL
  refine exists_listColoring_of_lt_nbrs (fun _ _ h hd ↦ h hd.symm) H.edges L
    fun e he ↦ ⟨H.edges.erase e, fun f hf hne _ ↦ Finset.mem_erase.mpr ⟨hne, hf⟩, ?_⟩
  rw [hL e he]; exact Finset.card_erase_lt_of_mem he

private lemma isEdgeListColorable_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) {ℓ : ℕ}
    (hH : H.IsEdgeListColorable ℓ) : (H.mapEquiv φ).IsEdgeListColorable ℓ := by
  intro L hL
  obtain ⟨c, hmem, hprop⟩ := hH (fun e ↦ L (e.map φ.toEmbedding))
    (fun e he ↦ hL _ (map_mem_mapEquiv_edges_iff.mpr he))
  refine ⟨fun e ↦ c (e.map φ.symm.toEmbedding), fun e he ↦ ?_, hprop.mapEquiv φ⟩
  have hback : (e.map φ.symm.toEmbedding).map φ.toEmbedding = e := by ext x; simp
  simpa only [hback] using hmem _ (mem_mapEquiv_edges_iff.mp he)

/-- The **list chromatic index** `χ'_\ell(H)` of a `k`-uniform hypergraph `H`. -/
noncomputable def listChromaticIndex (H : UniformHypergraph k V) : ℕ :=
  sInf {ℓ : ℕ | H.IsEdgeListColorable ℓ}

/-- Definitional unfolding of `TauCeti.UniformHypergraph.listChromaticIndex`. -/
lemma listChromaticIndex_def (H : UniformHypergraph k V) :
    H.listChromaticIndex = sInf {ℓ : ℕ | H.IsEdgeListColorable ℓ} := rfl

/-- The list chromatic index `H.listChromaticIndex` is attained by `H.IsEdgeListColorable`. -/
theorem isEdgeListColorable_listChromaticIndex (H : UniformHypergraph k V) :
    H.IsEdgeListColorable H.listChromaticIndex :=
  Nat.sInf_mem (s := {ℓ : ℕ | H.IsEdgeListColorable ℓ})
    ⟨#H.edges, H.isEdgeListColorable_card_edges⟩

/-- `H.listChromaticIndex ≤ ℓ` if and only if `H` is `ℓ`-edge-list-colorable. -/
theorem listChromaticIndex_le_iff {H : UniformHypergraph k V} {ℓ : ℕ} :
    H.listChromaticIndex ≤ ℓ ↔ H.IsEdgeListColorable ℓ :=
  ⟨fun h ↦ H.isEdgeListColorable_listChromaticIndex.mono h, fun h ↦ Nat.sInf_le h⟩

/-- The list chromatic index of `H` is at most `#H.edges`. -/
theorem listChromaticIndex_le_card_edges (H : UniformHypergraph k V) :
    H.listChromaticIndex ≤ #H.edges :=
  listChromaticIndex_le_iff.mpr H.isEdgeListColorable_card_edges

/-- The empty `k`-uniform hypergraph has list chromatic index `0`. -/
@[simp] theorem listChromaticIndex_empty (k : ℕ) (V : Type*) :
    (empty k V).listChromaticIndex = 0 :=
  Nat.eq_zero_of_le_zero (by simpa [edges_empty] using (empty k V).listChromaticIndex_le_card_edges)

/-- `H.chromaticIndex ≤ H.listChromaticIndex`. -/
theorem chromaticIndex_le_listChromaticIndex (H : UniformHypergraph k V) :
    H.chromaticIndex ≤ H.listChromaticIndex :=
  chromaticIndex_le_iff.mpr H.isEdgeListColorable_listChromaticIndex.isEdgeColorable

/-- Monotonicity of `listChromaticIndex` under hyperedge inclusion. -/
theorem listChromaticIndex_mono_subset {H₁ H₂ : UniformHypergraph k V}
    (hsub : H₁.edges ⊆ H₂.edges) : H₁.listChromaticIndex ≤ H₂.listChromaticIndex :=
  listChromaticIndex_le_iff.mpr (H₂.isEdgeListColorable_listChromaticIndex.subset hsub)

/-- Equivalence pushforward preserves the list chromatic index. -/
theorem listChromaticIndex_mapEquiv (φ : U ≃ V) (H : UniformHypergraph k U) :
    (H.mapEquiv φ).listChromaticIndex = H.listChromaticIndex := by
  refine le_antisymm (listChromaticIndex_le_iff.mpr
    (isEdgeListColorable_mapEquiv φ H H.isEdgeListColorable_listChromaticIndex)) ?_
  have hback := isEdgeListColorable_mapEquiv φ.symm (H.mapEquiv φ)
    (H.mapEquiv φ).isEdgeListColorable_listChromaticIndex
  rw [mapEquiv_trans, Equiv.self_trans_symm, mapEquiv_id] at hback
  exact listChromaticIndex_le_iff.mpr hback

/-- Every `k`-uniform hypergraph with at least one edge has `1 ≤ H.listChromaticIndex`. -/
theorem one_le_listChromaticIndex {H : UniformHypergraph k V} (hne : H.edges.Nonempty) :
    1 ≤ H.listChromaticIndex :=
  (one_le_chromaticIndex hne).trans H.chromaticIndex_le_listChromaticIndex

/-- When `H.edges.Nonempty`, `1 ≤ H.listChromaticIndex` and there exists a matching `M ⊆ H.edges`
with `(#H.edges : ℝ) / (H.listChromaticIndex : ℝ) ≤ (#M : ℝ)`. -/
theorem exists_isEdgeMatching_card_ge_of_listChromaticIndex {H : UniformHypergraph k V}
    (hne : H.edges.Nonempty) :
    1 ≤ H.listChromaticIndex ∧
      ∃ M ⊆ H.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
        (#H.edges : ℝ) / (H.listChromaticIndex : ℝ) ≤ (#M : ℝ) := by
  have h1 : 1 ≤ H.listChromaticIndex := one_le_listChromaticIndex hne
  obtain ⟨c, hc⟩ := (isEdgeColorable_iff_exists_fin h1).mp
    H.isEdgeListColorable_listChromaticIndex.isEdgeColorable
  obtain ⟨M, hM, hdisj, hcard⟩ := hc.exists_pairwiseDisjoint_card_le h1
  refine ⟨h1, M, hM, hdisj, ?_⟩
  have hpos : (0 : ℝ) < (H.listChromaticIndex : ℝ) := by exact_mod_cast h1
  rw [div_le_iff₀ hpos, mul_comm]; exact_mod_cast hcard

end EdgeColoringDefs

/-! ### 3. Greedy and Base List-Edge-Coloring Bounds -/

section GreedyBounds

variable {k : ℕ} {V : Type*}

private lemma isEdgeListColorable_one_of_pairwiseDisjoint {H : UniformHypergraph k V}
    (hdisj : ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → Disjoint e₁ e₂) :
    H.IsEdgeListColorable 1 := by
  classical
  intro L hL
  have hne : ∀ e, e ∈ H.edges → (L e).Nonempty := fun e he ↦
    Finset.card_pos.mp (by rw [hL e he]; decide)
  exact ⟨fun e ↦ if he : e ∈ H.edges then (hne e he).choose else 0,
    fun e he ↦ by simp only [dite_eq_left he]; exact (hne e he).choose_spec,
    fun _ he₁ _ he₂ hne' hnd ↦ (hnd (hdisj he₁ he₂ hne')).elim⟩

/-- If `[Fintype V] [Nonempty V]` and `H.maxDegree ≤ 1`, then `H` is `1`-edge-list-colorable. -/
theorem isEdgeListColorable_one_of_maxDegree_le_one [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (h : H.maxDegree ≤ 1) : H.IsEdgeListColorable 1 := by
  refine isEdgeListColorable_one_of_pairwiseDisjoint fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have hpair : {e₁, e₂} ⊆ H.incEdges v := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact mem_incEdges_iff.mpr ⟨he₁, hv₁⟩
    · rw [Finset.mem_singleton.mp he']; exact mem_incEdges_iff.mpr ⟨he₂, hv₂⟩
  have h2 : 2 ≤ H.degree v := by
    rw [degree_def, ← Finset.card_pair hne]; exact Finset.card_le_card hpair
  have hdeg := h2.trans ((H.degree_le_maxDegree v).trans h)
  omega

/-- If `[Fintype V] [Nonempty V]` and `H.maxDegree ≤ 1`, then `H.listChromaticIndex ≤ 1`. -/
theorem listChromaticIndex_le_one_of_maxDegree_le_one [Fintype V] [Nonempty V] [DecidableEq V]
    {H : UniformHypergraph k V} (h : H.maxDegree ≤ 1) : H.listChromaticIndex ≤ 1 :=
  listChromaticIndex_le_iff.mpr (isEdgeListColorable_one_of_maxDegree_le_one h)

/-- Any `k`-uniform hypergraph with `k ≤ 1` is `1`-edge-list-colorable. -/
theorem isEdgeListColorable_one_of_k_le_one {H : UniformHypergraph k V} (hk : k ≤ 1) :
    H.IsEdgeListColorable 1 := by
  refine isEdgeListColorable_one_of_pairwiseDisjoint fun e₁ he₁ e₂ he₂ hne ↦
    Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  have hk1 : k = 1 := by
    have hv₁_pos : 1 ≤ #e₁ := Finset.card_pos.mpr ⟨v, hv₁⟩
    have hc₁ := H.edge_card e₁ he₁; omega
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp ((H.edge_card e₁ he₁).trans hk1)
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp ((H.edge_card e₂ he₂).trans hk1)
  exact hne (congrArg (fun z : V ↦ ({z} : Finset V))
    ((Finset.mem_singleton.mp hv₁).symm.trans (Finset.mem_singleton.mp hv₂)))

/-- Any `k`-uniform hypergraph with `k ≤ 1` satisfies `H.listChromaticIndex ≤ 1`. -/
theorem listChromaticIndex_le_one_of_k_le_one {H : UniformHypergraph k V} (hk : k ≤ 1) :
    H.listChromaticIndex ≤ 1 :=
  listChromaticIndex_le_iff.mpr (isEdgeListColorable_one_of_k_le_one hk)

/-- Greedy edge-list-colorability: on a nonempty finite vertex type `V`, `H` is
`(k * (H.maxDegree - 1) + 1)`-edge-list-colorable. -/
theorem isEdgeListColorable_greedy [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) : H.IsEdgeListColorable (k * (H.maxDegree - 1) + 1) := by
  classical
  intro L hL
  refine exists_listColoring_of_lt_nbrs (fun _ _ h hd ↦ h hd.symm) H.edges L fun e he ↦ ?_
  refine ⟨e.biUnion fun v ↦ (H.incEdges v).erase e, fun f hf hne hnd ↦ ?_, ?_⟩
  · obtain ⟨v, hve, hvf⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr
      ⟨v, hve, Finset.mem_erase.mpr ⟨hne, mem_incEdges_iff.mpr ⟨hf, hvf⟩⟩⟩
  · rw [hL e he]
    calc #(e.biUnion fun v ↦ (H.incEdges v).erase e)
        ≤ ∑ v ∈ e, #((H.incEdges v).erase e) := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ e, (H.maxDegree - 1) := Finset.sum_le_sum fun v hv ↦ by
            rw [Finset.card_erase_of_mem (mem_incEdges_iff.mpr ⟨he, hv⟩), ← degree_def]
            exact Nat.sub_le_sub_right (H.degree_le_maxDegree v) 1
      _ = k * (H.maxDegree - 1) := by rw [Finset.sum_const, H.edge_card e he, smul_eq_mul]
      _ < k * (H.maxDegree - 1) + 1 := Nat.lt_succ_self _

/-- **Greedy edge-list-coloring upper bound**: on a nonempty finite vertex type `V`,
`H.listChromaticIndex ≤ k * (H.maxDegree - 1) + 1`. -/
theorem listChromaticIndex_le_greedy [Fintype V] [Nonempty V] [DecidableEq V]
    (H : UniformHypergraph k V) : H.listChromaticIndex ≤ k * (H.maxDegree - 1) + 1 :=
  listChromaticIndex_le_iff.mpr H.isEdgeListColorable_greedy

end GreedyBounds

end TauCeti.UniformHypergraph

/-! ### 4. Bridges to `Hypergraph V` and `H.lineGraph` -/

namespace Hypergraph

section LineGraphColoring

variable {V α : Type*}

/-- An edge map `c : E(H) → α` is a **proper edge coloring** of `H` if adjacent hyperedges in
`H.lineGraph` receive distinct colors. -/
def IsProperEdgeColoring (H : Hypergraph V) (c : E(H) → α) : Prop :=
  ∀ ⦃e₁ e₂ : E(H)⦄, H.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂

/-- Definitional unfolding of `Hypergraph.IsProperEdgeColoring`. -/
lemma isProperEdgeColoring_def (H : Hypergraph V) (c : E(H) → α) :
    H.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : E(H)⦄, H.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ := Iff.rfl

/-- Characterization of `Hypergraph.IsProperEdgeColoring`. -/
@[simp, grind =] theorem isProperEdgeColoring_iff {H : Hypergraph V} {c : E(H) → α} :
    H.IsProperEdgeColoring c ↔ ∀ ⦃e₁ e₂ : E(H)⦄, H.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂ := Iff.rfl

/-- Canonical equivalence between proper edge colorings of `H` and vertex colorings of
`H.lineGraph`. -/
def equivLineGraphColoring (H : Hypergraph V) (α : Type*) :
    {c : E(H) → α // H.IsProperEdgeColoring c} ≃ H.lineGraph.Coloring α where
  toFun c := SimpleGraph.Coloring.mk c.1 fun h ↦ c.2 h
  invFun C := ⟨C, fun _ _ h ↦ C.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Hypergraph.equivLineGraphColoring`. -/
@[simp] theorem equivLineGraphColoring_apply (H : Hypergraph V) (α : Type*)
    (c : {c : E(H) → α // H.IsProperEdgeColoring c}) (e : E(H)) :
    H.equivLineGraphColoring α c e = c.1 e := rfl

/-- Inverse evaluation of `Hypergraph.equivLineGraphColoring`. -/
@[simp] theorem equivLineGraphColoring_symm_apply (H : Hypergraph V) (α : Type*)
    (C : H.lineGraph.Coloring α) (e : E(H)) :
    ((H.equivLineGraphColoring α).symm C).1 e = C e := rfl

/-- A hypergraph `H` is **`ℓ`-edge-colorable** if it admits a proper edge coloring into `Fin ℓ`. -/
def IsEdgeColorable (H : Hypergraph V) (ℓ : ℕ) : Prop :=
  ∃ c : E(H) → Fin ℓ, H.IsProperEdgeColoring c

/-- Definitional unfolding of `Hypergraph.IsEdgeColorable`. -/
lemma isEdgeColorable_def (H : Hypergraph V) (ℓ : ℕ) :
    H.IsEdgeColorable ℓ ↔ ∃ c : E(H) → Fin ℓ, H.IsProperEdgeColoring c := Iff.rfl

/-- Characterization of `Hypergraph.IsEdgeColorable`. -/
@[grind =] theorem isEdgeColorable_iff {H : Hypergraph V} {ℓ : ℕ} :
    H.IsEdgeColorable ℓ ↔ ∃ c : E(H) → Fin ℓ, H.IsProperEdgeColoring c := Iff.rfl

/-- `H.IsEdgeColorable ℓ` is equivalent to `H.lineGraph.Colorable ℓ`. -/
theorem isEdgeColorable_iff_lineGraph_colorable {H : Hypergraph V} {ℓ : ℕ} :
    H.IsEdgeColorable ℓ ↔ H.lineGraph.Colorable ℓ :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨H.equivLineGraphColoring (Fin ℓ) ⟨c, hc⟩⟩,
    fun ⟨C⟩ ↦ ⟨(H.equivLineGraphColoring (Fin ℓ)).symm C,
      ((H.equivLineGraphColoring (Fin ℓ)).symm C).2⟩⟩

/-- Monotonicity of `Hypergraph.IsEdgeColorable` in the number of colors. -/
theorem IsEdgeColorable.mono {H : Hypergraph V} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hc : H.IsEdgeColorable ℓ₁) : H.IsEdgeColorable ℓ₂ :=
  let ⟨c, hp⟩ := hc; ⟨Fin.castLE h ∘ c, fun _ _ hadj hEq ↦ hp hadj (Fin.castLE_injective h hEq)⟩

/-- The **chromatic index** of `H : Hypergraph V`: `sInf {ℓ : ℕ | H.IsEdgeColorable ℓ}`. -/
noncomputable def chromaticIndex (H : Hypergraph V) : ℕ := sInf {ℓ : ℕ | H.IsEdgeColorable ℓ}

/-- Definitional unfolding of `Hypergraph.chromaticIndex`. -/
lemma chromaticIndex_def (H : Hypergraph V) :
    H.chromaticIndex = sInf {ℓ : ℕ | H.IsEdgeColorable ℓ} := rfl

/-- An edge map `c : E(H) → α` is a **proper `L`-list edge coloring** of `H` if `c e ∈ L e` for
every `e : E(H)` and `c` is a proper edge coloring of `H`. -/
def IsListEdgeColoring (H : Hypergraph V) (L : E(H) → Finset α) (c : E(H) → α) : Prop :=
  (∀ e : E(H), c e ∈ L e) ∧ H.IsProperEdgeColoring c

/-- Definitional unfolding of `Hypergraph.IsListEdgeColoring`. -/
lemma isListEdgeColoring_def (H : Hypergraph V) (L : E(H) → Finset α) (c : E(H) → α) :
    H.IsListEdgeColoring L c ↔ (∀ e : E(H), c e ∈ L e) ∧ H.IsProperEdgeColoring c := Iff.rfl

/-- Characterization of `Hypergraph.IsListEdgeColoring`. -/
@[simp, grind =] theorem isListEdgeColoring_iff {H : Hypergraph V} {L : E(H) → Finset α}
    {c : E(H) → α} :
    H.IsListEdgeColoring L c ↔ (∀ e : E(H), c e ∈ L e) ∧ H.IsProperEdgeColoring c := Iff.rfl

/-- A hypergraph `H` is **`ℓ`-edge-list-colorable** if every `ℓ`-list assignment
`L : E(H) → Finset ℕ` admits a proper `L`-list edge coloring. -/
def IsEdgeListColorable (H : Hypergraph V) (ℓ : ℕ) : Prop :=
  ∀ L : E(H) → Finset ℕ, (∀ e : E(H), #(L e) = ℓ) → ∃ c : E(H) → ℕ, H.IsListEdgeColoring L c

/-- Definitional unfolding of `Hypergraph.IsEdgeListColorable`. -/
lemma isEdgeListColorable_def (H : Hypergraph V) (ℓ : ℕ) :
    H.IsEdgeListColorable ℓ ↔ ∀ L : E(H) → Finset ℕ,
      (∀ e : E(H), #(L e) = ℓ) → ∃ c : E(H) → ℕ, H.IsListEdgeColoring L c := Iff.rfl

/-- Characterization of `Hypergraph.IsEdgeListColorable`. -/
@[grind =] theorem isEdgeListColorable_iff {H : Hypergraph V} {ℓ : ℕ} :
    H.IsEdgeListColorable ℓ ↔ ∀ L : E(H) → Finset ℕ,
      (∀ e : E(H), #(L e) = ℓ) → ∃ c : E(H) → ℕ, H.IsListEdgeColoring L c := Iff.rfl

/-- Monotonicity of `Hypergraph.IsEdgeListColorable` in the list size `ℓ₁ ≤ ℓ₂`. -/
theorem IsEdgeListColorable.mono {H : Hypergraph V} {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂)
    (hc : H.IsEdgeListColorable ℓ₁) : H.IsEdgeListColorable ℓ₂ := by
  intro L hL
  choose L₁ hL₁ using fun e : E(H) ↦ Finset.exists_subset_card_eq (h.trans_eq (hL e).symm)
  obtain ⟨c, hc₁⟩ := hc L₁ fun e ↦ (hL₁ e).2
  exact ⟨c, fun e ↦ (hL₁ e).1 (hc₁.1 e), hc₁.2⟩

/-- Every `ℓ`-edge-list-colorable hypergraph is `ℓ`-edge-colorable. -/
theorem IsEdgeListColorable.isEdgeColorable {H : Hypergraph V} {ℓ : ℕ}
    (hc : H.IsEdgeListColorable ℓ) : H.IsEdgeColorable ℓ := by
  obtain ⟨c, hmem, hprop⟩ := hc (fun _ ↦ Finset.range ℓ) fun _ ↦ Finset.card_range ℓ
  exact ⟨fun e ↦ ⟨c e, Finset.mem_range.mp (hmem e)⟩,
    fun _ _ hadj hEq ↦ hprop hadj (congrArg Fin.val hEq)⟩

/-- Every finite-edge hypergraph is `E(H).ncard`-edge-list-colorable. -/
theorem isEdgeListColorable_ncard_of_finite {H : Hypergraph V} (hE : E(H).Finite) :
    H.IsEdgeListColorable E(H).ncard := by
  classical
  have hfin : Finite E(H) := hE.to_subtype
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  intro L hL
  have hcard_univ : #(Finset.univ : Finset E(H)) = E(H).ncard := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  obtain ⟨c, hcL, hcprop⟩ := TauCeti.UniformHypergraph.exists_listColoring_of_lt_nbrs
    (fun _ _ h ↦ h.symm) (Finset.univ : Finset E(H)) L (R := H.lineGraph.Adj) fun e _ ↦
      ⟨Finset.univ.erase e, fun f _ hne _ ↦ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        by rw [hL e, ← hcard_univ]; exact Finset.card_erase_lt_of_mem (Finset.mem_univ e)⟩
  exact ⟨c, fun e ↦ hcL e (Finset.mem_univ e), fun _ _ hadj ↦
    hcprop _ (Finset.mem_univ _) _ (Finset.mem_univ _) (H.lineGraph.ne_of_adj hadj) hadj⟩

/-- Every finite-edge hypergraph is `E(H).ncard`-edge-colorable. -/
theorem isEdgeColorable_ncard_of_finite {H : Hypergraph V} (hE : E(H).Finite) :
    H.IsEdgeColorable E(H).ncard := (isEdgeListColorable_ncard_of_finite hE).isEdgeColorable

/-- When `E(H)` is finite, `H.IsEdgeColorable H.chromaticIndex` holds. -/
theorem isEdgeColorable_chromaticIndex {H : Hypergraph V} (hE : E(H).Finite) :
    H.IsEdgeColorable H.chromaticIndex :=
  Nat.sInf_mem (s := {ℓ : ℕ | H.IsEdgeColorable ℓ})
    ⟨E(H).ncard, isEdgeColorable_ncard_of_finite hE⟩

/-- When `E(H)` is finite, `H.chromaticIndex ≤ ℓ ↔ H.IsEdgeColorable ℓ`. -/
theorem chromaticIndex_le_iff {H : Hypergraph V} (hE : E(H).Finite) {ℓ : ℕ} :
    H.chromaticIndex ≤ ℓ ↔ H.IsEdgeColorable ℓ :=
  ⟨fun h ↦ (isEdgeColorable_chromaticIndex hE).mono h, fun h ↦ Nat.sInf_le h⟩

/-- The **list chromatic index** of `H : Hypergraph V`: `sInf {ℓ : ℕ | H.IsEdgeListColorable ℓ}`. -/
noncomputable def listChromaticIndex (H : Hypergraph V) : ℕ :=
  sInf {ℓ : ℕ | H.IsEdgeListColorable ℓ}

/-- Definitional unfolding of `Hypergraph.listChromaticIndex`. -/
lemma listChromaticIndex_def (H : Hypergraph V) :
    H.listChromaticIndex = sInf {ℓ : ℕ | H.IsEdgeListColorable ℓ} := rfl

/-- When `E(H)` is finite, `H.IsEdgeListColorable H.listChromaticIndex` holds. -/
theorem isEdgeListColorable_listChromaticIndex {H : Hypergraph V} (hE : E(H).Finite) :
    H.IsEdgeListColorable H.listChromaticIndex :=
  Nat.sInf_mem (s := {ℓ : ℕ | H.IsEdgeListColorable ℓ})
    ⟨E(H).ncard, isEdgeListColorable_ncard_of_finite hE⟩

/-- When `E(H)` is finite, `H.listChromaticIndex ≤ ℓ ↔ H.IsEdgeListColorable ℓ`. -/
theorem listChromaticIndex_le_iff {H : Hypergraph V} (hE : E(H).Finite) {ℓ : ℕ} :
    H.listChromaticIndex ≤ ℓ ↔ H.IsEdgeListColorable ℓ :=
  ⟨fun h ↦ (isEdgeListColorable_listChromaticIndex hE).mono h, fun h ↦ Nat.sInf_le h⟩

/-- When `E(H)` is finite, `H.chromaticIndex ≤ H.listChromaticIndex`. -/
theorem chromaticIndex_le_listChromaticIndex {H : Hypergraph V} (hE : E(H).Finite) :
    H.chromaticIndex ≤ H.listChromaticIndex :=
  (chromaticIndex_le_iff hE).mpr (isEdgeListColorable_listChromaticIndex hE).isEdgeColorable

end LineGraphColoring

end Hypergraph

namespace TauCeti.UniformHypergraph

section HypergraphBridge

variable {k : ℕ} {V : Type*}

/-- Canonical bijection `H.edges ≃ E(H.toHypergraph)` sending a finset edge to its coerced set. -/
noncomputable def edgesEquivToHypergraph (H : UniformHypergraph k V) :
    H.edges ≃ E(H.toHypergraph) where
  toFun e := ⟨(e.1 : Set V), coe_mem_toHypergraph_edgeSet.mpr e.2⟩
  invFun e := ⟨(H.isUniform_toHypergraph.finite_of_mem e.2).toFinset, by
    rw [← coe_mem_toHypergraph_edgeSet, Set.Finite.coe_toFinset]; exact e.2⟩
  left_inv _ := Subtype.ext (Finset.coe_injective (Set.Finite.coe_toFinset _))
  right_inv _ := Subtype.ext (Set.Finite.coe_toFinset _)

/-- Forward evaluation of `edgesEquivToHypergraph`. -/
@[simp] theorem edgesEquivToHypergraph_apply_coe (H : UniformHypergraph k V) (e : H.edges) :
    (H.edgesEquivToHypergraph e : Set V) = (e.1 : Set V) := rfl

/-- Inverse evaluation of `edgesEquivToHypergraph` as a coerced finset. -/
@[simp] theorem edgesEquivToHypergraph_symm_apply_coe (H : UniformHypergraph k V)
    (e : E(H.toHypergraph)) :
    ((H.edgesEquivToHypergraph.symm e : Finset V) : Set V) = (e.1 : Set V) :=
  Set.Finite.coe_toFinset _

private lemma lineGraph_adj_iff_not_disjoint {H : UniformHypergraph k V} {e₁ e₂ : H.edges} :
    H.toHypergraph.lineGraph.Adj (H.edgesEquivToHypergraph e₁) (H.edgesEquivToHypergraph e₂) ↔
      e₁.1 ≠ e₂.1 ∧ ¬ Disjoint e₁.1 e₂.1 := by
  rw [Hypergraph.lineGraph_adj]; simp only [edgesEquivToHypergraph_apply_coe]
  refine ⟨fun ⟨hne, v, hv₁, hv₂⟩ ↦ ⟨fun hEq ↦ hne (Subtype.ext (congrArg SetLike.coe hEq)),
      Finset.not_disjoint_iff.mpr ⟨v, hv₁, hv₂⟩⟩,
    fun ⟨hne, hnd⟩ ↦ let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnd
      ⟨fun hEq ↦ hne (Finset.coe_injective (congrArg Subtype.val hEq)), v, hv₁, hv₂⟩⟩

/-- `H.toHypergraph` is `ℓ`-edge-colorable if and only if `H` is `ℓ`-edge-colorable. -/
theorem toHypergraph_isEdgeColorable_iff (H : UniformHypergraph k V) (ℓ : ℕ) :
    H.toHypergraph.IsEdgeColorable ℓ ↔ H.IsEdgeColorable ℓ := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun e ↦ if he : e ∈ H.edges then (c (H.edgesEquivToHypergraph ⟨e, he⟩)).1 else 0,
      fun e he ↦ by simp only [dite_eq_left he]; exact (c _).2,
      fun e₁ he₁ e₂ he₂ hne hnd hEq ↦ ?_⟩
    simp only [dite_eq_left he₁, dite_eq_left he₂] at hEq
    exact hc (lineGraph_adj_iff_not_disjoint.mpr ⟨hne, hnd⟩) (Fin.ext hEq)
  · rintro ⟨c, hc_lt, hc⟩
    refine ⟨fun e ↦ ⟨c (H.edgesEquivToHypergraph.symm e),
      hc_lt _ (H.edgesEquivToHypergraph.symm e).2⟩, fun {e₁ e₂} hadj hEq ↦ ?_⟩
    obtain ⟨f₁, rfl⟩ := H.edgesEquivToHypergraph.surjective e₁
    obtain ⟨f₂, rfl⟩ := H.edgesEquivToHypergraph.surjective e₂
    obtain ⟨hne, hnd⟩ := lineGraph_adj_iff_not_disjoint.mp hadj
    simp only [Equiv.symm_apply_apply] at hEq
    exact hc f₁.2 f₂.2 hne hnd (congrArg Fin.val hEq)

/-- Bridge theorem: `H.toHypergraph.chromaticIndex = H.chromaticIndex`. -/
theorem toHypergraph_chromaticIndex (H : UniformHypergraph k V) :
    H.toHypergraph.chromaticIndex = H.chromaticIndex := by
  simp only [Hypergraph.chromaticIndex_def, chromaticIndex_def, toHypergraph_isEdgeColorable_iff]

/-- `H.toHypergraph` is `ℓ`-edge-list-colorable iff `H` is `ℓ`-edge-list-colorable. -/
theorem toHypergraph_isEdgeListColorable_iff (H : UniformHypergraph k V) (ℓ : ℕ) :
    H.toHypergraph.IsEdgeListColorable ℓ ↔ H.IsEdgeListColorable ℓ := by
  classical
  constructor
  · intro hH L hL
    obtain ⟨c, hcL, hcprop⟩ := hH (fun e ↦ L (H.edgesEquivToHypergraph.symm e))
      (fun e ↦ hL _ (H.edgesEquivToHypergraph.symm e).2)
    refine ⟨fun e ↦ if he : e ∈ H.edges then c (H.edgesEquivToHypergraph ⟨e, he⟩) else 0,
      fun e he ↦ by simp only [dite_eq_left he]; simpa using hcL (H.edgesEquivToHypergraph ⟨e, he⟩),
      fun e₁ he₁ e₂ he₂ hne hnd hEq ↦ ?_⟩
    simp only [dite_eq_left he₁, dite_eq_left he₂] at hEq
    exact hcprop (lineGraph_adj_iff_not_disjoint.mpr ⟨hne, hnd⟩) hEq
  · intro hH L hL
    let L' : Finset V → Finset ℕ := fun e ↦
      if he : e ∈ H.edges then L (H.edgesEquivToHypergraph ⟨e, he⟩) else Finset.range ℓ
    obtain ⟨c, hcL, hcprop⟩ := hH L' fun e he ↦ by simp only [L', dite_eq_left he]; exact hL _
    refine ⟨fun e ↦ c (H.edgesEquivToHypergraph.symm e), fun e ↦ ?_, fun {e₁ e₂} hadj hEq ↦ ?_⟩
    · obtain ⟨f, rfl⟩ := H.edgesEquivToHypergraph.surjective e
      simpa only [Equiv.symm_apply_apply, L', dite_eq_left f.2] using hcL f.1 f.2
    · obtain ⟨f₁, rfl⟩ := H.edgesEquivToHypergraph.surjective e₁
      obtain ⟨f₂, rfl⟩ := H.edgesEquivToHypergraph.surjective e₂
      obtain ⟨hne, hnd⟩ := lineGraph_adj_iff_not_disjoint.mp hadj
      simp only [Equiv.symm_apply_apply] at hEq
      exact hcprop f₁.2 f₂.2 hne hnd hEq

/-- Bridge theorem: `H.toHypergraph.listChromaticIndex = H.listChromaticIndex`. -/
theorem toHypergraph_listChromaticIndex (H : UniformHypergraph k V) :
    H.toHypergraph.listChromaticIndex = H.listChromaticIndex := by
  simp only [Hypergraph.listChromaticIndex_def, listChromaticIndex_def,
    toHypergraph_isEdgeListColorable_iff]

end HypergraphBridge

/-! ### 5. Canonical Regular Linear Construction (`affineLineHypergraph`) -/

section AffineLineHypergraph

/-- The affine line `{(i, m * i + b) | i : Fin k}` in `Fin k × ZMod q`. -/
def affineLine (k q : ℕ) (m b : ZMod q) : Finset (Fin k × ZMod q) :=
  Finset.univ.map ⟨fun i : Fin k ↦ (i, m * (i.1 : ZMod q) + b), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Definitional unfolding of `TauCeti.UniformHypergraph.affineLine`. -/
lemma affineLine_def (k q : ℕ) (m b : ZMod q) :
    affineLine k q m b = Finset.univ.map
      ⟨fun i : Fin k ↦ (i, m * (i.1 : ZMod q) + b), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := rfl

/-- Every affine line in `Fin k × ZMod q` has cardinality `k`. -/
@[simp] theorem card_affineLine (k q : ℕ) (m b : ZMod q) : #(affineLine k q m b) = k := by
  rw [affineLine_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Membership characterization for `affineLine k q m b`. -/
@[simp, grind =] theorem mem_affineLine_iff {k q : ℕ} {m b : ZMod q} {v : Fin k × ZMod q} :
    v ∈ affineLine k q m b ↔ v.2 = m * (v.1.1 : ZMod q) + b := by
  rw [affineLine_def, Finset.mem_map]
  refine ⟨fun ⟨i, _, hi⟩ ↦ by
      have h1 : i = v.1 := congrArg Prod.fst hi
      have h2 : m * (i.1 : ZMod q) + b = v.2 := congrArg Prod.snd hi
      rw [← h2, h1],
    fun h ↦ ⟨v.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩⟩

private lemma natCast_zmod_injOn {q a b : ℕ} (ha : a < q) (hb : b < q)
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

private lemma affineLine_injective {k d q : ℕ} (hk : 2 ≤ k) (hdq : d ≤ q) :
    Function.Injective (fun p : Fin d × ZMod q ↦ affineLine k q (p.1.1 : ZMod q) p.2) := by
  rintro ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ hEq; dsimp only at hEq
  have h0 : (⟨0, by omega⟩, b₁) ∈ affineLine k q (m₂.1 : ZMod q) b₂ :=
    hEq ▸ mem_affineLine_iff.mpr (by simp)
  rw [mem_affineLine_iff] at h0; simp only [Nat.cast_zero, mul_zero, zero_add] at h0
  have h1 : (⟨1, by omega⟩, (m₁.1 : ZMod q) + b₁) ∈ affineLine k q (m₂.1 : ZMod q) b₂ :=
    hEq ▸ mem_affineLine_iff.mpr (by simp)
  rw [mem_affineLine_iff] at h1; simp only [Nat.cast_one, mul_one, h0] at h1
  exact Prod.ext (Fin.ext (natCast_zmod_injOn (m₁.2.trans_le hdq) (m₂.2.trans_le hdq)
    (add_right_cancel h1))) h0

/-- The canonical `d`-regular linear `k`-uniform hypergraph on `Fin k × ZMod q` whose edges are
the affine lines `{(i, m * i + b) | i : Fin k}` with slopes `m < d` and intercepts `b : ZMod q`. -/
def affineLineHypergraph (k d q : ℕ) [NeZero q] (_hq_prime : Nat.Prime q) (_hk : 2 ≤ k)
    (_hkq : k ≤ q) (_hd : 1 ≤ d) (_hdq : d ≤ q) : UniformHypergraph k (Fin k × ZMod q) where
  edges := (Finset.univ : Finset (Fin d × ZMod q)).image
    fun p ↦ affineLine k q (p.1.1 : ZMod q) p.2
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩; exact card_affineLine k q (p.1.1 : ZMod q) p.2

/-- Membership characterization for `(affineLineHypergraph ...).edges`. -/
@[simp, grind =] theorem mem_edges_affineLineHypergraph_iff {k d q : ℕ} [NeZero q]
    (hq_prime : Nat.Prime q) (hk : 2 ≤ k) (hkq : k ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q)
    {e : Finset (Fin k × ZMod q)} :
    e ∈ (affineLineHypergraph k d q hq_prime hk hkq hd hdq).edges ↔
      ∃ (m : Fin d) (b : ZMod q), affineLine k q (m.1 : ZMod q) b = e := by
  simp [affineLineHypergraph]

/-- `affineLineHypergraph` is linear. -/
theorem isLinear_affineLineHypergraph (k d q : ℕ) [NeZero q] (hq_prime : Nat.Prime q)
    (hk : 2 ≤ k) (hkq : k ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q) :
    (affineLineHypergraph k d q hq_prime hk hkq hd hdq).IsLinear := by
  have hq_fact : Fact q.Prime := ⟨hq_prime⟩
  rw [isLinear_iff]; intro e₁ he₁ e₂ he₂ hne
  obtain ⟨m₁, b₁, rfl⟩ := (mem_edges_affineLineHypergraph_iff hq_prime hk hkq hd hdq).mp he₁
  obtain ⟨m₂, b₂, rfl⟩ := (mem_edges_affineLineHypergraph_iff hq_prime hk hkq hd hdq).mp he₂
  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
  rw [Finset.mem_inter, mem_affineLine_iff, mem_affineLine_iff] at hv₁ hv₂
  have hslope_ne : (m₁.1 : ZMod q) ≠ (m₂.1 : ZMod q) := fun hm ↦ hne <| by
    have hm' : m₁ = m₂ := Fin.ext (natCast_zmod_injOn (m₁.2.trans_le hdq) (m₂.2.trans_le hdq) hm)
    have hb' : b₁ = b₂ := by
      have h := hv₁.1.symm.trans hv₁.2; rwa [hm', add_left_cancel_iff] at h
    rw [hm', hb']
  have hmul : ((m₁.1 : ZMod q) - (m₂.1 : ZMod q)) *
      ((v₁.1.1 : ZMod q) - (v₂.1.1 : ZMod q)) = 0 := by
    have h1 := hv₁.1.symm.trans hv₁.2; have h2 := hv₂.1.symm.trans hv₂.2
    calc ((m₁.1 : ZMod q) - (m₂.1 : ZMod q)) * ((v₁.1.1 : ZMod q) - (v₂.1.1 : ZMod q))
        = ((m₁.1 : ZMod q) * (v₁.1.1 : ZMod q) + b₁ -
            ((m₂.1 : ZMod q) * (v₁.1.1 : ZMod q) + b₂)) -
          ((m₁.1 : ZMod q) * (v₂.1.1 : ZMod q) + b₁ -
            ((m₂.1 : ZMod q) * (v₂.1.1 : ZMod q) + b₂)) := by ring
      _ = 0 := by rw [h1, h2, sub_self, sub_self, sub_zero]
  have hi_cast : (v₁.1.1 : ZMod q) = (v₂.1.1 : ZMod q) := by
    rcases mul_eq_zero.mp hmul with hm0 | hi0
    · exact (hslope_ne (sub_eq_zero.mp hm0)).elim
    · exact sub_eq_zero.mp hi0
  have hi : v₁.1 = v₂.1 := Fin.ext (natCast_zmod_injOn (v₁.1.2.trans_le hkq)
    (v₂.1.2.trans_le hkq) hi_cast)
  exact Prod.ext hi (hv₁.1.trans (by rw [hi, ← hv₂.1]))

/-- Every vertex of `affineLineHypergraph` has degree `d`. -/
theorem degree_affineLineHypergraph (k d q : ℕ) [NeZero q] (hq_prime : Nat.Prime q)
    (hk : 2 ≤ k) (hkq : k ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q) (v : Fin k × ZMod q) :
    (affineLineHypergraph k d q hq_prime hk hkq hd hdq).degree v = d := by
  let f : Fin d → Finset (Fin k × ZMod q) :=
    fun m ↦ affineLine k q (m.1 : ZMod q) (v.2 - (m.1 : ZMod q) * (v.1.1 : ZMod q))
  have hfinj : Function.Injective f := fun _ _ hEq ↦
    (Prod.mk.inj (affineLine_injective hk hdq hEq)).1
  have hinc : (affineLineHypergraph k d q hq_prime hk hkq hd hdq).incEdges v =
      Finset.univ.image f := by
    ext e; simp only [mem_incEdges_iff, mem_edges_affineLineHypergraph_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨m, b, rfl⟩, hve⟩
      rw [mem_affineLine_iff] at hve
      exact ⟨m, by dsimp only [f]; rw [← eq_sub_of_add_eq' hve.symm]⟩
    · rintro ⟨m, rfl⟩
      exact ⟨⟨m, v.2 - (m.1 : ZMod q) * (v.1.1 : ZMod q), rfl⟩,
        mem_affineLine_iff.mpr (by ring)⟩
  rw [degree_def, hinc, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

/-- The edge count of `affineLineHypergraph` equals `d * q`. -/
theorem card_edges_affineLineHypergraph (k d q : ℕ) [NeZero q] (hq_prime : Nat.Prime q)
    (hk : 2 ≤ k) (hkq : k ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q) :
    #(affineLineHypergraph k d q hq_prime hk hkq hd hdq).edges = d * q := by
  change #((Finset.univ : Finset (Fin d × ZMod q)).image _) = d * q
  rw [Finset.card_image_of_injective _ (affineLine_injective hk hdq), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, ZMod.card q]

/-- `affineLineHypergraph` admits a perfect matching of cardinality `q` covering every vertex
(leaving `0` vertices uncovered). -/
theorem exists_perfect_matching_affineLineHypergraph (k d q : ℕ) [NeZero q]
    (hq_prime : Nat.Prime q) (hk : 2 ≤ k) (hkq : k ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q) :
    ∃ M ⊆ (affineLineHypergraph k d q hq_prime hk hkq hd hdq).edges,
      (M : Set (Finset (Fin k × ZMod q))).PairwiseDisjoint id ∧
        #M = q ∧ M.biUnion id = Finset.univ ∧ #(Finset.univ \ M.biUnion id) = 0 := by
  let m₀ : Fin d := ⟨0, hd⟩
  let g : ZMod q → Finset (Fin k × ZMod q) := fun b ↦ affineLine k q (m₀.1 : ZMod q) b
  have hginj : Function.Injective g := fun _ _ hEq ↦
    (Prod.mk.inj (affineLine_injective hk hdq hEq)).2
  have huniv : (Finset.univ.image g).biUnion id = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨g v.2, ⟨v.2, rfl⟩,
      mem_affineLine_iff.mpr (by simp only [m₀, Nat.cast_zero, zero_mul, zero_add])⟩
  refine ⟨Finset.univ.image g, ?_, ?_, ?_, huniv,
    by rw [huniv, Finset.sdiff_self, Finset.card_empty]⟩
  · intro e he; rcases Finset.mem_image.mp he with ⟨b, _, rfl⟩
    exact (mem_edges_affineLineHypergraph_iff hq_prime hk hkq hd hdq).mpr ⟨m₀, b, rfl⟩
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨b₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨b₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
    dsimp only [g, id] at hv₁ hv₂; rw [mem_affineLine_iff] at hv₁ hv₂
    have hb : b₁ = b₂ := by
      simpa only [m₀, Nat.cast_zero, zero_mul, zero_add] using hv₁.symm.trans hv₂
    rw [hb]
  · rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, ZMod.card q]

/-- Existence of a `d`-regular linear `k`-uniform hypergraph with a perfect matching on `Fin n` for
all `k ≥ 2` and `d ≥ 1`. -/
theorem exists_regular_linear_uniformHypergraph (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ (n : ℕ) (H : UniformHypergraph k (Fin n)),
      1 ≤ n ∧ H.edges.Nonempty ∧ H.IsLinear ∧ (∀ v : Fin n, H.degree v = d) ∧
        (∃ M ⊆ H.edges, (M : Set (Finset (Fin n))).PairwiseDisjoint id ∧ k * #M = n) := by
  obtain ⟨q, hmax, hq_prime⟩ := Nat.exists_infinite_primes (max k d)
  have hkq : k ≤ q := (le_max_left k d).trans hmax
  have hdq : d ≤ q := (le_max_right k d).trans hmax
  have hq_ne : NeZero q := ⟨hq_prime.ne_zero⟩
  let H₀ := affineLineHypergraph k d q hq_prime hk hkq hd hdq
  let n : ℕ := Fintype.card (Fin k × ZMod q)
  let φ : (Fin k × ZMod q) ≃ Fin n := Fintype.equivFin (Fin k × ZMod q)
  let H : UniformHypergraph k (Fin n) := H₀.mapEquiv φ
  have hn_eq : n = k * q := by simp [n, ZMod.card q]
  have hH_ne : H.edges.Nonempty := by
    rw [← Finset.card_pos, card_edges_mapEquiv, card_edges_affineLineHypergraph]
    exact Nat.mul_pos hd hq_prime.pos
  have hH_deg : ∀ v : Fin n, H.degree v = d := fun v ↦ by
    have hdeg_eq := (H₀.isoMapEquiv φ).degree_eq (φ.symm v)
    simp only [isoMapEquiv_apply, Equiv.apply_symm_apply] at hdeg_eq
    rw [hdeg_eq]; exact degree_affineLineHypergraph k d q hq_prime hk hkq hd hdq (φ.symm v)
  obtain ⟨M₀, hM₀, hM₀_disj, hM₀_card, _, _⟩ :=
    exists_perfect_matching_affineLineHypergraph k d q hq_prime hk hkq hd hdq
  let emb := (Finset.mapEmbedding φ.toEmbedding).toEmbedding
  refine ⟨n, H, hn_eq ▸ Nat.mul_pos (by omega) hq_prime.pos, hH_ne,
    (isLinear_affineLineHypergraph k d q hq_prime hk hkq hd hdq).mapEquiv φ, hH_deg,
    M₀.map emb, fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, by rw [Finset.card_map, hM₀_card, hn_eq]⟩
  · rcases Finset.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact map_mem_mapEquiv_edges_iff.mpr (hM₀ he₀)
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp he₁) with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he₂) with ⟨f₂, hf₂, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases Finset.mem_map.mp hv₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_map.mp hv₂ with ⟨u₂, hu₂, hu₂_eq⟩
    obtain rfl := φ.injective hu₂_eq
    exact Finset.disjoint_left.mp (hM₀_disj hf₁ hf₂ fun hEq ↦ hne (congrArg emb hEq)) hu₁ hu₂

end AffineLineHypergraph

/-! ### 6. Concrete Extremal Witnesses: Fano Plane (`PG(2, 2)`) and Triangle (`K_3`) -/

section Witnesses

/-- The Fano plane `PG(2, 2)` as a `3`-uniform hypergraph on `Fin 7`. -/
def fanoHypergraph : UniformHypergraph 3 (Fin 7) where
  edges := SteinerTriple.fanoBlocks
  edge_card _ hB := SteinerTriple.card_of_mem hB

/-- The edge finset of `fanoHypergraph` is `SteinerTriple.fanoBlocks`. -/
@[simp] theorem fanoHypergraph_edges : fanoHypergraph.edges = SteinerTriple.fanoBlocks := rfl

/-- `fanoHypergraph` has `7` edges. -/
theorem card_edges_fanoHypergraph : #fanoHypergraph.edges = 7 :=
  SteinerTriple.card_fanoBlocks

/-- `fanoHypergraph` is linear. -/
theorem isLinear_fanoHypergraph : fanoHypergraph.IsLinear := by
  rw [isLinear_iff_toHypergraph]
  have hEq : fanoHypergraph.toHypergraph = SteinerTriple.toHypergraph SteinerTriple.fanoBlocks := by
    ext x
    · simp
    · simp only [toHypergraph_edgeSet, fanoHypergraph_edges, SteinerTriple.toHypergraph_edgeSet,
        Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq]
  rw [hEq]; exact SteinerTriple.isLinear_toHypergraph SteinerTriple.fanoBlocks

/-- Every vertex of `fanoHypergraph` has degree `3`. -/
theorem degree_fanoHypergraph (v : Fin 7) : fanoHypergraph.degree v = 3 := by
  have h2 := SteinerTriple.two_mul_card_blocksContaining SteinerTriple.fanoBlocks v
  rw [Fintype.card_fin] at h2
  have hdeg : fanoHypergraph.degree v =
      #(SteinerTriple.blocksContaining SteinerTriple.fanoBlocks v) := by
    rw [degree_def, incEdges_def, fanoHypergraph_edges, SteinerTriple.blocksContaining_def]
  omega

/-- `fanoHypergraph` has maximum degree `3`. -/
theorem maxDegree_fanoHypergraph : fanoHypergraph.maxDegree = 3 :=
  le_antisymm (fanoHypergraph.maxDegree_le_of_forall_degree_le fun v ↦
    (degree_fanoHypergraph v).le)
    (by simpa only [degree_fanoHypergraph 0] using fanoHypergraph.degree_le_maxDegree 0)

private lemma fanoHypergraph_not_disjoint {e₁ e₂ : Finset (Fin 7)}
    (he₁ : e₁ ∈ fanoHypergraph.edges) (he₂ : e₂ ∈ fanoHypergraph.edges) : ¬ Disjoint e₁ e₂ := by
  rw [fanoHypergraph_edges] at he₁ he₂; intro hdisj
  obtain ⟨x, hx⟩ := SteinerTriple.nonempty_of_mem he₁
  have hx_not : x ∉ e₂ := Finset.disjoint_left.mp hdisj hx
  let f : e₂ → Finset (Fin 7) := fun y ↦
    SteinerTriple.blockOfPair SteinerTriple.fanoBlocks (fun hEq : x = y.1 ↦ hx_not (hEq ▸ y.2))
  have hsub : e₂.attach.image f ⊆
      (SteinerTriple.blocksContaining SteinerTriple.fanoBlocks x).erase e₁ := fun B hB ↦ by
    rcases Finset.mem_image.mp hB with ⟨⟨y, hy⟩, _, rfl⟩
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, SteinerTriple.mem_blocksContaining.mpr
      ⟨SteinerTriple.blockOfPair_mem _ _, SteinerTriple.fst_mem_blockOfPair _ _⟩⟩
    exact Finset.disjoint_left.mp hdisj
      (hEq ▸ SteinerTriple.snd_mem_blockOfPair SteinerTriple.fanoBlocks _) hy
  have hinj : Set.InjOn f (Finset.univ : Finset e₂) := fun y₁ _ y₂ _ hEq ↦ by_contra fun hne ↦ by
    have hyne : y₁.1 ≠ y₂.1 := fun h ↦ hne (Subtype.ext h)
    have hB₁ : f y₁ = e₂ := SteinerTriple.eq_of_mem_of_mem (SteinerTriple.blockOfPair_mem _ _) he₂
      hyne (SteinerTriple.snd_mem_blockOfPair _ _) (hEq ▸ SteinerTriple.snd_mem_blockOfPair _ _)
      y₁.2 y₂.2
    exact hx_not (hB₁ ▸ SteinerTriple.fst_mem_blockOfPair _ _)
  have hcard_img : #(e₂.attach.image f) = 3 := by
    rw [Finset.card_image_of_injOn fun y₁ _ y₂ _ h ↦ hinj (by simp) (by simp) h,
      Finset.card_attach, SteinerTriple.card_of_mem he₂]
  have hbc : #(SteinerTriple.blocksContaining SteinerTriple.fanoBlocks x) = 3 := by
    rw [SteinerTriple.blocksContaining_def, ← fanoHypergraph_edges, ← incEdges_def, ← degree_def]
    exact degree_fanoHypergraph x
  have hcard_er : #((SteinerTriple.blocksContaining SteinerTriple.fanoBlocks x).erase e₁) = 2 := by
    rw [Finset.card_erase_of_mem (SteinerTriple.mem_blocksContaining.mpr ⟨he₁, hx⟩), hbc]
  have hle := Finset.card_le_card hsub; omega

private lemma card_edges_le_chromaticIndex_of_pairwise_not_disjoint {k : ℕ} {V : Type*}
    {H : UniformHypergraph k V}
    (hnd : ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → ¬ Disjoint e₁ e₂) :
    #H.edges ≤ H.chromaticIndex := by
  classical
  obtain ⟨c, hc_lt, hc⟩ := H.isEdgeColorable_chromaticIndex
  have hinj : Set.InjOn c (H.edges : Set (Finset V)) := fun e₁ he₁ e₂ he₂ hEq ↦
    by_contra fun hne ↦ hc he₁ he₂ hne (hnd he₁ he₂ hne) hEq
  have hsub : H.edges.image c ⊆ Finset.range H.chromaticIndex := fun _ hn ↦
    let ⟨e, he, hEq⟩ := Finset.mem_image.mp hn; hEq ▸ Finset.mem_range.mpr (hc_lt e he)
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))

/-- The Fano plane has chromatic index `7`. -/
theorem chromaticIndex_fanoHypergraph : fanoHypergraph.chromaticIndex = 7 :=
  le_antisymm
    (fanoHypergraph.chromaticIndex_le_card_edges.trans_eq card_edges_fanoHypergraph)
    (card_edges_fanoHypergraph.symm.trans_le
      (card_edges_le_chromaticIndex_of_pairwise_not_disjoint
        fun _ he₁ _ he₂ _ ↦ fanoHypergraph_not_disjoint he₁ he₂))

/-- The Fano plane has list chromatic index `7`. -/
theorem listChromaticIndex_fanoHypergraph : fanoHypergraph.listChromaticIndex = 7 :=
  le_antisymm
    (fanoHypergraph.listChromaticIndex_le_card_edges.trans_eq card_edges_fanoHypergraph)
    (chromaticIndex_fanoHypergraph.symm.trans_le
      fanoHypergraph.chromaticIndex_le_listChromaticIndex)

/-- The Fano plane witnesses `H.maxDegree < H.listChromaticIndex` (`3 < 7`). -/
theorem maxDegree_lt_listChromaticIndex_fanoHypergraph :
    fanoHypergraph.maxDegree < fanoHypergraph.listChromaticIndex := by
  rw [maxDegree_fanoHypergraph, listChromaticIndex_fanoHypergraph]; decide

/-- The triangle graph `K_3` (`complete 2 (Fin 3)`) has `3` edges. -/
@[simp] theorem card_edges_complete_two_fin_three : #(complete 2 (Fin 3)).edges = 3 := by
  rw [card_edges_complete, Fintype.card_fin]; decide

/-- Every vertex of `K_3` (`complete 2 (Fin 3)`) has degree `2`. -/
theorem degree_complete_two_fin_three (v : Fin 3) : (complete 2 (Fin 3)).degree v = 2 := by
  have hcomp : (complete 2 (Fin 3)).edges = {{0, 1}, {0, 2}, {1, 2}} := by
    ext e; rw [mem_edges_complete]; revert e; decide
  rw [degree_def, incEdges_def, hcomp]; fin_cases v <;> decide

/-- `K_3` (`complete 2 (Fin 3)`) has maximum degree `2`. -/
theorem maxDegree_complete_two_fin_three : (complete 2 (Fin 3)).maxDegree = 2 :=
  le_antisymm ((complete 2 (Fin 3)).maxDegree_le_of_forall_degree_le fun v ↦
    (degree_complete_two_fin_three v).le)
    (by simpa only [degree_complete_two_fin_three 0] using
      (complete 2 (Fin 3)).degree_le_maxDegree 0)

/-- `K_3` (`complete 2 (Fin 3)`) has chromatic index `3`. -/
theorem chromaticIndex_complete_two_fin_three : (complete 2 (Fin 3)).chromaticIndex = 3 :=
  le_antisymm
    ((complete 2 (Fin 3)).chromaticIndex_le_card_edges.trans_eq card_edges_complete_two_fin_three)
    (card_edges_complete_two_fin_three.symm.trans_le
      (card_edges_le_chromaticIndex_of_pairwise_not_disjoint fun e₁ he₁ e₂ he₂ _ hd ↦ by
        have hcard := Finset.card_union_of_disjoint hd
        rw [mem_edges_complete.mp he₁, mem_edges_complete.mp he₂] at hcard
        have hle : #(e₁ ∪ e₂) ≤ Fintype.card (Fin 3) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle; omega))

/-- `K_3` (`complete 2 (Fin 3)`) has list chromatic index `3`. -/
theorem listChromaticIndex_complete_two_fin_three :
    (complete 2 (Fin 3)).listChromaticIndex = 3 :=
  le_antisymm
    ((complete 2 (Fin 3)).listChromaticIndex_le_card_edges.trans_eq
      card_edges_complete_two_fin_three)
    (chromaticIndex_complete_two_fin_three.symm.trans_le
      (complete 2 (Fin 3)).chromaticIndex_le_listChromaticIndex)

/-- Separation and non-vacuity witnesses: `singleEdgeFin3` has `listChromaticIndex = 1`, `P_3` has
`maxDegree = 2` and `listChromaticIndex = 2 < 3 = 2 * (2 - 1) + 1`, and two `3`-edges on `Fin 4`
sharing `{0, 1}` fail `IsLinear`. -/
theorem exists_edgeColoring_separation_witnesses :
    singleEdgeFin3.listChromaticIndex = 1 ∧
      (∃ H : UniformHypergraph 2 (Fin 3),
        H.maxDegree = 2 ∧ H.listChromaticIndex = 2 ∧
          H.listChromaticIndex < 2 * (H.maxDegree - 1) + 1) ∧
      (∃ H : UniformHypergraph 3 (Fin 4), ¬ H.IsLinear) := by
  let P3 : UniformHypergraph 2 (Fin 3) :=
    ⟨{{0, 1}, {1, 2}}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.mp he']; decide⟩
  let nonlin : UniformHypergraph 3 (Fin 4) :=
    ⟨{{0, 1, 2}, {0, 1, 3}}, fun e he ↦ by
      rcases Finset.mem_insert.mp he with rfl | he'
      · decide
      · rw [Finset.mem_singleton.mp he']; decide⟩
  have hs1 : singleEdgeFin3.listChromaticIndex = 1 := le_antisymm
    (singleEdgeFin3.listChromaticIndex_le_card_edges.trans_eq (by simp))
    (one_le_listChromaticIndex ⟨{0, 1}, by simp⟩)
  have hP3_deg : P3.maxDegree = 2 := by
    refine le_antisymm (P3.maxDegree_le_card_edges.trans_eq (by
      change #({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) = 2; decide)) ?_
    have hd1 : P3.degree 1 = 2 := by
      rw [degree_def, incEdges_def]
      change #(({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).filter ((1 : Fin 3) ∈ ·)) = 2
      decide
    exact hd1.symm.trans_le (P3.degree_le_maxDegree 1)
  have hP3_lci : P3.listChromaticIndex = 2 := by
    have hcard : #P3.edges = 2 := by
      change #({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) = 2; decide
    refine le_antisymm (P3.listChromaticIndex_le_card_edges.trans_eq hcard) (by_contra fun hlt ↦ ?_)
    have hle1 : P3.listChromaticIndex ≤ 1 := by omega
    obtain ⟨c, hcL, hcprop⟩ := (listChromaticIndex_le_iff.mp hle1) (fun _ ↦ {0}) fun _ _ ↦ rfl
    have h01 : ({0, 1} : Finset (Fin 3)) ∈ P3.edges := by simp [P3]
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ P3.edges := by simp [P3]
    exact hcprop h01 h12 (by decide) (Finset.not_disjoint_iff.mpr ⟨1, by simp, by simp⟩)
      ((Finset.mem_singleton.mp (hcL _ h01)).trans (Finset.mem_singleton.mp (hcL _ h12)).symm)
  refine ⟨hs1, ⟨P3, hP3_deg, hP3_lci, by omega⟩, ⟨nonlin, fun hlin ↦ ?_⟩⟩
  have hcard := hlin.card_inter_le_one
    (by simp [nonlin] : ({0, 1, 2} : Finset (Fin 4)) ∈ nonlin.edges)
    (by simp [nonlin] : ({0, 1, 3} : Finset (Fin 4)) ∈ nonlin.edges) (by decide)
  have hge : 2 ≤ #(({0, 1, 2} : Finset (Fin 4)) ∩ {0, 1, 3}) := by decide
  omega

end Witnesses

end TauCeti.UniformHypergraph
