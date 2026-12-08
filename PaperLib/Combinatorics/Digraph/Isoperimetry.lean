module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Digraph and Simple-Graph Isoperimetry, Eulerian Boundary Comparison, and Local Expansion

Vertex- and edge-isoperimetric invariants for finite directed graphs (`Digraph V`, permitting
self-loops) and simple graphs (`SimpleGraph V`), Babai's Eulerian in/out boundary comparison, and
the Babai--Szegedy local expansion bound for connected vertex-transitive graphs.

### Boundary regimes (`\label{rem:digraph_isoperimetry_boundary}`)
When `Fintype.card V ≤ 1`, no nonempty `A : Finset V` satisfies `2 * A.card ≤ Fintype.card V`, so
the infimum set is empty and `sInf ∅ = 0` in `ℝ`; attainment and nontrivial bounds assume
`2 ≤ Fintype.card V` (`3 ≤ Fintype.card V` for `⌈n/2⌉ / ⌊n/2⌋`). Self-loops do not affect
`D.extBoundary A`, so `D.loopless.outVertexIsoperimetric = D.outVertexIsoperimetric`.

## Main declarations

- `Digraph.maxOutDegree`, `Digraph.maxInDegree`, `SimpleGraph.maxOutDegree_toDigraph`
- `Digraph.outVertexIsoperimetric`, `Digraph.inVertexIsoperimetric`, `SimpleGraph.extBoundarySet`,
  `SimpleGraph.vertexIsoperimetric`, `SimpleGraph.edgeIsoperimetric`,
  `SimpleGraph.outCutArcCount_toDigraph_eq_card_crossingEdges`,
  `SimpleGraph.edgeIsoperimetric_le_mul_vertexIsoperimetric`,
  `SimpleGraph.edgeIsoperimetric_le_maxDegree_mul_vertexIsoperimetric`
- `Digraph.outVertexIsoperimetric_le_ceil_div_floor`, `Digraph.outVertexIsoperimetric_le_two`,
  `Digraph.outVertexIsoperimetric_le_one_of_even`
- `Digraph.IsBalanced.ncard_extBoundary_reverse_le`,
  `Digraph.IsBalanced.ncard_extBoundarySet_toSimpleGraphInclusive_le`,
  `Digraph.outVertexIsoperimetric_le_toSimpleGraphInclusive`,
  `Digraph.IsBalanced.vertexIsoperimetric_toSimpleGraphInclusive_le`,
  `Digraph.IsBalanced.inVertexIsoperimetric_le`,
  `Digraph.IsBalanced.outVertexIsoperimetric_div_le_inVertexIsoperimetric`
- `Digraph.IsVertexTransitive.toSimpleGraphInclusive`,
  `SimpleGraph.IsVertexTransitive.babaiSzegedy_extBoundarySet`,
  `SimpleGraph.IsVertexTransitive.babaiSzegedy_vertexIsoperimetric`
-/

@[expose] public section

open Finset Function

namespace Digraph

section MaxDegrees
variable {V W : Type*} [Fintype V]

/-- The maximum outdegree `Finset.univ.sup D.outDegree` of a finite digraph `D`. -/
noncomputable def maxOutDegree (D : Digraph V) : ℕ := Finset.univ.sup D.outDegree

lemma maxOutDegree_def (D : Digraph V) : D.maxOutDegree = Finset.univ.sup D.outDegree := rfl

/-- The maximum indegree `Finset.univ.sup D.inDegree` of a finite digraph `D`. -/
noncomputable def maxInDegree (D : Digraph V) : ℕ := Finset.univ.sup D.inDegree

lemma maxInDegree_def (D : Digraph V) : D.maxInDegree = Finset.univ.sup D.inDegree := rfl

/-- Every vertex outdegree is bounded above by `D.maxOutDegree`. -/
theorem outDegree_le_maxOutDegree (D : Digraph V) (v : V) : D.outDegree v ≤ D.maxOutDegree :=
  Finset.le_sup (f := D.outDegree) (Finset.mem_univ v)

/-- Every vertex indegree is bounded above by `D.maxInDegree`. -/
theorem inDegree_le_maxInDegree (D : Digraph V) (v : V) : D.inDegree v ≤ D.maxInDegree :=
  Finset.le_sup (f := D.inDegree) (Finset.mem_univ v)

@[grind =] theorem maxOutDegree_le_iff {D : Digraph V} {k : ℕ} :
    D.maxOutDegree ≤ k ↔ ∀ v : V, D.outDegree v ≤ k := by simp [maxOutDegree_def]

@[grind =] theorem maxInDegree_le_iff {D : Digraph V} {k : ℕ} :
    D.maxInDegree ≤ k ↔ ∀ v : V, D.inDegree v ≤ k := by simp [maxInDegree_def]

/-- The maximum outdegree of `D.reverse` equals the maximum indegree of `D`. -/
@[simp, grind =] theorem maxOutDegree_reverse (D : Digraph V) :
    D.reverse.maxOutDegree = D.maxInDegree := Finset.sup_congr rfl fun v _ ↦ D.outDegree_reverse v

/-- The maximum indegree of `D.reverse` equals the maximum outdegree of `D`. -/
@[simp, grind =] theorem maxInDegree_reverse (D : Digraph V) :
    D.reverse.maxInDegree = D.maxOutDegree := Finset.sup_congr rfl fun v _ ↦ D.inDegree_reverse v

@[simp] theorem maxOutDegree_bot : (⊥ : Digraph V).maxOutDegree = 0 := by simp [maxOutDegree_def]

@[simp] theorem maxInDegree_bot : (⊥ : Digraph V).maxInDegree = 0 := by simp [maxInDegree_def]

/-- In a balanced finite digraph, the maximum indegree equals the maximum outdegree. -/
theorem IsBalanced.maxInDegree_eq_maxOutDegree {D : Digraph V} (h : D.IsBalanced) :
    D.maxInDegree = D.maxOutDegree := Finset.sup_congr rfl fun v _ ↦ h.inDegree_eq_outDegree v

/-- Digraph isomorphisms preserve maximum outdegree. -/
theorem Iso.maxOutDegree_eq [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.maxOutDegree = D.maxOutDegree := by
  refine le_antisymm (maxOutDegree_le_iff.mpr fun w ↦ ?_) (maxOutDegree_le_iff.mpr fun v ↦ ?_)
  · obtain ⟨v, rfl⟩ := φ.surjective w; rw [φ.outDegree_eq v]; exact D.outDegree_le_maxOutDegree v
  · rw [← φ.outDegree_eq v]; exact E.outDegree_le_maxOutDegree (φ v)

/-- Digraph isomorphisms preserve maximum indegree. -/
theorem Iso.maxInDegree_eq [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.maxInDegree = D.maxInDegree := by
  simpa only [maxOutDegree_reverse] using φ.reverse.maxOutDegree_eq
end MaxDegrees

section BoundaryLoopless
variable {V : Type*}

@[simp, grind =] theorem extBoundary_loopless (D : Digraph V) (X : Set V) :
    D.loopless.extBoundary X = D.extBoundary X := by
  ext y; simp only [mem_extBoundary_iff, mem_outImage_iff, loopless_adj]
  exact ⟨fun ⟨⟨x, hx, hxy, _⟩, hy⟩ ↦ ⟨⟨x, hx, hxy⟩, hy⟩,
    fun ⟨⟨x, hx, hxy⟩, hy⟩ ↦ ⟨⟨x, hx, hxy, fun h ↦ hy (h ▸ hx)⟩, hy⟩⟩
end BoundaryLoopless

section VertexIsoperimetry
variable {V W : Type*} [Fintype V]

private lemma bddBelow_ratio_set (f : Finset V → ℕ) :
    BddBelow {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      r = (f A : ℝ) / A.card} :=
  ⟨0, by rintro _ ⟨A, _, _, rfl⟩; positivity⟩

private lemma exists_finset_sInf_ratio_eq (hcard : 2 ≤ Fintype.card V) (f : Finset V → ℕ) :
    ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      sInf {r : ℝ | ∃ B : Finset V, 0 < B.card ∧ 2 * B.card ≤ Fintype.card V ∧
        r = (f B : ℝ) / B.card} = (f A : ℝ) / A.card := by
  classical
  let T : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V ↦ 0 < A.card ∧ 2 * A.card ≤ Fintype.card V
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hTne : T.Nonempty := ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simpa⟩⟩
  obtain ⟨A, hAT, hAmin⟩ := T.exists_min_image (fun B ↦ (f B : ℝ) / B.card) hTne
  have hA := (Finset.mem_filter.mp hAT).2
  refine ⟨A, hA.1, hA.2, le_antisymm (csInf_le (bddBelow_ratio_set f) ⟨A, hA.1, hA.2, rfl⟩) ?_⟩
  exact le_csInf ⟨(f A : ℝ) / A.card, A, hA.1, hA.2, rfl⟩ fun _ ⟨B, hB1, hB2, hr⟩ ↦
    hr ▸ hAmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ B, hB1, hB2⟩)

private lemma sInf_ratio_le_of_le (hcard : 2 ≤ Fintype.card V) (f g : Finset V → ℕ) {c : ℝ}
    (hfg : ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
      (f A : ℝ) ≤ c * (g A : ℝ)) :
    sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      r = (f A : ℝ) / A.card} ≤
    c * sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      r = (g A : ℝ) / A.card} := by
  obtain ⟨A, hA1, hA2, hgA⟩ := exists_finset_sInf_ratio_eq hcard g
  rw [hgA]
  calc
    sInf _ ≤ (f A : ℝ) / A.card := csInf_le (bddBelow_ratio_set f) ⟨A, hA1, hA2, rfl⟩
    _ ≤ (c * (g A : ℝ)) / A.card := by gcongr; exact hfg A hA1 hA2
    _ = c * ((g A : ℝ) / A.card) := mul_div_assoc c _ _

private lemma iso_sInf_ratio_eq [Fintype W] (e : V ≃ W) (f : Finset V → ℕ) (g : Finset W → ℕ)
    (hfg : ∀ A : Finset V, g (A.map e.toEmbedding) = f A) :
    sInf {r : ℝ | ∃ B : Finset W, 0 < B.card ∧ 2 * B.card ≤ Fintype.card W ∧
      r = (g B : ℝ) / B.card} =
    sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      r = (f A : ℝ) / A.card} := by
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e
  congr 1; ext r; constructor
  · rintro ⟨B, hB1, hB2, rfl⟩
    let A : Finset V := B.map e.symm.toEmbedding
    have hAB : A.map e.toEmbedding = B := by ext w; simp [A]
    exact ⟨A, by simpa [A] using hB1, by simpa [A, hcard] using hB2, by rw [← hAB, hfg A]; simp [A]⟩
  · rintro ⟨A, hA1, hA2, rfl⟩
    exact ⟨A.map e.toEmbedding, by simpa using hA1, by simpa [← hcard] using hA2,
      by rw [hfg A]; simp⟩

/-- The out-vertex-isoperimetric number of a finite digraph `D`, defined as the infimum of
`|∂⁺ A| / |A|` over nonempty subsets `A` of size at most `|V| / 2`. -/
noncomputable def outVertexIsoperimetric (D : Digraph V) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
    r = ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card}

lemma outVertexIsoperimetric_def (D : Digraph V) :
    D.outVertexIsoperimetric =
      sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card} := rfl

/-- The in-vertex-isoperimetric number of a finite digraph `D`, equal to
`D.reverse.outVertexIsoperimetric`. -/
noncomputable def inVertexIsoperimetric (D : Digraph V) : ℝ := D.reverse.outVertexIsoperimetric

lemma inVertexIsoperimetric_def (D : Digraph V) :
    D.inVertexIsoperimetric = D.reverse.outVertexIsoperimetric := rfl

@[simp, grind =] theorem outVertexIsoperimetric_reverse (D : Digraph V) :
    D.reverse.outVertexIsoperimetric = D.inVertexIsoperimetric := rfl

@[simp, grind =] theorem inVertexIsoperimetric_reverse (D : Digraph V) :
    D.reverse.inVertexIsoperimetric = D.outVertexIsoperimetric := by
  rw [inVertexIsoperimetric_def, reverse_reverse]

/-- Every valid subset `A` (`0 < |A|` and `2|A| ≤ |V|`) bounds `D.outVertexIsoperimetric` above. -/
theorem outVertexIsoperimetric_le_div (D : Digraph V) {A : Finset V} (hpos : 0 < A.card)
    (hhalf : 2 * A.card ≤ Fintype.card V) :
    D.outVertexIsoperimetric ≤ ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card := by
  rw [outVertexIsoperimetric_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩ ⟨A, hpos, hhalf, rfl⟩

/-- When `2 ≤ Fintype.card V`, `D.outVertexIsoperimetric` is attained by a valid subset `A`. -/
theorem exists_finset_outVertexIsoperimetric_eq (D : Digraph V) (hcard : 2 ≤ Fintype.card V) :
    ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      D.outVertexIsoperimetric = ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card := by
  rw [outVertexIsoperimetric_def]
  exact exists_finset_sInf_ratio_eq hcard fun B ↦ (D.extBoundary (B : Set V)).ncard

/-- Lower-bound characterization of `D.outVertexIsoperimetric` when `2 ≤ Fintype.card V`. -/
theorem le_outVertexIsoperimetric_iff (D : Digraph V) (hcard : 2 ≤ Fintype.card V) {c : ℝ} :
    c ≤ D.outVertexIsoperimetric ↔
      ∀ A : Finset V, 0 < A.card → 2 * A.card ≤ Fintype.card V →
        c ≤ ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card := by
  refine ⟨fun hc A hpos hhalf ↦ hc.trans (D.outVertexIsoperimetric_le_div hpos hhalf), fun h ↦ ?_⟩
  obtain ⟨A, hpos, hhalf, hA⟩ := D.exists_finset_outVertexIsoperimetric_eq hcard
  exact hA ▸ h A hpos hhalf

/-- The out-vertex-isoperimetric number is always nonnegative. -/
theorem outVertexIsoperimetric_nonneg (D : Digraph V) : 0 ≤ D.outVertexIsoperimetric := by
  by_cases hcard : 2 ≤ Fintype.card V
  · rw [D.le_outVertexIsoperimetric_iff hcard]; intro A _ _; positivity
  · have hempty : {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    rw [outVertexIsoperimetric_def, hempty, Real.sInf_empty]

/-- The in-vertex-isoperimetric number is always nonnegative. -/
theorem inVertexIsoperimetric_nonneg (D : Digraph V) : 0 ≤ D.inVertexIsoperimetric :=
  D.reverse.outVertexIsoperimetric_nonneg

/-- Every strongly connected finite digraph on `≥ 2` vertices has `0 < D.outVertexIsoperimetric`. -/
theorem IsStronglyConnected.outVertexIsoperimetric_pos {D : Digraph V}
    (hsc : D.IsStronglyConnected) (hcard : 2 ≤ Fintype.card V) :
    0 < D.outVertexIsoperimetric := by
  obtain ⟨A, hpos, hhalf, hA⟩ := D.exists_finset_outVertexIsoperimetric_eq hcard
  rw [hA]
  have hnu : (A : Set V) ≠ Set.univ := fun huniv ↦ by
    have h := congrArg Set.ncard huniv
    rw [Set.ncard_coe_finset, Set.ncard_univ, Nat.card_eq_fintype_card] at h; omega
  obtain ⟨u, hu, v, hv, huv⟩ :=
    hsc.exists_adj_mem_notMem (Finset.coe_nonempty.mpr (Finset.card_pos.mp hpos)) hnu
  have hBpos : 0 < (D.extBoundary (A : Set V)).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, ⟨u, hu, huv⟩, hv⟩
  positivity

/-- Deleting self-loops leaves `D.outVertexIsoperimetric` unchanged. -/
@[simp] theorem outVertexIsoperimetric_loopless (D : Digraph V) :
    D.loopless.outVertexIsoperimetric = D.outVertexIsoperimetric := by
  simp only [outVertexIsoperimetric_def, extBoundary_loopless]

/-- Digraph isomorphisms preserve `outVertexIsoperimetric`. -/
theorem Iso.outVertexIsoperimetric_eq [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.outVertexIsoperimetric = D.outVertexIsoperimetric :=
  iso_sInf_ratio_eq φ.toEquiv (fun A ↦ (D.extBoundary (A : Set V)).ncard)
    (fun B ↦ (E.extBoundary (B : Set W)).ncard) fun A ↦ by
      have hcoe : ((A.map φ.toEquiv.toEmbedding : Finset W) : Set W) = φ '' (A : Set V) := by
        ext w; simp
      rw [hcoe, φ.extBoundary_image, Set.ncard_image_of_injective _ φ.injective]

/-- Digraph isomorphisms preserve `inVertexIsoperimetric`. -/
theorem Iso.inVertexIsoperimetric_eq [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    E.inVertexIsoperimetric = D.inVertexIsoperimetric := φ.reverse.outVertexIsoperimetric_eq

private lemma ncard_extBoundary_le_sub_card (D : Digraph V) (A : Finset V) :
    (D.extBoundary (A : Set V)).ncard ≤ Fintype.card V - A.card := by
  have hle : (D.extBoundary (A : Set V)).ncard ≤ ((A : Set V)ᶜ).ncard :=
    Set.ncard_le_ncard (fun _ hy ↦ hy.2) (Set.toFinite _)
  have hunion := Set.ncard_union_eq (disjoint_compl_right (a := (A : Set V)))
    (Set.toFinite _) (Set.toFinite _)
  rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card,
    Set.ncard_coe_finset] at hunion
  omega

/-- Universal half-set upper bound: for `3 ≤ Fintype.card V`,
`D.outVertexIsoperimetric ≤ ⌈n/2⌉ / ⌊n/2⌋`. -/
theorem outVertexIsoperimetric_le_ceil_div_floor (D : Digraph V) (hcard : 3 ≤ Fintype.card V) :
    D.outVertexIsoperimetric ≤
      (((Fintype.card V + 1) / 2 : ℕ) : ℝ) / ((Fintype.card V / 2 : ℕ) : ℝ) := by
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (show Fintype.card V / 2 ≤ (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
  have hB_le : (D.extBoundary (A : Set V)).ncard ≤ (Fintype.card V + 1) / 2 := by
    have := D.ncard_extBoundary_le_sub_card A; omega
  calc
    D.outVertexIsoperimetric ≤ ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card :=
      D.outVertexIsoperimetric_le_div (by omega) (by omega)
    _ ≤ (((Fintype.card V + 1) / 2 : ℕ) : ℝ) / ((Fintype.card V / 2 : ℕ) : ℝ) := by
      rw [hAcard]; gcongr

/-- Universal upper bound `D.outVertexIsoperimetric ≤ 2` for every digraph on `≥ 3` vertices. -/
theorem outVertexIsoperimetric_le_two (D : Digraph V) (hcard : 3 ≤ Fintype.card V) :
    D.outVertexIsoperimetric ≤ 2 := by
  refine (D.outVertexIsoperimetric_le_ceil_div_floor hcard).trans ?_
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < Fintype.card V / 2))]
  exact_mod_cast (show (Fintype.card V + 1) / 2 ≤ 2 * (Fintype.card V / 2) by omega)

/-- For every digraph on an even number `≥ 2` of vertices, `D.outVertexIsoperimetric ≤ 1`. -/
theorem outVertexIsoperimetric_le_one_of_even (D : Digraph V) (hcard : 2 ≤ Fintype.card V)
    (heven : Even (Fintype.card V)) : D.outVertexIsoperimetric ≤ 1 := by
  obtain ⟨m, hm⟩ := heven
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq
    (show m ≤ (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
  have hB_le : (D.extBoundary (A : Set V)).ncard ≤ m := by
    have := D.ncard_extBoundary_le_sub_card A; omega
  calc
    D.outVertexIsoperimetric ≤ ((D.extBoundary (A : Set V)).ncard : ℝ) / A.card :=
      D.outVertexIsoperimetric_le_div (by omega) (by omega)
    _ ≤ (m : ℝ) / m := by rw [hAcard]; gcongr
    _ = 1 := div_self (by exact_mod_cast (by omega : m ≠ 0))

/-- Finite bound on outgoing cut arcs against a uniform indegree cap `d` on boundary vertices. -/
private lemma outCutArcCount_le_mul_ncard_extBoundary (D : Digraph V) (A : Finset V) {d : ℕ}
    (hdeg : ∀ v : V, D.inDegree v ≤ d) :
    D.outCutArcCount A ≤ d * (D.extBoundary (A : Set V)).ncard := by
  classical
  rw [outCutArcCount_eq_card_filter]
  let B : Finset V := (D.extBoundary (A : Set V)).toFinset
  have hBcard : B.card = (D.extBoundary (A : Set V)).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hsub : (Finset.univ.filter fun p : V × V ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ D.Adj p.1 p.2) ⊆
      B.biUnion fun v ↦ (Finset.univ.filter fun u : V ↦ D.Adj u v).image fun u ↦ (u, v) :=
    fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_biUnion.mpr ⟨p.2, Set.mem_toFinset.mpr ⟨⟨p.1, hp.1, hp.2.2⟩, hp.2.1⟩,
        Finset.mem_image.mpr ⟨p.1, by simp [hp.2.2], rfl⟩⟩
  calc
    #(Finset.univ.filter fun p : V × V ↦ p.1 ∈ A ∧ p.2 ∉ A ∧ D.Adj p.1 p.2)
        ≤ ∑ v ∈ B, #((Finset.univ.filter fun u : V ↦ D.Adj u v).image fun u ↦ (u, v)) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ v ∈ B, D.inDegree v := Finset.sum_le_sum fun v _ ↦ by
      rw [D.inDegree_eq_card_filter]; exact Finset.card_image_le
    _ ≤ ∑ _v ∈ B, d := Finset.sum_le_sum fun v _ ↦ hdeg v
    _ = d * (D.extBoundary (A : Set V)).ncard := by
      rw [Finset.sum_const, smul_eq_mul, hBcard, mul_comm]
end VertexIsoperimetry

end Digraph

namespace SimpleGraph

section MaxOutDegreeBridge
variable {V : Type*} [Fintype V]

@[simp] theorem outDegree_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toDigraph.outDegree v = G.degree v := by
  rw [Digraph.outDegree_def, ← G.ncard_neighborSet]; congr 1

/-- The maximum outdegree of `G.toDigraph` equals `G.maxDegree`. -/
@[simp, grind =] theorem maxOutDegree_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.maxOutDegree = G.maxDegree :=
  le_antisymm (Digraph.maxOutDegree_le_iff.mpr fun v ↦ by
      rw [outDegree_toDigraph]; exact G.degree_le_maxDegree v)
    (G.maxDegree_le_of_forall_degree_le _ fun v ↦
      outDegree_toDigraph G v ▸ G.toDigraph.outDegree_le_maxOutDegree v)

@[simp] theorem maxInDegree_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.maxInDegree = G.maxDegree := by
  rw [← Digraph.maxOutDegree_reverse, reverse_toDigraph, maxOutDegree_toDigraph]
end MaxOutDegreeBridge

section VertexBoundary
variable {V W : Type*}

/-- The exterior vertex boundary `G.toDigraph.extBoundary A` of `A` in a simple graph `G`. -/
def extBoundarySet (G : SimpleGraph V) (A : Set V) : Set V := G.toDigraph.extBoundary A

lemma extBoundarySet_def (G : SimpleGraph V) (A : Set V) :
    G.extBoundarySet A = G.toDigraph.extBoundary A := rfl

@[simp, grind =] theorem mem_extBoundarySet_iff {G : SimpleGraph V} {A : Set V} {v : V} :
    v ∈ G.extBoundarySet A ↔ (∃ u ∈ A, G.Adj u v) ∧ v ∉ A := by simp [extBoundarySet_def]

theorem Iso.extBoundarySet_image {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (A : Set V) : H.extBoundarySet (φ '' A) = φ '' G.extBoundarySet A := by
  let ψ : G.toDigraph.Iso H.toDigraph := { toEquiv := φ.toEquiv, map_rel_iff' := φ.map_rel_iff }
  exact ψ.extBoundary_image A
end VertexBoundary

section GraphIsoperimetry
variable {V W : Type*} [Fintype V]

/-- The vertex-isoperimetric number `G.toDigraph.outVertexIsoperimetric` of a finite simple graph.
-/
noncomputable def vertexIsoperimetric (G : SimpleGraph V) : ℝ :=
  G.toDigraph.outVertexIsoperimetric

lemma vertexIsoperimetric_def (G : SimpleGraph V) :
    G.vertexIsoperimetric = G.toDigraph.outVertexIsoperimetric := rfl

/-- The unnormalized edge-isoperimetric number `h_E(G)` of a finite simple graph `G`. -/
noncomputable def edgeIsoperimetric (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
    r = (G.toDigraph.outCutArcCount A : ℝ) / A.card}

lemma edgeIsoperimetric_def (G : SimpleGraph V) :
    G.edgeIsoperimetric =
      sInf {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
        r = (G.toDigraph.outCutArcCount A : ℝ) / A.card} := rfl

/-- `G.toDigraph.outCutArcCount A` equals the number of crossing edges between `A` and `Aᶜ`. -/
theorem outCutArcCount_toDigraph_eq_card_crossingEdges [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    G.toDigraph.outCutArcCount A =
      #(G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)) := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter]
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj] at hp
      exact Finset.mem_filter.mpr ⟨G.mem_edgeFinset.mpr hp.2.2, p.1, hp.1, p.2, hp.2.1, rfl⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj] at hp₁ hp₂
      exact (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
        fun ⟨_, h2⟩ ↦ (hp₁.2.1 (h2 ▸ hp₂.1)).elim)
    (fun e he ↦ by
      obtain ⟨heG, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
      exact ⟨(u, v), by simp [hu, hv, (G.mem_edgeSet).mp (G.mem_edgeFinset.mp heG)], rfl⟩)

/-- Every valid subset `A` yields an upper bound on `G.vertexIsoperimetric`. -/
theorem vertexIsoperimetric_le_div (G : SimpleGraph V) {A : Finset V} (hpos : 0 < A.card)
    (hhalf : 2 * A.card ≤ Fintype.card V) :
    G.vertexIsoperimetric ≤ ((G.extBoundarySet (A : Set V)).ncard : ℝ) / A.card :=
  G.toDigraph.outVertexIsoperimetric_le_div hpos hhalf

/-- When `2 ≤ Fintype.card V`, `G.vertexIsoperimetric` is attained by a valid subset `A`. -/
theorem exists_finset_vertexIsoperimetric_eq (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      G.vertexIsoperimetric = ((G.extBoundarySet (A : Set V)).ncard : ℝ) / A.card :=
  G.toDigraph.exists_finset_outVertexIsoperimetric_eq hcard

/-- Every valid subset `A` yields an upper bound on `G.edgeIsoperimetric`. -/
theorem edgeIsoperimetric_le_div (G : SimpleGraph V) {A : Finset V} (hpos : 0 < A.card)
    (hhalf : 2 * A.card ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤ (G.toDigraph.outCutArcCount A : ℝ) / A.card := by
  rw [edgeIsoperimetric_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; positivity⟩ ⟨A, hpos, hhalf, rfl⟩

/-- When `2 ≤ Fintype.card V`, `G.edgeIsoperimetric` is attained by a valid subset `A`. -/
theorem exists_finset_edgeIsoperimetric_eq (G : SimpleGraph V) (hcard : 2 ≤ Fintype.card V) :
    ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
      G.edgeIsoperimetric = (G.toDigraph.outCutArcCount A : ℝ) / A.card :=
  Digraph.exists_finset_sInf_ratio_eq hcard G.toDigraph.outCutArcCount

/-- Graph isomorphisms preserve `vertexIsoperimetric`. -/
theorem Iso.vertexIsoperimetric_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : H.vertexIsoperimetric = G.vertexIsoperimetric := by
  let ψ : G.toDigraph.Iso H.toDigraph := { toEquiv := φ.toEquiv, map_rel_iff' := φ.map_rel_iff }
  exact ψ.outVertexIsoperimetric_eq

/-- Graph isomorphisms preserve `edgeIsoperimetric`. -/
theorem Iso.edgeIsoperimetric_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : H.edgeIsoperimetric = G.edgeIsoperimetric :=
  Digraph.iso_sInf_ratio_eq φ.toEquiv G.toDigraph.outCutArcCount H.toDigraph.outCutArcCount
    fun A ↦ by
      classical
      rw [Digraph.outCutArcCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter]
      exact (Finset.card_bij (fun p _ ↦ (φ p.1, φ p.2))
        (fun p hp ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk, toDigraph_adj] at hp ⊢
          exact ⟨⟨p.1, hp.1, rfl⟩, fun ⟨a, ha, h⟩ ↦ hp.2.1 (φ.injective h ▸ ha),
            φ.map_rel_iff.mpr hp.2.2⟩)
        (fun p₁ _ p₂ _ h ↦ Prod.ext (φ.injective (congrArg Prod.fst h))
          (φ.injective (congrArg Prod.snd h)))
        (fun q hq ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk, toDigraph_adj] at hq
          obtain ⟨u, hu, huq⟩ := hq.1
          exact ⟨(u, φ.symm q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu,
            fun hv ↦ hq.2.1 ⟨φ.symm q.2, hv, φ.apply_symm_apply q.2⟩,
            (toDigraph_adj G _ _).mpr (φ.map_rel_iff.mp (by simpa [huq] using hq.2.2))⟩,
            Prod.ext huq (φ.apply_symm_apply q.2)⟩)).symm

/-- If `∀ v, G.degree v ≤ d`, then `G.edgeIsoperimetric ≤ d * G.vertexIsoperimetric`. -/
theorem edgeIsoperimetric_le_mul_vertexIsoperimetric (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d) (hcard : 2 ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤ (d : ℝ) * G.vertexIsoperimetric := by
  rw [edgeIsoperimetric_def, vertexIsoperimetric_def, Digraph.outVertexIsoperimetric_def]
  exact Digraph.sInf_ratio_le_of_le hcard G.toDigraph.outCutArcCount
    (fun A ↦ (G.toDigraph.extBoundary (A : Set V)).ncard) fun A _ _ ↦ by
      have h := Digraph.outCutArcCount_le_mul_ncard_extBoundary G.toDigraph A fun v ↦ by
        rw [← Digraph.outDegree_reverse, reverse_toDigraph, outDegree_toDigraph]; exact hdeg v
      exact_mod_cast h

/-- Specialization of `edgeIsoperimetric_le_mul_vertexIsoperimetric` to `d = G.maxDegree`. -/
theorem edgeIsoperimetric_le_maxDegree_mul_vertexIsoperimetric (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V) :
    G.edgeIsoperimetric ≤ (G.maxDegree : ℝ) * G.vertexIsoperimetric :=
  G.edgeIsoperimetric_le_mul_vertexIsoperimetric G.degree_le_maxDegree hcard
end GraphIsoperimetry

end SimpleGraph

namespace Digraph

section BoundaryToSimpleGraph
variable {V : Type*}

/-- `D.toSimpleGraphInclusive.extBoundarySet A = D.extBoundary A ∪ D.reverse.extBoundary A`. -/
theorem extBoundarySet_toSimpleGraphInclusive (D : Digraph V) (A : Set V) :
    D.toSimpleGraphInclusive.extBoundarySet A = D.extBoundary A ∪ D.reverse.extBoundary A := by
  ext y
  simp only [SimpleGraph.mem_extBoundarySet_iff, Set.mem_union, mem_extBoundary_iff,
    mem_outImage_iff, reverse_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨⟨x, hx, _, h⟩, hy⟩ ↦ h.elim (fun hxy ↦ .inl ⟨⟨x, hx, hxy⟩, hy⟩)
      fun hyx ↦ .inr ⟨⟨x, hx, hyx⟩, hy⟩,
    fun h ↦ h.elim (fun ⟨⟨x, hx, hxy⟩, hy⟩ ↦ ⟨⟨x, hx, fun e ↦ hy (e ▸ hx), .inl hxy⟩, hy⟩)
      fun ⟨⟨x, hx, hyx⟩, hy⟩ ↦ ⟨⟨x, hx, fun e ↦ hy (e ▸ hx), .inr hyx⟩, hy⟩⟩
end BoundaryToSimpleGraph

section EulerianComparison
variable {V : Type*} [Fintype V]

/-- **Babai's Eulerian in/out boundary comparison**: in a finite balanced digraph `D`, every vertex
subset `A` satisfies `|∂⁻ A| ≤ D⁻ · |∂⁺ A|`. -/
theorem IsBalanced.ncard_extBoundary_reverse_le {D : Digraph V} (hbal : D.IsBalanced)
    (A : Set V) : (D.reverse.extBoundary A).ncard ≤ D.maxInDegree * (D.extBoundary A).ncard := by
  classical
  let Af : Finset V := A.toFinset
  rw [← Set.coe_toFinset A]
  have hrev : (D.reverse.extBoundary (Af : Set V)).ncard ≤ D.inCutArcCount Af := by
    rw [inCutArcCount_eq_card_filter, ← Set.coe_toFinset (D.reverse.extBoundary (Af : Set V)),
      Set.ncard_coe_finset]
    refine (Finset.card_le_card (t := (Finset.univ.filter
      fun p : V × V ↦ p.1 ∉ Af ∧ p.2 ∈ Af ∧ D.Adj p.1 p.2).image Prod.fst)
      fun v hv ↦ ?_).trans Finset.card_image_le
    obtain ⟨⟨u, hu, hvu⟩, hvA⟩ := Set.mem_toFinset.mp hv
    exact Finset.mem_image.mpr
      ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA, hu, reverse_adj.mp hvu⟩, rfl⟩
  exact hrev.trans ((isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount.mp hbal Af).symm ▸
    outCutArcCount_le_mul_ncard_extBoundary D Af D.inDegree_le_maxInDegree)

/-- In a finite balanced digraph `D`, the undirected vertex boundary of `A` in
`D.toSimpleGraphInclusive` has size at most `(D.maxInDegree + 1) * |∂⁺ A|`. -/
theorem IsBalanced.ncard_extBoundarySet_toSimpleGraphInclusive_le {D : Digraph V}
    (hbal : D.IsBalanced) (A : Set V) :
    (D.toSimpleGraphInclusive.extBoundarySet A).ncard ≤
      (D.maxInDegree + 1) * (D.extBoundary A).ncard := by
  rw [extBoundarySet_toSimpleGraphInclusive]
  calc
    (D.extBoundary A ∪ D.reverse.extBoundary A).ncard
        ≤ (D.extBoundary A).ncard + (D.reverse.extBoundary A).ncard := Set.ncard_union_le _ _
    _ ≤ (D.extBoundary A).ncard + D.maxInDegree * (D.extBoundary A).ncard :=
      Nat.add_le_add_left (hbal.ncard_extBoundary_reverse_le A) _
    _ = (D.maxInDegree + 1) * (D.extBoundary A).ncard := by ring

/-- `D.outVertexIsoperimetric ≤ D.toSimpleGraphInclusive.vertexIsoperimetric`. -/
theorem outVertexIsoperimetric_le_toSimpleGraphInclusive (D : Digraph V) :
    D.outVertexIsoperimetric ≤ D.toSimpleGraphInclusive.vertexIsoperimetric := by
  rw [SimpleGraph.vertexIsoperimetric_def, outVertexIsoperimetric_def, outVertexIsoperimetric_def]
  by_cases hcard : 2 ≤ Fintype.card V
  · simpa only [one_mul] using sInf_ratio_le_of_le hcard
      (fun A ↦ (D.extBoundary (A : Set V)).ncard)
      (fun A ↦ (D.toSimpleGraphInclusive.toDigraph.extBoundary (A : Set V)).ncard) (c := 1)
      fun A _ _ ↦ by
        rw [one_mul]
        exact_mod_cast Set.ncard_le_ncard
          (by rw [← SimpleGraph.extBoundarySet_def, extBoundarySet_toSimpleGraphInclusive]
              exact Set.subset_union_left) (Set.toFinite _)
  · have hempty : ∀ f : Finset V → ℕ,
        {r : ℝ | ∃ A : Finset V, 0 < A.card ∧ 2 * A.card ≤ Fintype.card V ∧
          r = (f A : ℝ) / A.card} = ∅ := fun f ↦ Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨_, h1, h2, _⟩ ↦ by omega
    rw [hempty, hempty]

/-- `D.inVertexIsoperimetric ≤ D.toSimpleGraphInclusive.vertexIsoperimetric`. -/
theorem inVertexIsoperimetric_le_toSimpleGraphInclusive (D : Digraph V) :
    D.inVertexIsoperimetric ≤ D.toSimpleGraphInclusive.vertexIsoperimetric := by
  rw [inVertexIsoperimetric_def, ← toSimpleGraphInclusive_reverse]
  exact D.reverse.outVertexIsoperimetric_le_toSimpleGraphInclusive

/-- In a finite balanced digraph on `≥ 2` vertices,
`D.toSimpleGraphInclusive.vertexIsoperimetric ≤ (D.maxInDegree + 1) * D.outVertexIsoperimetric`. -/
theorem IsBalanced.vertexIsoperimetric_toSimpleGraphInclusive_le {D : Digraph V}
    (hbal : D.IsBalanced) (hcard : 2 ≤ Fintype.card V) :
    D.toSimpleGraphInclusive.vertexIsoperimetric ≤
      (D.maxInDegree + 1 : ℝ) * D.outVertexIsoperimetric := by
  rw [SimpleGraph.vertexIsoperimetric_def, outVertexIsoperimetric_def, outVertexIsoperimetric_def]
  exact sInf_ratio_le_of_le hcard
    (fun A ↦ (D.toSimpleGraphInclusive.toDigraph.extBoundary (A : Set V)).ncard)
    (fun A ↦ (D.extBoundary (A : Set V)).ncard) fun A _ _ ↦ by
      exact_mod_cast hbal.ncard_extBoundarySet_toSimpleGraphInclusive_le (A : Set V)

/-- In a finite balanced digraph on `≥ 2` vertices,
`D.inVertexIsoperimetric ≤ D.maxInDegree * D.outVertexIsoperimetric`. -/
theorem IsBalanced.inVertexIsoperimetric_le {D : Digraph V} (hbal : D.IsBalanced)
    (hcard : 2 ≤ Fintype.card V) :
    D.inVertexIsoperimetric ≤ (D.maxInDegree : ℝ) * D.outVertexIsoperimetric := by
  rw [inVertexIsoperimetric_def, outVertexIsoperimetric_def, outVertexIsoperimetric_def]
  exact sInf_ratio_le_of_le hcard
    (fun A ↦ (D.reverse.extBoundary (A : Set V)).ncard)
    (fun A ↦ (D.extBoundary (A : Set V)).ncard) fun A _ _ ↦ by
      exact_mod_cast hbal.ncard_extBoundary_reverse_le (A : Set V)

/-- In a finite balanced digraph on `≥ 2` vertices,
`D.toSimpleGraphInclusive.vertexIsoperimetric ≤ (D.maxOutDegree + 1) * D.inVertexIsoperimetric`. -/
theorem IsBalanced.vertexIsoperimetric_toSimpleGraphInclusive_le_inVertexIsoperimetric
    {D : Digraph V} (hbal : D.IsBalanced) (hcard : 2 ≤ Fintype.card V) :
    D.toSimpleGraphInclusive.vertexIsoperimetric ≤
      (D.maxOutDegree + 1 : ℝ) * D.inVertexIsoperimetric := by
  simpa only [toSimpleGraphInclusive_reverse, maxInDegree_reverse, outVertexIsoperimetric_reverse]
    using hbal.reverse.vertexIsoperimetric_toSimpleGraphInclusive_le hcard

/-- In a strongly connected balanced finite digraph on `≥ 2` vertices,
`D.outVertexIsoperimetric / D.maxOutDegree ≤ D.inVertexIsoperimetric`. -/
theorem IsBalanced.outVertexIsoperimetric_div_le_inVertexIsoperimetric {D : Digraph V}
    (hbal : D.IsBalanced) (hsc : D.IsStronglyConnected) (hcard : 2 ≤ Fintype.card V) :
    D.outVertexIsoperimetric / (D.maxOutDegree : ℝ) ≤ D.inVertexIsoperimetric := by
  have hmax_pos : (0 : ℝ) < (D.maxOutDegree : ℝ) := by
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hnu : ({u} : Set V) ≠ Set.univ := fun h ↦
      huv.symm (Set.mem_singleton_iff.mp (h ▸ Set.mem_univ v))
    obtain ⟨x, -, y, -, hxy⟩ := hsc.exists_adj_mem_notMem ⟨u, rfl⟩ hnu
    exact_mod_cast lt_of_lt_of_le (outDegree_pos_iff.mpr ⟨y, hxy⟩) (D.outDegree_le_maxOutDegree x)
  rw [div_le_iff₀ hmax_pos, mul_comm]
  simpa only [inVertexIsoperimetric_reverse, maxInDegree_reverse, outVertexIsoperimetric_reverse]
    using hbal.reverse.inVertexIsoperimetric_le hcard
end EulerianComparison

end Digraph

namespace SimpleGraph

section VertexTransitivity
variable {V W : Type*}

theorem isVertexTransitive_top : (⊤ : SimpleGraph V).IsVertexTransitive := by
  classical
  exact fun u v ↦
    ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := by simp }, Equiv.swap_apply_left u v⟩

theorem isVertexTransitive_bot : (⊥ : SimpleGraph V).IsVertexTransitive := by
  classical
  exact fun u v ↦
    ⟨{ toEquiv := Equiv.swap u v, map_rel_iff' := by simp }, Equiv.swap_apply_left u v⟩

/-- Graph isomorphisms preserve and reflect vertex-transitivity. -/
theorem Iso.isVertexTransitive_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.IsVertexTransitive ↔ H.IsVertexTransitive :=
  ⟨fun h x y ↦ let ⟨ψ, hψ⟩ := h (φ.symm x) (φ.symm y); ⟨φ.symm.trans (ψ.trans φ), by simp [hψ]⟩,
   fun h u v ↦ let ⟨ψ, hψ⟩ := h (φ u) (φ v); ⟨φ.trans (ψ.trans φ.symm), by simp [hψ]⟩⟩

/-- Nontrivial positive and negative witnesses for `SimpleGraph.IsVertexTransitive` on `Fin 3`. -/
theorem exists_fin_three_isVertexTransitive_and_not_isVertexTransitive :
    (∃ G : SimpleGraph (Fin 3), G.IsVertexTransitive) ∧
      ∃ H : SimpleGraph (Fin 3), ¬ H.IsVertexTransitive := by
  let H : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun u v : Fin 3 ↦ u = 0 ∧ v = 1
  refine ⟨⟨⊤, isVertexTransitive_top⟩, ⟨H, fun h ↦ ?_⟩⟩
  obtain ⟨φ, hφ⟩ := h 0 2
  have hadj : H.Adj 2 (φ 1) := hφ ▸ φ.map_rel_iff.mpr ⟨by decide, .inl ⟨rfl, rfl⟩⟩
  rcases hadj.2 with ⟨h20, _⟩ | ⟨_, h21⟩
  · exact absurd h20 (by decide)
  · exact absurd h21 (by decide)
end VertexTransitivity

end SimpleGraph

namespace Digraph

/-- The inclusive underlying simple graph of a vertex-transitive digraph is vertex-transitive. -/
theorem IsVertexTransitive.toSimpleGraphInclusive {V : Type*} {D : Digraph V}
    (h : D.IsVertexTransitive) : D.toSimpleGraphInclusive.IsVertexTransitive := by
  intro u v; obtain ⟨φ, hφ⟩ := h u v
  refine ⟨{ toEquiv := φ.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ }, hφ⟩
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨fun e ↦ hne (congrArg φ e), h.imp φ.map_rel_iff.mp φ.map_rel_iff.mp⟩,
    fun ⟨hne, h⟩ ↦ ⟨fun e ↦ hne (φ.injective e), h.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr⟩⟩

end Digraph

namespace SimpleGraph

section BabaiSzegedy

private lemma walk_cross_mem_extBoundarySet {V : Type*} {G : SimpleGraph V} {A : Finset V}
    {u₀ v : V} (P : G.Walk u₀ v) (φ : G ≃g G)
    (hcross : (φ u₀ ∈ A ∧ φ v ∉ A) ∨ (φ u₀ ∉ A ∧ φ v ∈ A)) :
    (∃ i ∈ Finset.Icc 1 P.length, φ (P.getVert i) ∈ G.extBoundarySet (A : Set V)) ∨
      (φ u₀ ∈ G.extBoundarySet (A : Set V) ∧ φ v ∈ A) := by
  classical
  have hstart : P.getVert 0 = u₀ := P.getVert_zero
  have hend : P.getVert P.length = v := P.getVert_length
  rcases hcross with ⟨hu₀, hv⟩ | ⟨hu₀, hv⟩
  · have hex : ∃ n, φ (P.getVert n) ∉ A := ⟨P.length, by simpa [hend] using hv⟩
    let k := Nat.find hex
    have hk_not : φ (P.getVert k) ∉ A := Nat.find_spec hex
    have hk_le : k ≤ P.length := Nat.find_le (by simpa [hend] using hv)
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hk_not (by simpa [hk0, hstart] using hu₀)
    have hprev : φ (P.getVert (k - 1)) ∈ A := by
      by_contra hnot; exact Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one) hnot
    have hadj : G.Adj (P.getVert (k - 1)) (P.getVert k) := by
      have h := P.adj_getVert_succ (i := k - 1) (by omega); rwa [Nat.sub_add_cancel hk_pos] at h
    exact .inl ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩,
      mem_extBoundarySet_iff.mpr ⟨⟨φ (P.getVert (k - 1)), hprev, φ.map_rel_iff.mpr hadj⟩, hk_not⟩⟩
  · let F : Finset ℕ := (Finset.Icc 0 P.length).filter fun j ↦ φ (P.getVert j) ∉ A
    have hS : F.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by simpa [hstart]⟩⟩
    let k := F.max' hS
    have hk_mem := Finset.max'_mem F hS
    have hk_le : k ≤ P.length := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).2
    have hk_not : φ (P.getVert k) ∉ A := (Finset.mem_filter.mp hk_mem).2
    have hk_lt : k < P.length :=
      lt_of_le_of_ne hk_le fun hkeq ↦ hk_not (by simpa [hkeq, hend] using hv)
    have hnext : φ (P.getVert (k + 1)) ∈ A := by
      by_contra hnot
      have hle : k + 1 ≤ k := Finset.le_max' F (k + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hk_lt⟩, hnot⟩)
      omega
    have hbdry : φ (P.getVert k) ∈ G.extBoundarySet (A : Set V) :=
      mem_extBoundarySet_iff.mpr
        ⟨⟨φ (P.getVert (k + 1)), hnext, φ.map_rel_iff.mpr (P.adj_getVert_succ hk_lt).symm⟩, hk_not⟩
    by_cases hk0 : k = 0
    · exact .inr ⟨by simpa [hk0, hstart] using hbdry, hv⟩
    · exact .inl ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hk_le⟩, hbdry⟩

variable {V : Type*} [Fintype V]

private lemma card_aut_mem_mul_card_eq [DecidableEq V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) [Fintype (G ≃g G)] (S : Finset V) (w : V) :
    Fintype.card V * #(Finset.univ.filter fun φ : G ≃g G ↦ φ w ∈ S) =
      Fintype.card (G ≃g G) * S.card := by
  have hind : ∀ u : V, #(Finset.univ.filter fun φ : G ≃g G ↦ φ u ∈ S) =
      #(Finset.univ.filter fun φ : G ≃g G ↦ φ w ∈ S) := fun u ↦ by
    obtain ⟨ψ, hψ⟩ := hvt w u
    refine Finset.card_bij (fun φ _ ↦ ψ.trans φ)
      (fun φ hφ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.trans_apply, hψ] at hφ ⊢
        exact hφ)
      (fun φ₁ _ φ₂ _ h ↦ by ext x; simpa using DFunLike.congr_fun h (ψ.symm x))
      (fun φ hφ ↦ ⟨ψ.symm.trans φ, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.trans_apply] at hφ ⊢
        simpa [← hψ] using hφ, by ext x; simp⟩)
  calc
    Fintype.card V * #(Finset.univ.filter fun φ : G ≃g G ↦ φ w ∈ S)
        = ∑ _u : V, #(Finset.univ.filter fun φ : G ≃g G ↦ φ w ∈ S) := by simp
    _ = ∑ u : V, #(Finset.univ.filter fun φ : G ≃g G ↦ φ u ∈ S) :=
      Finset.sum_congr rfl fun u _ ↦ (hind u).symm
    _ = ∑ φ : G ≃g G, ∑ u : V, if φ u ∈ S then 1 else 0 := by
      rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ Finset.card_filter _ _
    _ = ∑ φ : G ≃g G, S.card := Finset.sum_congr rfl fun φ _ ↦ by
      rw [← Finset.card_filter]
      exact Finset.card_bij (fun u _ ↦ φ u) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h ↦ φ.injective h)
        (fun y hy ↦ ⟨φ.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          φ.apply_symm_apply y⟩)
    _ = Fintype.card (G ≃g G) * S.card := by simp

private lemma card_prod_aut_filter [DecidableEq V] {G : SimpleGraph V} [Fintype (G ≃g G)]
    (T₁ : Finset (G ≃g G)) (T₂ : Finset V) :
    #(Finset.univ.filter fun p : (G ≃g G) × V ↦ p.1 ∈ T₁ ∧ p.1 p.2 ∈ T₂) = T₁.card * T₂.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.1 p.2))
    (fun p hp ↦ Finset.mem_product.mpr (Finset.mem_filter.mp hp).2)
    (fun p₁ _ p₂ _ heq ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq; rw [h1] at h2; exact Prod.ext h1 (p₂.1.injective h2))
    (fun q hq ↦ by
      obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
      exact ⟨(q.1, q.1.symm q.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1, by simpa using hq2⟩,
        Prod.ext rfl (q.1.apply_symm_apply q.2)⟩)

/-- **Babai--Szegedy local expansion (vertex-boundary form)**: in a finite connected
vertex-transitive simple graph `G` of order `N ≥ 2` and diameter `R`, every nonempty vertex subset
`A` satisfies `2 (1 - |A| / N) / (R + |A| / N) ≤ |∂_v A| / |A|`. -/
theorem IsVertexTransitive.babaiSzegedy_extBoundarySet {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V)
    {A : Finset V} (hA : A.Nonempty) :
    2 * (1 - (A.card : ℝ) / Fintype.card V) / ((G.diam : ℝ) + (A.card : ℝ) / Fintype.card V) ≤
      ((G.extBoundarySet (A : Set V)).ncard : ℝ) / A.card := by
  classical
  have : Finite (G ≃g G) :=
    Finite.of_injective (fun φ : G ≃g G ↦ (φ : V → V)) DFunLike.coe_injective
  let : Fintype (G ≃g G) := Fintype.ofFinite (G ≃g G)
  let N : ℕ := Fintype.card V; let M : ℕ := Fintype.card (G ≃g G)
  let B : Finset V := (G.extBoundarySet (A : Set V)).toFinset
  have hBcard : B.card = (G.extBoundarySet (A : Set V)).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have : Nonempty V := ⟨u₀⟩
  have hediam : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  choose P hPlen using fun v : V ↦ hconn.exists_walk_length_eq_dist u₀ v
  have hPdiam : ∀ v : V, (P v).length ≤ G.diam := fun v ↦
    (hPlen v).le.trans (G.dist_le_diam hediam)
  let S₁ : Finset ((G ≃g G) × V) := Finset.univ.filter fun p ↦ p.1 u₀ ∈ A ∧ p.1 p.2 ∉ A
  let S₂ : Finset ((G ≃g G) × V) := Finset.univ.filter fun p ↦ p.1 u₀ ∉ A ∧ p.1 p.2 ∈ A
  let U₁ : Finset ((G ≃g G) × V) := (Finset.Icc 1 G.diam).biUnion fun i ↦
    Finset.univ.filter fun p : (G ≃g G) × V ↦ p.1 ((P p.2).getVert i) ∈ B
  let U₂ : Finset ((G ≃g G) × V) := Finset.univ.filter fun p ↦ p.1 u₀ ∈ B ∧ p.1 p.2 ∈ A
  have hsub : S₁ ∪ S₂ ⊆ U₁ ∪ U₂ := fun p hp ↦ by
    have hcross : (p.1 u₀ ∈ A ∧ p.1 p.2 ∉ A) ∨ (p.1 u₀ ∉ A ∧ p.1 p.2 ∈ A) :=
      (Finset.mem_union.mp hp).elim (fun h ↦ .inl (Finset.mem_filter.mp h).2)
        fun h ↦ .inr (Finset.mem_filter.mp h).2
    rcases walk_cross_mem_extBoundarySet (P p.2) p.1 hcross with ⟨i, hi, hbi⟩ | ⟨hbu, hv⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans (hPdiam p.2)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mpr hbi⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_toFinset.mpr hbu, hv⟩)
  have hcompl : (Finset.univ \ A).card = N - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]
  have hS₁ : S₁.card = #(Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ A) * (N - A.card) := by
    simpa [S₁, hcompl] using card_prod_aut_filter
      (Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ A) (Finset.univ \ A)
  have hS₂ : S₂.card = #(Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ Finset.univ \ A) * A.card := by
    simpa [S₂] using card_prod_aut_filter
      (Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ Finset.univ \ A) A
  have hU₂ : U₂.card = #(Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ B) * A.card := by
    simpa [U₂] using card_prod_aut_filter (Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ B) A
  have hU₁ : N * U₁.card ≤ G.diam * (M * B.card) * N := by
    have hstep : U₁.card ≤ ∑ i ∈ Finset.Icc 1 G.diam,
        ∑ v : V, #(Finset.univ.filter fun φ : G ≃g G ↦ φ ((P v).getVert i) ∈ B) :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ le_of_eq <| by
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        exact Finset.sum_congr rfl fun v _ ↦ (Finset.card_filter _ _).symm)
    calc
      N * U₁.card ≤ ∑ i ∈ Finset.Icc 1 G.diam,
          ∑ v : V, (N * #(Finset.univ.filter fun φ : G ≃g G ↦ φ ((P v).getVert i) ∈ B)) := by
        simpa only [Finset.mul_sum] using Nat.mul_le_mul_left N hstep
      _ = ∑ _i ∈ Finset.Icc 1 G.diam, ∑ _v : V, (M * B.card) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦
          card_aut_mem_mul_card_eq hvt B ((P v).getVert i)
      _ = G.diam * (M * B.card) * N := by simp [N, Nat.card_Icc]; ring
  have hRHS_nat : 2 * M * A.card * (N - A.card) ≤ M * B.card * (G.diam * N + A.card) := by
    have hLHS : N * (S₁.card + S₂.card) = 2 * M * A.card * (N - A.card) := by
      calc
        N * (S₁.card + S₂.card) =
            (N * #(Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ A)) * (N - A.card) +
              (N * #(Finset.univ.filter fun φ : G ≃g G ↦ φ u₀ ∈ Finset.univ \ A)) * A.card := by
          rw [hS₁, hS₂]; ring
        _ = (M * A.card) * (N - A.card) + (M * (N - A.card)) * A.card := by
          rw [card_aut_mem_mul_card_eq hvt A u₀,
            card_aut_mem_mul_card_eq hvt (Finset.univ \ A) u₀, hcompl]
        _ = 2 * M * A.card * (N - A.card) := by ring
    have hunion : S₁.card + S₂.card ≤ U₁.card + U₂.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁.1)]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le U₁ U₂)
    have hU₂_mul : N * U₂.card = M * B.card * A.card := by
      rw [hU₂, ← mul_assoc, card_aut_mem_mul_card_eq hvt B u₀]
    calc
      2 * M * A.card * (N - A.card) = N * (S₁.card + S₂.card) := hLHS.symm
      _ ≤ N * U₁.card + N * U₂.card := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left N hunion
      _ ≤ G.diam * (M * B.card) * N + M * B.card * A.card := by
        rw [hU₂_mul]; exact Nat.add_le_add_right hU₁ _
      _ = M * B.card * (G.diam * N + A.card) := by ring
  have hnat_cancel : 2 * A.card * (N - A.card) ≤ B.card * (G.diam * N + A.card) :=
    Nat.le_of_mul_le_mul_left (by linarith : M * (2 * A.card * (N - A.card)) ≤
      M * (B.card * (G.diam * N + A.card))) (Fintype.card_pos_iff.mpr ⟨RelIso.refl _⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hR : (2 : ℝ) * A.card * ((N : ℝ) - A.card) ≤
      (B.card : ℝ) * ((G.diam : ℝ) * N + A.card) := by
    have hcast : ((2 * A.card * (N - A.card) : ℕ) : ℝ) ≤
        ((B.card * (G.diam * N + A.card) : ℕ) : ℝ) := by exact_mod_cast hnat_cancel
    push_cast at hcast; rwa [Nat.cast_sub (Finset.card_le_univ A)] at hcast
  rw [← hBcard, div_le_div_iff₀ (by positivity : (0 : ℝ) < (G.diam : ℝ) + (A.card : ℝ) / N) hApos]
  refine le_of_mul_le_mul_right ?_ hNpos
  have h1 : (2 * (1 - (A.card : ℝ) / N) * A.card) * N =
      2 * (A.card : ℝ) * ((N : ℝ) - A.card) := by field_simp [hNpos.ne']
  have h2 : ((B.card : ℝ) * ((G.diam : ℝ) + (A.card : ℝ) / N)) * N =
      (B.card : ℝ) * ((G.diam : ℝ) * N + A.card) := by field_simp [hNpos.ne']
  rw [h1, h2]; exact hR

/-- **Babai--Szegedy isoperimetric bound**: every finite connected vertex-transitive simple graph
`G` on at least two vertices satisfies `2 / (2 * G.diam + 1) ≤ G.vertexIsoperimetric`. -/
theorem IsVertexTransitive.babaiSzegedy_vertexIsoperimetric {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 / (2 * (G.diam : ℝ) + 1) ≤ G.vertexIsoperimetric := by
  obtain ⟨A, hA1, hA2, hA⟩ := G.exists_finset_vertexIsoperimetric_eq hcard
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA1
  have hratio : (A.card : ℝ) / Fintype.card V ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hNpos zero_lt_two]
    exact_mod_cast (by omega : A.card * 2 ≤ 1 * Fintype.card V)
  rw [hA]
  refine le_trans ?_ (hvt.babaiSzegedy_extBoundarySet hconn hcard (Finset.card_pos.mp hA1))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
end BabaiSzegedy

end SimpleGraph

namespace Digraph

section Witnesses

private lemma cycleFinThree_adj_iff_eq_add_one (u v : Fin 3) :
    cycleFinThree.Adj u v ↔ v = u + 1 := by
  rw [cycleFinThree_adj]; fin_cases u <;> fin_cases v <;> decide

/-- `cycleFinThree` is balanced with `maxOutDegree = maxInDegree = 1`. -/
theorem cycleFinThree_balanced_and_maxDegrees :
    cycleFinThree.IsBalanced ∧ cycleFinThree.maxOutDegree = 1 ∧
      cycleFinThree.maxInDegree = 1 := by
  classical
  have hout : ∀ v : Fin 3, cycleFinThree.outDegree v = 1 := fun v ↦ by
    rw [outDegree_eq_card_filter]
    have h : (Finset.univ.filter fun w : Fin 3 ↦ w = v + 1) = {v + 1} := by ext w; simp
    simpa only [cycleFinThree_adj_iff_eq_add_one, Finset.card_singleton] using
      congrArg Finset.card h
  have hin : ∀ v : Fin 3, cycleFinThree.inDegree v = 1 := fun v ↦ by
    rw [inDegree_eq_card_filter]
    have h : (Finset.univ.filter fun u : Fin 3 ↦ v = u + 1) = {v - 1} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu ↦ by rw [hu, add_sub_cancel_right], fun hu ↦ by rw [hu, sub_add_cancel]⟩
    simpa only [cycleFinThree_adj_iff_eq_add_one, Finset.card_singleton] using
      congrArg Finset.card h
  refine ⟨fun v ↦ by rw [hin v, hout v],
    le_antisymm (maxOutDegree_le_iff.mpr fun v ↦ (hout v).le)
      ((hout 0).ge.trans (cycleFinThree.outDegree_le_maxOutDegree 0)),
    le_antisymm (maxInDegree_le_iff.mpr fun v ↦ (hin v).le)
      ((hin 0).ge.trans (cycleFinThree.inDegree_le_maxInDegree 0))⟩

/-- `cycleFinThree` is strongly connected, has `outVertexIsoperimetric = 1`,
`inVertexIsoperimetric = 1`, and underlying simple graph `⊤` with `vertexIsoperimetric = 2`
(attaining both the `n = 3` half-set bound `2` and the Eulerian factor `maxInDegree + 1 = 2`). -/
theorem cycleFinThree_isoperimetric_witness :
    cycleFinThree.IsStronglyConnected ∧
      cycleFinThree.outVertexIsoperimetric = 1 ∧
      cycleFinThree.inVertexIsoperimetric = 1 ∧
      cycleFinThree.toSimpleGraphInclusive = ⊤ ∧
      cycleFinThree.toSimpleGraphInclusive.vertexIsoperimetric = 2 := by
  have htop : cycleFinThree.toSimpleGraphInclusive = ⊤ := by
    ext u v; simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      cycleFinThree_adj_iff_eq_add_one, SimpleGraph.top_adj]; fin_cases u <;> fin_cases v <;> decide
  have hout_single : ∀ v : Fin 3,
      (cycleFinThree.extBoundary ({v} : Set (Fin 3))).ncard = 1 := fun v ↦ by
    have hset : cycleFinThree.extBoundary ({v} : Set (Fin 3)) = {v + 1} := by
      ext w; simp only [mem_extBoundary_iff, mem_outImage_iff, Set.mem_singleton_iff,
        cycleFinThree_adj_iff_eq_add_one]
      exact ⟨fun ⟨⟨_, rfl, hw⟩, _⟩ ↦ hw,
        fun hw ↦ ⟨⟨v, rfl, hw⟩, fun hv ↦ by rw [hw] at hv; fin_cases v <;> cases hv⟩⟩
    rw [hset, Set.ncard_singleton]
  have hcardA1 : ∀ {A : Finset (Fin 3)}, 0 < A.card → 2 * A.card ≤ Fintype.card (Fin 3) →
      ∃ v, A = {v} := fun {A} hpos hhalf ↦
    Finset.card_eq_one.mp (have h3 : Fintype.card (Fin 3) = 3 := rfl; by omega)
  have hout_iso : cycleFinThree.outVertexIsoperimetric = 1 :=
    le_antisymm (by simpa [hout_single 0] using
        cycleFinThree.outVertexIsoperimetric_le_div (A := {0}) (by simp) (by decide))
      ((cycleFinThree.le_outVertexIsoperimetric_iff (by decide)).mpr fun A hpos hhalf ↦ by
        obtain ⟨v, rfl⟩ := hcardA1 hpos hhalf; simp [hout_single v])
  have hrev_iso : cycleFinThree.inVertexIsoperimetric = 1 := by
    let φ : cycleFinThree.Iso cycleFinThree.reverse :=
      { toFun := (-·), invFun := (-·), left_inv := neg_neg, right_inv := neg_neg
        map_rel_iff' := fun {a b} ↦ by
          change cycleFinThree.Adj (-b) (-a) ↔ cycleFinThree.Adj a b
          simp only [cycleFinThree_adj_iff_eq_add_one]; fin_cases a <;> fin_cases b <;> decide }
    rw [inVertexIsoperimetric_def, φ.outVertexIsoperimetric_eq, hout_iso]
  have htop_iso : (⊤ : SimpleGraph (Fin 3)).vertexIsoperimetric = 2 := by
    have hbdry : ∀ v : Fin 3,
        ((⊤ : SimpleGraph (Fin 3)).extBoundarySet ({v} : Set (Fin 3))).ncard = 2 := fun v ↦ by
      have hset : (⊤ : SimpleGraph (Fin 3)).extBoundarySet ({v} : Set (Fin 3)) =
          ({v} : Set (Fin 3))ᶜ := by ext w; simp [SimpleGraph.mem_extBoundarySet_iff, eq_comm]
      have hunion := Set.ncard_union_eq (disjoint_compl_right (a := ({v} : Set (Fin 3))))
        (Set.toFinite _) (Set.toFinite _)
      rw [Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card,
        Set.ncard_singleton] at hunion
      have h3 : Fintype.card (Fin 3) = 3 := rfl
      rw [hset]; omega
    refine le_antisymm (by simpa [hbdry 0] using
        (⊤ : SimpleGraph (Fin 3)).vertexIsoperimetric_le_div (A := {0}) (by simp) (by decide)) ?_
    rw [SimpleGraph.vertexIsoperimetric_def,
      (⊤ : SimpleGraph (Fin 3)).toDigraph.le_outVertexIsoperimetric_iff (by decide)]
    intro A hpos hhalf; obtain ⟨v, rfl⟩ := hcardA1 hpos hhalf
    simpa [SimpleGraph.extBoundarySet_def] using (hbdry v).ge
  exact ⟨isStronglyConnected_cycleFinThree, hout_iso, hrev_iso, htop, htop ▸ htop_iso⟩
end Witnesses

end Digraph
