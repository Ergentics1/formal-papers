module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.DirectedStronglyRegular.Basic
public import PaperLib.Combinatorics.Hypergraph.TwoGraph
public import PaperLib.AlgebraicTopology.LatticeHomology.GraphZeta

/-!
# Turán `(3, 4)`-Graphs and the Fon-der-Flaass Construction

Turán's `(3, 4)`-graph property on `3`-uniform hypergraphs
(`TauCeti.UniformHypergraph.IsThreeFourGraph`) and D. G. Fon-der-Flaass's (1988) construction of
`(3, 4)`-graphs from oriented digraphs without induced directed `4`-cycles
(`Digraph.fdfHypergraph`, *Mathematical Notes* 44(4), 781–783; cf. P. Turán (1941)):

1. **`(3, 4)`-graph predicate**: `TauCeti.UniformHypergraph.IsThreeFourGraph`,
   `TauCeti.UniformHypergraph.isThreeFourGraph_def`, and
   `TauCeti.UniformHypergraph.isThreeFourGraph_iff`.
2. **Fon-der-Flaass `3`-uniform hypergraph `F(Γ)` and complement `CF(Γ)`**:
   `Digraph.fdfHypergraph`, `Digraph.fdfHypergraph_def`, `Digraph.mem_fdfHypergraph_edges_iff`,
   `Digraph.complFdfHypergraph`, `Digraph.complFdfHypergraph_def`, and
   `Digraph.mem_complFdfHypergraph_edges_iff`.
3. **Hypergraph complementation duality**: `Digraph.compl_fdfHypergraph_eq`,
   `Digraph.compl_complFdfHypergraph_eq`, and
   `Digraph.card_edges_fdfHypergraph_add_complFdfHypergraph`.
4. **Fon-der-Flaass `(3, 4)`-graph theorem and `Fin 4` separation witness**:
   `Digraph.isThreeFourGraph_fdfHypergraph` and
   `Digraph.exists_fdfHypergraph_isThreeFourGraph_witness`.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-- A `3`-uniform hypergraph `H` on `V` is a **`(3, 4)`-graph** (`H.IsThreeFourGraph`) if it
contains no weak independent set of cardinality `4`. -/
@[expose] def IsThreeFourGraph {V : Type*} (H : UniformHypergraph 3 V) : Prop :=
  ∀ S : Finset V, #S = 4 → ¬ H.IsWeakIndep S

/-- Definitional unfolding of `TauCeti.UniformHypergraph.IsThreeFourGraph`. -/
lemma isThreeFourGraph_def {V : Type*} (H : UniformHypergraph 3 V) :
    H.IsThreeFourGraph = ∀ S : Finset V, #S = 4 → ¬ H.IsWeakIndep S := by
  rfl

/-- Characterization of `TauCeti.UniformHypergraph.IsThreeFourGraph`. -/
@[simp, grind =] lemma isThreeFourGraph_iff {V : Type*} {H : UniformHypergraph 3 V} :
    H.IsThreeFourGraph ↔ ∀ S : Finset V, #S = 4 → ¬ H.IsWeakIndep S :=
  Iff.rfl

end TauCeti.UniformHypergraph

namespace Digraph

section InducedTripleHelpers

variable {V : Type*}

private lemma inducedEdgeCount_triple_eq [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    TauCeti.inducedEdgeCount G {a, b, c} =
      (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj b c then 1 else 0) := by
  have h2 := TauCeti.two_mul_inducedEdgeCount G {a, b, c}
  have hsum :
      ∑ u ∈ ({a, b, c} : Finset V), (({a, b, c} : Finset V).filter (G.Adj u)).card =
        2 * ((if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
          (if G.Adj b c then 1 else 0)) := by
    rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton]
    have ha : (({a, b, c} : Finset V).filter (G.Adj a)).card =
        (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) := by
      rw [filter_insert, ite_eq_right (G.loopless.irrefl a), filter_insert, filter_singleton]
      by_cases h1 : G.Adj a b <;> by_cases h2' : G.Adj a c <;>
        simp [h1, h2', hbc]
    have hb : (({a, b, c} : Finset V).filter (G.Adj b)).card =
        (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) := by
      rw [filter_insert, filter_insert, ite_eq_right (G.loopless.irrefl b), filter_singleton]
      by_cases h1 : G.Adj a b <;> by_cases h2' : G.Adj b c <;>
        simp [h1, h2', hac, G.adj_comm]
    have hc : (({a, b, c} : Finset V).filter (G.Adj c)).card =
        (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) := by
      rw [filter_insert, filter_insert, filter_singleton, ite_eq_right (G.loopless.irrefl c)]
      by_cases h1 : G.Adj a c <;> by_cases h2' : G.Adj b c <;>
        simp [h1, h2', hab, G.adj_comm]
    omega
  omega

private lemma two_le_inducedEdgeCount_iff_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hS : #S = 3) :
    2 ≤ TauCeti.inducedEdgeCount G S ↔
      ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  classical
  rcases card_eq_three.mp hS with ⟨a, b, c, hab, hac, hbc, rfl⟩
  rw [inducedEdgeCount_triple_eq G hab hac hbc]
  constructor
  · intro hle
    by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
    · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc, hac, h1, h2⟩
    · exact ⟨a, by simp, b, by simp, c, by simp, hab, hbc, hac, h1, h2⟩
    · exact ⟨b, by simp, a, by simp, c, by simp, hab.symm, hac, hbc, h1.symm, h3⟩
    · simp [h1, h2, h3] at hle
    · exact ⟨c, by simp, a, by simp, b, by simp, hac.symm, hab, hbc.symm, h2.symm, h3.symm⟩
    · simp [h1, h2, h3] at hle
    · simp [h1, h2, h3] at hle
    · simp [h1, h2, h3] at hle
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
    simp only [mem_insert, mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl
    all_goals try (exfalso; first | exact hxy rfl | exact hyz rfl | exact hxz rfl)
    all_goals split_ifs <;> simp_all [G.adj_comm]

end InducedTripleHelpers

section FdfHypergraph

variable {V : Type*}

/-- The Fon-der-Flaass `3`-uniform hypergraph `F(Γ)` on finite `V`: a `3`-element subset `e` is a
hyperedge if its underlying simple graph spans at most `1` edge in `e` or some vertex in `e` has
out-arcs to both of the other vertices in `e`. -/
noncomputable def fdfHypergraph [Fintype V] (Γ : Digraph V) : TauCeti.UniformHypergraph 3 V := by
  classical
  exact
    ⟨(univ.powersetCard 3).filter fun e ↦
        TauCeti.inducedEdgeCount Γ.toSimpleGraphInclusive e ≤ 1 ∨
          ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Γ.Adj x y ∧ Γ.Adj x z,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

/-- Definitional unfolding of `Digraph.fdfHypergraph`. -/
lemma fdfHypergraph_def [Fintype V] (Γ : Digraph V) :
    Γ.fdfHypergraph = by
      classical
      exact
        ⟨(univ.powersetCard 3).filter fun e ↦
            TauCeti.inducedEdgeCount Γ.toSimpleGraphInclusive e ≤ 1 ∨
              ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Γ.Adj x y ∧ Γ.Adj x z,
          fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- Membership characterization for hyperedges of `Digraph.fdfHypergraph`. -/
@[simp, grind =] lemma mem_fdfHypergraph_edges_iff [Fintype V] {Γ : Digraph V}
    {e : Finset V} :
    e ∈ Γ.fdfHypergraph.edges ↔
      #e = 3 ∧
        (@TauCeti.inducedEdgeCount V Γ.toSimpleGraphInclusive (Classical.decRel _) e ≤ 1 ∨
          ∃ x ∈ e, ∃ y ∈ e, ∃ z ∈ e, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Γ.Adj x y ∧ Γ.Adj x z) := by
  classical
  change e ∈ (univ.powersetCard 3).filter _ ↔ _
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]

/-- The complement Fon-der-Flaass `3`-uniform hypergraph `CF(Γ)` on finite `V`: a `3`-element subset
`e` is a hyperedge if its underlying simple graph spans at least `2` edges in `e` and no vertex in
`e` has out-arcs to both of the other vertices in `e`. -/
noncomputable def complFdfHypergraph [Fintype V] (Γ : Digraph V) :
    TauCeti.UniformHypergraph 3 V := by
  classical
  exact
    ⟨(univ.powersetCard 3).filter fun e ↦
        2 ≤ TauCeti.inducedEdgeCount Γ.toSimpleGraphInclusive e ∧
          ∀ x ∈ e, ∀ y ∈ e, ∀ z ∈ e, x ≠ y → y ≠ z → x ≠ z → ¬ (Γ.Adj x y ∧ Γ.Adj x z),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩

/-- Definitional unfolding of `Digraph.complFdfHypergraph`. -/
lemma complFdfHypergraph_def [Fintype V] (Γ : Digraph V) :
    Γ.complFdfHypergraph = by
      classical
      exact
        ⟨(univ.powersetCard 3).filter fun e ↦
            2 ≤ TauCeti.inducedEdgeCount Γ.toSimpleGraphInclusive e ∧
              ∀ x ∈ e, ∀ y ∈ e, ∀ z ∈ e, x ≠ y → y ≠ z → x ≠ z → ¬ (Γ.Adj x y ∧ Γ.Adj x z),
          fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by
  rfl

/-- Membership characterization for hyperedges of `Digraph.complFdfHypergraph`. -/
@[simp, grind =] lemma mem_complFdfHypergraph_edges_iff [Fintype V] {Γ : Digraph V}
    {e : Finset V} :
    e ∈ Γ.complFdfHypergraph.edges ↔
      #e = 3 ∧ 2 ≤ @TauCeti.inducedEdgeCount V Γ.toSimpleGraphInclusive (Classical.decRel _) e ∧
        ∀ x ∈ e, ∀ y ∈ e, ∀ z ∈ e, x ≠ y → y ≠ z → x ≠ z → ¬ (Γ.Adj x y ∧ Γ.Adj x z) := by
  classical
  change e ∈ (univ.powersetCard 3).filter _ ↔ _
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]

/-- The hypergraph complement of `Γ.fdfHypergraph` equals `Γ.complFdfHypergraph`. -/
@[simp] lemma compl_fdfHypergraph_eq [Fintype V] [DecidableEq V] (Γ : Digraph V) :
    Γ.fdfHypergraph.edgeCompl = Γ.complFdfHypergraph := by
  classical
  ext e
  simp only [TauCeti.UniformHypergraph.mem_edgeCompl_edges_iff, mem_complFdfHypergraph_edges_iff]
  constructor
  · rintro ⟨he3, hnot⟩
    refine ⟨he3, ?_, fun x hx y hy z hz hxy hyz hxz hadj ↦
      hnot (mem_fdfHypergraph_edges_iff.mpr ⟨he3, Or.inr
        ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj.1, hadj.2⟩⟩)⟩
    by_contra hlt
    exact hnot (mem_fdfHypergraph_edges_iff.mpr ⟨he3, Or.inl (by omega)⟩)
  · rintro ⟨he3, h2, hno⟩
    refine ⟨he3, fun hf ↦ ?_⟩
    rcases (mem_fdfHypergraph_edges_iff.mp hf).2 with h1 |
        ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
    · omega
    · exact hno x hx y hy z hz hxy hyz hxz ⟨hadj1, hadj2⟩

/-- The hypergraph complement of `Γ.complFdfHypergraph` equals `Γ.fdfHypergraph`. -/
@[simp] lemma compl_complFdfHypergraph_eq [Fintype V] [DecidableEq V] (Γ : Digraph V) :
    Γ.complFdfHypergraph.edgeCompl = Γ.fdfHypergraph := by
  rw [← compl_fdfHypergraph_eq, TauCeti.UniformHypergraph.edgeCompl_edgeCompl]

/-- Partition of `3`-element vertex subsets between `Γ.fdfHypergraph` and
`Γ.complFdfHypergraph`. -/
lemma card_edges_fdfHypergraph_add_complFdfHypergraph [Fintype V] (Γ : Digraph V) :
    #Γ.fdfHypergraph.edges + #Γ.complFdfHypergraph.edges = (Fintype.card V).choose 3 := by
  classical
  rw [← compl_fdfHypergraph_eq, add_comm]
  exact Γ.fdfHypergraph.card_edges_compl_add_card_edges

private lemma fin4_degree_add_inducedEdgeCount_erase (H : SimpleGraph (Fin 4))
    [DecidableRel H.Adj] (z : Fin 4) :
    H.degree z + TauCeti.inducedEdgeCount H (univ.erase z) = #H.edgeFinset := by
  classical
  have hins := TauCeti.inducedEdgeCount_insert H (u := z) (F := univ.erase z) (notMem_erase z univ)
  rw [insert_erase (mem_univ z)] at hins
  have hdeg : ((univ.erase z).filter (H.Adj z)).card = H.degree z := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp only [mem_filter, mem_erase, mem_univ, and_true, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(H.ne_of_adj h).symm, h⟩⟩
  have huniv : TauCeti.inducedEdgeCount H univ = #H.edgeFinset := by
    have h2 := TauCeti.two_mul_inducedEdgeCount H univ
    have hsum : ∑ u ∈ (univ : Finset (Fin 4)), ((univ : Finset (Fin 4)).filter (H.Adj u)).card =
        2 * #H.edgeFinset := by
      rw [← H.sum_degrees_eq_twice_card_edges]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    omega
  omega

private lemma fin4_sum_inducedEdgeCount_erase (H : SimpleGraph (Fin 4)) [DecidableRel H.Adj] :
    ∑ i : Fin 4, TauCeti.inducedEdgeCount H (univ.erase i) = 2 * #H.edgeFinset := by
  have hsum :
      ∑ z : Fin 4, (H.degree z + TauCeti.inducedEdgeCount H (univ.erase z)) =
        ∑ _z : Fin 4, #H.edgeFinset :=
    sum_congr rfl fun z _ ↦ fin4_degree_add_inducedEdgeCount_erase H z
  rw [sum_add_distrib, H.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma fin4_perm_three_iter_ne {σ : Fin 4 → Fin 4} (hσ_inj : Function.Injective σ)
    (hσ1 : ∀ x : Fin 4, σ x ≠ x) (hσ2 : ∀ x : Fin 4, σ (σ x) ≠ x) (x : Fin 4) :
    σ (σ (σ x)) ≠ x := by
  intro h3x
  have hcard_lt : #({x, σ x, σ (σ x)} : Finset (Fin 4)) < #(univ : Finset (Fin 4)) := by
    have hle : #({x, σ x, σ (σ x)} : Finset (Fin 4)) ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
    simp only [card_univ, Fintype.card_fin]
    omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [mem_insert, mem_singleton, not_or] at hw
  have hw1 : x ≠ w := Ne.symm hw.1
  have hw2 : σ x ≠ w := Ne.symm hw.2.1
  have hw3 : σ (σ x) ≠ w := Ne.symm hw.2.2
  have huniv : ({x, σ x, σ (σ x), w} : Finset (Fin 4)) = univ := by
    refine eq_univ_of_card _ ?_
    rw [card_insert_of_notMem (by simp [(hσ1 x).symm, (hσ2 x).symm, hw1]),
      card_insert_of_notMem (by simp [(hσ1 (σ x)).symm, hw2]), card_pair hw3,
      Fintype.card_fin]
  have hmem : σ w ∈ ({x, σ x, σ (σ x), w} : Finset (Fin 4)) := by
    rw [huniv]; exact mem_univ _
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h
  · exact hw.2.2 (hσ_inj (h.trans h3x.symm))
  · exact hw.1 (hσ_inj h)
  · exact hw.2.1 (hσ_inj h)
  · exact hσ1 w h

private lemma directedCycleFour_embedding_of_fin4 {D : Digraph (Fin 4)} (hD : D.IsOriented)
    [DecidableRel D.toSimpleGraphInclusive.Adj]
    (h1 : ∀ T : Finset (Fin 4), #T = 3 →
      2 ≤ TauCeti.inducedEdgeCount D.toSimpleGraphInclusive T)
    (h2 : ∀ T : Finset (Fin 4), #T = 3 →
      ¬ ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ D.Adj x y ∧ D.Adj x z) :
    Nonempty (PaperLib.Digraph.directedCycleFour.Embedding D) := by
  classical
  let H := D.toSimpleGraphInclusive
  have hOH : D.IsOrientationOf H := ⟨hD, rfl⟩
  have hout_unique : ∀ x y z : Fin 4, D.Adj x y → D.Adj x z → y = z := by
    intro x y z hxy hxz
    by_contra hyz
    have hxy_ne : x ≠ y := hD.isLoopless.ne_of_adj hxy
    have hxz_ne : x ≠ z := hD.isLoopless.ne_of_adj hxz
    have hcard : #({x, y, z} : Finset (Fin 4)) = 3 := by simp [hxy_ne, hxz_ne, hyz]
    exact h2 {x, y, z} hcard ⟨x, by simp, y, by simp, z, by simp, hxy_ne, hyz, hxz_ne, hxy, hxz⟩
  have hout_le : ∀ x : Fin 4, D.outDegree x ≤ 1 := fun x ↦ by
    rw [D.outDegree_eq_card_filter]
    exact card_le_one.mpr fun y hy z hz ↦
      hout_unique x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have harc_le : #H.edgeFinset ≤ 4 := by
    rw [← hOH.arcCount_eq_card_edgeFinset, ← D.sum_outDegree_eq_arcCount]
    calc ∑ x : Fin 4, D.outDegree x ≤ ∑ _x : Fin 4, 1 := sum_le_sum fun x _ ↦ hout_le x
      _ = 4 := by simp
  have harc_ge : 4 ≤ #H.edgeFinset := by
    have hsum : 8 ≤ ∑ i : Fin 4, TauCeti.inducedEdgeCount H (univ.erase i) := by
      calc 8 = ∑ _i : Fin 4, 2 := by simp
        _ ≤ ∑ i : Fin 4, TauCeti.inducedEdgeCount H (univ.erase i) :=
          sum_le_sum fun i _ ↦ h1 (univ.erase i) (by simp)
    rw [fin4_sum_inducedEdgeCount_erase H] at hsum
    omega
  have hedge_eq : #H.edgeFinset = 4 := le_antisymm harc_le harc_ge
  have hout_eq : ∀ x : Fin 4, D.outDegree x = 1 := fun x ↦ by
    have hsum4 : ∑ y : Fin 4, D.outDegree y = 4 := by
      rw [D.sum_outDegree_eq_arcCount, hOH.arcCount_eq_card_edgeFinset, hedge_eq]
    by_contra hne
    have hx0 : D.outDegree x = 0 := by have := hout_le x; omega
    have hsum_le : ∑ y : Fin 4, D.outDegree y ≤ 3 := by
      rw [← add_sum_erase _ _ (mem_univ x), hx0, zero_add]
      calc ∑ y ∈ univ.erase x, D.outDegree y
          ≤ ∑ _y ∈ univ.erase x, 1 := sum_le_sum fun y _ ↦ hout_le y
        _ = 3 := by simp
    omega
  have hin_le : ∀ z : Fin 4, D.inDegree z ≤ 1 := fun z ↦ by
    have hdeg := fin4_degree_add_inducedEdgeCount_erase H z
    have hle : 2 ≤ TauCeti.inducedEdgeCount H (univ.erase z) := h1 (univ.erase z) (by simp)
    have hdeg_le : H.degree z ≤ 2 := by omega
    have hsum_deg := hOH.outDegree_add_inDegree z
    have hout1 := hout_eq z
    omega
  have hex : ∀ x : Fin 4, ∃ y : Fin 4, D.Adj x y := fun x ↦
    D.outDegree_pos_iff.mp (by rw [hout_eq x]; decide)
  let σ : Fin 4 → Fin 4 := fun x ↦ (hex x).choose
  have hσ : ∀ x : Fin 4, D.Adj x (σ x) := fun x ↦ (hex x).choose_spec
  have hσ_inj : Function.Injective σ := fun x y hxy ↦ by
    have hin := hin_le (σ x)
    rw [D.inDegree_eq_card_filter] at hin
    exact card_le_one.mp hin x (mem_filter.mpr ⟨mem_univ x, hσ x⟩)
      y (mem_filter.mpr ⟨mem_univ y, by rw [hxy]; exact hσ y⟩)
  have hσ1 : ∀ x : Fin 4, σ x ≠ x := fun x ↦ (hD.isLoopless.ne_of_adj (hσ x)).symm
  have hσ2 : ∀ x : Fin 4, σ (σ x) ≠ x := fun x h2x ↦
    hD.not_adj_symm (hσ x) (by simpa [h2x] using hσ (σ x))
  have hσ3 : ∀ x : Fin 4, σ (σ (σ x)) ≠ x := fin4_perm_three_iter_ne hσ_inj hσ1 hσ2
  let g : Fin 4 → Fin 4 := fun k ↦ σ^[k.val] 0
  have hg0 : g 0 = 0 := rfl
  have hg1 : g 1 = σ 0 := rfl
  have hg2 : g 2 = σ (σ 0) := rfl
  have hg3 : g 3 = σ (σ (σ 0)) := rfl
  have hg01 : g 0 ≠ g 1 := (hσ1 0).symm
  have hg02 : g 0 ≠ g 2 := (hσ2 0).symm
  have hg03 : g 0 ≠ g 3 := (hσ3 0).symm
  have hg12 : g 1 ≠ g 2 := fun h ↦ hg01 (hσ_inj h)
  have hg13 : g 1 ≠ g 3 := fun h ↦ hg02 (hσ_inj h)
  have hg23 : g 2 ≠ g 3 := fun h ↦ hg01 (hσ_inj (hσ_inj h))
  have hg_inj : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij hg01 | exact absurd hij hg02 | exact absurd hij hg03 |
        exact absurd hij hg12 | exact absurd hij hg13 | exact absurd hij hg23 |
        exact absurd hij.symm hg01 | exact absurd hij.symm hg02 | exact absurd hij.symm hg03 |
        exact absurd hij.symm hg12 | exact absurd hij.symm hg13 | exact absurd hij.symm hg23
  have hg4 : σ (g 3) = g 0 := by
    have hmem : σ (g 3) ∈ ({g 0, g 1, g 2, g 3} : Finset (Fin 4)) := by
      have huniv : ({g 0, g 1, g 2, g 3} : Finset (Fin 4)) = univ :=
        eq_univ_of_card _ (by simp [hg01, hg02, hg03, hg12, hg13, hg23])
      rw [huniv]
      exact mem_univ _
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exact absurd (hσ_inj (h.trans hg1)) hg03.symm
    · exact absurd (hσ_inj (h.trans hg2)) hg13.symm
    · exact absurd h (hσ1 (g 3))
  have hstep : ∀ k : Fin 4, σ (g k) = g ⟨(k.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := by
    intro k
    fin_cases k
    · exact hg1.symm
    · exact hg2.symm
    · exact hg3.symm
    · exact hg4
  refine ⟨⟨⟨g, hg_inj⟩, ?_⟩⟩
  intro i j
  dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk]
  constructor
  · intro hadj
    have huniq : g j = σ (g i) := hout_unique (g i) (g j) (σ (g i)) hadj (hσ (g i))
    rw [hstep i] at huniq
    have hij := hg_inj huniq
    rw [PaperLib.Digraph.directedCycleFour_adj]
    exact (congrArg Fin.val hij).symm
  · intro hadj
    rw [PaperLib.Digraph.directedCycleFour_adj] at hadj
    have hj : j = ⟨(i.val + 1) % 4, Nat.mod_lt _ (by decide)⟩ := Fin.ext hadj.symm
    rw [hj, ← hstep i]
    exact hσ (g i)

/-- **Fon-der-Flaass `(3, 4)`-graph theorem**: every oriented `directedCycleFour`-free digraph `Γ`
produces a `(3, 4)`-graph `Γ.fdfHypergraph` (Fon-der-Flaass 1988). -/
theorem isThreeFourGraph_fdfHypergraph [Fintype V] {Γ : Digraph V} (hΓ : Γ.IsOriented)
    (hC4 : IsEmpty (PaperLib.Digraph.directedCycleFour.Embedding Γ)) :
    Γ.fdfHypergraph.IsThreeFourGraph := by
  classical
  rw [TauCeti.UniformHypergraph.isThreeFourGraph_iff]
  intro S hS hInd
  rw [TauCeti.UniformHypergraph.isWeakIndep_iff] at hInd
  have hcard : Fintype.card S = 4 := by simp [hS]
  let e : S ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let ι : Fin 4 → V := fun i ↦ (e.symm i).1
  have hι_inj : Function.Injective ι := fun i j hij ↦
    e.symm.injective (Subtype.ext hij)
  have hι_mem : ∀ i : Fin 4, ι i ∈ S := fun i ↦ (e.symm i).2
  let D : Digraph (Fin 4) := ⟨fun i j ↦ Γ.Adj (ι i) (ι j)⟩
  have hD : D.IsOriented := fun i j hij hji ↦ hΓ hij hji
  have h1 : ∀ T : Finset (Fin 4), #T = 3 →
      2 ≤ TauCeti.inducedEdgeCount D.toSimpleGraphInclusive T := by
    intro T hT
    have himg_sub : T.image ι ⊆ S := image_subset_iff.mpr fun i _ ↦ hι_mem i
    have himg_card : #(T.image ι) = 3 := by rwa [card_image_of_injective T hι_inj]
    have hnot : T.image ι ∉ Γ.fdfHypergraph.edges := fun hm ↦ hInd _ hm himg_sub
    rw [mem_fdfHypergraph_edges_iff] at hnot
    have hcount : TauCeti.inducedEdgeCount D.toSimpleGraphInclusive T =
        TauCeti.inducedEdgeCount Γ.toSimpleGraphInclusive (T.image ι) := by
      rcases card_eq_three.mp hT with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have hia : ι a ≠ ι b := hι_inj.ne hab
      have hic : ι a ≠ ι c := hι_inj.ne hac
      have hibc : ι b ≠ ι c := hι_inj.ne hbc
      rw [inducedEdgeCount_triple_eq D.toSimpleGraphInclusive hab hac hbc,
        show ({a, b, c} : Finset (Fin 4)).image ι = {ι a, ι b, ι c} by simp [image_insert],
        inducedEdgeCount_triple_eq Γ.toSimpleGraphInclusive hia hic hibc]
      have hadj : ∀ i j : Fin 4,
          D.toSimpleGraphInclusive.Adj i j ↔ Γ.toSimpleGraphInclusive.Adj (ι i) (ι j) := by
        intro i j
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D, hι_inj.ne_iff]
      simp only [hadj]
    rw [hcount]
    by_contra hlt
    exact hnot ⟨himg_card, Or.inl (by omega)⟩
  have h2 : ∀ T : Finset (Fin 4), #T = 3 →
      ¬ ∃ x ∈ T, ∃ y ∈ T, ∃ z ∈ T, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ D.Adj x y ∧ D.Adj x z := by
    rintro T hT ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
    have himg_sub : T.image ι ⊆ S := image_subset_iff.mpr fun i _ ↦ hι_mem i
    have himg_card : #(T.image ι) = 3 := by rwa [card_image_of_injective T hι_inj]
    refine hInd (T.image ι) (mem_fdfHypergraph_edges_iff.mpr ⟨himg_card, Or.inr ?_⟩) himg_sub
    exact ⟨ι x, mem_image_of_mem _ hx, ι y, mem_image_of_mem _ hy, ι z, mem_image_of_mem _ hz,
      hι_inj.ne hxy, hι_inj.ne hyz, hι_inj.ne hxz, hadj1, hadj2⟩
  obtain ⟨f⟩ := directedCycleFour_embedding_of_fin4 hD h1 h2
  exact hC4.false (f.trans ⟨⟨ι, hι_inj⟩, Iff.rfl⟩)

/-- Non-vacuity and separation witness on `Fin 4`: the oriented `3`-cycle `0 → 1 → 2 → 0` (with
isolated vertex `3`) is `directedCycleFour`-free and yields a `(3, 4)`-graph `Γ.fdfHypergraph` with
`#Γ.fdfHypergraph.edges = 3` and `#Γ.complFdfHypergraph.edges = 1`, whereas the empty `3`-graph
`TauCeti.UniformHypergraph.empty 3 (Fin 4)` is not a `(3, 4)`-graph. -/
theorem exists_fdfHypergraph_isThreeFourGraph_witness :
    let Γ : Digraph (Fin 4) :=
      ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0)⟩
    Γ.IsOriented ∧ IsEmpty (PaperLib.Digraph.directedCycleFour.Embedding Γ) ∧
      Γ.fdfHypergraph.IsThreeFourGraph ∧
      #Γ.fdfHypergraph.edges = 3 ∧ #Γ.complFdfHypergraph.edges = 1 ∧
      ¬ (TauCeti.UniformHypergraph.empty 3 (Fin 4)).IsThreeFourGraph := by
  classical
  intro Γ
  have hΓ : Γ.IsOriented := by
    intro i j hij hji
    fin_cases i <;> fin_cases j <;> simp_all [Γ]
  have hC4 : IsEmpty (PaperLib.Digraph.directedCycleFour.Embedding Γ) := by
    refine ⟨fun f ↦ ?_⟩
    have h01 : Γ.Adj (f 0) (f 1) :=
      f.map_rel_iff.mpr ((PaperLib.Digraph.directedCycleFour_adj 0 1).mpr (by decide))
    have h12 : Γ.Adj (f 1) (f 2) :=
      f.map_rel_iff.mpr ((PaperLib.Digraph.directedCycleFour_adj 1 2).mpr (by decide))
    have h23 : Γ.Adj (f 2) (f 3) :=
      f.map_rel_iff.mpr ((PaperLib.Digraph.directedCycleFour_adj 2 3).mpr (by decide))
    have h30 : Γ.Adj (f 3) (f 0) :=
      f.map_rel_iff.mpr ((PaperLib.Digraph.directedCycleFour_adj 3 0).mpr (by decide))
    have hne3 : ∀ k : Fin 4, f k ≠ 3 := by
      intro k hk
      fin_cases k
      · change f 0 = 3 at hk; rw [hk] at h01; simp [Γ] at h01
      · change f 1 = 3 at hk; rw [hk] at h12; simp [Γ] at h12
      · change f 2 = 3 at hk; rw [hk] at h23; simp [Γ] at h23
      · change f 3 = 3 at hk; rw [hk] at h30; simp [Γ] at h30
    have hmem3 : ∀ u : Fin 4, u ≠ 3 → u ∈ ({0, 1, 2} : Finset (Fin 4)) := fun u hu ↦ by
      fin_cases u <;> simp_all
    have himg : ({f 0, f 1, f 2, f 3} : Finset (Fin 4)) ⊆ ({0, 1, 2} : Finset (Fin 4)) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hmem3 _ (hne3 _)
    have hcard4 : #({f 0, f 1, f 2, f 3} : Finset (Fin 4)) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair (f.injective.ne (by decide))]
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨f.injective.ne (by decide), f.injective.ne (by decide)⟩
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨f.injective.ne (by decide), f.injective.ne (by decide), f.injective.ne (by decide)⟩
    have hle := card_le_card himg
    rw [hcard4] at hle
    norm_num at hle
  have h34 : Γ.fdfHypergraph.IsThreeFourGraph := isThreeFourGraph_fdfHypergraph hΓ hC4
  have hcf_edges : Γ.complFdfHypergraph.edges = {{0, 1, 2}} := by
    ext e
    rw [mem_complFdfHypergraph_edges_iff, mem_singleton]
    constructor
    · rintro ⟨he3, h2, -⟩
      rw [two_le_inducedEdgeCount_iff_three he3] at h2
      rcases h2 with ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
      have hne3_of_adj : ∀ u v : Fin 4, Γ.toSimpleGraphInclusive.Adj u v → u ≠ 3 := by
        intro u v huv hu3
        subst hu3
        simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Γ] at huv
      have hmem3 : ∀ u : Fin 4, u ≠ 3 → u ∈ ({0, 1, 2} : Finset (Fin 4)) := fun u hu ↦ by
        fin_cases u <;> simp_all
      have hx_mem := hmem3 x (hne3_of_adj x y hadj1)
      have hy_mem := hmem3 y (hne3_of_adj y x hadj1.symm)
      have hz_mem := hmem3 z (hne3_of_adj z x hadj2.symm)
      have hsub_xyz : ({x, y, z} : Finset (Fin 4)) ⊆ {0, 1, 2} :=
        insert_subset_iff.mpr ⟨hx_mem, insert_subset_iff.mpr ⟨hy_mem,
          singleton_subset_iff.mpr hz_mem⟩⟩
      have hcard_xyz : #({x, y, z} : Finset (Fin 4)) = 3 := by
        rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
      have hxyz : ({x, y, z} : Finset (Fin 4)) = {0, 1, 2} :=
        eq_of_subset_of_card_le hsub_xyz (by rw [hcard_xyz]; decide)
      have hsub : {x, y, z} ⊆ e := insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hy,
        singleton_subset_iff.mpr hz⟩⟩
      rw [hxyz] at hsub
      exact (eq_of_subset_of_card_le hsub (by rw [he3]; decide)).symm
    · rintro rfl
      refine ⟨by decide, ?_, ?_⟩
      · rw [two_le_inducedEdgeCount_iff_three (by decide)]
        refine ⟨0, by simp, 1, by simp, 2, by simp, by decide, by decide, by decide, ?_, ?_⟩
        · refine ⟨by decide, Or.inl (by simp [Γ])⟩
        · refine ⟨by decide, Or.inr (by simp [Γ])⟩
      · intro x hx y hy z hz hxy hyz hxz hadj
        simp only [mem_insert, mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl
        all_goals try (exfalso; first | exact hxy rfl | exact hyz rfl | exact hxz rfl)
        all_goals simp [Γ, Fin.ext_iff] at hadj
  have hcf_card : #Γ.complFdfHypergraph.edges = 1 := by rw [hcf_edges, card_singleton]
  have hf_card : #Γ.fdfHypergraph.edges = 3 := by
    have hsum := card_edges_fdfHypergraph_add_complFdfHypergraph Γ
    rw [hcf_card, Fintype.card_fin, show Nat.choose 4 3 = 4 by decide] at hsum
    omega
  have hempty : ¬ (TauCeti.UniformHypergraph.empty 3 (Fin 4)).IsThreeFourGraph := by
    intro h
    exact h univ (by simp)
      (TauCeti.UniformHypergraph.isWeakIndep_iff.mpr fun e he ↦ by simp at he)
  exact ⟨hΓ, hC4, h34, hf_card, hcf_card, hempty⟩

end FdfHypergraph

end Digraph
