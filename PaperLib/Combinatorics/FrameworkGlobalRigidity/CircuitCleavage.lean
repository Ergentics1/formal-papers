module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarRigidityConnectivity

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Planar Rigidity Circuits, Forests, and Critical Subsets

Pure-formalization under standard Lean axioms of the basic structural theory of planar
$\mathcal{R}_2$-circuits:
* `SimpleGraph.addEdge`, `SimpleGraph.oneReduce`, `SimpleGraph.IsPlanarCircuit`,
  `SimpleGraph.IsCritical`, `SimpleGraph.IsCircuitAdm`, `SimpleGraph.IsThreeAdm`, and
  `PaperLib.FrameworkGlobalRigidity.IsTwoSep`,
* Exact submodularity and degree-sum identities for `edgeFinsetOn` and `crossEdgeFinset`,
* Minimum degree $\ge 3$, $2$-vertex-connectivity, equivalence with matroid circuits of
  `G.rigidityMatroid 2`, and the forest property of degree-$3$ vertices,
* Critical subsets: connectedness, $2$-vertex-connectivity for `|X| ≥ 3`, submodularity, and
  co-critical edge/degree-$3$ counting.
-/

@[expose] public section

namespace PaperLib.FrameworkGlobalRigidity

/-- A $2$-separation `(A, B)` of `G` with separator `{p, q}`. -/
def IsTwoSep {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (p q : V) : Prop :=
  A ∪ B = Finset.univ ∧ A ∩ B = {p, q} ∧ p ≠ q ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
    ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ G.Adj u v

end PaperLib.FrameworkGlobalRigidity

namespace SimpleGraph

/-! ### 1. Core Definitions and Edge-Counting Identities -/

section CoreDefs

variable {V : Type*}

/-- Add a single undirected edge `{x, y}` to a simple graph `G` (a no-op if `x = y`). -/
def addEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(x, y)}

@[simp] theorem addEdge_adj (G : SimpleGraph V) (x y u v : V) :
    (G.addEdge x y).Adj u v ↔ G.Adj u v ∨ (u ≠ v ∧ s(u, v) = s(x, y)) := by
  simp only [addEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff]
  tauto

theorem le_addEdge (G : SimpleGraph V) (x y : V) : G ≤ G.addEdge x y :=
  le_sup_left

theorem addEdge_comm (G : SimpleGraph V) (x y : V) : G.addEdge x y = G.addEdge y x := by
  ext u v; simp [Sym2.eq_swap]

theorem addEdge_eq_self_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    G.addEdge x y = G := by
  ext u v
  simp only [addEdge_adj, or_iff_left_iff_imp]
  rintro ⟨_, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- Delete vertex `v` and add edge `{x, y}` on the remaining vertex type `{u : V // u ≠ v}`. -/
def oneReduce (G : SimpleGraph V) (v x y : V) : SimpleGraph {u : V // u ≠ v} :=
  (G.addEdge x y).induce {u : V | u ≠ v}

@[simp] theorem oneReduce_adj (G : SimpleGraph V) (v x y : V) (a b : {u : V // u ≠ v}) :
    (G.oneReduce v x y).Adj a b ↔ G.Adj a.1 b.1 ∨ (a.1 ≠ b.1 ∧ s(a.1, b.1) = s(x, y)) := by
  simp [oneReduce]

/-- Combinatorial characterization of a spanning planar $\mathcal{R}_2$-circuit on `V`. -/
def IsPlanarCircuit [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    Nat.card G.edgeSet = 2 * Fintype.card V - 2 ∧
    ∀ S : Finset V, S ≠ Finset.univ → 2 ≤ S.card →
      Nat.card (G.induce (S : Set V)).edgeSet ≤ 2 * S.card - 3

/-- A proper subset `X` of `V` is critical in `G` if `|X| ≥ 2` and `i_G(X) = 2|X| - 3`. -/
def IsCritical [Fintype V] (G : SimpleGraph V) (X : Finset V) : Prop :=
  X ≠ Finset.univ ∧ 2 ≤ X.card ∧ Nat.card (G.induce (X : Set V)).edgeSet = 2 * X.card - 3

/-- `v` is circuit-admissible via non-adjacent neighbors `x, y` if `G - v + xy` is a circuit. -/
def IsCircuitAdmAt [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v x y : V) : Prop :=
  Nat.card (G.neighborSet v) = 3 ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y ∧
    (G.oneReduce v x y).IsPlanarCircuit

/-- `v` is circuit-admissible if some non-adjacent pair of neighbors makes `G - v + xy`
a circuit. -/
def IsCircuitAdm [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x y : V, G.IsCircuitAdmAt v x y

/-- `v` is $3$-admissible via `x, y` if `G - v + xy` is a $3$-connected planar circuit. -/
def IsThreeAdmAt [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v x y : V) : Prop :=
  G.IsCircuitAdmAt v x y ∧ (G.oneReduce v x y).IsVertexConnected 3

/-- `v` is $3$-admissible if some pair `x, y` makes `G - v + xy` a $3$-connected circuit. -/
def IsThreeAdm [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : Prop :=
  ∃ x y : V, G.IsThreeAdmAt v x y

/-- The cardinality of the neighbor set equals the vertex degree. -/
theorem natCard_neighborSet_eq_degree [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, ← G.card_neighborFinset_eq_degree]
  exact Fintype.card_of_subtype (G.neighborFinset v) fun w ↦ G.mem_neighborFinset v w

/-- Edges of `G` with one endpoint in `A` and one endpoint in `B`. -/
def crossEdgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v)

@[simp] theorem mem_crossEdgeFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} {e : Sym2 V} :
    e ∈ G.crossEdgeFinset A B ↔ e ∈ G.edgeFinset ∧ ∃ u ∈ A, ∃ v ∈ B, e = s(u, v) :=
  Finset.mem_filter

theorem crossEdgeFinset_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : G.crossEdgeFinset A B = G.crossEdgeFinset B A := by
  ext e
  simp only [mem_crossEdgeFinset, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨v, hv, u, hu, rfl⟩; exact ⟨u, hu, v, hv, Sym2.eq_swap⟩

theorem crossEdgeFinset_eq_empty_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} :
    G.crossEdgeFinset A B = ∅ ↔ ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_crossEdgeFinset, not_and]
  constructor
  · intro h u hu v hv hadj
    exact h s(u, v) (G.mem_edgeFinset.mpr hadj) ⟨u, hu, v, hv, rfl⟩
  · rintro h e he ⟨u, hu, v, hv, rfl⟩
    exact h u hu v hv (G.mem_edgeFinset.mp he)

theorem isPlanarCircuit_iff_edgeFinsetOn [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsPlanarCircuit ↔
      4 ≤ Fintype.card V ∧
        G.edgeFinset.card = 2 * Fintype.card V - 2 ∧
        ∀ S : Finset V, S ≠ Finset.univ → 2 ≤ S.card →
          (G.edgeFinsetOn S).card ≤ 2 * S.card - 3 := by
  simp only [IsPlanarCircuit, ← G.card_edgeFinsetOn_eq_natCard_induce,
    Nat.card_eq_fintype_card, card_edgeSet]

theorem isCritical_iff_edgeFinsetOn [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    G.IsCritical X ↔
      X ≠ Finset.univ ∧ 2 ≤ X.card ∧ (G.edgeFinsetOn X).card = 2 * X.card - 3 := by
  simp only [IsCritical, ← G.card_edgeFinsetOn_eq_natCard_induce]

private lemma natCard_induce_map_iso {A B : Type*}
    {G₁ : SimpleGraph A} {G₂ : SimpleGraph B} (f : G₁ ≃g G₂) (S : Finset A) :
    Nat.card (G₁.induce (S : Set A)).edgeSet =
      Nat.card (G₂.induce ((S.map f.toEquiv.toEmbedding : Finset B) : Set B)).edgeSet := by
  let eS : G₁.induce (S : Set A) ≃g
      G₂.induce ((S.map f.toEquiv.toEmbedding : Finset B) : Set B) :=
    { toFun := fun x ↦ ⟨f x.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦ ⟨f.symm y.1, by
        obtain ⟨a, ha, hfa⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have : f.symm y.1 = a := by rw [← hfa]; exact f.symm_apply_apply a
        exact Finset.mem_coe.mpr (this ▸ ha)⟩
      left_inv := fun x ↦ Subtype.ext (f.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (f.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ f.map_rel_iff }
  exact Nat.card_congr eS.mapEdgeSet

/-- Graph isomorphism preserves `IsPlanarCircuit`. -/
theorem Iso.isPlanarCircuit_iff {W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsPlanarCircuit ↔ H.IsPlanarCircuit := by
  have hcardV : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  have hcardE : Nat.card G.edgeSet = Nat.card H.edgeSet := Nat.card_congr e.mapEdgeSet
  constructor
  · rintro ⟨h4, hE, hS⟩
    refine ⟨hcardV ▸ h4, hcardE ▸ hcardV ▸ hE, fun T hT hT2 ↦ ?_⟩
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS_ne : S ≠ Finset.univ := fun h ↦ hT <| by
      ext w
      have hmem : e.symm w ∈ S := h.symm ▸ Finset.mem_univ _
      obtain ⟨w', hw', hww⟩ := Finset.mem_map.mp hmem
      have : w' = w := e.symm.injective hww
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ this ▸ hw'⟩
    have hS_card : S.card = T.card := Finset.card_map _
    have hmap : S.map e.toEquiv.toEmbedding = T := by
      ext w
      simp only [S, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
        simpa using hw'
      · intro hw; exact ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩
    have heq := natCard_induce_map_iso e S
    rw [hmap] at heq
    rw [← heq, ← hS_card]
    exact hS S hS_ne (hS_card ▸ hT2)
  · rintro ⟨h4, hE, hT⟩
    refine ⟨hcardV.symm ▸ h4, hcardE.symm ▸ hcardV.symm ▸ hE, fun S hS hS2 ↦ ?_⟩
    let T : Finset W := S.map e.toEquiv.toEmbedding
    have hT_ne : T ≠ Finset.univ := fun h ↦ hS <| by
      ext v
      have hmem : e v ∈ T := h.symm ▸ Finset.mem_univ _
      obtain ⟨v', hv', hvv⟩ := Finset.mem_map.mp hmem
      have : v' = v := e.injective hvv
      exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ this ▸ hv'⟩
    have hT_card : T.card = S.card := Finset.card_map _
    rw [natCard_induce_map_iso e S, ← hT_card]
    exact hT T hT_ne (hT_card ▸ hS2)

/-- Exact submodularity identity for `edgeFinsetOn`:
`i(A ∪ B) + i(A ∩ B) = i(A) + i(B) + d(A \ B, B \ A)`. -/
theorem card_edgeFinsetOn_union_add_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    (G.edgeFinsetOn (A ∪ B)).card + (G.edgeFinsetOn (A ∩ B)).card =
      (G.edgeFinsetOn A).card + (G.edgeFinsetOn B).card +
        (G.crossEdgeFinset (A \ B) (B \ A)).card := by
  have hunion : G.edgeFinsetOn (A ∪ B) =
      (G.edgeFinsetOn A ∪ G.edgeFinsetOn B) ∪ G.crossEdgeFinset (A \ B) (B \ A) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [edgeFinsetOn_mk_mem, Finset.mem_union, mem_crossEdgeFinset, G.mem_edgeFinset,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨huv, hu, hv⟩
        rcases hu with huA | huB <;> rcases hv with hvA | hvB
        · exact Or.inl (Or.inl ⟨huv, huA, hvA⟩)
        · by_cases huB : u ∈ B
          · exact Or.inl (Or.inr ⟨huv, huB, hvB⟩)
          · by_cases hvA : v ∈ A
            · exact Or.inl (Or.inl ⟨huv, huA, hvA⟩)
            · exact Or.inr ⟨huv, u, ⟨huA, huB⟩, v, ⟨hvB, hvA⟩, rfl⟩
        · by_cases hvB : v ∈ B
          · exact Or.inl (Or.inr ⟨huv, huB, hvB⟩)
          · by_cases huA : u ∈ A
            · exact Or.inl (Or.inl ⟨huv, huA, hvA⟩)
            · exact Or.inr ⟨huv, v, ⟨hvA, hvB⟩, u, ⟨huB, huA⟩, Sym2.eq_swap⟩
        · exact Or.inl (Or.inr ⟨huv, huB, hvB⟩)
      · rintro ((⟨huv, hu, hv⟩ | ⟨huv, hu, hv⟩) | ⟨huv, x, ⟨hxA, _⟩, y, ⟨hyB, _⟩, heq⟩)
        · exact ⟨huv, Or.inl hu, Or.inl hv⟩
        · exact ⟨huv, Or.inr hu, Or.inr hv⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨huv, Or.inl hxA, Or.inr hyB⟩
          · exact ⟨huv, Or.inr hyB, Or.inl hxA⟩
  have hdisj : Disjoint (G.edgeFinsetOn A ∪ G.edgeFinsetOn B)
      (G.crossEdgeFinset (A \ B) (B \ A)) := by
    rw [Finset.disjoint_left]
    intro e heAB heX
    obtain ⟨_, x, hx, y, hy, rfl⟩ := mem_crossEdgeFinset.mp heX
    rcases Finset.mem_union.mp heAB with heA | heB
    · exact (Finset.mem_sdiff.mp hy).2 (edgeFinsetOn_mk_mem.mp heA).2.2
    · exact (Finset.mem_sdiff.mp hx).2 (edgeFinsetOn_mk_mem.mp heB).2.1
  rw [hunion, Finset.card_union_of_disjoint hdisj, G.edgeFinsetOn_inter A B]
  have hiu := Finset.card_union_add_card_inter (G.edgeFinsetOn A) (G.edgeFinsetOn B)
  omega

/-- Disjoint-union edge count: `i(A ∪ B) = i(A) + i(B) + d(A, B)` when `Disjoint A B`. -/
theorem card_edgeFinsetOn_union_of_disjoint [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B : Finset V} (hAB : Disjoint A B) :
    (G.edgeFinsetOn (A ∪ B)).card =
      (G.edgeFinsetOn A).card + (G.edgeFinsetOn B).card + (G.crossEdgeFinset A B).card := by
  have h := G.card_edgeFinsetOn_union_add_inter A B
  have hinter : A ∩ B = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hAB
  have hempty : G.edgeFinsetOn ∅ = ∅ := by
    ext e; induction e using Sym2.inductionOn with | _ u v => simp
  rw [hinter, hempty, Finset.card_empty, add_zero, Finset.sdiff_eq_self_of_disjoint hAB,
    Finset.sdiff_eq_self_of_disjoint hAB.symm] at h
  exact h

/-- Degree of `v` into a set `X` (disjoint from `{v}`) equals `(G.crossEdgeFinset {v} X).card`. -/
theorem card_crossEdgeFinset_singleton [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} {X : Finset V} (hv : v ∉ X) :
    (G.crossEdgeFinset {v} X).card = (G.neighborFinset v ∩ X).card := by
  refine Finset.card_bij (fun e _ ↦ if h : ∃ u ∈ X, e = s(v, u) then h.choose else v)
    ?_ ?_ ?_
  · intro e he
    obtain ⟨heG, a, ha, u, hu, rfl⟩ := mem_crossEdgeFinset.mp he
    rw [Finset.mem_singleton] at ha; subst a
    have hex : ∃ w ∈ X, s(v, u) = s(v, w) := ⟨u, hu, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch := hex.choose_spec
    have hvw : G.Adj v hex.choose := by
      have := G.mem_edgeFinset.mp heG
      rwa [hch.2] at this
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v _).mpr hvw, hch.1⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨_, a₁, ha₁, u₁, hu₁, rfl⟩ := mem_crossEdgeFinset.mp he₁
    obtain ⟨_, a₂, ha₂, u₂, hu₂, rfl⟩ := mem_crossEdgeFinset.mp he₂
    rw [Finset.mem_singleton] at ha₁ ha₂; subst a₁ a₂
    have hex₁ : ∃ w ∈ X, s(v, u₁) = s(v, w) := ⟨u₁, hu₁, rfl⟩
    have hex₂ : ∃ w ∈ X, s(v, u₂) = s(v, w) := ⟨u₂, hu₂, rfl⟩
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    rw [hex₁.choose_spec.2, hex₂.choose_spec.2, heq]
  · intro u hu
    obtain ⟨hvu, huX⟩ := Finset.mem_inter.mp hu
    have hadj := (G.mem_neighborFinset v u).mp hvu
    refine ⟨s(v, u), mem_crossEdgeFinset.mpr ⟨G.mem_edgeFinset.mpr hadj, v,
      Finset.mem_singleton_self v, u, huX, rfl⟩, ?_⟩
    have hex : ∃ w ∈ X, s(v, u) = s(v, w) := ⟨u, huX, rfl⟩
    simp only [hex, ↓reduceDIte]
    rcases Sym2.eq_iff.mp hex.choose_spec.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2.symm
    · exact (hv (h1 ▸ hex.choose_spec.1)).elim

/-- Degree sum identity on a subset `C`: `∑ v ∈ C, deg_G(v) = 2 * i_G(C) + d_G(C, Cᶜ)`. -/
theorem sum_degree_eq_two_mul_add_cross [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) :
    ∑ v ∈ C, G.degree v =
      2 * (G.edgeFinsetOn C).card + (G.crossEdgeFinset C Cᶜ).card := by
  have hsplit : ∀ v ∈ C, G.degree v =
      (G.neighborFinset v ∩ C).card + (G.neighborFinset v ∩ Cᶜ).card := fun v _ ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset v ∩ C) (G.neighborFinset v ∩ Cᶜ) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_right)
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      Finset.union_compl, Finset.inter_univ]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · have hhs := (G.induce (C : Set V)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ v : C, (G.induce (C : Set V)).degree v = (G.neighborFinset v.1 ∩ C).card := by
      intro v
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro w hw
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v.1 w.1).mpr
          ((SimpleGraph.mem_neighborFinset _ v w).mp hw), w.2⟩
      · intro u hu
        obtain ⟨hvu, huC⟩ := Finset.mem_inter.mp hu
        exact ⟨⟨u, huC⟩, (SimpleGraph.mem_neighborFinset _ v ⟨u, huC⟩).mpr
          ((G.mem_neighborFinset v.1 u).mp hvu), rfl⟩
    have hsum : ∑ v ∈ C, (G.neighborFinset v ∩ C).card =
        ∑ v : C, (G.induce (C : Set V)).degree v := by
      rw [← Finset.sum_coe_sort C]
      exact Finset.sum_congr rfl fun v _ ↦ (hdeg v).symm
    have hcard : (G.induce (C : Set V)).edgeFinset.card = (G.edgeFinsetOn C).card := by
      rw [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card,
        ← G.card_edgeFinsetOn_eq_natCard_induce C]
    exact hsum.trans (hhs.trans (by rw [hcard]))
  · have h1 : G.crossEdgeFinset C Cᶜ = C.biUnion fun v ↦ G.crossEdgeFinset {v} Cᶜ := by
      ext e
      simp only [mem_crossEdgeFinset, Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨he, u, hu, w, hw, rfl⟩
        exact ⟨u, hu, he, u, rfl, w, hw, rfl⟩
      · rintro ⟨u, hu, he, a, rfl, w, hw, rfl⟩
        exact ⟨he, a, hu, w, hw, rfl⟩
    have hpw : (C : Set V).PairwiseDisjoint fun v ↦ G.crossEdgeFinset {v} Cᶜ := by
      intro u hu v hv huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e heu hev
      obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_crossEdgeFinset.mp heu
      obtain ⟨_, c, hc, d, hd, heq⟩ := mem_crossEdgeFinset.mp hev
      rw [Finset.mem_singleton] at ha hc; subst a c
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact huv rfl
      · exact (Finset.mem_compl.mp hb) hv
    rw [h1, Finset.card_biUnion hpw]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact (G.card_crossEdgeFinset_singleton (by simpa using hv)).symm

/-- Adding a single non-edge increases `edgeFinset.card` by 1. -/
theorem card_edgeFinset_addEdge [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} [DecidableRel (G.addEdge x y).Adj]
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    (G.addEdge x y).edgeFinset.card = G.edgeFinset.card + 1 := by
  classical
  have heq : (G.addEdge x y).edgeFinset = insert s(x, y) G.edgeFinset := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, addEdge_adj, Finset.mem_insert]
      constructor
      · rintro (h | ⟨_, heq⟩)
        · exact Or.inr h
        · exact Or.inl heq
      · rintro (heq | h)
        · right
          refine ⟨fun h' ↦ ?_, heq⟩
          subst h'
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hxy rfl
        · exact Or.inl h
  rw [heq, Finset.card_insert_of_notMem (by simpa using hnadj)]

/-- Edge count of `edgeFinsetOn S` in `G.addEdge x y` when `x, y ∈ S` and `¬ G.Adj x y`. -/
theorem card_edgeFinsetOn_addEdge_of_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} [DecidableRel (G.addEdge x y).Adj]
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    {S : Finset V} (hx : x ∈ S) (hy : y ∈ S) :
    ((G.addEdge x y).edgeFinsetOn S).card = (G.edgeFinsetOn S).card + 1 := by
  have heq : (G.addEdge x y).edgeFinsetOn S = insert s(x, y) (G.edgeFinsetOn S) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [edgeFinsetOn_mk_mem, addEdge_adj, Finset.mem_insert]
      constructor
      · rintro ⟨h | ⟨_, heq⟩, hu, hv⟩
        · exact Or.inr ⟨h, hu, hv⟩
        · exact Or.inl heq
      · rintro (heq | ⟨h, hu, hv⟩)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr ⟨hxy, rfl⟩, hx, hy⟩
          · exact ⟨Or.inr ⟨hxy.symm, Sym2.eq_swap⟩, hy, hx⟩
        · exact ⟨Or.inl h, hu, hv⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [edgeFinsetOn_mk_mem, hnadj])]

/-- Edge count of `edgeFinsetOn S` in `G.addEdge x y` when `{x, y} ⊄ S`. -/
theorem edgeFinsetOn_addEdge_of_not_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x y : V} [DecidableRel (G.addEdge x y).Adj]
    {S : Finset V} (hnot : ¬ (x ∈ S ∧ y ∈ S)) :
    (G.addEdge x y).edgeFinsetOn S = G.edgeFinsetOn S := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    simp only [edgeFinsetOn_mk_mem, addEdge_adj]
    constructor
    · rintro ⟨h | ⟨_, heq⟩, hu, hv⟩
      · exact ⟨h, hu, hv⟩
      · exfalso; apply hnot
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hu, hv⟩
        · exact ⟨hv, hu⟩
    · rintro ⟨h, hu, hv⟩; exact ⟨Or.inl h, hu, hv⟩

private lemma natCard_edgeSet_deleteEdges_singleton_add_one [Finite V] (G : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet := by
  classical
  cases nonempty_fintype V
  simp only [Nat.card_eq_fintype_card, card_edgeSet]
  have heq : (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
    ext e'
    simp [mem_edgeFinset, edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  rw [heq, Finset.card_erase_add_one (G.mem_edgeFinset.mpr he)]

private lemma card_edgeFinsetOn_eq_zero_of_card_le_one [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {T : Finset V} (hT : T.card ≤ 1) :
    (G.edgeFinsetOn T).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hxy, hx, hy⟩ := edgeFinsetOn_mk_mem.mp he
    exact hxy.ne (Finset.card_le_one.mp hT x hx y hy)

private lemma eq_univ_of_subset_univ [Fintype V] {A B : Finset V}
    (hAB : A ⊆ B) (hA : A = Finset.univ) : B = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun x ↦ hAB (hA ▸ Finset.mem_univ x)

end CoreDefs

/-! ### 2. Basic Properties of Planar Circuits and Forests -/

section PlanarCircuitBasics

variable {V : Type*} [Fintype V]

/-- Every vertex in a planar circuit has degree at least `3`. -/
theorem IsPlanarCircuit.three_le_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (v : V) : 3 ≤ G.degree v := by
  classical
  rw [isPlanarCircuit_iff_edgeFinsetOn] at hG
  obtain ⟨h4, hE, hS⟩ := hG
  let U : Finset V := Finset.univ.erase v
  have hU_ne : U ≠ Finset.univ := fun h ↦ by
    have : v ∈ U := h.symm ▸ Finset.mem_univ v
    simp [U] at this
  have hU_card : U.card = Fintype.card V - 1 := by simp [U]
  have hU_le := hS U hU_ne (by omega)
  have hdisj : Disjoint ({v} : Finset V) U := by simp [U]
  have hunion : ({v} : Finset V) ∪ U = Finset.univ := by
    ext u; simp only [U, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase,
      Finset.mem_univ, iff_true]; tauto
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  rw [hunion, G.edgeFinsetOn_univ] at hcnt
  have hv0 : (G.edgeFinsetOn {v}).card = 0 :=
    card_edgeFinsetOn_eq_zero_of_card_le_one G (by simp)
  have hcross : (G.crossEdgeFinset {v} U).card = G.degree v := by
    rw [G.card_crossEdgeFinset_singleton (by simp [U])]
    have : G.neighborFinset v ∩ U = G.neighborFinset v := by
      ext u; simp only [U, Finset.mem_inter, G.mem_neighborFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, and_iff_left_iff_imp]
      exact fun h ↦ h.ne'
    rw [this, G.card_neighborFinset_eq_degree]
  omega

/-- Every planar circuit is $2$-vertex-connected. -/
theorem IsPlanarCircuit.isVertexConnected_two {G : SimpleGraph V} (hG : G.IsPlanarCircuit) :
    G.IsVertexConnected 2 := by
  classical
  rw [isPlanarCircuit_iff_edgeFinsetOn] at hG
  obtain ⟨h4, hE, hS⟩ := hG
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 3 ≤ Fintype.card V), ?_⟩
  intro s hs
  lift s to Finset V using s.toFinite
  rw [Set.encard_coe_eq_coe_finsetCard] at hs
  have hs1 : s.card ≤ 1 := by
    have : s.card < 2 := by exact_mod_cast hs
    omega
  by_contra hnot
  have hnot' : ¬ ∀ u v : ↑(s : Set V)ᶜ, (G.induce (s : Set V)ᶜ).Reachable u v := hnot
  push Not at hnot'
  obtain ⟨u₀, v₀, huv⟩ := hnot'
  let B : Finset V := Finset.univ.filter fun x ↦
    ∃ hx : x ∉ s, (G.induce (s : Set V)ᶜ).Reachable v₀ ⟨x, hx⟩
  let A : Finset V := (s ∪ B)ᶜ
  have huA : u₀.1 ∈ A := by
    simp only [A, B, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    rintro (h1 | ⟨_, hr⟩)
    · exact u₀.2 h1
    · exact huv hr.symm
  have hvB : v₀.1 ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v₀.2, .rfl⟩
  have hA_ne : A.Nonempty := ⟨u₀.1, huA⟩
  have hB_ne : B.Nonempty := ⟨v₀.1, hvB⟩
  have hdisj_AB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact (Finset.mem_compl.mp hxA) (Finset.mem_union_right _ hxB)
  have hdisj_sA : Disjoint s A := by
    rw [Finset.disjoint_left]; intro x hxs hxA
    exact (Finset.mem_compl.mp hxA) (Finset.mem_union_left _ hxs)
  have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨_, hrb⟩ := (Finset.mem_filter.mp hb).2
    have ha_ns : a ∉ s := Finset.disjoint_right.mp hdisj_sA ha
    have hra : (G.induce (s : Set V)ᶜ).Reachable v₀ ⟨a, ha_ns⟩ :=
      hrb.trans (SimpleGraph.Adj.reachable hadj.symm)
    exact (Finset.mem_compl.mp ha) (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ns, hra⟩))
  set S₁ := A ∪ s
  set S₂ := B ∪ s
  have hdisj_sB : Disjoint s B := by
    rw [Finset.disjoint_left]; intro x hxs hxB
    exact (Finset.mem_filter.mp hxB).2.1 hxs
  have hS1_card : S₁.card = A.card + s.card := Finset.card_union_of_disjoint hdisj_sA.symm
  have hS2_card : S₂.card = B.card + s.card := Finset.card_union_of_disjoint hdisj_sB.symm
  have hS12 : S₁ ∪ S₂ = Finset.univ := by
    ext x; simp only [S₁, S₂, A, Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]
    tauto
  have hS12_inter : S₁ ∩ S₂ = s := by
    ext x; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxs, hxB | hxs'⟩
      · exact (Finset.disjoint_left.mp hdisj_AB hxA hxB).elim
      · exact hxs'
      · exact hxs
      · exact hxs
    · intro hxs; exact ⟨Or.inr hxs, Or.inr hxs⟩
  have hsubmod := G.card_edgeFinsetOn_union_add_inter S₁ S₂
  have hs_edges : (G.edgeFinsetOn s).card = 0 :=
    card_edgeFinsetOn_eq_zero_of_card_le_one G hs1
  have hcross0 : (G.crossEdgeFinset (S₁ \ S₂) (S₂ \ S₁)).card = 0 := by
    rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
    intro a ha b hb
    have haA : a ∈ A := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1 with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h)).elim
    have hbB : b ∈ B := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hb).1 with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ h)).elim
    exact hno_cross a haA b hbB
  rw [hS12, G.edgeFinsetOn_univ, hS12_inter, hs_edges, hcross0, add_zero, add_zero] at hsubmod
  have hcard_sum : S₁.card + S₂.card = Fintype.card V + s.card := by
    have := Finset.card_union_add_card_inter S₁ S₂
    rw [hS12, hS12_inter, Finset.card_univ] at this
    exact this.symm
  have hS1_ne : S₁ ≠ Finset.univ := fun h ↦ by
    have : v₀.1 ∈ S₁ := h.symm ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp this with hvA | hvs
    · exact Finset.disjoint_left.mp hdisj_AB hvA hvB
    · exact v₀.2 hvs
  have hS2_ne : S₂ ≠ Finset.univ := fun h ↦ by
    have : u₀.1 ∈ S₂ := h.symm ▸ Finset.mem_univ _
    rcases Finset.mem_union.mp this with huB | hus
    · exact Finset.disjoint_left.mp hdisj_AB huA huB
    · exact u₀.2 hus
  have hApos : 1 ≤ A.card := hA_ne.card_pos
  have hBpos : 1 ≤ B.card := hB_ne.card_pos
  have hS1_le : (2 ≤ S₁.card ∧ (G.edgeFinsetOn S₁).card ≤ 2 * S₁.card - 3) ∨ S₁.card = 1 := by
    by_cases h2 : 2 ≤ S₁.card
    · exact Or.inl ⟨h2, hS S₁ hS1_ne h2⟩
    · right; omega
  have hS2_le : (2 ≤ S₂.card ∧ (G.edgeFinsetOn S₂).card ≤ 2 * S₂.card - 3) ∨ S₂.card = 1 := by
    by_cases h2 : 2 ≤ S₂.card
    · exact Or.inl ⟨h2, hS S₂ hS2_ne h2⟩
    · right; omega
  rcases hS1_le with ⟨_, h1⟩ | h1 <;> rcases hS2_le with ⟨_, h2⟩ | h2
  · omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₂.card ≤ 1); omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₁.card ≤ 1); omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₁.card ≤ 1)
    have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₂.card ≤ 1)
    omega

/-- Deleting any edge from a planar circuit produces a Laman graph. -/
theorem IsPlanarCircuit.isLamanGraph_deleteEdges_singleton {G : SimpleGraph V}
    (hG : G.IsPlanarCircuit) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (G.deleteEdges {e}).IsLamanGraph := by
  classical
  have hcard_del : Nat.card (G.deleteEdges {e}).edgeSet + 1 = Nat.card G.edgeSet :=
    natCard_edgeSet_deleteEdges_singleton_add_one G he
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hE : Nat.card G.edgeSet = 2 * Fintype.card V - 2 := hG.2.1
  refine ⟨by omega, ?_, by omega⟩
  rw [isLamanSparse_iff_edgeFinsetOn]
  intro S hS2
  by_cases hSu : S = Finset.univ
  · subst hSu
    rw [edgeFinsetOn_univ, ← card_edgeSet, ← Nat.card_eq_fintype_card, Finset.card_univ]
    omega
  · have hle : ((G.deleteEdges {e}).edgeFinsetOn S).card ≤ (G.edgeFinsetOn S).card :=
      Finset.card_le_card (edgeFinsetOn_mono (G.deleteEdges_le {e}) S)
    exact hle.trans (hG'.2.2 S hSu hS2)

/-- Every planar circuit is a circuit of `G.rigidityMatroid 2` on `G.edgeSet`. -/
theorem IsPlanarCircuit.matroid_isCircuit {G : SimpleGraph V} (hG : G.IsPlanarCircuit) :
    (G.rigidityMatroid 2).IsCircuit G.edgeSet := by
  classical
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨?_, ?_⟩
  · rw [Matroid.Dep]
    refine ⟨fun hind ↦ ?_, Set.Subset.rfl⟩
    have hsp : G.IsLamanSparse := (isRigidityIndep_two_iff_isLamanSparse G).mp
      (by rwa [isRigidityIndep_def])
    have hle := ((isLamanSparse_iff_edgeFinsetOn G).mp hsp) Finset.univ
      (by rw [Finset.card_univ]; have := hG.1; omega)
    rw [edgeFinsetOn_univ, Finset.card_univ, ← card_edgeSet, ← Nat.card_eq_fintype_card] at hle
    have := hG.1; have := hG.2.1; omega
  · intro e he
    have hL : (G.deleteEdges {e}).IsLamanGraph := hG.isLamanGraph_deleteEdges_singleton he
    have hind : (G.deleteEdges {e}).IsRigidityIndep 2 := hL.isRigidityIndep_two (Fintype.card V) rfl
    rw [isRigidityIndep_def, ← rigidityMatroid_restrict_of_le (G.deleteEdges_le {e}) 2,
      Matroid.restrict_indep_iff, edgeSet_deleteEdges] at hind
    exact hind.1

/-- Every planar circuit is $\mathcal{R}_2$-connected. -/
theorem IsPlanarCircuit.isRigidityConnected {G : SimpleGraph V} (hG : G.IsPlanarCircuit) :
    G.IsRigidityConnected 2 := by
  have hC := hG.matroid_isCircuit
  refine ⟨by have := hG.1; have := hG.2.1; omega, ?_⟩
  rw [Matroid.connected_iff_forall_circuitRel]
  intro e₁ he₁ e₂ he₂
  exact hC.circuitRel he₁ he₂

/-- Converse: if `G.edgeSet` is a circuit of `G.rigidityMatroid 2` with no isolated vertices,
then `G.IsPlanarCircuit`. -/
theorem isPlanarCircuit_of_matroid_isCircuit [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hC : (G.rigidityMatroid 2).IsCircuit G.edgeSet)
    (hcov : edgeVertices G.edgeFinset = Finset.univ) :
    G.IsPlanarCircuit := by
  have hspec := isCircuit_planar_spec (G := G) (F := G.edgeFinset) (by simpa using hC)
  dsimp only at hspec
  rw [hcov, Finset.card_univ] at hspec
  rw [isPlanarCircuit_iff_edgeFinsetOn]
  refine ⟨hspec.1, hspec.2.1, fun S hS hS2 ↦ ?_⟩
  have hss : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hS
  have h := hspec.2.2.1 S hss hS2
  exact h

/-- On 4 vertices, `G.IsPlanarCircuit ↔ G = ⊤`. -/
theorem isPlanarCircuit_iff_eq_top_of_card_eq_four {G : SimpleGraph V}
    (hcard : Fintype.card V = 4) : G.IsPlanarCircuit ↔ G = ⊤ := by
  classical
  constructor
  · intro hG
    have hE : G.edgeFinset.card = 6 := by
      have := hG.2.1; rw [Nat.card_eq_fintype_card, card_edgeSet] at this; omega
    have htop : (⊤ : SimpleGraph V).edgeFinset.card = 6 := by
      rw [card_edgeFinset_top_eq_card_choose_two, hcard]; decide
    have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e he ↦ by
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [mem_edgeFinset, mem_edgeSet, top_adj] at he ⊢
        exact he.ne
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    ext u v
    constructor
    · intro h; exact h.ne
    · intro h
      have : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset :=
        (⊤ : SimpleGraph V).mem_edgeFinset.mpr h
      rw [← heq] at this
      exact G.mem_edgeFinset.mp this
  · rintro rfl
    rw [isPlanarCircuit_iff_edgeFinsetOn]
    refine ⟨by omega, ?_, fun S hS hS2 ↦ ?_⟩
    · rw [card_edgeFinset_top_eq_card_choose_two, hcard]; decide
    · have hSlt : S.card < 4 := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS)
        rw [Finset.card_univ, hcard] at this; exact this
      have hle : ((⊤ : SimpleGraph V).edgeFinsetOn S).card ≤ S.card.choose 2 := by
        rw [card_edgeFinsetOn_eq_natCard_induce, Nat.card_eq_fintype_card, card_edgeSet]
        have := ((⊤ : SimpleGraph V).induce (S : Set V)).card_edgeFinset_le_card_choose_two
        simpa [Fintype.card_coe] using this
      interval_cases hSc : S.card <;> norm_num at hle ⊢ <;> omega

/-- Every planar circuit is $2$-redundantly rigid. -/
theorem IsPlanarCircuit.isRedundantlyRigidGraph {G : SimpleGraph V} (hG : G.IsPlanarCircuit) :
    G.IsRedundantlyRigidGraph 2 := by
  classical
  have hrc := hG.isRigidityConnected
  have hne : G.edgeSet.Nonempty := by
    have hpos : 0 < Nat.card G.edgeSet := by have := hG.1; have := hG.2.1; omega
    exact Set.nonempty_coe_sort.mp (Nat.card_pos_iff.mp hpos).1
  obtain ⟨e, he⟩ := hne
  have hdel := hG.isLamanGraph_deleteEdges_singleton he
  have hdel_rk : (G.deleteEdges {e}).rigidityRank 2 = 2 * Fintype.card V - 3 := by
    rw [(isRigidityIndep_iff_rigidityRank_eq_card_edgeSet _ 2).mp
      (hdel.isRigidityIndep_two (Fintype.card V) rfl), hdel.2.2]
  have hrk : G.rigidityRank 2 + (2 + 1).choose 2 = 2 * Fintype.card V := by
    have hge : 2 * Fintype.card V - 3 ≤ G.rigidityRank 2 :=
      hdel_rk ▸ rigidityRank_mono (G.deleteEdges_le {e}) 2
    have hle := G.rigidityRank_add_choose_le (d := 2) (by have := hG.1; omega)
    have hch : (2 + 1).choose 2 = 3 := by decide
    have := hG.1; omega
  exact IsRedundantlyRigidGraph.of_isRigidityConnected (by have := hG.1; omega) hrk hrc

/-- Forest bound for degree-$3$ vertices in a planar circuit:
for nonempty `S ⊆ V_3(G)` with `2 ≤ Sᶜ.card`, `i_G(S) ≤ |S| - 1` (and equality iff `Sᶜ` is
critical). -/
theorem IsPlanarCircuit.card_edgeFinsetOn_degThree_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsPlanarCircuit) {S : Finset V} (hSne : S.Nonempty)
    (hS3 : ∀ v ∈ S, G.degree v = 3) (hcompl : 2 ≤ Sᶜ.card) :
    (G.edgeFinsetOn S).card ≤ S.card - 1 ∧
      ((G.edgeFinsetOn S).card = S.card - 1 ↔ G.IsCritical Sᶜ) := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hsum : ∑ v ∈ S, G.degree v = 3 * S.card := by
    rw [Finset.sum_congr rfl fun v hv ↦ hS3 v hv, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdeg := G.sum_degree_eq_two_mul_add_cross S
  rw [hsum] at hdeg
  have hpart := G.card_edgeFinsetOn_union_of_disjoint (A := S) (B := Sᶜ) disjoint_compl_right
  rw [Finset.union_compl, G.edgeFinsetOn_univ, hG'.2.1] at hpart
  have hSc_card : S.card + Sᶜ.card = Fintype.card V := by
    have := Finset.card_add_card_compl S; omega
  have hSc_ne : Sᶜ ≠ Finset.univ := fun h ↦ by
    obtain ⟨v, hv⟩ := hSne
    exact (Finset.mem_compl.mp (h.symm ▸ Finset.mem_univ v)) hv
  have hSc_le := hG'.2.2 Sᶜ hSc_ne hcompl
  have hpos := hSne.card_pos
  refine ⟨by omega, ?_⟩
  rw [isCritical_iff_edgeFinsetOn]
  exact ⟨fun h ↦ ⟨hSc_ne, hcompl, by omega⟩, fun ⟨_, _, h⟩ ↦ by omega⟩

private lemma sum_internal_deg_eq_two_mul_edgeFinsetOn [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Finset V) :
    ∑ x ∈ T, (G.neighborFinset x ∩ T).card = 2 * (G.edgeFinsetOn T).card := by
  have h1 := G.sum_degree_eq_two_mul_add_cross T
  have hsplit : ∀ v ∈ T, G.degree v =
      (G.neighborFinset v ∩ T).card + (G.neighborFinset v ∩ Tᶜ).card := fun v _ ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hdisj : Disjoint (G.neighborFinset v ∩ T) (G.neighborFinset v ∩ Tᶜ) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right disjoint_compl_right)
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
      Finset.union_compl, Finset.inter_univ]
  have hcross : ∑ v ∈ T, (G.neighborFinset v ∩ Tᶜ).card = (G.crossEdgeFinset T Tᶜ).card := by
    have h2 : G.crossEdgeFinset T Tᶜ = T.biUnion fun v ↦ G.crossEdgeFinset {v} Tᶜ := by
      ext e; simp only [mem_crossEdgeFinset, Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨he, u, hu, w, hw, rfl⟩; exact ⟨u, hu, he, u, rfl, w, hw, rfl⟩
      · rintro ⟨u, hu, he, a, rfl, w, hw, rfl⟩; exact ⟨he, a, hu, w, hw, rfl⟩
    have hpw : (T : Set V).PairwiseDisjoint fun v ↦ G.crossEdgeFinset {v} Tᶜ := by
      intro u hu v hv huv
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e heu hev
      obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_crossEdgeFinset.mp heu
      obtain ⟨_, c, hc, d, hd, heq⟩ := mem_crossEdgeFinset.mp hev
      rw [Finset.mem_singleton] at ha hc; subst a c
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact huv rfl
      · exact (Finset.mem_compl.mp hb) hv
    rw [h2, Finset.card_biUnion hpw]
    exact Finset.sum_congr rfl fun v hv ↦
      (G.card_crossEdgeFinset_singleton (by simpa using hv)).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hcross] at h1
  omega

/-- Forest leaf lemma: if `S` has size `≥ 2` and every nonempty `T ⊆ S` has `i_G(T) ≤ |T| - 1`,
then `S` contains at least two distinct vertices of internal degree `≤ 1`. -/
theorem exists_two_leaves_of_forest [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS2 : 2 ≤ S.card)
    (hfor : ∀ T : Finset V, T.Nonempty → T ⊆ S → (G.edgeFinsetOn T).card ≤ T.card - 1) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ (G.neighborFinset u ∩ S).card ≤ 1 ∧
      (G.neighborFinset v ∩ S).card ≤ 1 := by
  let L : Finset V := S.filter fun x ↦ (G.neighborFinset x ∩ S).card ≤ 1
  suffices hL2 : 2 ≤ L.card by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
    exact ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, huv,
      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩
  by_contra hlt
  have hsub : L ⊆ S := Finset.filter_subset _ _
  have hcard_sdiff : (S \ L).card + L.card = S.card := Finset.card_sdiff_add_card_eq_card hsub
  have hR_ne : (S \ L).Nonempty := Finset.card_pos.mp (by omega)
  have hR_for : (G.edgeFinsetOn (S \ L)).card ≤ (S \ L).card - 1 :=
    hfor (S \ L) hR_ne Finset.sdiff_subset
  have hdisj : Disjoint (S \ L) L := disjoint_sdiff_self_left
  have hunion : (S \ L) ∪ L = S := Finset.sdiff_union_of_subset hsub
  have hsum_R : ∑ x ∈ S \ L, (G.neighborFinset x ∩ S).card =
      2 * (G.edgeFinsetOn (S \ L)).card + (G.crossEdgeFinset (S \ L) L).card := by
    have hsplit : ∀ x ∈ S \ L, (G.neighborFinset x ∩ S).card =
        (G.neighborFinset x ∩ (S \ L)).card + (G.neighborFinset x ∩ L).card := fun x _ ↦ by
      have hd : Disjoint (G.neighborFinset x ∩ (S \ L)) (G.neighborFinset x ∩ L) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_right
          (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj)
      rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left, hunion]
    have hcross : ∑ x ∈ S \ L, (G.neighborFinset x ∩ L).card =
        (G.crossEdgeFinset (S \ L) L).card := by
      have h2 : G.crossEdgeFinset (S \ L) L =
          (S \ L).biUnion fun v ↦ G.crossEdgeFinset {v} L := by
        ext e; simp only [mem_crossEdgeFinset, Finset.mem_biUnion, Finset.mem_singleton]
        constructor
        · rintro ⟨he, u, hu, w, hw, rfl⟩; exact ⟨u, hu, he, u, rfl, w, hw, rfl⟩
        · rintro ⟨u, hu, he, a, rfl, w, hw, rfl⟩; exact ⟨he, a, hu, w, hw, rfl⟩
      have hpw : ((S \ L : Finset V) : Set V).PairwiseDisjoint
          fun v ↦ G.crossEdgeFinset {v} L := by
        intro u hu v hv huv
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro e heu hev
        obtain ⟨_, a, ha, b, hb, rfl⟩ := mem_crossEdgeFinset.mp heu
        obtain ⟨_, c, hc, d, hd, heq⟩ := mem_crossEdgeFinset.mp hev
        rw [Finset.mem_singleton] at ha hc; subst a c
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact huv rfl
        · exact (Finset.mem_sdiff.mp hv).2 hb
      rw [h2, Finset.card_biUnion hpw]
      exact Finset.sum_congr rfl fun v hv ↦
        (G.card_crossEdgeFinset_singleton (Finset.mem_sdiff.mp hv).2).symm
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib,
      sum_internal_deg_eq_two_mul_edgeFinsetOn G (S \ L), hcross]
  have hcross_le : (G.crossEdgeFinset (S \ L) L).card ≤ L.card := by
    by_cases hL0 : L.card = 0
    · have hLe : L = ∅ := Finset.card_eq_zero.mp hL0
      rw [hLe, Finset.card_empty]
      have : G.crossEdgeFinset (S \ ∅) ∅ = ∅ := by
        rw [crossEdgeFinset_eq_empty_iff]; intro _ _ _ hb; exact (Finset.notMem_empty _ hb).elim
      rw [this, Finset.card_empty]
    · have hL1 : L.card = 1 := by omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hL1
      rw [hu, G.crossEdgeFinset_comm (S \ {u}) {u},
        G.card_crossEdgeFinset_singleton (by simp), Finset.card_singleton]
      have huL : u ∈ L := hu.symm ▸ Finset.mem_singleton_self u
      have hu_deg : (G.neighborFinset u ∩ S).card ≤ 1 := (Finset.mem_filter.mp huL).2
      exact (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)).trans hu_deg
  have hge : 2 * (S \ L).card ≤ ∑ x ∈ S \ L, (G.neighborFinset x ∩ S).card := by
    calc 2 * (S \ L).card = ∑ _ ∈ S \ L, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ S \ L, (G.neighborFinset x ∩ S).card := Finset.sum_le_sum fun x hx ↦ by
        have hxS := (Finset.mem_sdiff.mp hx).1
        have hxL := (Finset.mem_sdiff.mp hx).2
        simp only [L, Finset.mem_filter, hxS, true_and, not_le] at hxL
        omega
  omega

/-- Connectedness of a tree: if every nonempty `T ⊆ S` has `i_G(T) ≤ |T| - 1` and
`i_G(S) = |S| - 1`, then `G.induce S` is connected. -/
theorem connected_induce_of_tree [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hSne : S.Nonempty)
    (hfor : ∀ T : Finset V, T.Nonempty → T ⊆ S → (G.edgeFinsetOn T).card ≤ T.card - 1)
    (htree : (G.edgeFinsetOn S).card = S.card - 1) :
    (G.induce (S : Set V)).Connected := by
  classical
  refine { nonempty := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩, preconnected := fun u v ↦ ?_ }
  by_contra hnot
  let A : Finset V := S.filter fun x ↦ ∃ hx : x ∈ S, (G.induce (S : Set V)).Reachable u ⟨x, hx⟩
  let B : Finset V := S \ A
  have huA : u.1 ∈ A := Finset.mem_filter.mpr ⟨u.2, u.2, .rfl⟩
  have hvB : v.1 ∈ B := Finset.mem_sdiff.mpr ⟨v.2, fun h ↦ hnot (Finset.mem_filter.mp h).2.2⟩
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.sdiff_subset
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = S := Finset.union_sdiff_of_subset hAS
  have hcross : (G.crossEdgeFinset A B).card = 0 := by
    rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
    intro a ha b hb hadj
    obtain ⟨_, _, hra⟩ := Finset.mem_filter.mp ha
    have hbS := (Finset.mem_sdiff.mp hb).1
    have hrb : (G.induce (S : Set V)).Reachable u ⟨b, hbS⟩ :=
      hra.trans (SimpleGraph.Adj.reachable hadj)
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbS, hbS, hrb⟩)
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  rw [hunion, hcross, add_zero, htree] at hcnt
  have hcard : A.card + B.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hA := hfor A ⟨u.1, huA⟩ hAS
  have hB := hfor B ⟨v.1, hvB⟩ hBS
  have hApos : 1 ≤ A.card := Finset.Nonempty.card_pos ⟨u.1, huA⟩
  have hBpos : 1 ≤ B.card := Finset.Nonempty.card_pos ⟨v.1, hvB⟩
  omega

end PlanarCircuitBasics

/-! ### 3. Critical Subsets, 2-Connectivity, Submodularity, and Co-Critical Counting -/

section CriticalSets

variable {V : Type*} [Fintype V]

/-- Every critical subset `X` in a planar circuit induces a connected graph. -/
theorem IsCritical.connected {G : SimpleGraph V} (hG : G.IsPlanarCircuit)
    {X : Finset V} (hX : G.IsCritical X) : (G.induce (X : Set V)).Connected := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
  refine { nonempty := ⟨⟨hXne.choose, hXne.choose_spec⟩⟩, preconnected := fun u v ↦ ?_ }
  by_contra hnot
  let A : Finset V := X.filter fun x ↦ ∃ hx : x ∈ X, (G.induce (X : Set V)).Reachable u ⟨x, hx⟩
  let B : Finset V := X \ A
  have huA : u.1 ∈ A := Finset.mem_filter.mpr ⟨u.2, u.2, .rfl⟩
  have hvB : v.1 ∈ B := Finset.mem_sdiff.mpr ⟨v.2, fun h ↦ hnot (Finset.mem_filter.mp h).2.2⟩
  have hdisj : Disjoint A B := disjoint_sdiff_self_right
  have hunion : A ∪ B = X := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hcross : (G.crossEdgeFinset A B).card = 0 := by
    rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
    intro a ha b hb hadj
    obtain ⟨_, _, hra⟩ := Finset.mem_filter.mp ha
    have hbX := (Finset.mem_sdiff.mp hb).1
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbX, hbX,
      hra.trans (SimpleGraph.Adj.reachable hadj)⟩)
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  rw [hunion, hcross, add_zero, hX'.2.2] at hcnt
  have hcard : A.card + B.card = X.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hAne : A ≠ Finset.univ := fun h ↦ hX'.1 (eq_univ_of_subset_univ (Finset.filter_subset _ _) h)
  have hBne : B ≠ Finset.univ := fun h ↦ hX'.1 (eq_univ_of_subset_univ Finset.sdiff_subset h)
  have hA1 : (2 ≤ A.card ∧ (G.edgeFinsetOn A).card ≤ 2 * A.card - 3) ∨ A.card = 1 := by
    by_cases h2 : 2 ≤ A.card
    · exact Or.inl ⟨h2, hG'.2.2 A hAne h2⟩
    · right; have := Finset.Nonempty.card_pos ⟨u.1, huA⟩; omega
  have hB1 : (2 ≤ B.card ∧ (G.edgeFinsetOn B).card ≤ 2 * B.card - 3) ∨ B.card = 1 := by
    by_cases h2 : 2 ≤ B.card
    · exact Or.inl ⟨h2, hG'.2.2 B hBne h2⟩
    · right; have := Finset.Nonempty.card_pos ⟨v.1, hvB⟩; omega
  rcases hA1 with ⟨_, hA⟩ | hA <;> rcases hB1 with ⟨_, hB⟩ | hB
  · omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : B.card ≤ 1); omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : A.card ≤ 1); omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : A.card ≤ 1)
    have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : B.card ≤ 1)
    omega

/-- Every critical subset `X` with `|X| ≥ 3` in a planar circuit induces a $2$-connected graph. -/
theorem IsCritical.isVertexConnected_two {G : SimpleGraph V} (hG : G.IsPlanarCircuit)
    {X : Finset V} (hX : G.IsCritical X) (hX3 : 3 ≤ X.card) :
    (G.induce (X : Set V)).IsVertexConnected 2 := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  rw [SimpleGraph.isVertexConnected_iff]
  have hcardX : Fintype.card ↥(X : Set V) = X.card :=
    Fintype.card_of_subtype X fun _ ↦ Finset.mem_coe
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, hcardX]; exact_mod_cast hX3, ?_⟩
  intro s hs
  lift s to Finset ↥(X : Set V) using s.toFinite
  rw [Set.encard_coe_eq_coe_finsetCard] at hs
  have hs1 : s.card ≤ 1 := by
    have : s.card < 2 := by exact_mod_cast hs
    omega
  by_contra hnot
  have hnot' : ¬ ∀ u v : ↑(s : Set ↥(X : Set V))ᶜ,
      ((G.induce (X : Set V)).induce (s : Set ↥(X : Set V))ᶜ).Reachable u v := hnot
  push Not at hnot'
  obtain ⟨u₀, v₀, huv⟩ := hnot'
  let sV : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
  have hsV_sub : sV ⊆ X := by
    intro x hx; obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx; exact a.2
  have hsV_card : sV.card ≤ 1 := by rw [Finset.card_map]; exact hs1
  let B : Finset V := (X \ sV).filter fun x ↦
    ∃ hx : x ∈ X, ∃ hns : (⟨x, hx⟩ : ↥(X : Set V)) ∉ s,
      ((G.induce (X : Set V)).induce (s : Set ↥(X : Set V))ᶜ).Reachable v₀ ⟨⟨x, hx⟩, hns⟩
  let A : Finset V := (X \ sV) \ B
  have huA : u₀.1.1 ∈ A := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨u₀.1.2, fun h ↦ ?_⟩, fun h ↦ ?_⟩
    · obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp h
      exact u₀.2 (Subtype.ext haeq ▸ ha)
    · exact huv (Finset.mem_filter.mp h).2.2.2.symm
  have hvB : v₀.1.1 ∈ B := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨v₀.1.2, fun h ↦ ?_⟩, v₀.1.2, v₀.2, .rfl⟩
    obtain ⟨a, ha, haeq⟩ := Finset.mem_map.mp h
    exact v₀.2 (Subtype.ext haeq ▸ ha)
  have hdisj_AB : Disjoint A B := disjoint_sdiff_self_left
  have hno_cross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb hadj
    have haXs := (Finset.mem_sdiff.mp ha).1
    have haX := (Finset.mem_sdiff.mp haXs).1
    have ha_ns : (⟨a, haX⟩ : ↥(X : Set V)) ∉ s := fun h ↦
      (Finset.mem_sdiff.mp haXs).2 (Finset.mem_map.mpr ⟨⟨a, haX⟩, h, rfl⟩)
    obtain ⟨_, hbX, hb_ns, hrb⟩ := Finset.mem_filter.mp hb
    have hra : ((G.induce (X : Set V)).induce (s : Set ↥(X : Set V))ᶜ).Reachable v₀
        ⟨⟨a, haX⟩, ha_ns⟩ := hrb.trans (SimpleGraph.Adj.reachable hadj.symm)
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨haXs, haX, ha_ns, hra⟩)
  set S₁ := A ∪ sV
  set S₂ := B ∪ sV
  have hdisj_sVA : Disjoint sV A := by
    rw [Finset.disjoint_left]; intro x hxs hxA
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxA).1).2 hxs
  have hdisj_sVB : Disjoint sV B := by
    rw [Finset.disjoint_left]; intro x hxs hxB
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).2 hxs
  have hS1_card : S₁.card = A.card + sV.card := Finset.card_union_of_disjoint hdisj_sVA.symm
  have hS2_card : S₂.card = B.card + sV.card := Finset.card_union_of_disjoint hdisj_sVB.symm
  have hApos : 1 ≤ A.card := Finset.Nonempty.card_pos ⟨u₀.1.1, huA⟩
  have hBpos : 1 ≤ B.card := Finset.Nonempty.card_pos ⟨v₀.1.1, hvB⟩
  have hS12 : S₁ ∪ S₂ = X := by
    ext x
    simp only [S₁, S₂, A, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((⟨⟨hxX, _⟩, _⟩ | hxs) | (hxB | hxs))
      · exact hxX
      · exact hsV_sub hxs
      · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxB).1).1
      · exact hsV_sub hxs
    · intro hxX
      by_cases hxs : x ∈ sV
      · exact Or.inl (Or.inr hxs)
      · by_cases hxB : x ∈ B
        · exact Or.inr (Or.inl hxB)
        · exact Or.inl (Or.inl ⟨⟨hxX, hxs⟩, hxB⟩)
  have hS12_inter : S₁ ∩ S₂ = sV := by
    ext x; simp only [S₁, S₂, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxs, hxB | hxs'⟩
      · exact (Finset.disjoint_left.mp hdisj_AB hxA hxB).elim
      · exact hxs'
      · exact hxs
      · exact hxs
    · intro hxs; exact ⟨Or.inr hxs, Or.inr hxs⟩
  have hsubmod := G.card_edgeFinsetOn_union_add_inter S₁ S₂
  have hs_edges : (G.edgeFinsetOn sV).card = 0 :=
    card_edgeFinsetOn_eq_zero_of_card_le_one G hsV_card
  have hcross0 : (G.crossEdgeFinset (S₁ \ S₂) (S₂ \ S₁)).card = 0 := by
    rw [Finset.card_eq_zero, crossEdgeFinset_eq_empty_iff]
    intro a ha b hb
    have haA : a ∈ A := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp ha).1 with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h)).elim
    have hbB : b ∈ B := by
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hb).1 with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ h)).elim
    exact hno_cross a haA b hbB
  rw [hS12, hX'.2.2, hS12_inter, hs_edges, hcross0, add_zero, add_zero] at hsubmod
  have hcard_sum : S₁.card + S₂.card = X.card + sV.card := by
    have := Finset.card_union_add_card_inter S₁ S₂
    rw [hS12, hS12_inter] at this; exact this.symm
  have hS1_sub : S₁ ⊆ X := hS12 ▸ Finset.subset_union_left
  have hS2_sub : S₂ ⊆ X := hS12 ▸ Finset.subset_union_right
  have hS1_ne : S₁ ≠ Finset.univ := fun h ↦ hX'.1 (eq_univ_of_subset_univ hS1_sub h)
  have hS2_ne : S₂ ≠ Finset.univ := fun h ↦ hX'.1 (eq_univ_of_subset_univ hS2_sub h)
  have hS1_le : (2 ≤ S₁.card ∧ (G.edgeFinsetOn S₁).card ≤ 2 * S₁.card - 3) ∨ S₁.card = 1 := by
    by_cases h2 : 2 ≤ S₁.card
    · exact Or.inl ⟨h2, hG'.2.2 S₁ hS1_ne h2⟩
    · right; omega
  have hS2_le : (2 ≤ S₂.card ∧ (G.edgeFinsetOn S₂).card ≤ 2 * S₂.card - 3) ∨ S₂.card = 1 := by
    by_cases h2 : 2 ≤ S₂.card
    · exact Or.inl ⟨h2, hG'.2.2 S₂ hS2_ne h2⟩
    · right; omega
  rcases hS1_le with ⟨_, h1⟩ | h1 <;> rcases hS2_le with ⟨_, h2⟩ | h2
  · omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₂.card ≤ 1); omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₁.card ≤ 1); omega
  · have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₁.card ≤ 1)
    have := card_edgeFinsetOn_eq_zero_of_card_le_one G (by omega : S₂.card ≤ 1)
    omega

/-- Submodularity of critical sets with intersection of size `≥ 2` and proper union. -/
theorem IsCritical.union_and_inter [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {X Y : Finset V} (hX : G.IsCritical X) (hY : G.IsCritical Y)
    (hinter : 2 ≤ (X ∩ Y).card) (hunion : X ∪ Y ≠ Finset.univ) :
    G.IsCritical (X ∪ Y) ∧ G.IsCritical (X ∩ Y) ∧
      (G.crossEdgeFinset (X \ Y) (Y \ X)).card = 0 := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  have hY' := (isCritical_iff_edgeFinsetOn G Y).mp hY
  have hsub := G.card_edgeFinsetOn_union_add_inter X Y
  rw [hX'.2.2, hY'.2.2] at hsub
  have hcard := Finset.card_union_add_card_inter X Y
  have hU2 : 2 ≤ (X ∪ Y).card := hX'.2.1.trans (Finset.card_le_card Finset.subset_union_left)
  have hIne : X ∩ Y ≠ Finset.univ := fun h ↦
    hX'.1 (eq_univ_of_subset_univ Finset.inter_subset_left h)
  have hUle := hG'.2.2 (X ∪ Y) hunion hU2
  have hIle := hG'.2.2 (X ∩ Y) hIne hinter
  refine ⟨(isCritical_iff_edgeFinsetOn G _).mpr ⟨hunion, hU2, by omega⟩,
    (isCritical_iff_edgeFinsetOn G _).mpr ⟨hIne, hinter, by omega⟩, by omega⟩

/-- `{v}ᶜ` is critical in a planar circuit iff `G.degree v = 3`. -/
theorem IsPlanarCircuit.isCritical_compl_singleton [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsPlanarCircuit) {v : V} :
    G.IsCritical ({v} : Finset V)ᶜ ↔ G.degree v = 3 := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hc : ({v} : Finset V)ᶜ.card = Fintype.card V - 1 := by
    rw [Finset.card_compl, Finset.card_singleton]
  have h3le := hG.three_le_degree v
  have hpart := G.card_edgeFinsetOn_union_of_disjoint (A := {v}) (B := ({v} : Finset V)ᶜ)
    disjoint_compl_right
  rw [Finset.union_compl, G.edgeFinsetOn_univ, hG'.2.1] at hpart
  have hv0 : (G.edgeFinsetOn {v}).card = 0 :=
    card_edgeFinsetOn_eq_zero_of_card_le_one G (by simp)
  have hcross : (G.crossEdgeFinset {v} ({v} : Finset V)ᶜ).card = G.degree v := by
    rw [G.card_crossEdgeFinset_singleton (by simp)]
    have : G.neighborFinset v ∩ ({v} : Finset V)ᶜ = G.neighborFinset v := by
      ext u; simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_compl,
        Finset.mem_singleton, and_iff_left_iff_imp]; exact fun h ↦ h.ne'
    rw [this, G.card_neighborFinset_eq_degree]
  rw [isCritical_iff_edgeFinsetOn]
  have hne : ({v} : Finset V)ᶜ ≠ Finset.univ := fun heq ↦ by
    have : v ∈ ({v} : Finset V)ᶜ := heq.symm ▸ Finset.mem_univ v
    simp at this
  constructor
  · intro ⟨_, _, heq⟩; omega
  · intro hdeg; exact ⟨hne, by omega, by omega⟩

/-- Co-critical counting: for a critical set `X` with `C = Xᶜ` and `2 ≤ C.card`,
`i_G(C) + d_G(C, X) = 2|C| + 1`, `4 ≤ d_G(C, X)`, and `d_G(C, X) - 2 ≤ |C ∩ V_3|`. -/
theorem IsCritical.compl_counting [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {X : Finset V} (hX : G.IsCritical X) (hC2 : 2 ≤ Xᶜ.card) :
    (G.edgeFinsetOn Xᶜ).card + (G.crossEdgeFinset Xᶜ X).card = 2 * Xᶜ.card + 1 ∧
      4 ≤ (G.crossEdgeFinset Xᶜ X).card ∧
      (G.crossEdgeFinset Xᶜ X).card - 2 ≤ (Xᶜ.filter fun v ↦ G.degree v = 3).card := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  set C := Xᶜ with hC_def
  have hpart := G.card_edgeFinsetOn_union_of_disjoint (A := C) (B := X) disjoint_compl_left
  have hcu : C ∪ X = Finset.univ := by rw [Finset.union_comm]; exact Finset.union_compl X
  rw [hcu, G.edgeFinsetOn_univ, hG'.2.1, hX'.2.2] at hpart
  have hcard : C.card + X.card = Fintype.card V := by
    have := Finset.card_add_card_compl X; rw [← hC_def] at this; omega
  have hCne : C ≠ Finset.univ := fun h ↦ by
    have : C.card = Fintype.card V := by rw [h, Finset.card_univ]
    omega
  have hCle := hG'.2.2 C hCne hC2
  have h1 : (G.edgeFinsetOn C).card + (G.crossEdgeFinset C X).card = 2 * C.card + 1 := by omega
  have h4 : 4 ≤ (G.crossEdgeFinset C X).card := by omega
  have hdegsum := G.sum_degree_eq_two_mul_add_cross C
  rw [hC_def, compl_compl] at hdegsum
  rw [← hC_def] at hdegsum
  set C3 := C.filter fun v ↦ G.degree v = 3
  set C4 := C \ C3
  have hC3_sub : C3 ⊆ C := Finset.filter_subset _ _
  have hC4_card : C4.card + C3.card = C.card := Finset.card_sdiff_add_card_eq_card hC3_sub
  have hsum_lb : 3 * C3.card + 4 * C4.card ≤ ∑ v ∈ C, G.degree v := by
    have hdisj : Disjoint C3 C4 := disjoint_sdiff_self_right
    have hunion : C3 ∪ C4 = C := Finset.union_sdiff_of_subset hC3_sub
    rw [← hunion, Finset.sum_union hdisj]
    have h3 : ∑ v ∈ C3, G.degree v = 3 * C3.card := by
      rw [Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2, Finset.sum_const,
        smul_eq_mul, mul_comm]
    have h4' : 4 * C4.card ≤ ∑ v ∈ C4, G.degree v := by
      rw [show 4 * C4.card = ∑ _ ∈ C4, 4 by rw [Finset.sum_const, smul_eq_mul, mul_comm]]
      exact Finset.sum_le_sum fun v hv ↦ by
        have hvC := (Finset.mem_sdiff.mp hv).1
        have h3v := hG.three_le_degree v
        have hne3 : G.degree v ≠ 3 := fun h ↦
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvC, h⟩)
        omega
    omega
  exact ⟨h1, h4, by omega⟩

/-- Adding a degree-$3$ vertex with $2$ neighbors in a critical set `X` yields a critical set
(provided `insert u X ≠ univ`). -/
theorem IsCritical.insert_degThree [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hX : G.IsCritical X) {u : V} (hu : u ∉ X)
    (hdu : (G.neighborFinset u ∩ X).card = 2) (hne : insert u X ≠ Finset.univ) :
    G.IsCritical (insert u X) := by
  have hX' := (isCritical_iff_edgeFinsetOn G X).mp hX
  have hdisj : Disjoint ({u} : Finset V) X := Finset.disjoint_singleton_left.mpr hu
  have hcnt := G.card_edgeFinsetOn_union_of_disjoint hdisj
  have hu0 : (G.edgeFinsetOn {u}).card = 0 :=
    card_edgeFinsetOn_eq_zero_of_card_le_one G (by simp)
  rw [Finset.singleton_union, hu0, zero_add, hX'.2.2,
    G.card_crossEdgeFinset_singleton hu, hdu] at hcnt
  rw [isCritical_iff_edgeFinsetOn]
  have hcard : (insert u X).card = X.card + 1 := Finset.card_insert_of_notMem hu
  exact ⟨hne, by omega, by omega⟩

end CriticalSets

end SimpleGraph
