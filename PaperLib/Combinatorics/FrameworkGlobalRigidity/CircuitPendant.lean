module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.CircuitFlower

/-!
# $1$-Pendants and Triangle-Shrinking in Planar Circuits

This module formalizes Berg–Jordán's $1$-pendant reduction machinery for $3$-connected planar
circuits (`SimpleGraph.IsPlanarCircuit`):

1. **Creation of $1$-pendants**: whenever a circuit-admissible reduction `G.oneReduce v x y` of a
   $3$-connected planar circuit fails to be $3$-connected, a $2$-separation produces a $1$-pendant
   `(B, p, q, z, v)` with `x, y ∉ B \ {p, q}`.
2. **Minimal $1$-pendants**: any $1$-pendant contains an inclusion-minimal `(B, p, q, z, v)`
   whose cleaved side `(G + pq)[B]` is $3$-connected.
3. **Triangle-shrinking**: replacing `B` by a triangle on `{p, q, z}` produces a smaller
   $3$-connected planar circuit `shrinkGraph` on `|V| - |B| + 3` vertices (`5 ≤ |Ṽ| < |V|`).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*}

/-! ### 1. Definition and Basic Properties of $1$-Pendants -/

section OnePendantDefs

variable [Fintype V] [DecidableEq V]

/-- A $1$-pendant `(B, p, q, z, v)` of a planar circuit `G`: a critical vertex subset `B` with
`4 ≤ |B|` and `|B| + 1 < |V|`, containing pairwise distinct `p, q, z` with `¬ G.Adj p q`, `v ∉ B`,
`G.Adj z v`, such that `(G + pq)[B]` is a planar circuit and `s(z, v)` is the unique edge of `G`
between `B \ {p, q}` and `Bᶜ`. -/
def IsOnePendant (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (p q z v : V) : Prop :=
  4 ≤ B.card ∧ B.card + 1 < Fintype.card V ∧
    p ∈ B ∧ q ∈ B ∧ z ∈ B ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
    ¬ G.Adj p q ∧ v ∉ B ∧ G.Adj z v ∧
    G.IsCritical B ∧
    ((G.addEdge p q).induce (B : Set V)).IsPlanarCircuit ∧
    G.crossEdgeFinset (B \ {p, q}) Bᶜ = {s(z, v)}

/-- A singleton vertex set induces zero edges. -/
theorem card_edgeFinsetOn_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.edgeFinsetOn {u}).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
    rw [Finset.mem_singleton] at ha hb; exact hab.ne (ha.trans hb.symm)

/-- Swapping `p` and `q` preserves `IsOnePendant`. -/
theorem IsOnePendant.symm {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v) :
    G.IsOnePendant B q p z v := by
  obtain ⟨h4, hlt, hpB, hqB, hzB, hpq, hpz, hqz, hnadj, hvB, hzv, hcrit, hGB, hcross⟩ := h
  have hadd : G.addEdge q p = G.addEdge p q := by
    ext a b; simp only [addEdge_adj, Sym2.eq_swap]
  have hpair : ({q, p} : Finset V) = {p, q} := Finset.pair_comm q p
  refine ⟨h4, hlt, hqB, hpB, hzB, hpq.symm, hqz, hpz, fun hadj ↦ hnadj hadj.symm,
    hvB, hzv, hcrit, ?_, ?_⟩
  · rwa [hadd]
  · rwa [hpair]

/-- Every edge between `B \ {p, q}` and `Bᶜ` in a $1$-pendant is `s(z, v)`. -/
theorem IsOnePendant.eq_zv_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v)
    {a b : V} (ha : a ∈ B \ {p, q}) (hb : b ∈ Bᶜ) (hadj : G.Adj a b) :
    a = z ∧ b = v := by
  have hmem : s(a, b) ∈ G.crossEdgeFinset (B \ {p, q}) Bᶜ := by
    simp only [mem_crossEdgeFinset, mem_edgeFinset, mem_edgeSet]
    exact ⟨hadj, a, ha, b, hb, rfl⟩
  rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2, Finset.mem_singleton, Sym2.eq_iff] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ((Finset.mem_compl.mp hb) h.2.2.2.2.1).elim

/-- The vertex subset `Bᶜ ∪ {p, q, z}` of the triangle-shrunken graph of a $1$-pendant. -/
def shrinkSet (B : Finset V) (p q z : V) : Finset V :=
  Bᶜ ∪ {p, q, z}

/-- Membership in `shrinkSet B p q z`. -/
@[simp] theorem mem_shrinkSet {B : Finset V} {p q z u : V} :
    u ∈ shrinkSet B p q z ↔ u ∉ B ∨ u = p ∨ u = q ∨ u = z := by
  simp only [shrinkSet, Finset.mem_union, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton]

/-- The triangle-shrunken graph obtained from a $1$-pendant `(B, p, q, z, v)` by replacing `B`
with a triangle on `{p, q, z}`. -/
def shrinkGraph (G : SimpleGraph V) (B : Finset V) (p q z : V) :
    SimpleGraph ↥((shrinkSet B p q z : Finset V) : Set V) :=
  (((G.addEdge p q).addEdge p z).addEdge q z).induce ((shrinkSet B p q z : Finset V) : Set V)

/-- Adjacency in `shrinkGraph` agrees with `G` whenever at least one endpoint lies in `Bᶜ`. -/
theorem shrinkGraph_adj_of_mem_compl {G : SimpleGraph V} {B : Finset V} {p q z : V}
    (hpB : p ∈ B) (hqB : q ∈ B) (hzB : z ∈ B)
    {u w : ↥((shrinkSet B p q z : Finset V) : Set V)} (hu : u.1 ∈ Bᶜ) :
    (shrinkGraph G B p q z).Adj u w ↔ G.Adj u.1 w.1 := by
  have hup : u.1 ≠ p := fun h ↦ (Finset.mem_compl.mp hu) (by rwa [h])
  have huq : u.1 ≠ q := fun h ↦ (Finset.mem_compl.mp hu) (by rwa [h])
  have huz : u.1 ≠ z := fun h ↦ (Finset.mem_compl.mp hu) (by rwa [h])
  simp only [shrinkGraph, SimpleGraph.induce_adj, addEdge_adj, Sym2.eq_iff]
  tauto

/-- Distinct vertices among `{p, q, z}` are adjacent in `shrinkGraph`. -/
theorem shrinkGraph_adj_of_mem_triple {G : SimpleGraph V} {B : Finset V} {p q z : V}
    {u w : ↥((shrinkSet B p q z : Finset V) : Set V)}
    (hu : u.1 ∈ ({p, q, z} : Finset V)) (hw : w.1 ∈ ({p, q, z} : Finset V)) (hne : u ≠ w) :
    (shrinkGraph G B p q z).Adj u w := by
  have hne' : u.1 ≠ w.1 := fun h ↦ hne (Subtype.ext h)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
  simp only [shrinkGraph, SimpleGraph.induce_adj, addEdge_adj]
  rcases hu with h1 | h1 | h1 <;> rcases hw with h2 | h2 | h2 <;>
    simp_all

/-- Cardinality of `shrinkSet B p q z`. -/
theorem card_shrinkSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v) :
    (shrinkSet B p q z).card = Fintype.card V - B.card + 3 := by
  have hdisj : Disjoint Bᶜ ({p, q, z} : Finset V) := by
    rw [Finset.disjoint_right]; intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_compl]
    rcases hx with rfl | rfl | rfl
    · exact not_not.mpr h.2.2.1
    · exact not_not.mpr h.2.2.2.1
    · exact not_not.mpr h.2.2.2.2.1
  have h3 : ({p, q, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h.2.2.2.2.2.2.2.1]
    simp [h.2.2.2.2.2.1, h.2.2.2.2.2.2.1]
  rw [shrinkSet, Finset.card_union_of_disjoint hdisj, Finset.card_compl, h3]

/-- Vertex count of `shrinkGraph` satisfies `5 ≤ |Ṽ| < |V|`. -/
theorem IsOnePendant.shrinkGraph_card {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v) :
    Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) = Fintype.card V - B.card + 3 ∧
      5 ≤ Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) ∧
      Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) < Fintype.card V := by
  have hc : Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) =
      (shrinkSet B p q z).card :=
    Fintype.card_of_subtype (shrinkSet B p q z) (fun _ ↦ Finset.mem_coe)
  rw [hc, card_shrinkSet h]
  have h4 := h.1
  have hlt := h.2.1
  exact ⟨rfl, by omega, by omega⟩

end OnePendantDefs

/-! ### 2. Degree Bounds in $2$-Separations of Planar Circuits -/

section TwoSepDegrees

variable [Fintype V] [DecidableEq V]

/-- In a $2$-separation `(A, B, p, q)` of a planar circuit `G`, `p` has at least $2$ neighbors in
`A \ B`. -/
theorem IsPlanarCircuit.two_le_card_nbrs_sdiff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q) :
    2 ≤ (G.neighborFinset p ∩ (A \ B)).card := by
  classical
  have ⟨hnadj, _, _, _, _, hGA, _⟩ := hG.cleave_twoSep hsep
  have hpA : p ∈ A := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).1
  have hqA : q ∈ A := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hdeg3 : 3 ≤ ((G.addEdge p q).induce (A : Set V)).degree ⟨p, hpA⟩ :=
    hGA.three_le_degree ⟨p, hpA⟩
  let S : Finset ↥(A : Set V) := ((G.addEdge p q).induce (A : Set V)).neighborFinset ⟨p, hpA⟩
  have hsub : S.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      insert q (G.neighborFinset p ∩ (A \ B)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hadj : (G.addEdge p q).Adj p y.1 :=
      (SimpleGraph.mem_neighborFinset ((G.addEdge p q).induce (A : Set V)) ⟨p, hpA⟩ y).mp hy
    by_cases hyq : y.1 = q
    · exact Finset.mem_insert.mpr (Or.inl hyq)
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨?_, ?_⟩))
      · have hpy : G.Adj p y.1 := by
          rcases (G.addEdge_adj p q p y.1).mp hadj with h1 | ⟨_, h2⟩
          · exact h1
          · rcases Sym2.eq_iff.mp h2 with ⟨_, hq'⟩ | ⟨hpq', _⟩
            · exact (hyq hq').elim
            · exact (hsep.2.2.1 hpq').elim
        exact (G.mem_neighborFinset p y.1).mpr hpy
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp y.2, fun hyB ↦ ?_⟩
        have hyAB : y.1 ∈ ({p, q} : Finset V) :=
          hsep.2.1 ▸ Finset.mem_inter.mpr ⟨Finset.mem_coe.mp y.2, hyB⟩
        rcases Finset.mem_insert.mp hyAB with hyp | hyq'
        · exact hadj.ne hyp.symm
        · exact hyq (Finset.mem_singleton.mp hyq')
  have hcard : S.card ≤ (G.neighborFinset p ∩ (A \ B)).card + 1 := by
    calc S.card = (S.map ⟨Subtype.val, Subtype.val_injective⟩).card := (Finset.card_map _).symm
      _ ≤ (insert q (G.neighborFinset p ∩ (A \ B))).card := Finset.card_le_card hsub
      _ ≤ (G.neighborFinset p ∩ (A \ B)).card + 1 := Finset.card_insert_le _ _
  have hScard : S.card = ((G.addEdge p q).induce (A : Set V)).degree ⟨p, hpA⟩ :=
    SimpleGraph.card_neighborFinset_eq_degree _ _
  omega

/-- Every cut vertex in a $2$-separation of a planar circuit has degree at least $4$. -/
theorem IsPlanarCircuit.four_le_degree_of_isTwoSep {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q) :
    4 ≤ G.degree p ∧ 4 ≤ G.degree q := by
  have haux : ∀ {A' B' : Finset V} {a b : V}, IsTwoSep G A' B' a b → 4 ≤ G.degree a := by
    intro A' B' a b hs
    have h1 := hG.two_le_card_nbrs_sdiff hs
    have h2 := hG.two_le_card_nbrs_sdiff hs.symm
    have hdisj : Disjoint (G.neighborFinset a ∩ (A' \ B')) (G.neighborFinset a ∩ (B' \ A')) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx1).2).2
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).1
    have hsub : (G.neighborFinset a ∩ (A' \ B')) ∪ (G.neighborFinset a ∩ (B' \ A')) ⊆
        G.neighborFinset a :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, G.card_neighborFinset_eq_degree] at hle
    omega
  have hswap : IsTwoSep G A B q p := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsep
    exact ⟨h1, by rwa [Finset.pair_comm], h3.symm, h4, h5, h6⟩
  exact ⟨haux hsep, haux hswap⟩

end TwoSepDegrees

/-! ### 3. Creation and Minimality of $1$-Pendants -/

section PendantCreation

private def induce_addEdge_iso_oneReduce {G : SimpleGraph V} {v x y : V}
    {B' : Finset {u : V // u ≠ v}} {p' q' : {u : V // u ≠ v}}
    (hx : x ≠ v) (hy : y ≠ v) (hxy : ¬ (⟨x, hx⟩ ∈ B' ∧ ⟨y, hy⟩ ∈ B')) :
    ((G.oneReduce v x y).addEdge p' q').induce (B' : Set {u : V // u ≠ v}) ≃g
      (G.addEdge p'.1 q'.1).induce
        ((B'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) :=
  { toFun := fun a ↦ ⟨a.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩
    invFun := fun b ↦
      have hb : ∃ a ∈ B', a.1 = b.1 := Finset.mem_map.mp (Finset.mem_coe.mp b.2)
      have hbv : b.1 ≠ v := by obtain ⟨a, _, ha⟩ := hb; exact ha ▸ a.2
      ⟨⟨b.1, hbv⟩, Finset.mem_coe.mpr (by
        obtain ⟨a, ha, haeq⟩ := hb
        have heq : (⟨b.1, hbv⟩ : {u : V // u ≠ v}) = a := Subtype.ext haeq.symm
        exact heq ▸ ha)⟩
    left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl
    map_rel_iff' := by
      intro a b
      change (G.addEdge p'.1 q'.1).Adj a.1.1 b.1.1 ↔
        ((G.oneReduce v x y).addEdge p' q').Adj a.1 b.1
      simp only [addEdge_adj, oneReduce_adj, Sym2.eq_iff]
      constructor
      · rintro (h1 | ⟨hne, h2⟩)
        · exact Or.inl (Or.inl h1)
        · refine Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩
          rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Or.inl ⟨Subtype.ext h3, Subtype.ext h4⟩
          · exact Or.inr ⟨Subtype.ext h3, Subtype.ext h4⟩
      · rintro ((h1 | ⟨_, h2⟩) | ⟨hne, h3⟩)
        · exact Or.inl h1
        · exfalso
          rcases h2 with ⟨hax, hby⟩ | ⟨hay, hbx⟩
          · exact hxy ⟨(Subtype.ext hax : a.1 = ⟨x, hx⟩) ▸ Finset.mem_coe.mp a.2,
              (Subtype.ext hby : b.1 = ⟨y, hy⟩) ▸ Finset.mem_coe.mp b.2⟩
          · exact hxy ⟨(Subtype.ext hbx : b.1 = ⟨x, hx⟩) ▸ Finset.mem_coe.mp b.2,
              (Subtype.ext hay : a.1 = ⟨y, hy⟩) ▸ Finset.mem_coe.mp a.2⟩
        · refine Or.inr ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
          rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · exact Or.inl ⟨congrArg Subtype.val h4, congrArg Subtype.val h5⟩
          · exact Or.inr ⟨congrArg Subtype.val h4, congrArg Subtype.val h5⟩ }

variable [Fintype V] [DecidableEq V]

/-- If `(v, x, y)` is circuit-admissible in a $3$-connected planar circuit `G` but
`G.oneReduce v x y` is not $3$-connected, then `G` has a $1$-pendant `(B, p, q, z, v)` with
`x, y ∉ B \ {p, q}`. -/
theorem IsPlanarCircuit.exists_isOnePendant_of_not_threeConn {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {v x y : V} (hadm : G.IsCircuitAdmAt v x y)
    (hnot3 : ¬ (G.oneReduce v x y).IsVertexConnected 3) :
    ∃ B : Finset V, ∃ p q z : V,
      G.IsOnePendant B p q z v ∧ x ∉ B \ {p, q} ∧ y ∉ B \ {p, q} := by
  classical
  obtain ⟨hdeg, hvx, hvy, hxy, hnadj_xy, hG₁⟩ := hadm
  rw [natCard_neighborSet_eq_degree] at hdeg
  have h5 : 5 ≤ Fintype.card V := hG.five_le_card_of_not_adj hxy hnadj_xy
  have hcard' : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hG₁_2 : (G.oneReduce v x y).IsVertexConnected 2 := hG₁.isVertexConnected_two
  obtain ⟨A₀', B₀', p₀', q₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hG₁_2 hnot3
  have hxne : x ≠ v := hvx.ne'
  have hyne : y ≠ v := hvy.ne'
  let x' : {u : V // u ≠ v} := ⟨x, hxne⟩
  let y' : {u : V // u ≠ v} := ⟨y, hyne⟩
  have hxy_adj : (G.oneReduce v x y).Adj x' y' := by
    rw [oneReduce_adj]; exact Or.inr ⟨hxy, rfl⟩
  have hor : (x' ∈ A₀' ∧ y' ∈ A₀') ∨ (x' ∈ B₀' ∧ y' ∈ B₀') := by
    by_contra hneither
    push Not at hneither
    rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ x') with hxA | hxB
    · have hyA : y' ∉ A₀' := hneither.1 hxA
      have hyB : y' ∈ B₀' := by
        rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ y') with h | h
        · exact (hyA h).elim
        · exact h
      have hxB : x' ∉ B₀' := fun hxB' ↦ hneither.2 hxB' hyB
      exact hsep₀.2.2.2.2.2 x' hxA hxB y' hyB hyA hxy_adj
    · have hyB : y' ∉ B₀' := hneither.2 hxB
      have hyA : y' ∈ A₀' := by
        rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ y') with h | h
        · exact h
        · exact (hyB h).elim
      have hxA : x' ∉ A₀' := fun hxA' ↦ hneither.1 hxA' hyA
      exact hsep₀.2.2.2.2.2 y' hyA hyB x' hxB hxA hxy_adj.symm
  obtain ⟨A', B', p', q', hsep, hxA', hyA'⟩ :
      ∃ A' B' : Finset {u : V // u ≠ v}, ∃ p' q' : {u : V // u ≠ v},
        IsTwoSep (G.oneReduce v x y) A' B' p' q' ∧ x' ∈ A' ∧ y' ∈ A' := by
    rcases hor with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
    · exact ⟨A₀', B₀', p₀', q₀', hsep₀, hxA, hyA⟩
    · exact ⟨B₀', A₀', p₀', q₀', hsep₀.symm, hxB, hyB⟩
  have ⟨hnadj_pq', hA4', hB4', _, hBcrit', _, hGB'⟩ := hG₁.cleave_twoSep hsep
  have hxy_notB' : ¬ (x' ∈ B' ∧ y' ∈ B') := by
    rintro ⟨hxB', hyB'⟩
    have hx_pq : x' ∈ ({p', q'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hxA', hxB'⟩
    have hy_pq : y' ∈ ({p', q'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hyA', hyB'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pq hy_pq
    rcases hx_pq with h1 | h1 <;> rcases hy_pq with h2 | h2
    · exact hxy_adj.ne (h1.trans h2.symm)
    · exact hnadj_pq' (h1 ▸ h2 ▸ hxy_adj)
    · exact hnadj_pq' (h1 ▸ h2 ▸ hxy_adj.symm)
    · exact hxy_adj.ne (h1.trans h2.symm)
  let A : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let B : Finset V := B'.map ⟨Subtype.val, Subtype.val_injective⟩
  let p : V := p'.1
  let q : V := q'.1
  have hAcard : A.card = A'.card := Finset.card_map _
  have hBcard : B.card = B'.card := Finset.card_map _
  have hvA : v ∉ A := fun h ↦ by obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h; exact u.2 hu
  have hvB : v ∉ B := fun h ↦ by obtain ⟨u, _, hu⟩ := Finset.mem_map.mp h; exact u.2 hu
  have hAB_union : A ∪ B = ({v} : Finset V)ᶜ := by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_compl, Finset.mem_singleton]
    constructor
    · rintro (⟨a, _, rfl⟩ | ⟨b, _, rfl⟩)
      · exact a.2
      · exact b.2
    · intro huv
      rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ (⟨u, huv⟩ : {a : V // a ≠ v})) with
        hA | hB
      · exact Or.inl ⟨⟨u, huv⟩, hA, rfl⟩
      · exact Or.inr ⟨⟨u, huv⟩, hB, rfl⟩
  have hAB_inter : A ∩ B = {p, q} := by
    ext u
    simp only [A, B, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
      have hab : a = b := Subtype.ext hba.symm
      have hmem : a ∈ ({p', q'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨ha, hab ▸ hb⟩
      rcases Finset.mem_insert.mp hmem with rfl | hq'
      · exact Or.inl rfl
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hq'))
    · rintro (rfl | rfl)
      · have hp := Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p' {q'})
        exact ⟨⟨p', hp.1, rfl⟩, ⟨p', hp.2, rfl⟩⟩
      · have hq := Finset.mem_inter.mp
          (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q'))
        exact ⟨⟨q', hq.1, rfl⟩, ⟨q', hq.2, rfl⟩⟩
  have hpq : p ≠ q := fun h ↦ hsep.2.2.1 (Subtype.ext h)
  have hpB : p ∈ B := (Finset.mem_inter.mp (hAB_inter.symm ▸ Finset.mem_insert_self p {q})).2
  have hqB : q ∈ B := (Finset.mem_inter.mp
    (hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  have hpA : p ∈ A := (Finset.mem_inter.mp (hAB_inter.symm ▸ Finset.mem_insert_self p {q})).1
  have hqA : q ∈ A := (Finset.mem_inter.mp
    (hAB_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1
  have hAB_card : A.card + B.card = Fintype.card V + 1 := by
    have h1 := Finset.card_union_add_card_inter A B
    rw [hAB_union, hAB_inter, Finset.card_compl, Finset.card_singleton, Finset.card_pair hpq] at h1
    omega
  have hnadj_pq : ¬ G.Adj p q := fun hadj ↦ hnadj_pq' (Or.inl hadj)
  have hBcrit : G.IsCritical B := by
    have hBne : B ≠ Finset.univ := fun h ↦ hvB (h.symm ▸ Finset.mem_univ v)
    have hB_iso : (G.oneReduce v x y).induce (B' : Set _) ≃g G.induce (B : Set V) :=
      { toFun := fun a ↦ ⟨a.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩)⟩
        invFun := fun b ↦
          have hb : ∃ a ∈ B', a.1 = b.1 := Finset.mem_map.mp (Finset.mem_coe.mp b.2)
          have hbv : b.1 ≠ v := by obtain ⟨a, _, ha⟩ := hb; exact ha ▸ a.2
          ⟨⟨b.1, hbv⟩, Finset.mem_coe.mpr (by
            obtain ⟨a, ha, haeq⟩ := hb
            have heq : (⟨b.1, hbv⟩ : {u : V // u ≠ v}) = a := Subtype.ext haeq.symm
            exact heq ▸ ha)⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := by
          intro a b
          change G.Adj a.1.1 b.1.1 ↔ (G.addEdge x y).Adj a.1.1 b.1.1
          rw [addEdge_adj, Sym2.eq_iff]
          constructor
          · exact Or.inl
          · rintro (h1 | ⟨_, h2⟩)
            · exact h1
            · exfalso
              rcases h2 with ⟨hax, hby⟩ | ⟨hay, hbx⟩
              · exact hxy_notB' ⟨(Subtype.ext hax : a.1 = x') ▸ Finset.mem_coe.mp a.2,
                  (Subtype.ext hby : b.1 = y') ▸ Finset.mem_coe.mp b.2⟩
              · exact hxy_notB' ⟨(Subtype.ext hbx : b.1 = x') ▸ Finset.mem_coe.mp b.2,
                  (Subtype.ext hay : a.1 = y') ▸ Finset.mem_coe.mp a.2⟩ }
    have hedge : Nat.card (G.induce (B : Set V)).edgeSet = 2 * B.card - 3 := by
      rw [← Nat.card_congr hB_iso.mapEdgeSet, hBcrit'.2.2, hBcard]
    exact ⟨hBne, by omega, hedge⟩
  have hGB : ((G.addEdge p q).induce (B : Set V)).IsPlanarCircuit :=
    (Iso.isPlanarCircuit_iff (induce_addEdge_iso_oneReduce hxne hyne hxy_notB')).mp hGB'
  -- Find the third neighbor `z` of `v`
  have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with h1 | h1
    · rw [h1]; exact (G.mem_neighborFinset v x).mpr hvx
    · rw [h1]; exact (G.mem_neighborFinset v y).mpr hvy
  have hrem_card : (G.neighborFinset v \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_xy,
      G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hz_mem : z ∈ G.neighborFinset v \ {x, y} := hz_eq.symm ▸ Finset.mem_singleton_self z
  have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_sdiff.mp hz_mem).1
  have hzx : z ≠ x := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
  have hzy : z ≠ y := fun h ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [h])
  have hnbrs_v : G.neighborFinset v = {x, y, z} := by
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases hux : u = x
      · exact Or.inl hux
      · by_cases huy : u = y
        · exact Or.inr (Or.inl huy)
        · have hu_sdiff : u ∈ G.neighborFinset v \ {x, y} :=
            Finset.mem_sdiff.mpr ⟨hu, by simp [hux, huy]⟩
          rw [hz_eq, Finset.mem_singleton] at hu_sdiff
          exact Or.inr (Or.inr hu_sdiff)
    · rintro (h1 | h1 | h1)
      · rw [h1]; exact (G.mem_neighborFinset v x).mpr hvx
      · rw [h1]; exact (G.mem_neighborFinset v y).mpr hvy
      · rw [h1]; exact (G.mem_neighborFinset v z).mpr hvz
  have hno_cross_AB : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ G.Adj a b := by
    intro a ha haB b hb hbA hadj
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    have haB' : a' ∉ B' := fun h ↦ haB (Finset.mem_map.mpr ⟨a', h, rfl⟩)
    have hbA' : b' ∉ A' := fun h ↦ hbA (Finset.mem_map.mpr ⟨b', h, rfl⟩)
    exact hsep.2.2.2.2.2 a' ha' haB' b' hb' hbA' (Or.inl hadj)
  have hxA : x ∈ A := Finset.mem_map.mpr ⟨x', hxA', rfl⟩
  have hyA : y ∈ A := Finset.mem_map.mpr ⟨y', hyA', rfl⟩
  have hz_in_Bsdiff : z ∈ B \ {p, q} := by
    by_contra hz_not
    have hzA : z ∈ A := by
      have hzv : z ∈ ({v} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hvz.ne'])
      rcases Finset.mem_union.mp (hAB_union.symm ▸ hzv) with hA | hB
      · exact hA
      · have hzpq : z ∈ ({p, q} : Finset V) := by
          by_contra hnpq; exact hz_not (Finset.mem_sdiff.mpr ⟨hB, hnpq⟩)
        exact (Finset.mem_inter.mp (hAB_inter.symm ▸ hzpq)).1
    have hGsep : IsTwoSep G (insert v A) B p q := by
      refine ⟨?_, ?_, hpq, ?_, by omega, ?_⟩
      · ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases huv : u = v
        · exact Or.inl (Or.inl huv)
        · have hu : u ∈ ({v} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [huv])
          rcases Finset.mem_union.mp (hAB_union.symm ▸ hu) with hA | hB
          · exact Or.inl (Or.inr hA)
          · exact Or.inr hB
      · ext u; rw [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hu | huA, huB⟩
          · exact (hvB (hu ▸ huB)).elim
          · exact hAB_inter ▸ Finset.mem_inter.mpr ⟨huA, huB⟩
        · intro hu
          have h := Finset.mem_inter.mp (hAB_inter.symm ▸ hu)
          exact ⟨Or.inr h.1, h.2⟩
      · rw [Finset.card_insert_of_notMem hvA]; omega
      · intro a ha haB b hb hbA hadj
        rcases Finset.mem_insert.mp ha with ha' | haA
        · rw [ha'] at hadj
          have hb_nbr : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hadj
          rw [hnbrs_v] at hb_nbr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_nbr
          rcases hb_nbr with h1 | h1 | h1
          · rw [h1] at hbA; exact hbA (Finset.mem_insert_of_mem hxA)
          · rw [h1] at hbA; exact hbA (Finset.mem_insert_of_mem hyA)
          · rw [h1] at hbA; exact hbA (Finset.mem_insert_of_mem hzA)
        · exact hno_cross_AB a haA haB b hb (fun h ↦ hbA (Finset.mem_insert_of_mem h)) hadj
    exact hGsep.not_isVertexConnected_three h3
  have hzB : z ∈ B := (Finset.mem_sdiff.mp hz_in_Bsdiff).1
  have hpz : p ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Bsdiff).2 (by simp [h])
  have hqz : q ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Bsdiff).2 (by simp [h])
  have hcross : G.crossEdgeFinset (B \ {p, q}) Bᶜ = {s(z, v)} := by
    ext e
    simp only [mem_crossEdgeFinset, mem_edgeFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨heG, a, ha, b, hb, rfl⟩
      have haB : a ∈ B := (Finset.mem_sdiff.mp ha).1
      have haA : a ∉ A := fun haA' ↦ (Finset.mem_sdiff.mp ha).2
        (hAB_inter ▸ Finset.mem_inter.mpr ⟨haA', haB⟩)
      have hbB : b ∉ B := Finset.mem_compl.mp hb
      by_cases hbv : b = v
      · subst hbv
        have ha_nbr : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr heG.symm
        rw [hnbrs_v] at ha_nbr
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_nbr
        rcases ha_nbr with h1 | h1 | h1
        · exact (haA (h1 ▸ hxA)).elim
        · exact (haA (h1 ▸ hyA)).elim
        · rw [h1]
      · have hbA : b ∈ A := by
          have hbc : b ∈ ({v} : Finset V)ᶜ := Finset.mem_compl.mpr (by simp [hbv])
          rcases Finset.mem_union.mp (hAB_union.symm ▸ hbc) with h | h
          · exact h
          · exact (hbB h).elim
        exact (hno_cross_AB b hbA hbB a haB haA heG.symm).elim
    · rintro rfl
      exact ⟨hvz.symm, z, hz_in_Bsdiff, v, Finset.mem_compl.mpr hvB, rfl⟩
  refine ⟨B, p, q, z,
    ⟨by omega, by omega, hpB, hqB, hzB, hpq, hpz, hqz, hnadj_pq, hvB, hvz.symm,
      hBcrit, hGB, hcross⟩, ?_, ?_⟩
  · intro hx; exact (Finset.mem_sdiff.mp hx).2
      (hAB_inter ▸ Finset.mem_inter.mpr ⟨hxA, (Finset.mem_sdiff.mp hx).1⟩)
  · intro hy; exact (Finset.mem_sdiff.mp hy).2
      (hAB_inter ▸ Finset.mem_inter.mpr ⟨hyA, (Finset.mem_sdiff.mp hy).1⟩)

/-- Every $1$-pendant `(B₀, p₀, q₀, z₀, v)` of a $3$-connected planar circuit contains a
$1$-pendant `(B, p, q, z, v)` with `B ⊆ B₀` whose cleaved side `(G + pq)[B]` is $3$-connected. -/
theorem IsOnePendant.exists_minimal_threeConn {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3)
    {B₀ : Finset V} {p₀ q₀ z₀ v : V} (h₀ : G.IsOnePendant B₀ p₀ q₀ z₀ v) :
    ∃ B : Finset V, ∃ p q z : V,
      B ⊆ B₀ ∧ G.IsOnePendant B p q z v ∧
        ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3 := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ B : Finset V, ∃ p q z : V, B.card = n ∧ B ⊆ B₀ ∧ G.IsOnePendant B p q z v
  have hex : ∃ n, P n := ⟨B₀.card, B₀, p₀, q₀, z₀, rfl, Finset.Subset.refl _, h₀⟩
  let m := Nat.find hex
  obtain ⟨B, p, q, z, hBm, hBsub, hB⟩ := Nat.find_spec hex
  refine ⟨B, p, q, z, hBsub, hB, ?_⟩
  by_contra hnot3
  have ⟨hB4, hBlt, hpB, hqB, hzB, hpq, hpz, hqz, hnadj_pq, hvB, hzv, hBcrit, hGB, hcross⟩ := hB
  have hGB_card : Fintype.card ↥(B : Set V) = B.card :=
    Fintype.card_of_subtype B (fun _ ↦ Finset.mem_coe)
  obtain ⟨C₀', D₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hGB.isVertexConnected_two hnot3
  let p' : ↥(B : Set V) := ⟨p, hpB⟩
  let q' : ↥(B : Set V) := ⟨q, hqB⟩
  have hpq_adj : ((G.addEdge p q).induce (B : Set V)).Adj p' q' := by
    change (G.addEdge p q).Adj p q
    exact (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
  have hor : (p' ∈ C₀' ∧ q' ∈ C₀') ∨ (p' ∈ D₀' ∧ q' ∈ D₀') := by
    by_contra hneither; push Not at hneither
    rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ p') with hpC | hpD
    · have hqC : q' ∉ C₀' := hneither.1 hpC
      have hqD : q' ∈ D₀' := by
        rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q') with h | h
        · exact (hqC h).elim
        · exact h
      have hpD : p' ∉ D₀' := fun h ↦ hneither.2 h hqD
      exact hsep₀.2.2.2.2.2 p' hpC hpD q' hqD hqC hpq_adj
    · have hqD : q' ∉ D₀' := hneither.2 hpD
      have hqC : q' ∈ C₀' := by
        rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q') with h | h
        · exact h
        · exact (hqD h).elim
      have hpC : p' ∉ C₀' := fun h ↦ hneither.1 h hqC
      exact hsep₀.2.2.2.2.2 q' hqC hqD p' hpD hpC hpq_adj.symm
  obtain ⟨C', D', a', b', hsep, hpC', hqC'⟩ :
      ∃ C' D' : Finset ↥(B : Set V), ∃ a' b' : ↥(B : Set V),
        IsTwoSep ((G.addEdge p q).induce (B : Set V)) C' D' a' b' ∧ p' ∈ C' ∧ q' ∈ C' := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C₀', D₀', a₀', b₀', hsep₀, h1, h2⟩
    · exact ⟨D₀', C₀', a₀', b₀', hsep₀.symm, h1, h2⟩
  have ⟨hnadj_ab', hC4', hD4', _, hDcrit', _, hGD'⟩ := hGB.cleave_twoSep hsep
  have hpq_notD' : ¬ (p' ∈ D' ∧ q' ∈ D') := by
    rintro ⟨hpD', hqD'⟩
    have hp_ab : p' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hpC', hpD'⟩
    have hq_ab : q' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hqC', hqD'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_ab hq_ab
    rcases hp_ab with h1 | h1 <;> rcases hq_ab with h2 | h2
    · exact hpq_adj.ne (h1.trans h2.symm)
    · exact hnadj_ab' (h1 ▸ h2 ▸ hpq_adj)
    · exact hnadj_ab' (h1 ▸ h2 ▸ hpq_adj.symm)
    · exact hpq_adj.ne (h1.trans h2.symm)
  let C : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
  let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩
  let a : V := a'.1
  let b : V := b'.1
  have hCcard : C.card = C'.card := Finset.card_map _
  have hDcard : D.card = D'.card := Finset.card_map _
  have hCD_union : C ∪ D = B := by
    ext u
    simp only [C, D, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact Finset.mem_coe.mp x.2
    · intro huB
      rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ (⟨u, huB⟩ : ↥(B : Set V))) with
        hC | hD
      · exact Or.inl ⟨⟨u, huB⟩, hC, rfl⟩
      · exact Or.inr ⟨⟨u, huB⟩, hD, rfl⟩
  have hCD_inter : C ∩ D = {a, b} := by
    ext u
    simp only [C, D, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
      have hxy : x = y := Subtype.ext hyx.symm
      have hmem : x ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hx, hxy ▸ hy⟩
      rcases Finset.mem_insert.mp hmem with rfl | hb'
      · exact Or.inl rfl
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb'))
    · rintro (rfl | rfl)
      · have ha := Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self a' {b'})
        exact ⟨⟨a', ha.1, rfl⟩, ⟨a', ha.2, rfl⟩⟩
      · have hb := Finset.mem_inter.mp
          (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
        exact ⟨⟨b', hb.1, rfl⟩, ⟨b', hb.2, rfl⟩⟩
  have hab : a ≠ b := fun h ↦ hsep.2.2.1 (Subtype.ext h)
  have hDsubB : D ⊆ B := fun u hu ↦ hCD_union ▸ Finset.mem_union_right C hu
  have hCD_card : C.card + D.card = B.card + 2 := by
    have h1 := Finset.card_union_add_card_inter C D
    rw [hCD_union, hCD_inter, Finset.card_pair hab] at h1
    omega
  have hDlt : D.card < m := by omega
  have haD : a ∈ D := (Finset.mem_inter.mp (hCD_inter.symm ▸ Finset.mem_insert_self a {b})).2
  have hbD : b ∈ D := (Finset.mem_inter.mp
    (hCD_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hnadj_ab : ¬ G.Adj a b := fun hadj ↦ hnadj_ab' (Or.inl hadj)
  have hvD : v ∉ D := fun h ↦ hvB (hDsubB h)
  have hDsdiff_sub : D \ {a, b} ⊆ B \ {p, q} := by
    intro u hu
    obtain ⟨huD, huab⟩ := Finset.mem_sdiff.mp hu
    refine Finset.mem_sdiff.mpr ⟨hDsubB huD, fun hupq ↦ ?_⟩
    have huC : u ∈ C := by
      rcases Finset.mem_insert.mp hupq with rfl | huq
      · exact Finset.mem_map.mpr ⟨p', hpC', rfl⟩
      · rw [Finset.mem_singleton.mp huq]; exact Finset.mem_map.mpr ⟨q', hqC', rfl⟩
    exact huab (hCD_inter ▸ Finset.mem_inter.mpr ⟨huC, huD⟩)
  have hno_cross_CD : ∀ u ∈ C, u ∉ D → ∀ w ∈ D, w ∉ C → ¬ G.Adj u w := by
    intro u hu huD w hw hwC hadj
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨w', hw', rfl⟩ := Finset.mem_map.mp hw
    exact hsep.2.2.2.2.2 u' hu' (fun h ↦ huD (Finset.mem_map.mpr ⟨u', h, rfl⟩))
      w' hw' (fun h ↦ hwC (Finset.mem_map.mpr ⟨w', h, rfl⟩)) (Or.inl hadj)
  have hz_in_Dsdiff : z ∈ D \ {a, b} := by
    by_contra hz_not
    have hGsep : IsTwoSep G (Dᶜ ∪ {a, b}) D a b := by
      refine ⟨?_, ?_, hab, ?_, by omega, ?_⟩
      · ext u; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
      · ext u; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]
        constructor
        · rintro ⟨hu | hu, huD⟩
          · exact (hu huD).elim
          · exact hu
        · intro hu; refine ⟨Or.inr hu, ?_⟩
          rcases Finset.mem_insert.mp hu with rfl | h
          · exact haD
          · rw [Finset.mem_singleton.mp h]; exact hbD
      · have hsub : ({a, b, v} : Finset V) ⊆ Dᶜ ∪ {a, b} := by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_insert_self a {b})
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
          · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hvD)
        have hav : a ≠ v := fun h ↦ hvD (h ▸ haD)
        have hbv : b ≠ v := fun h ↦ hvD (h ▸ hbD)
        have h3v : ({a, b, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hbv]; simp [hab, hav]
        exact h3v ▸ Finset.card_le_card hsub
      · intro u hu huD w hw hwDc hadj
        have hw_ab : w ∉ ({a, b} : Finset V) := fun h ↦ hwDc (Finset.mem_union_right _ h)
        have hw_sdiff : w ∈ D \ {a, b} := Finset.mem_sdiff.mpr ⟨hw, hw_ab⟩
        by_cases huB : u ∈ B
        · have huC : u ∈ C := by
            rcases Finset.mem_union.mp (hCD_union.symm ▸ huB) with hC | hD
            · exact hC
            · exact (huD hD).elim
          have hwC : w ∉ C := fun h ↦ hw_ab (hCD_inter ▸ Finset.mem_inter.mpr ⟨h, hw⟩)
          exact hno_cross_CD u huC huD w hw hwC hadj
        · have hzw := hB.eq_zv_of_adj (hDsdiff_sub hw_sdiff) (Finset.mem_compl.mpr huB) hadj.symm
          exact hz_not (hzw.1 ▸ hw_sdiff)
    exact hGsep.not_isVertexConnected_three h3
  have hzD : z ∈ D := (Finset.mem_sdiff.mp hz_in_Dsdiff).1
  have haz : a ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Dsdiff).2 (by simp [h])
  have hbz : b ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Dsdiff).2 (by simp [h])
  have hcrossD : G.crossEdgeFinset (D \ {a, b}) Dᶜ = {s(z, v)} := by
    ext e
    simp only [mem_crossEdgeFinset, mem_edgeFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨heG, u, hu, w, hw, rfl⟩
      have huD : u ∈ D := (Finset.mem_sdiff.mp hu).1
      have hwD : w ∉ D := Finset.mem_compl.mp hw
      by_cases hwB : w ∈ B
      · have hwC : w ∈ C := by
          rcases Finset.mem_union.mp (hCD_union.symm ▸ hwB) with hC | hD
          · exact hC
          · exact (hwD hD).elim
        have huC : u ∉ C := fun h ↦ (Finset.mem_sdiff.mp hu).2
          (hCD_inter ▸ Finset.mem_inter.mpr ⟨h, huD⟩)
        exact (hno_cross_CD w hwC hwD u huD huC heG.symm).elim
      · obtain ⟨rfl, rfl⟩ :=
          hB.eq_zv_of_adj (hDsdiff_sub hu) (Finset.mem_compl.mpr hwB) heG
        rfl
    · rintro rfl
      exact ⟨hzv, z, hz_in_Dsdiff, v, Finset.mem_compl.mpr hvD, rfl⟩
  have hD_iso : ((G.addEdge p q).induce (B : Set V)).induce (D' : Set _) ≃g G.induce (D : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ D', x.1 = y.1 := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have hyB : y.1 ∈ (B : Set V) := by obtain ⟨x, _, hx⟩ := hy; exact hx ▸ x.2
        ⟨⟨y.1, hyB⟩, Finset.mem_coe.mpr (by
          obtain ⟨x, hx, hxeq⟩ := hy
          have heq : (⟨y.1, hyB⟩ : ↥(B : Set V)) = x := Subtype.ext hxeq.symm
          exact heq ▸ hx)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro x y
        change G.Adj x.1.1 y.1.1 ↔ (G.addEdge p q).Adj x.1.1 y.1.1
        rw [addEdge_adj, Sym2.eq_iff]
        constructor
        · exact Or.inl
        · rintro (h1 | ⟨_, h2⟩)
          · exact h1
          · exfalso
            rcases h2 with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
            · exact hpq_notD' ⟨(Subtype.ext hxp : x.1 = p') ▸ Finset.mem_coe.mp x.2,
                (Subtype.ext hyq : y.1 = q') ▸ Finset.mem_coe.mp y.2⟩
            · exact hpq_notD' ⟨(Subtype.ext hyp : y.1 = p') ▸ Finset.mem_coe.mp y.2,
                (Subtype.ext hxq : x.1 = q') ▸ Finset.mem_coe.mp x.2⟩ }
  have hDcrit : G.IsCritical D := by
    have hDne : D ≠ Finset.univ := fun h ↦ hvD (h.symm ▸ Finset.mem_univ v)
    have hedge : Nat.card (G.induce (D : Set V)).edgeSet = 2 * D.card - 3 := by
      rw [← Nat.card_congr hD_iso.mapEdgeSet, hDcrit'.2.2, hDcard]
    exact ⟨hDne, by omega, hedge⟩
  have hGD_iso :
      (((G.addEdge p q).induce (B : Set V)).addEdge a' b').induce (D' : Set _) ≃g
        (G.addEdge a b).induce (D : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ D', x.1 = y.1 := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        have hyB : y.1 ∈ (B : Set V) := by obtain ⟨x, _, hx⟩ := hy; exact hx ▸ x.2
        ⟨⟨y.1, hyB⟩, Finset.mem_coe.mpr (by
          obtain ⟨x, hx, hxeq⟩ := hy
          have heq : (⟨y.1, hyB⟩ : ↥(B : Set V)) = x := Subtype.ext hxeq.symm
          exact heq ▸ hx)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro x y
        change (G.addEdge a b).Adj x.1.1 y.1.1 ↔
          (((G.addEdge p q).induce (B : Set V)).addEdge a' b').Adj x.1 y.1
        simp only [addEdge_adj, SimpleGraph.induce_adj, Sym2.eq_iff]
        constructor
        · rintro (h1 | ⟨hne, h2⟩)
          · exact Or.inl (Or.inl h1)
          · refine Or.inr ⟨fun h ↦ hne (congrArg Subtype.val h), ?_⟩
            rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨Subtype.ext h3, Subtype.ext h4⟩
            · exact Or.inr ⟨Subtype.ext h3, Subtype.ext h4⟩
        · rintro ((h1 | ⟨_, h2⟩) | ⟨hne, h3⟩)
          · exact Or.inl h1
          · exfalso
            rcases h2 with ⟨hxp, hyq⟩ | ⟨hxq, hyp⟩
            · exact hpq_notD' ⟨(Subtype.ext hxp : x.1 = p') ▸ Finset.mem_coe.mp x.2,
                (Subtype.ext hyq : y.1 = q') ▸ Finset.mem_coe.mp y.2⟩
            · exact hpq_notD' ⟨(Subtype.ext hyp : y.1 = p') ▸ Finset.mem_coe.mp y.2,
                (Subtype.ext hxq : x.1 = q') ▸ Finset.mem_coe.mp x.2⟩
          · refine Or.inr ⟨fun h ↦ hne (Subtype.ext h), ?_⟩
            rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
            · exact Or.inl ⟨congrArg Subtype.val h4, congrArg Subtype.val h5⟩
            · exact Or.inr ⟨congrArg Subtype.val h4, congrArg Subtype.val h5⟩ }
  have hGD : ((G.addEdge a b).induce (D : Set V)).IsPlanarCircuit :=
    (Iso.isPlanarCircuit_iff hGD_iso).mp hGD'
  have hD_pend : G.IsOnePendant D a b z v :=
    ⟨by omega, by omega, haD, hbD, hzD, hab, haz, hbz, hnadj_ab, hvD, hzv, hDcrit, hGD, hcrossD⟩
  exact Nat.find_min hex hDlt ⟨D, a, b, z, rfl, hDsubB.trans hBsub, hD_pend⟩

end PendantCreation

/-! ### 4. Triangle-Shrinking Preserves Planar Circuit and $3$-Connectivity -/

section ShrinkProperties

variable [Fintype V] [DecidableEq V]

/-- Sharp edge upper bound for subsets `T ⊆ Bᶜ ∪ {p, q}` containing `{p, q}` in a $1$-pendant:
always `i_G(T) ≤ 2|T| - 4`, equality at `T = Bᶜ ∪ {p, q}`, and `i_G(T) ≤ 2|T| - 5` whenever
`T ⊊ Bᶜ ∪ {p, q}` and `v ∈ T`. -/
theorem IsOnePendant.card_edgeFinsetOn_compl_union_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v)
    {T : Finset V} (hTsub : T ⊆ Bᶜ ∪ {p, q}) (hpT : p ∈ T) (hqT : q ∈ T) :
    (G.edgeFinsetOn T).card ≤ 2 * T.card - 4 ∧
      (T = Bᶜ ∪ {p, q} → (G.edgeFinsetOn T).card = 2 * T.card - 4) ∧
      (T ≠ Bᶜ ∪ {p, q} → v ∈ T → (G.edgeFinsetOn T).card ≤ 2 * T.card - 5) := by
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  have hB' := (isCritical_iff_edgeFinsetOn G B).mp h.2.2.2.2.2.2.2.2.2.2.2.1
  have hTB_inter : T ∩ B = {p, q} := by
    ext u; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huT, huB⟩
      rcases Finset.mem_union.mp (hTsub huT) with huc | hupq
      · exact ((Finset.mem_compl.mp huc) huB).elim
      · simpa using hupq
    · rintro (rfl | rfl)
      · exact ⟨hpT, h.2.2.1⟩
      · exact ⟨hqT, h.2.2.2.1⟩
  have hsub := G.card_edgeFinsetOn_union_add_inter T B
  have hpq0 : (G.edgeFinsetOn {p, q}).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := edgeFinsetOn_mk_mem.mp he
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab.ne rfl
      · exact h.2.2.2.2.2.2.2.2.1 hab
      · exact h.2.2.2.2.2.2.2.2.1 hab.symm
      · exact hab.ne rfl
  rw [hTB_inter, hpq0, add_zero, hB'.2.2] at hsub
  have hcard := Finset.card_union_add_card_inter T B
  rw [hTB_inter, Finset.card_pair h.2.2.2.2.2.1] at hcard
  have hBsdiff : B \ T = B \ {p, q} := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huB, huT⟩
      refine ⟨huB, ?_⟩
      rintro (rfl | rfl)
      · exact huT hpT
      · exact huT hqT
    · rintro ⟨huB, hupq⟩
      refine ⟨huB, fun huT ↦ hupq ?_⟩
      have : u ∈ T ∩ B := Finset.mem_inter.mpr ⟨huT, huB⟩
      rw [hTB_inter] at this; simpa using this
  have hTsdiff : T \ B ⊆ Bᶜ := fun u hu ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2
  have hcross_sub : G.crossEdgeFinset (T \ B) (B \ T) ⊆ {s(z, v)} := by
    rw [hBsdiff, G.crossEdgeFinset_comm, ← h.2.2.2.2.2.2.2.2.2.2.2.2.2]
    intro e he
    simp only [mem_crossEdgeFinset, mem_edgeFinset] at he ⊢
    obtain ⟨heG, a, ha, b, hb, rfl⟩ := he
    exact ⟨heG, a, ha, b, hTsdiff hb, rfl⟩
  have hcross_le : (G.crossEdgeFinset (T \ B) (B \ T)).card ≤ 1 := by
    exact (Finset.card_le_card hcross_sub).trans (by simp)
  have hT2 : 2 ≤ T.card := by
    have hsub2 : ({p, q} : Finset V) ⊆ T := fun u hu ↦ by
      rcases Finset.mem_insert.mp hu with rfl | huq
      · exact hpT
      · rw [Finset.mem_singleton.mp huq]; exact hqT
    exact (Finset.card_pair h.2.2.2.2.2.1 ▸ Finset.card_le_card hsub2)
  have hcross_eq1 : v ∈ T → (G.crossEdgeFinset (T \ B) (B \ T)).card = 1 := by
    intro hvT
    have hmem : s(z, v) ∈ G.crossEdgeFinset (T \ B) (B \ T) := by
      simp only [mem_crossEdgeFinset, mem_edgeFinset, mem_edgeSet]
      refine ⟨h.2.2.2.2.2.2.2.2.2.2.1, v, Finset.mem_sdiff.mpr ⟨hvT, h.2.2.2.2.2.2.2.2.2.1⟩,
        z, ?_, Sym2.eq_swap⟩
      rw [hBsdiff]; exact Finset.mem_sdiff.mpr ⟨h.2.2.2.2.1, by
        simp [h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm]⟩
    have hpos : 1 ≤ (G.crossEdgeFinset (T \ B) (B \ T)).card :=
      Finset.card_pos.mpr ⟨s(z, v), hmem⟩
    omega
  have hunion_eq : T = Bᶜ ∪ {p, q} ↔ T ∪ B = Finset.univ := by
    constructor
    · intro hEq; rw [hEq]
      ext u; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
    · intro hU
      ext u; constructor
      · exact fun hu ↦ hTsub hu
      · intro hu
        rcases Finset.mem_union.mp hu with huc | hupq
        · rcases Finset.mem_union.mp (hU.symm ▸ Finset.mem_univ u) with hT | hB
          · exact hT
          · exact ((Finset.mem_compl.mp huc) hB).elim
        · rcases Finset.mem_insert.mp hupq with rfl | huq
          · exact hpT
          · rw [Finset.mem_singleton.mp huq]; exact hqT
  have h4 := h.1
  refine ⟨?_, ?_, ?_⟩
  · by_cases hTeq : T = Bᶜ ∪ {p, q}
    · have hU := hunion_eq.mp hTeq
      have hvT : v ∈ T :=
        hTeq ▸ Finset.mem_union_left _ (Finset.mem_compl.mpr h.2.2.2.2.2.2.2.2.2.1)
      have hc1 := hcross_eq1 hvT
      rw [hU, G.edgeFinsetOn_univ, hG'.2.1] at hsub
      have hcardU : (T ∪ B).card = Fintype.card V := by rw [hU, Finset.card_univ]
      omega
    · have hUne : T ∪ B ≠ Finset.univ := fun hU ↦ hTeq (hunion_eq.mpr hU)
      have hle := hG'.2.2 (T ∪ B) hUne (by omega)
      omega
  · intro hTeq
    have hU := hunion_eq.mp hTeq
    have hvT : v ∈ T :=
      hTeq ▸ Finset.mem_union_left _ (Finset.mem_compl.mpr h.2.2.2.2.2.2.2.2.2.1)
    have hc1 := hcross_eq1 hvT
    rw [hU, G.edgeFinsetOn_univ, hG'.2.1] at hsub
    have hcardU : (T ∪ B).card = Fintype.card V := by rw [hU, Finset.card_univ]
    omega
  · intro hTne hvT
    have hUne : T ∪ B ≠ Finset.univ := fun hU ↦ hTne (hunion_eq.mpr hU)
    have hle := hG'.2.2 (T ∪ B) hUne (by omega)
    have hc1 := hcross_eq1 hvT
    omega

/-- The triangle-shrunken graph of a $1$-pendant is a planar circuit. -/
theorem IsOnePendant.shrinkGraph_isPlanarCircuit {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v) :
    (shrinkGraph G B p q z).IsPlanarCircuit := by
  classical
  have hG' := (isPlanarCircuit_iff_edgeFinsetOn G).mp hG
  let S := shrinkSet B p q z
  let R : Finset V := Bᶜ ∪ {p, q}
  let H : SimpleGraph V := ((G.addEdge p q).addEdge p z).addEdge q z
  have hpB : p ∈ B := h.2.2.1
  have hqB : q ∈ B := h.2.2.2.1
  have hzB : z ∈ B := h.2.2.2.2.1
  have hpq : p ≠ q := h.2.2.2.2.2.1
  have hpz : p ≠ z := h.2.2.2.2.2.2.1
  have hqz : q ≠ z := h.2.2.2.2.2.2.2.1
  have hnadj_pq : ¬ G.Adj p q := h.2.2.2.2.2.2.2.2.1
  have hvB : v ∉ B := h.2.2.2.2.2.2.2.2.2.1
  have hzv : G.Adj z v := h.2.2.2.2.2.2.2.2.2.2.1
  have hzR : z ∉ R := by
    simp only [R, Finset.mem_union, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
      not_or]
    exact ⟨not_not.mpr hzB, hpz.symm, hqz.symm⟩
  have hSR : S = insert z R := by
    ext u; simp only [S, shrinkSet, R, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hH_on_R : ∀ T ⊆ R, (H.edgeFinsetOn T).card = ((G.addEdge p q).edgeFinsetOn T).card := by
    intro T hTR
    have hzT : z ∉ T := fun hz ↦ hzR (hTR hz)
    have h1 : ¬ (q ∈ T ∧ z ∈ T) := fun h' ↦ hzT h'.2
    have h2 : ¬ (p ∈ T ∧ z ∈ T) := fun h' ↦ hzT h'.2
    rw [edgeFinsetOn_addEdge_of_not_mem _ h1, edgeFinsetOn_addEdge_of_not_mem _ h2]
  have hH_nbrs_z : H.neighborFinset z ∩ R = {p, q, v} := by
    ext u
    simp only [Finset.mem_inter, H.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hadj, huR⟩
      by_cases hup : u = p
      · exact Or.inl hup
      · by_cases huq : u = q
        · exact Or.inr (Or.inl huq)
        · have huc : u ∈ Bᶜ := by
            rcases Finset.mem_union.mp huR with h1 | h2
            · exact h1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with rfl | rfl
              · exact (hup rfl).elim
              · exact (huq rfl).elim
          have hGzu : G.Adj z u := by
            simp only [H, addEdge_adj, Sym2.eq_iff] at hadj
            rcases hadj with ((h1 | ⟨_, h2⟩) | ⟨_, h3⟩) | ⟨_, h4⟩
            · exact h1
            · exfalso; rcases h2 with ⟨h5, _⟩ | ⟨h5, _⟩
              · exact hpz h5.symm
              · exact hqz h5.symm
            · exfalso; rcases h3 with ⟨h5, _⟩ | ⟨_, h6⟩
              · exact hpz h5.symm
              · exact hup h6
            · exfalso; rcases h4 with ⟨h5, _⟩ | ⟨_, h6⟩
              · exact hqz h5.symm
              · exact huq h6
          have hz_sdiff : z ∈ B \ {p, q} :=
            Finset.mem_sdiff.mpr ⟨hzB, by simp [hpz.symm, hqz.symm]⟩
          exact Or.inr (Or.inr (h.eq_zv_of_adj hz_sdiff huc hGzu).2)
    · rintro (h1 | h1 | h1)
      · rw [h1]
        exact ⟨by simp [H, addEdge_adj, hpz.symm, Sym2.eq_swap],
          Finset.mem_union_right _ (Finset.mem_insert_self p {q})⟩
      · rw [h1]
        exact ⟨by simp [H, addEdge_adj, hqz.symm, Sym2.eq_swap],
          Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))⟩
      · rw [h1]
        exact ⟨by simp [H, addEdge_adj, hzv],
          Finset.mem_union_left _ (Finset.mem_compl.mpr hvB)⟩
  have hH_on_subR : ∀ T ⊆ R, 2 ≤ T.card → (H.edgeFinsetOn T).card ≤ 2 * T.card - 3 := by
    intro T hTR hT2
    rw [hH_on_R T hTR]
    by_cases hpqT : p ∈ T ∧ q ∈ T
    · rw [card_edgeFinsetOn_addEdge_of_mem G hpq hnadj_pq hpqT.1 hpqT.2]
      have hbd := (h.card_edgeFinsetOn_compl_union_pair hG hTR hpqT.1 hpqT.2).1
      omega
    · rw [edgeFinsetOn_addEdge_of_not_mem G hpqT]
      have hTne : T ≠ Finset.univ := fun hU ↦ hzR (hTR (hU.symm ▸ Finset.mem_univ z))
      exact hG'.2.2 T hTne hT2
  have hcardS : Fintype.card ↥(S : Set V) = S.card :=
    Fintype.card_of_subtype S (fun _ ↦ Finset.mem_coe)
  have hS5 : 5 ≤ S.card := by
    have h5' : 5 ≤ Fintype.card ↥(S : Set V) := (h.shrinkGraph_card).2.1
    omega
  have hR_card : R.card + 1 = S.card := by
    rw [hSR, Finset.card_insert_of_notMem hzR]
  have hR_edges : (H.edgeFinsetOn R).card = 2 * R.card - 3 := by
    rw [hH_on_R R (Finset.Subset.refl _),
      card_edgeFinsetOn_addEdge_of_mem G hpq hnadj_pq
        (Finset.mem_union_right _ (Finset.mem_insert_self p {q}))
        (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))]
    have heq := (h.card_edgeFinsetOn_compl_union_pair hG (Finset.Subset.refl _)
      (Finset.mem_union_right _ (Finset.mem_insert_self p {q}))
      (Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self q)))).2.1 rfl
    change (G.edgeFinsetOn R).card + 1 = 2 * R.card - 3
    change (G.edgeFinsetOn R).card = 2 * R.card - 4 at heq
    omega
  have hS_edges : (H.edgeFinsetOn S).card = 2 * S.card - 2 := by
    have hdisj : Disjoint ({z} : Finset V) R := Finset.disjoint_singleton_left.mpr hzR
    have hcnt := H.card_edgeFinsetOn_union_of_disjoint hdisj
    rw [Finset.singleton_union, ← hSR, card_edgeFinsetOn_singleton, zero_add, hR_edges,
      H.card_crossEdgeFinset_singleton hzR, hH_nbrs_z] at hcnt
    have hpv : p ≠ v := fun h ↦ hvB (h ▸ hpB)
    have hqv : q ≠ v := fun h ↦ hvB (h ▸ hqB)
    have h3 : ({p, q, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hqv]; simp [hpq, hpv]
    rw [h3] at hcnt
    omega
  refine ⟨by change 4 ≤ Fintype.card ↥(S : Set V); omega, ?_, ?_⟩
  · change Nat.card (H.induce (S : Set V)).edgeSet = 2 * Fintype.card ↥(S : Set V) - 2
    rw [← card_edgeFinsetOn_eq_natCard_induce, hcardS, hS_edges]
  · intro T' hTne hT2
    let T : Finset V := T'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hTcard : T.card = T'.card := Finset.card_map _
    have hTS : T ⊆ S := fun u hu ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu; exact Finset.mem_coe.mp a.2
    have hTneS : T ≠ S := fun hEq ↦ hTne <| by
      ext a; simp only [Finset.mem_univ, iff_true]
      have ha : a.1 ∈ T := hEq ▸ Finset.mem_coe.mp a.2
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp ha
      exact Subtype.ext hba ▸ hb
    change Nat.card ((H.induce (S : Set V)).induce (T' : Set _)).edgeSet ≤ 2 * T'.card - 3
    rw [natCard_edgeSet_induce_induce, ← card_edgeFinsetOn_eq_natCard_induce, ← hTcard]
    change (H.edgeFinsetOn T).card ≤ 2 * T.card - 3
    by_cases hzT : z ∈ T
    · let T₀ := T.erase z
      have hzT₀ : z ∉ T₀ := Finset.notMem_erase z T
      have hT₀R : T₀ ⊆ R := fun u hu ↦ by
        have h1 : u ∈ insert z R := hSR ▸ hTS (Finset.mem_of_mem_erase hu)
        rcases Finset.mem_insert.mp h1 with rfl | h2
        · exact ((Finset.mem_erase.mp hu).1 rfl).elim
        · exact h2
      have hT₀neR : T₀ ≠ R := fun hEq ↦ hTneS <| by
        rw [hSR, ← hEq, Finset.insert_erase hzT]
      have hT_eq : insert z T₀ = T := Finset.insert_erase hzT
      have hT₀_card : T₀.card + 1 = T.card := by
        rw [← hT_eq, Finset.card_insert_of_notMem hzT₀]
      have hdisj : Disjoint ({z} : Finset V) T₀ := Finset.disjoint_singleton_left.mpr hzT₀
      have hcnt := H.card_edgeFinsetOn_union_of_disjoint hdisj
      rw [Finset.singleton_union, hT_eq, card_edgeFinsetOn_singleton, zero_add,
        H.card_crossEdgeFinset_singleton hzT₀] at hcnt
      have hsub_nbrs : H.neighborFinset z ∩ T₀ ⊆ {p, q, v} := by
        rw [← hH_nbrs_z]; exact Finset.inter_subset_inter_left hT₀R
      have hd_le3 : (H.neighborFinset z ∩ T₀).card ≤ 3 := by
        have hpv : p ≠ v := fun h ↦ hvB (h ▸ hpB)
        have hqv : q ≠ v := fun h ↦ hvB (h ▸ hqB)
        have h3 : ({p, q, v} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hqv]; simp [hpq, hpv]
        exact h3 ▸ Finset.card_le_card hsub_nbrs
      by_cases hT₀1 : T₀.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hT₀1
        have h0 : (H.edgeFinsetOn T₀).card = 0 := hu ▸ card_edgeFinsetOn_singleton H u
        have hd1 : (H.neighborFinset z ∩ T₀).card ≤ 1 := by
          exact (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
        omega
      · have hT₀2 : 2 ≤ T₀.card := by omega
        by_cases hd3 : (H.neighborFinset z ∩ T₀).card = 3
        · have hT₀3 : 3 ≤ T₀.card := hd3 ▸ Finset.card_le_card Finset.inter_subset_right
          have heq_nbrs : H.neighborFinset z ∩ T₀ = {p, q, v} := by
            have hpv : p ≠ v := fun h ↦ hvB (h ▸ hpB)
            have hqv : q ≠ v := fun h ↦ hvB (h ▸ hqB)
            have h3 : ({p, q, v} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hqv]; simp [hpq, hpv]
            exact Finset.eq_of_subset_of_card_le hsub_nbrs (by omega)
          have hpT₀ : p ∈ T₀ := (Finset.mem_inter.mp (by rw [heq_nbrs]; simp)).2
          have hqT₀ : q ∈ T₀ := (Finset.mem_inter.mp (by rw [heq_nbrs]; simp)).2
          have hvT₀ : v ∈ T₀ := (Finset.mem_inter.mp (by rw [heq_nbrs]; simp)).2
          have hsharp := (h.card_edgeFinsetOn_compl_union_pair hG hT₀R hpT₀ hqT₀).2.2 hT₀neR hvT₀
          rw [hH_on_R T₀ hT₀R, card_edgeFinsetOn_addEdge_of_mem G hpq hnadj_pq hpT₀ hqT₀] at hcnt
          omega
        · have hle := hH_on_subR T₀ hT₀R hT₀2
          omega
    · have hTR : T ⊆ R := fun u hu ↦ by
        rcases Finset.mem_insert.mp (hSR ▸ hTS hu) with rfl | h2
        · exact (hzT hu).elim
        · exact h2
      exact hH_on_subR T hTR (by omega)

/-- The triangle-shrunken graph of a $1$-pendant in a $3$-connected planar circuit is
$3$-connected. -/
theorem IsOnePendant.shrinkGraph_isVertexConnected_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsPlanarCircuit) (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v : V} (h : G.IsOnePendant B p q z v) :
    (shrinkGraph G B p q z).IsVertexConnected 3 := by
  classical
  have hGt := h.shrinkGraph_isPlanarCircuit hG
  have h5 := (h.shrinkGraph_card).2.1
  by_contra hnot3
  obtain ⟨A₀', B₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hGt.isVertexConnected_two hnot3
  have hpS : p ∈ shrinkSet B p q z := Finset.mem_union_right _ (by simp)
  have hqS : q ∈ shrinkSet B p q z := Finset.mem_union_right _ (by simp)
  have hzS : z ∈ shrinkSet B p q z := Finset.mem_union_right _ (by simp)
  let p' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨p, hpS⟩
  let q' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨q, hqS⟩
  let z' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨z, hzS⟩
  have hpq' : (shrinkGraph G B p q z).Adj p' q' :=
    shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [q'])
      (fun heq ↦ h.2.2.2.2.2.1 (congrArg Subtype.val heq))
  have hpz' : (shrinkGraph G B p q z).Adj p' z' :=
    shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [z'])
      (fun heq ↦ h.2.2.2.2.2.2.1 (congrArg Subtype.val heq))
  have hqz' : (shrinkGraph G B p q z).Adj q' z' :=
    shrinkGraph_adj_of_mem_triple (by simp [q']) (by simp [z'])
      (fun heq ↦ h.2.2.2.2.2.2.2.1 (congrArg Subtype.val heq))
  -- A triangle lies wholly on one side of any 2-separation
  have htri : (p' ∈ A₀' ∧ q' ∈ A₀' ∧ z' ∈ A₀') ∨ (p' ∈ B₀' ∧ q' ∈ B₀' ∧ z' ∈ B₀') := by
    have hno := hsep₀.2.2.2.2.2
    have hm : ∀ u : ↥((shrinkSet B p q z : Finset V) : Set V), u ∈ A₀' ∨ u ∈ B₀' := fun u ↦
      Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ u)
    by_cases hpA : p' ∈ A₀' <;> by_cases hqA : q' ∈ A₀' <;> by_cases hzA : z' ∈ A₀'
    · exact Or.inl ⟨hpA, hqA, hzA⟩
    · have hzB : z' ∈ B₀' := (hm z').resolve_left hzA
      have hpB : p' ∈ B₀' := by by_contra hnpB; exact hno p' hpA hnpB z' hzB hzA hpz'
      have hqB : q' ∈ B₀' := by by_contra hnqB; exact hno q' hqA hnqB z' hzB hzA hqz'
      exact Or.inr ⟨hpB, hqB, hzB⟩
    · have hqB : q' ∈ B₀' := (hm q').resolve_left hqA
      have hpB : p' ∈ B₀' := by by_contra hnpB; exact hno p' hpA hnpB q' hqB hqA hpq'
      have hzB : z' ∈ B₀' := by by_contra hnzB; exact hno z' hzA hnzB q' hqB hqA hqz'.symm
      exact Or.inr ⟨hpB, hqB, hzB⟩
    · have hqB : q' ∈ B₀' := (hm q').resolve_left hqA
      have hzB : z' ∈ B₀' := (hm z').resolve_left hzA
      have hpB : p' ∈ B₀' := by by_contra hnpB; exact hno p' hpA hnpB q' hqB hqA hpq'
      exact Or.inr ⟨hpB, hqB, hzB⟩
    · have hpB : p' ∈ B₀' := (hm p').resolve_left hpA
      have hqB : q' ∈ B₀' := by by_contra hnqB; exact hno q' hqA hnqB p' hpB hpA hpq'.symm
      have hzB : z' ∈ B₀' := by by_contra hnzB; exact hno z' hzA hnzB p' hpB hpA hpz'.symm
      exact Or.inr ⟨hpB, hqB, hzB⟩
    · have hpB : p' ∈ B₀' := (hm p').resolve_left hpA
      have hzB : z' ∈ B₀' := (hm z').resolve_left hzA
      have hqB : q' ∈ B₀' := by by_contra hnqB; exact hno q' hqA hnqB p' hpB hpA hpq'.symm
      exact Or.inr ⟨hpB, hqB, hzB⟩
    · have hpB : p' ∈ B₀' := (hm p').resolve_left hpA
      have hqB : q' ∈ B₀' := (hm q').resolve_left hqA
      have hzB : z' ∈ B₀' := by by_contra hnzB; exact hno z' hzA hnzB p' hpB hpA hpz'.symm
      exact Or.inr ⟨hpB, hqB, hzB⟩
    · exact Or.inr ⟨(hm p').resolve_left hpA, (hm q').resolve_left hqA, (hm z').resolve_left hzA⟩
  obtain ⟨A', B', a', b', hsep, hpB', hqB', hzB'⟩ :
      ∃ A' B' : Finset ↥((shrinkSet B p q z : Finset V) : Set V),
      ∃ a' b' : ↥((shrinkSet B p q z : Finset V) : Set V),
        IsTwoSep (shrinkGraph G B p q z) A' B' a' b' ∧ p' ∈ B' ∧ q' ∈ B' ∧ z' ∈ B' := by
    rcases htri with ⟨h1, h2, h3'⟩ | ⟨h1, h2, h3'⟩
    · exact ⟨B₀', A₀', a₀', b₀', hsep₀.symm, h1, h2, h3'⟩
    · exact ⟨A₀', B₀', a₀', b₀', hsep₀, h1, h2, h3'⟩
  -- `z'` has degree 3 in `shrinkGraph`, so `z' ∉ {a', b'}`
  have hdeg_z : (shrinkGraph G B p q z).degree z' ≤ 3 := by
    have hvS : v ∈ shrinkSet B p q z :=
      Finset.mem_union_left _ (Finset.mem_compl.mpr h.2.2.2.2.2.2.2.2.2.1)
    let v' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨v, hvS⟩
    have hsub : (shrinkGraph G B p q z).neighborFinset z' ⊆ {p', q', v'} := by
      intro u hu
      have hadj : (shrinkGraph G B p q z).Adj z' u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
      by_cases hup : u = p'
      · simp [hup]
      · by_cases huq : u = q'
        · simp [huq]
        · have hu_ne_z : u ≠ z' := hadj.ne'
          have huc : u.1 ∈ Bᶜ := by
            rcases Finset.mem_union.mp (Finset.mem_coe.mp u.2) with h1 | h2
            · exact h1
            · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
              rcases h2 with h3' | h3' | h3'
              · exact (hup (Subtype.ext h3')).elim
              · exact (huq (Subtype.ext h3')).elim
              · exact (hu_ne_z (Subtype.ext h3')).elim
          have hGzu : G.Adj z u.1 :=
            ((shrinkGraph_adj_of_mem_compl h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 huc).mp hadj.symm).symm
          have hz_sdiff : z ∈ B \ {p, q} :=
            Finset.mem_sdiff.mpr ⟨h.2.2.2.2.1, by
              simp [h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm]⟩
          have huv : u = v' := Subtype.ext (h.eq_zv_of_adj hz_sdiff huc hGzu).2
          simp [huv]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans (by
      calc ({p', q', v'} : Finset _).card
          ≤ ({q', v'} : Finset _).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({v'} : Finset _).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp)
  have ⟨hda, hdb⟩ := hGt.four_le_degree_of_isTwoSep hsep
  have hza' : z' ≠ a' := fun heq ↦ by rw [heq] at hdeg_z; omega
  have hzb' : z' ≠ b' := fun heq ↦ by rw [heq] at hdeg_z; omega
  have hz_notA' : z' ∉ A' := fun hzA' ↦ by
    have hmem : z' ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hzA', hzB'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hza' h1
    · exact hzb' h2
  let AV : Finset V := A'.map ⟨Subtype.val, Subtype.val_injective⟩
  let BV : Finset V := B'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ B
  have hGsep : IsTwoSep G AV BV a'.1 b'.1 := by
    refine ⟨?_, ?_, fun heq ↦ hsep.2.2.1 (Subtype.ext heq), ?_, ?_, ?_⟩
    · ext u; simp only [AV, BV, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_univ, iff_true]
      by_cases huB : u ∈ B
      · exact Or.inr (Or.inr huB)
      · have huS : u ∈ shrinkSet B p q z := Finset.mem_union_left _ (Finset.mem_compl.mpr huB)
        let u' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨u, huS⟩
        rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ u') with hA | hB'
        · exact Or.inl ⟨u', hA, rfl⟩
        · exact Or.inr (Or.inl ⟨u', hB', rfl⟩)
    · ext u; simp only [AV, BV, Finset.mem_inter, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, hxA, rfl⟩, ⟨y, hyB, hyx⟩ | hxB⟩
        · have hxy : x = y := Subtype.ext hyx.symm
          have hmem : x ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hxA, hxy ▸ hyB⟩
          rcases Finset.mem_insert.mp hmem with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb))
        · have hxB' : x ∈ B' := by
            rcases Finset.mem_union.mp (Finset.mem_coe.mp x.2) with hxc | hxtri
            · exact ((Finset.mem_compl.mp hxc) hxB).elim
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hxtri
              rcases hxtri with h1 | h1 | h1
              · exact (Subtype.ext h1 : x = p') ▸ hpB'
              · exact (Subtype.ext h1 : x = q') ▸ hqB'
              · exact (Subtype.ext h1 : x = z') ▸ hzB'
          have hmem : x ∈ ({a', b'} : Finset _) := hsep.2.1 ▸ Finset.mem_inter.mpr ⟨hxA, hxB'⟩
          rcases Finset.mem_insert.mp hmem with rfl | hb
          · exact Or.inl rfl
          · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp hb))
      · rintro (rfl | rfl)
        · have ha := Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self a' {b'})
          exact ⟨⟨a', ha.1, rfl⟩, Or.inl ⟨a', ha.2, rfl⟩⟩
        · have hb := Finset.mem_inter.mp
            (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b'))
          exact ⟨⟨b', hb.1, rfl⟩, Or.inl ⟨b', hb.2, rfl⟩⟩
    · rw [Finset.card_map]; exact hsep.2.2.2.1
    · have hB4 := h.1
      have hle : B.card ≤ BV.card := Finset.card_le_card Finset.subset_union_right
      omega
    · intro u huAV huBV w hwBV hwAV hadj
      obtain ⟨u', hu'A, rfl⟩ := Finset.mem_map.mp huAV
      have hu'B : u' ∉ B' := fun h' ↦
        huBV (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨u', h', rfl⟩))
      have hu_notB : u'.1 ∉ B := fun h' ↦ huBV (Finset.mem_union_right _ h')
      have hu_compl : u'.1 ∈ Bᶜ := Finset.mem_compl.mpr hu_notB
      rcases Finset.mem_union.mp hwBV with hwB' | hwB
      · obtain ⟨w', hw'B, rfl⟩ := Finset.mem_map.mp hwB'
        have hw'A : w' ∉ A' := fun h' ↦ hwAV (Finset.mem_map.mpr ⟨w', h', rfl⟩)
        exact hsep.2.2.2.2.2 u' hu'A hu'B w' hw'B hw'A
          ((shrinkGraph_adj_of_mem_compl h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 hu_compl).mpr hadj)
      · by_cases hw_tri : w ∈ ({p, q, z} : Finset V)
        · have hwS : w ∈ shrinkSet B p q z := Finset.mem_union_right _ hw_tri
          let w' : ↥((shrinkSet B p q z : Finset V) : Set V) := ⟨w, hwS⟩
          have hw'B : w' ∈ B' := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tri
            rcases hw_tri with h1 | h1 | h1
            · exact (Subtype.ext h1 : w' = p') ▸ hpB'
            · exact (Subtype.ext h1 : w' = q') ▸ hqB'
            · exact (Subtype.ext h1 : w' = z') ▸ hzB'
          have hw'A : w' ∉ A' := fun h' ↦ hwAV (Finset.mem_map.mpr ⟨w', h', rfl⟩)
          exact hsep.2.2.2.2.2 u' hu'A hu'B w' hw'B hw'A
            ((shrinkGraph_adj_of_mem_compl h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 hu_compl).mpr hadj)
        · have hw_sdiff : w ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨hwB, fun h' ↦ hw_tri (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢; tauto)⟩
          have hwz := (h.eq_zv_of_adj hw_sdiff hu_compl hadj.symm).1
          exact hw_tri (by simp [hwz])
  exact hGsep.not_isVertexConnected_three h3

end ShrinkProperties

end SimpleGraph
