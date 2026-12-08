module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.EarDecomposition

/-!
# $M$-Pendants for Spanning $M$-Connected Graphs

This module generalizes the $1$-pendant machinery from planar circuits (`CircuitPendant`) to
arbitrary spanning $M$-connected graphs (`SimpleGraph.IsMConnected`), supporting Jackson–Jordán's
lobe-reduction theorems (Theorems 5.4 and 6.1):

1. **$2$-Separator Degree Bounds & Edge-Deletion $2$-Connectivity**:
   `IsMConnected.two_le_card_nbrs_sdiff`, `IsMConnected.four_le_degree_of_isTwoSep`,
   `IsVertexConnected.deleteEdge_isVertexConnected_two`.
2. **$M$-Pendants (`SimpleGraph.IsMPendant`)**: creation from a non-$3$-connected $M$-admissible
   $1$-reduction (preserving external degree $\ge 2$), minimality with $3$-connected cleaved side,
   and creation from a $2$-separator of an edge-deleted $M$-connected graph.
   (Triangle-shrinking preservation lives in `MPendantShrink`.)
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.FrameworkGlobalRigidity (IsTwoSep)

variable {V : Type*}

private lemma card_coe_set {W : Type*} (S : Finset W)
    [Fintype ↥(S : Set W)] : Fintype.card ↥(S : Set W) = S.card := by
  classical
  convert Fintype.card_ofFinset S fun _ ↦ Finset.mem_coe

/-! ### 1. $2$-Separator Degree Bounds and Edge-Deletion $2$-Connectivity -/

section TwoSepDegrees

variable [Fintype V] [DecidableEq V]

/-- In a $2$-separation `(A, B, p, q)` of an `IsMConnected` graph `G`, `p` has at least $2$
neighbors in `A \ B`. -/
theorem IsMConnected.two_le_card_nbrs_sdiff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsMConnected) {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q) :
    2 ≤ (G.neighborFinset p ∩ (A \ B)).card := by
  classical
  have ⟨hGA, _⟩ := hG.cleave_twoSep hsep
  have hpA : p ∈ A := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).1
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

/-- Every cut vertex in a $2$-separation of an `IsMConnected` graph has degree at least $4$. -/
theorem IsMConnected.four_le_degree_of_isTwoSep {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsMConnected) {A B : Finset V} {p q : V} (hsep : IsTwoSep G A B p q) :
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

section DeleteEdgeTwoConn

variable [Fintype V]

/-- Deleting a single edge from a $3$-connected graph on at least $4$ vertices preserves
$2$-vertex-connectivity. -/
theorem IsVertexConnected.deleteEdge_isVertexConnected_two {G : SimpleGraph V}
    (h4 : 4 ≤ Fintype.card V) (h3 : G.IsVertexConnected 3) (p q : V) :
    (G.deleteEdges {s(p, q)}).IsVertexConnected 2 := by
  classical
  let K := G.deleteEdges {s(p, q)}
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast (by omega : 2 < Fintype.card V),
    fun S hS ↦ ?_⟩
  have hSf : S.Finite := Set.toFinite S
  have hScard : hSf.toFinset.card ≤ 1 := by
    have h1 : (hSf.toFinset.card : ENat) < 2 := by
      rwa [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
    have h2 : hSf.toFinset.card < 2 := by exact_mod_cast h1
    omega
  by_contra hnot
  have hnotp : ¬ (K.induce Sᶜ).Preconnected := hnot
  rw [SimpleGraph.Preconnected] at hnotp
  push Not at hnotp
  obtain ⟨u, w, hno⟩ := hnotp
  let L : Finset V := Finset.univ.filter fun x ↦ ∃ hx : x ∈ Sᶜ, (K.induce Sᶜ).Reachable u ⟨x, hx⟩
  let R : Finset V := Finset.univ.filter fun x ↦ x ∈ Sᶜ ∧ x ∉ L
  have huL : u.1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, SimpleGraph.Reachable.refl u⟩
  have hwR : w.1 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, fun h ↦ by
    obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp h; exact hno hr⟩
  have hdisj : Disjoint L R := Finset.disjoint_left.mpr fun _ hxL hxR ↦
    (Finset.mem_filter.mp hxR).2.2 hxL
  have hL_notS : ∀ x ∈ L, x ∉ S := fun x hx ↦ (Finset.mem_filter.mp hx).2.1
  have hR_notS : ∀ x ∈ R, x ∉ S := fun x hx ↦ (Finset.mem_filter.mp hx).2.1
  have hpart : L ∪ R ∪ hSf.toFinset = Finset.univ := by
    ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.Finite.mem_toFinset, iff_true]
    by_cases hxS : x ∈ S
    · exact Or.inr hxS
    · by_cases hxL : (K.induce Sᶜ).Reachable u ⟨x, hxS⟩
      · exact Or.inl (Or.inl ⟨hxS, hxL⟩)
      · exact Or.inl (Or.inr ⟨hxS, fun ⟨_, hr⟩ ↦ hxL hr⟩)
  have hcard_sum : L.card + R.card + hSf.toFinset.card = Fintype.card V := by
    have h1 : Disjoint (L ∪ R) hSf.toFinset := Finset.disjoint_left.mpr fun x hx hS' ↦ by
      rcases Finset.mem_union.mp hx with h | h
      · exact hL_notS x h (hSf.mem_toFinset.mp hS')
      · exact hR_notS x h (hSf.mem_toFinset.mp hS')
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint hdisj, Finset.card_univ]
      at hc
    exact hc
  have hnoK : ∀ x ∈ L, ∀ y ∈ R, ¬ K.Adj x y := by
    intro x hxL y hyR hadj
    obtain ⟨_, hxS, hr⟩ := Finset.mem_filter.mp hxL
    obtain ⟨_, hyS, hyL⟩ := Finset.mem_filter.mp hyR
    have hstep : (K.induce Sᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := hadj
    exact hyL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, hr.trans hstep.reachable⟩)
  have hcrossG : ∀ x ∈ L, ∀ y ∈ R, G.Adj x y → s(x, y) = s(p, q) := by
    intro x hxL y hyR hadj
    by_contra hne
    exact hnoK x hxL y hyR (deleteEdges_adj.mpr ⟨hadj, hne⟩)
  -- Either L or R has card ≥ 2; remove S ∪ {endpoint in larger side} (size ≤ 2) to disconnect G
  have hkill : ∀ {X Y : Finset V}, Disjoint X Y → (∀ x ∈ X, x ∉ S) → (∀ y ∈ Y, y ∉ S) →
      X ∪ Y ∪ hSf.toFinset = Finset.univ → 2 ≤ X.card → 1 ≤ Y.card →
      (∀ x ∈ X, ∀ y ∈ Y, G.Adj x y → s(x, y) = s(p, q)) → False := by
    intro X Y hdXY hXS hYS hcov hX2 hY1 hcr
    obtain ⟨x₀, hx₀, hrest⟩ : ∃ x₀ ∈ X, ∀ x ∈ X.erase x₀, ∀ y ∈ Y, ¬ G.Adj x y := by
      by_cases hpX : p ∈ X
      · refine ⟨p, hpX, fun x hx y hy hadj ↦ ?_⟩
        rcases Sym2.eq_iff.mp (hcr x (Finset.mem_of_mem_erase hx) y hy hadj) with
          ⟨hxp, _⟩ | ⟨_, hyp⟩
        · exact (Finset.mem_erase.mp hx).1 hxp
        · exact Finset.disjoint_left.mp hdXY hpX (hyp ▸ hy)
      · by_cases hqX : q ∈ X
        · refine ⟨q, hqX, fun x hx y hy hadj ↦ ?_⟩
          rcases Sym2.eq_iff.mp (hcr x (Finset.mem_of_mem_erase hx) y hy hadj) with
            ⟨_, hyq⟩ | ⟨hxq, _⟩
          · exact Finset.disjoint_left.mp hdXY hqX (hyq ▸ hy)
          · exact (Finset.mem_erase.mp hx).1 hxq
        · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < X.card)
          refine ⟨x₀, hx₀, fun x hx y hy hadj ↦ ?_⟩
          rcases Sym2.eq_iff.mp (hcr x (Finset.mem_of_mem_erase hx) y hy hadj) with
            ⟨hxp, _⟩ | ⟨hxq, _⟩
          · exact hpX (hxp ▸ Finset.mem_of_mem_erase hx)
          · exact hqX (hxq ▸ Finset.mem_of_mem_erase hx)
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx₀]; omega)
    obtain ⟨y₁, hy₁⟩ := Finset.card_pos.mp (by omega : 0 < Y.card)
    let T : Set V := insert x₀ S
    have hTlt : T.encard < 3 := by
      have hTf : (insert x₀ hSf.toFinset : Finset V).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hTeq : T = ((insert x₀ hSf.toFinset : Finset V) : Set V) := by
        simp [T]
      rw [hTeq, Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast (by omega : (insert x₀ hSf.toFinset).card < 3)
    have hconn := (SimpleGraph.isVertexConnected_iff.mp h3).2 hTlt
    have hx₁T : x₁ ∈ Tᶜ := fun h ↦ by
      rcases Set.mem_insert_iff.mp h with rfl | hS'
      · exact (Finset.mem_erase.mp hx₁).1 rfl
      · exact hXS x₁ (Finset.mem_of_mem_erase hx₁) hS'
    have hy₁T : y₁ ∈ Tᶜ := fun h ↦ by
      rcases Set.mem_insert_iff.mp h with rfl | hS'
      · exact Finset.disjoint_left.mp hdXY hx₀ hy₁
      · exact hYS y₁ hy₁ hS'
    obtain ⟨walk⟩ := hconn ⟨x₁, hx₁T⟩ ⟨y₁, hy₁T⟩
    have hstay : ∀ {a b : ↥Tᶜ}, (G.induce Tᶜ).Walk a b → a.1 ∈ X.erase x₀ → b.1 ∈ X.erase x₀ := by
      intro a b pwalk
      induction pwalk with
      | nil => exact id
      | @cons a b c hab _ ih =>
        intro ha
        apply ih
        have hbX : b.1 ∈ X := by
          have hb_mem : b.1 ∈ X ∪ Y ∪ hSf.toFinset := hcov.symm ▸ Finset.mem_univ b.1
          rcases Finset.mem_union.mp hb_mem with hXY | hS'
          · rcases Finset.mem_union.mp hXY with hX' | hY'
            · exact hX'
            · exact (hrest a.1 ha b.1 hY' hab).elim
          · exact (b.2 (Set.mem_insert_of_mem x₀ (hSf.mem_toFinset.mp hS'))).elim
        exact Finset.mem_erase.mpr ⟨fun heq ↦ b.2 (Set.mem_insert_iff.mpr (Or.inl heq)), hbX⟩
    have hy₁X := hstay walk hx₁
    exact Finset.disjoint_left.mp hdXY (Finset.mem_of_mem_erase hy₁X) hy₁
  have hL1 : 1 ≤ L.card := Finset.card_pos.mpr ⟨u.1, huL⟩
  have hR1 : 1 ≤ R.card := Finset.card_pos.mpr ⟨w.1, hwR⟩
  by_cases hL2 : 2 ≤ L.card
  · exact hkill hdisj hL_notS hR_notS hpart hL2 hR1 hcrossG
  · exact hkill hdisj.symm hR_notS hL_notS (by rw [Finset.union_comm R L]; exact hpart)
      (by omega) hL1 fun y hy x hx hadj ↦ by rw [Sym2.eq_swap]; exact hcrossG x hx y hy hadj.symm

end DeleteEdgeTwoConn

/-! ### 2. $M$-Pendants (`IsMPendant`) and Basic Properties -/

section MPendantDef

variable [Fintype V] [DecidableEq V]

/-- A $1$-pendant region `(B, p, q, z, v)` of a graph `G` in the $M$-connected setting:
`B` is a vertex subset of size `4 ≤ |B| ≤ |V| - 2` containing distinct `p, q, z`, with `v ∉ B`,
`G.Adj z v`, `((G + pq)[B]).IsMConnected`, and `s(z, v)` the unique cross-edge between
`B \ {p, q}` and `Bᶜ`. -/
def IsMPendant (G : SimpleGraph V) (B : Finset V) (p q z v : V) : Prop :=
  4 ≤ B.card ∧ B.card + 2 ≤ Fintype.card V ∧
    p ∈ B ∧ q ∈ B ∧ z ∈ B ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
    v ∉ B ∧ G.Adj z v ∧
    ((G.addEdge p q).induce (B : Set V)).IsMConnected ∧
    ∀ a ∈ B \ {p, q}, ∀ b ∈ Bᶜ, G.Adj a b → a = z ∧ b = v

/-- Expansion lemma for `SimpleGraph.IsMPendant`. -/
@[simp] theorem isMPendant_iff {G : SimpleGraph V} {B : Finset V} {p q z v : V} :
    G.IsMPendant B p q z v ↔
      4 ≤ B.card ∧ B.card + 2 ≤ Fintype.card V ∧
      p ∈ B ∧ q ∈ B ∧ z ∈ B ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z ∧
      v ∉ B ∧ G.Adj z v ∧
      ((G.addEdge p q).induce (B : Set V)).IsMConnected ∧
      ∀ a ∈ B \ {p, q}, ∀ b ∈ Bᶜ, G.Adj a b → a = z ∧ b = v :=
  Iff.rfl

/-- Symmetry of `IsMPendant` in `p` and `q`. -/
theorem IsMPendant.symm {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v) : G.IsMPendant B q p z v := by
  obtain ⟨h1, h2, hp, hq, hz, hpq, hpz, hqz, hv, hzv, hM, hcr⟩ := h
  refine ⟨h1, h2, hq, hp, hz, hpq.symm, hqz, hpz, hv, hzv, ?_, fun a ha b hb hadj ↦ ?_⟩
  · rwa [addEdge_comm]
  · exact hcr a (by rwa [Finset.pair_comm]) b hb hadj

/-- Every cross-edge between `B \ {p, q}` and `Bᶜ` in an `IsMPendant` is `(z, v)`. -/
theorem IsMPendant.eq_zv_of_adj {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v) {a b : V} (ha : a ∈ B \ {p, q}) (hb : b ∈ Bᶜ)
    (hab : G.Adj a b) : a = z ∧ b = v :=
  h.2.2.2.2.2.2.2.2.2.2.2 a ha b hb hab

/-- The triangle-shrunken vertex set of an `IsMPendant` has size between `5` and `|V| - 1`. -/
theorem IsMPendant.shrinkGraph_card {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v) :
    5 ≤ Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) ∧
      Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) < Fintype.card V := by
  have ⟨hB4, hB2, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _⟩ := h
  have hdisj : Disjoint Bᶜ ({p, q, z} : Finset V) := by
    rw [Finset.disjoint_left]; intro u huc hut
    simp only [Finset.mem_insert, Finset.mem_singleton] at hut
    rcases hut with rfl | rfl | rfl <;> exact (Finset.mem_compl.mp huc) (by assumption)
  have h3 : ({p, q, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hqz]; simp [hpq, hpz]
  have hScard : (shrinkSet B p q z).card = Fintype.card V - B.card + 3 := by
    rw [shrinkSet, Finset.card_union_of_disjoint hdisj, Finset.card_compl, h3]
  have hft : Fintype.card ↥((shrinkSet B p q z : Finset V) : Set V) =
      (shrinkSet B p q z).card := Fintype.card_of_subtype _ fun _ ↦ Finset.mem_coe
  omega

/-- If `G.IsMinMConnExcept a b` with `s(p, q) ≠ s(a, b)` and `shrinkGraph G B p q z` is
`IsMConnected`, then `¬ G.Adj p q`. -/
theorem IsMPendant.not_adj_pq_of_isMinMConnExcept {G : SimpleGraph V} {B : Finset V}
    {p q z v a b : V} (h : G.IsMPendant B p q z v) (hmin : G.IsMinMConnExcept a b)
    (hne : s(p, q) ≠ s(a, b)) (hGt : (shrinkGraph G B p q z).IsMConnected) :
    ¬ G.Adj p q := fun hpq ↦ by
  have ⟨_, _, hpB, hqB, hzB, hne_pq, hpz, hqz, hvB, hzv, hH1, hcr⟩ := h
  have hdel := isMConnected_deleteEdges_of_shrink_gluing
    hpB hqB hzB hne_pq hpz hqz hvB hzv hcr hH1 hGt
  exact hmin.2 s(p, q) (G.mem_edgeSet.mpr hpq) hne hdel

/-- If `p` has at least $2$ neighbors in `Bᶜ`, then `p` has degree at least $4$ in `shrinkGraph`. -/
theorem IsMPendant.four_le_degree_shrinkGraph_of_extDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {p q z v : V} (h : G.IsMPendant B p q z v)
    (hdeg2 : 2 ≤ (G.neighborFinset p ∩ Bᶜ).card) :
    ∀ [DecidableRel (shrinkGraph G B p q z).Adj],
      4 ≤ (shrinkGraph G B p q z).degree ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩ := by
  intro _
  classical
  have ⟨_, _, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, _⟩ := h
  let S := shrinkSet B p q z
  let p' : ↥(S : Set V) := ⟨p, mem_shrinkSet.mpr (Or.inr (Or.inl rfl))⟩
  let q' : ↥(S : Set V) := ⟨q, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let z' : ↥(S : Set V) := ⟨z, mem_shrinkSet.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  let extN : Finset ↥(S : Set V) :=
    Finset.univ.filter fun u ↦ u.1 ∈ G.neighborFinset p ∩ Bᶜ
  have hext_card : extN.card = (G.neighborFinset p ∩ Bᶜ).card := by
    let f : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hmap : extN.map f = G.neighborFinset p ∩ Bᶜ := by
      ext u; simp only [extN, f, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ hr, fun hu ↦
        ⟨⟨u, mem_shrinkSet.mpr (Or.inl (Finset.mem_compl.mp (Finset.mem_inter.mp hu).2))⟩,
          hu, rfl⟩⟩
    rw [← Finset.card_map f, hmap]
  have hsub : extN ∪ {q', z'} ⊆ (shrinkGraph G B p q z).neighborFinset p' := by
    intro u hu
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨hnbr, huc⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp h1).2
      exact ((shrinkGraph_adj_of_mem_compl hpB hqB hzB huc).mpr
        ((G.mem_neighborFinset p u.1).mp hnbr).symm).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [q'])
          (fun heq ↦ hpq (congrArg Subtype.val heq))
      · exact shrinkGraph_adj_of_mem_triple (by simp [p']) (by simp [z'])
          (fun heq ↦ hpz (congrArg Subtype.val heq))
  have hdisj : Disjoint extN ({q', z'} : Finset ↥(S : Set V)) := by
    rw [Finset.disjoint_right]; intro u hu h1
    have huc := (Finset.mem_inter.mp (Finset.mem_filter.mp h1).2).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (Finset.mem_compl.mp huc) hqB
    · exact (Finset.mem_compl.mp huc) hzB
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hext_card,
    Finset.card_pair (fun heq ↦ hqz (congrArg Subtype.val heq)),
    SimpleGraph.card_neighborFinset_eq_degree] at hle
  dsimp only [p'] at hle
  omega

/-- In an `IsMPendant` of a $3$-connected graph, `p` has at least one neighbor in `Bᶜ`. -/
theorem IsMPendant.exists_nbr_in_compl_left {G : SimpleGraph V} (h3 : G.IsVertexConnected 3)
    {B : Finset V} {p q z v : V} (h : G.IsMPendant B p q z v) :
    ∃ t ∈ Bᶜ, G.Adj p t := by
  by_contra hno; push Not at hno
  have ⟨hB4, hB2, hpB, hqB, hzB, hpq, hpz, hqz, _, _, _, hcr⟩ := h
  have hsep : IsTwoSep G B (Bᶜ ∪ {q, z}) q z := by
    refine ⟨?_, ?_, hqz, by omega, ?_, ?_⟩
    · ext u; simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ, iff_true]; tauto
    · ext u; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨huB, huc | rfl | rfl⟩
        · exact (huc huB).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hqB, Or.inr (Or.inl rfl)⟩
        · exact ⟨hzB, Or.inr (Or.inr rfl)⟩
    · have hdisj : Disjoint Bᶜ ({q, z} : Finset V) := by
        rw [Finset.disjoint_left]; intro u huc hut
        simp only [Finset.mem_insert, Finset.mem_singleton] at hut
        rcases hut with rfl | rfl
        · exact (Finset.mem_compl.mp huc) hqB
        · exact (Finset.mem_compl.mp huc) hzB
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_compl, Finset.card_pair hqz]; omega
    · intro a haB haR b hbR hbB hadj
      have hbc : b ∈ Bᶜ := Finset.mem_compl.mpr hbB
      by_cases hap : a = p
      · exact hno b hbc (hap ▸ hadj)
      · have haq : a ≠ q := fun h' ↦ haR (Finset.mem_union_right _ (by simp [h']))
        have haz : a ≠ z := fun h' ↦ haR (Finset.mem_union_right _ (by simp [h']))
        have ha_sd : a ∈ B \ {p, q} := Finset.mem_sdiff.mpr ⟨haB, by simp [hap, haq]⟩
        exact haz (hcr a ha_sd b hbc hadj).1
  exact hsep.not_isVertexConnected_three h3

/-- If `(G + pq)[B]` is $3$-connected for an `IsMPendant`, then `G[B]` is $2$-connected. -/
theorem IsMPendant.isVertexConnected_two_induce {G : SimpleGraph V} {B : Finset V} {p q z v : V}
    (h : G.IsMPendant B p q z v)
    (hGB3 : ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3) :
    (G.induce (B : Set V)).IsVertexConnected 2 := by
  have hB4 : 4 ≤ Fintype.card ↥(B : Set V) := by
    rw [card_coe_set]; exact h.1
  let p' : ↥(B : Set V) := ⟨p, h.2.2.1⟩
  let q' : ↥(B : Set V) := ⟨q, h.2.2.2.1⟩
  have h2 := hGB3.deleteEdge_isVertexConnected_two hB4 p' q'
  refine h2.of_le fun a b hab ↦ ?_
  obtain ⟨hadd, hne⟩ := deleteEdges_adj.mp hab
  rcases (G.addEdge_adj p q a.1 b.1).mp hadd with hG | ⟨_, hpair⟩
  · exact hG
  · exfalso; apply hne
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at hpair ⊢
    rcases hpair with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2'⟩
    · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2'⟩

end MPendantDef

/-! ### 3. Creation and Minimality of $M$-Pendants -/

section MPendantCreation

variable [Fintype V] [DecidableEq V]

private def induce_addEdge_iso_oneReduce_M {G : SimpleGraph V} {v x y : V}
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

/-- If `(v, x, y)` is $M$-admissible in a $3$-connected graph `G` but `G.oneReduce v x y` is not
$3$-connected, then `G` has an `IsMPendant` `(B, p, q, z, v)` with `x, y ∉ B \ {p, q}`,
`¬ (x ∈ B ∧ y ∈ B)`, and external degree at least $2$ at both `p` and `q`. -/
theorem exists_isMPendant_extDeg_of_not_threeConn {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3) {v x y : V} (hadm : G.IsMAdmAt v x y)
    (hnot3 : ¬ (G.oneReduce v x y).IsVertexConnected 3) :
    ∃ B : Finset V, ∃ p q z : V,
      G.IsMPendant B p q z v ∧ x ∉ B \ {p, q} ∧ y ∉ B \ {p, q} ∧ ¬ (x ∈ B ∧ y ∈ B) ∧
      2 ≤ (G.neighborFinset p ∩ Bᶜ).card ∧ 2 ≤ (G.neighborFinset q ∩ Bᶜ).card := by
  classical
  obtain ⟨hdeg, hvx, hvy, hxy, _, hG₁⟩ := hadm
  rw [natCard_neighborSet_eq_degree] at hdeg
  have hcard' : Fintype.card {u : V // u ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have h4' : 4 ≤ Fintype.card {u : V // u ≠ v} := hG₁.four_le_card
  have h5 : 5 ≤ Fintype.card V := by omega
  obtain ⟨A₀', B₀', p₀', q₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three h4' hG₁.isVertexConnected_two hnot3
  have hxne : x ≠ v := hvx.ne'
  have hyne : y ≠ v := hvy.ne'
  let x' : {u : V // u ≠ v} := ⟨x, hxne⟩
  let y' : {u : V // u ≠ v} := ⟨y, hyne⟩
  have hxy_adj : (G.oneReduce v x y).Adj x' y' := by
    rw [oneReduce_adj]; exact Or.inr ⟨hxy, rfl⟩
  have hor : (x' ∈ A₀' ∧ y' ∈ A₀') ∨ (x' ∈ B₀' ∧ y' ∈ B₀') := by
    by_contra hneither; push Not at hneither
    rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ x') with hxA | hxB
    · have hyA : y' ∉ A₀' := hneither.1 hxA
      have hyB : y' ∈ B₀' :=
        (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ y')).resolve_left hyA
      exact hsep₀.2.2.2.2.2 x' hxA (fun h ↦ hneither.2 h hyB) y' hyB hyA hxy_adj
    · have hyB : y' ∉ B₀' := hneither.2 hxB
      have hyA : y' ∈ A₀' :=
        (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ y')).resolve_right hyB
      exact hsep₀.2.2.2.2.2 y' hyA hyB x' hxB (fun h ↦ hneither.1 h hyA) hxy_adj.symm
  obtain ⟨A', B', p', q', hsep, hxA', hyA'⟩ :
      ∃ A' B' : Finset {u : V // u ≠ v}, ∃ p' q' : {u : V // u ≠ v},
        IsTwoSep (G.oneReduce v x y) A' B' p' q' ∧ x' ∈ A' ∧ y' ∈ A' := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨A₀', B₀', p₀', q₀', hsep₀, h1, h2⟩
    · exact ⟨B₀', A₀', p₀', q₀', hsep₀.symm, h1, h2⟩
  have ⟨hGA', hGB'⟩ := hG₁.cleave_twoSep hsep
  have hA4' : 4 ≤ A'.card := by
    have := hGA'.four_le_card; rwa [card_coe_set] at this
  have hB4' : 4 ≤ B'.card := by
    have := hGB'.four_le_card; rwa [card_coe_set] at this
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
  have hAB_card : A.card + B.card = Fintype.card V + 1 := by
    have h1 := Finset.card_union_add_card_inter A B
    rw [hAB_union, hAB_inter, Finset.card_compl, Finset.card_singleton, Finset.card_pair hpq] at h1
    omega
  -- Find the third neighbor `z` of `v`
  have hsub_xy : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (G.mem_neighborFinset v u).mpr hvx
    · exact (G.mem_neighborFinset v u).mpr hvy
  have hrem_card : (G.neighborFinset v \ {x, y}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_xy,
      G.card_neighborFinset_eq_degree, hdeg, Finset.card_pair hxy]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hz_mem : z ∈ G.neighborFinset v \ {x, y} := hz_eq.symm ▸ Finset.mem_singleton_self z
  have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_sdiff.mp hz_mem).1
  have hnbrs_v : G.neighborFinset v = {x, y, z} := by
    ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hu
      by_cases hux : u = x
      · exact Or.inl hux
      · by_cases huy : u = y
        · exact Or.inr (Or.inl huy)
        · have hu_sd : u ∈ G.neighborFinset v \ {x, y} :=
            Finset.mem_sdiff.mpr ⟨hu, by simp [hux, huy]⟩
          rw [hz_eq, Finset.mem_singleton] at hu_sd; exact Or.inr (Or.inr hu_sd)
    · rintro (rfl | rfl | rfl)
      · exact (G.mem_neighborFinset v u).mpr hvx
      · exact (G.mem_neighborFinset v u).mpr hvy
      · exact (G.mem_neighborFinset v u).mpr hvz
  have hno_cross_AB : ∀ a ∈ A, a ∉ B → ∀ b ∈ B, b ∉ A → ¬ G.Adj a b := by
    intro a ha haB b hb hbA hadj
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact hsep.2.2.2.2.2 a' ha' (fun h ↦ haB (Finset.mem_map.mpr ⟨a', h, rfl⟩))
      b' hb' (fun h ↦ hbA (Finset.mem_map.mpr ⟨b', h, rfl⟩)) (Or.inl hadj)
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
        · have huc : u ∈ ({v} : Finset V)ᶜ :=
            Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
          rcases Finset.mem_union.mp (hAB_union.symm ▸ huc) with hA | hB
          · exact Or.inl (Or.inr hA)
          · exact Or.inr hB
      · ext u; rw [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huA, huB⟩
          · exact (hvB huB).elim
          · exact hAB_inter ▸ Finset.mem_inter.mpr ⟨huA, huB⟩
        · intro hu; have h := Finset.mem_inter.mp (hAB_inter.symm ▸ hu); exact ⟨Or.inr h.1, h.2⟩
      · rw [Finset.card_insert_of_notMem hvA]; omega
      · intro a ha haB b hb hbA hadj
        rcases Finset.mem_insert.mp ha with ha_eq | haA
        · have hb_nbr : b ∈ ({x, y, z} : Finset V) :=
            hnbrs_v ▸ (G.mem_neighborFinset v b).mpr (ha_eq ▸ hadj)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hb_nbr
          rcases hb_nbr with rfl | rfl | rfl
          · exact hbA (Finset.mem_insert_of_mem hxA)
          · exact hbA (Finset.mem_insert_of_mem hyA)
          · exact hbA (Finset.mem_insert_of_mem hzA)
        · exact hno_cross_AB a haA haB b hb (fun h ↦ hbA (Finset.mem_insert_of_mem h)) hadj
    exact hGsep.not_isVertexConnected_three h3
  have hzB : z ∈ B := (Finset.mem_sdiff.mp hz_in_Bsdiff).1
  have hpz : p ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Bsdiff).2 (by simp [h])
  have hqz : q ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Bsdiff).2 (by simp [h])
  -- Moreover `¬ (x ∈ B ∧ y ∈ B)` since otherwise all 3 neighbors of `v` lie in `B`!
  have hxy_notB : ¬ (x ∈ B ∧ y ∈ B) := by
    rintro ⟨hxB, hyB⟩
    have hGsep : IsTwoSep G A (insert v B) p q := by
      refine ⟨?_, ?_, hpq, by omega, ?_, ?_⟩
      · ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
        by_cases huv : u = v
        · exact Or.inr (Or.inl huv)
        · have huc : u ∈ ({v} : Finset V)ᶜ :=
            Finset.mem_compl.mpr (Finset.notMem_singleton.mpr huv)
          rcases Finset.mem_union.mp (hAB_union.symm ▸ huc) with hA | hB
          · exact Or.inl hA
          · exact Or.inr (Or.inr hB)
      · ext u; rw [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨huA, rfl | huB⟩
          · exact (hvA huA).elim
          · exact hAB_inter ▸ Finset.mem_inter.mpr ⟨huA, huB⟩
        · intro hu; have h := Finset.mem_inter.mp (hAB_inter.symm ▸ hu); exact ⟨h.1, Or.inr h.2⟩
      · rw [Finset.card_insert_of_notMem hvB]; omega
      · intro a ha haB b hb hbA hadj
        rcases Finset.mem_insert.mp hb with hb_eq | hbB
        · have ha_nbr : a ∈ ({x, y, z} : Finset V) :=
            hnbrs_v ▸ (G.mem_neighborFinset v a).mpr (hb_eq ▸ hadj.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_nbr
          rcases ha_nbr with rfl | rfl | rfl
          · exact haB (Finset.mem_insert_of_mem hxB)
          · exact haB (Finset.mem_insert_of_mem hyB)
          · exact haB (Finset.mem_insert_of_mem hzB)
        · exact hno_cross_AB a ha (fun h ↦ haB (Finset.mem_insert_of_mem h)) b hbB hbA hadj
    exact hGsep.not_isVertexConnected_three h3
  have hxy_notB' : ¬ (x' ∈ B' ∧ y' ∈ B') := fun ⟨h1, h2⟩ ↦
    hxy_notB ⟨Finset.mem_map.mpr ⟨x', h1, rfl⟩, Finset.mem_map.mpr ⟨y', h2, rfl⟩⟩
  have hGB : ((G.addEdge p q).induce (B : Set V)).IsMConnected :=
    (Iso.isMConnected_iff (induce_addEdge_iso_oneReduce_M hxne hyne hxy_notB')).mp hGB'
  have hcross : ∀ a ∈ B \ {p, q}, ∀ b ∈ Bᶜ, G.Adj a b → a = z ∧ b = v := by
    intro a ha b hb hadj
    have haB : a ∈ B := (Finset.mem_sdiff.mp ha).1
    have haA : a ∉ A := fun haA' ↦ (Finset.mem_sdiff.mp ha).2
      (hAB_inter ▸ Finset.mem_inter.mpr ⟨haA', haB⟩)
    have hbB : b ∉ B := Finset.mem_compl.mp hb
    by_cases hbv : b = v
    · have ha_nbr : a ∈ ({x, y, z} : Finset V) :=
        hnbrs_v ▸ (G.mem_neighborFinset v a).mpr (hbv ▸ hadj.symm)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_nbr
      rcases ha_nbr with rfl | rfl | rfl
      · exact (haA hxA).elim
      · exact (haA hyA).elim
      · exact ⟨rfl, hbv⟩
    · have hbc : b ∈ ({v} : Finset V)ᶜ :=
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hbv)
      have hbA : b ∈ A := (Finset.mem_union.mp (hAB_union.symm ▸ hbc)).resolve_right hbB
      exact (hno_cross_AB b hbA hbB a haB haA hadj.symm).elim
  -- External degree ≥ 2 at both p and q via injective map from G₁-neighbors in A' \ B'
  have hextDeg : ∀ r' : {u : V // u ≠ v},
      2 ≤ ((G.oneReduce v x y).neighborFinset r' ∩ (A' \ B')).card →
      2 ≤ (G.neighborFinset r'.1 ∩ Bᶜ).card := by
    intro r' h2
    let f : {u : V // u ≠ v} → V := fun u' ↦ if G.Adj r'.1 u'.1 then u'.1 else v
    have hmaps : ∀ u' ∈ (G.oneReduce v x y).neighborFinset r' ∩ (A' \ B'),
        f u' ∈ G.neighborFinset r'.1 ∩ Bᶜ := by
      intro u' hu'
      obtain ⟨hnbr, hAB⟩ := Finset.mem_inter.mp hu'
      have hadj : (G.oneReduce v x y).Adj r' u' := (SimpleGraph.mem_neighborFinset _ _ _).mp hnbr
      have hu'c : u'.1 ∈ Bᶜ := Finset.mem_compl.mpr fun huB ↦
        (Finset.mem_sdiff.mp hAB).2 (by
          obtain ⟨w', hw', hweq⟩ := Finset.mem_map.mp huB
          exact (Subtype.ext hweq.symm : u' = w') ▸ hw')
      dsimp only [f]
      split_ifs with hGadj
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r'.1 u'.1).mpr hGadj, hu'c⟩
      · rcases (G.oneReduce_adj v x y r' u').mp hadj with h1 | ⟨_, h2'⟩
        · exact (hGadj h1).elim
        · have hrv : G.Adj r'.1 v := by
            rcases Sym2.eq_iff.mp h2' with ⟨hrx, _⟩ | ⟨hry, _⟩
            · exact (hrx.symm ▸ hvx).symm
            · exact (hry.symm ▸ hvy).symm
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r'.1 v).mpr hrv,
            Finset.mem_compl.mpr hvB⟩
    have hinj : Set.InjOn f ↑((G.oneReduce v x y).neighborFinset r' ∩ (A' \ B')) := by
      intro u₁ hu₁ u₂ hu₂ heq
      have ha₁ : (G.oneReduce v x y).Adj r' u₁ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu₁).1
      have ha₂ : (G.oneReduce v x y).Adj r' u₂ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu₂).1
      dsimp only [f] at heq
      by_cases h1' : G.Adj r'.1 u₁.1 <;> by_cases h2' : G.Adj r'.1 u₂.1 <;>
        simp only [h1', h2', ↓reduceIte] at heq
      · exact Subtype.ext heq
      · exact (u₁.2 heq).elim
      · exact (u₂.2 heq.symm).elim
      · have hp1 := ((G.oneReduce_adj v x y r' u₁).mp ha₁).resolve_left h1'
        have hp2 := ((G.oneReduce_adj v x y r' u₂).mp ha₂).resolve_left h2'
        rcases Sym2.eq_iff.mp hp1.2 with ⟨hrx, hu1y⟩ | ⟨hry, hu1x⟩
        · rcases Sym2.eq_iff.mp hp2.2 with ⟨_, hu2y⟩ | ⟨hry2, _⟩
          · exact Subtype.ext (hu1y.trans hu2y.symm)
          · exact (hxy (hrx.symm.trans hry2)).elim
        · rcases Sym2.eq_iff.mp hp2.2 with ⟨hrx2, _⟩ | ⟨_, hu2x⟩
          · exact (hxy (hrx2.symm.trans hry)).elim
          · exact Subtype.ext (hu1x.trans hu2x.symm)
    calc 2 ≤ ((G.oneReduce v x y).neighborFinset r' ∩ (A' \ B')).card := h2
      _ ≤ (G.neighborFinset r'.1 ∩ Bᶜ).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hp_ext := hextDeg p' (hG₁.two_le_card_nbrs_sdiff hsep)
  have hsep_sw : IsTwoSep (G.oneReduce v x y) A' B' q' p' := by
    obtain ⟨h1, h2, h3', h4'', h5', h6⟩ := hsep
    exact ⟨h1, by rwa [Finset.pair_comm], h3'.symm, h4'', h5', h6⟩
  have hq_ext := hextDeg q' (hG₁.two_le_card_nbrs_sdiff hsep_sw)
  refine ⟨B, p, q, z,
    ⟨by omega, by omega, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hvz.symm, hGB, hcross⟩, ?_, ?_,
    hxy_notB, hp_ext, hq_ext⟩
  · intro hx; exact (Finset.mem_sdiff.mp hx).2
      (hAB_inter ▸ Finset.mem_inter.mpr ⟨hxA, (Finset.mem_sdiff.mp hx).1⟩)
  · intro hy; exact (Finset.mem_sdiff.mp hy).2
      (hAB_inter ▸ Finset.mem_inter.mpr ⟨hyA, (Finset.mem_sdiff.mp hy).1⟩)

/-- Every `IsMPendant` `(B₀, p₀, q₀, z₀, v)` of a $3$-connected graph with external degree $\ge 2$
at `p₀, q₀` contains a minimal `IsMPendant` `(B, p, q, z, v)` with `B ⊆ B₀`,
`B \ {p, q} ⊆ B₀ \ {p₀, q₀}`, `((G + pq)[B]).IsVertexConnected 3`, and external degree $\ge 2$ at
both `p` and `q`. -/
theorem IsMPendant.exists_minimal_threeConn_extDeg {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : G.IsVertexConnected 3) {B₀ : Finset V} {p₀ q₀ z₀ v : V}
    (h₀ : G.IsMPendant B₀ p₀ q₀ z₀ v)
    (hp₀ : 2 ≤ (G.neighborFinset p₀ ∩ B₀ᶜ).card) (hq₀ : 2 ≤ (G.neighborFinset q₀ ∩ B₀ᶜ).card) :
    ∃ B : Finset V, ∃ p q z : V,
      B ⊆ B₀ ∧ B \ {p, q} ⊆ B₀ \ {p₀, q₀} ∧ G.IsMPendant B p q z v ∧
      ((G.addEdge p q).induce (B : Set V)).IsVertexConnected 3 ∧
      2 ≤ (G.neighborFinset p ∩ Bᶜ).card ∧ 2 ≤ (G.neighborFinset q ∩ Bᶜ).card := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ B : Finset V, ∃ p q z : V,
      B.card = n ∧ B ⊆ B₀ ∧ B \ {p, q} ⊆ B₀ \ {p₀, q₀} ∧ G.IsMPendant B p q z v ∧
      2 ≤ (G.neighborFinset p ∩ Bᶜ).card ∧ 2 ≤ (G.neighborFinset q ∩ Bᶜ).card
  have hex : ∃ n, P n := ⟨B₀.card, B₀, p₀, q₀, z₀, rfl, Finset.Subset.refl _,
    Finset.Subset.refl _, h₀, hp₀, hq₀⟩
  let m := Nat.find hex
  obtain ⟨B, p, q, z, hBm, hBsub, hBsdiff_sub, hB, hp_ext, hq_ext⟩ := Nat.find_spec hex
  refine ⟨B, p, q, z, hBsub, hBsdiff_sub, hB, ?_, hp_ext, hq_ext⟩
  by_contra hnot3
  have ⟨hB4, hB2, hpB, hqB, hzB, hpq, hpz, hqz, hvB, hzv, hGB, hcross⟩ := hB
  have hGB_card : Fintype.card ↥(B : Set V) = B.card :=
    Fintype.card_ofFinset B fun _ ↦ Finset.mem_coe
  obtain ⟨C₀', D₀', a₀', b₀', hsep₀⟩ :=
    exists_isTwoSep_of_not_isVertexConnected_three (by omega) hGB.isVertexConnected_two hnot3
  let p' : ↥(B : Set V) := ⟨p, hpB⟩
  let q' : ↥(B : Set V) := ⟨q, hqB⟩
  have hpq_adj : ((G.addEdge p q).induce (B : Set V)).Adj p' q' :=
    (G.addEdge_adj p q p q).mpr (Or.inr ⟨hpq, rfl⟩)
  have hor : (p' ∈ C₀' ∧ q' ∈ C₀') ∨ (p' ∈ D₀' ∧ q' ∈ D₀') := by
    by_contra hneither; push Not at hneither
    rcases Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ p') with hpC | hpD
    · have hqC := hneither.1 hpC
      have hqD := (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q')).resolve_left hqC
      exact hsep₀.2.2.2.2.2 p' hpC (fun h ↦ hneither.2 h hqD) q' hqD hqC hpq_adj
    · have hqD := hneither.2 hpD
      have hqC := (Finset.mem_union.mp (hsep₀.1.symm ▸ Finset.mem_univ q')).resolve_right hqD
      exact hsep₀.2.2.2.2.2 q' hqC hqD p' hpD (fun h ↦ hneither.1 h hqC) hpq_adj.symm
  obtain ⟨C', D', a', b', hsep, hpC', hqC'⟩ :
      ∃ C' D' : Finset ↥(B : Set V), ∃ a' b' : ↥(B : Set V),
        IsTwoSep ((G.addEdge p q).induce (B : Set V)) C' D' a' b' ∧ p' ∈ C' ∧ q' ∈ C' := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C₀', D₀', a₀', b₀', hsep₀, h1, h2⟩
    · exact ⟨D₀', C₀', a₀', b₀', hsep₀.symm, h1, h2⟩
  have ⟨hGC', hGD'⟩ := hGB.cleave_twoSep hsep
  have hC4' : 4 ≤ C'.card := by
    have := hGC'.four_le_card; rwa [card_coe_set] at this
  have hD4' : 4 ≤ D'.card := by
    have := hGD'.four_le_card; rwa [card_coe_set] at this
  let C : Finset V := C'.map ⟨Subtype.val, Subtype.val_injective⟩
  let D : Finset V := D'.map ⟨Subtype.val, Subtype.val_injective⟩
  let a : V := a'.1
  let b : V := b'.1
  have hCcard : C.card = C'.card := Finset.card_map _
  have hDcard : D.card = D'.card := Finset.card_map _
  have hCD_union : C ∪ D = B := by
    ext u; simp only [C, D, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact Finset.mem_coe.mp x.2
    · intro huB
      rcases Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ (⟨u, huB⟩ : ↥(B : Set V))) with
        hC | hD
      · exact Or.inl ⟨⟨u, huB⟩, hC, rfl⟩
      · exact Or.inr ⟨⟨u, huB⟩, hD, rfl⟩
  have hCD_inter : C ∩ D = {a, b} := by
    ext u; simp only [C, D, Finset.mem_inter, Finset.mem_map, Function.Embedding.coeFn_mk,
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
    rw [hCD_union, hCD_inter, Finset.card_pair hab] at h1; omega
  have hDlt : D.card < m := by omega
  have haD : a ∈ D := (Finset.mem_inter.mp (hCD_inter.symm ▸ Finset.mem_insert_self a {b})).2
  have hbD : b ∈ D := (Finset.mem_inter.mp
    (hCD_inter.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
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
        have hw_sd : w ∈ D \ {a, b} := Finset.mem_sdiff.mpr ⟨hw, hw_ab⟩
        by_cases huB : u ∈ B
        · have huC : u ∈ C := (Finset.mem_union.mp (hCD_union.symm ▸ huB)).resolve_right huD
          have hwC : w ∉ C := fun h ↦ hw_ab (hCD_inter ▸ Finset.mem_inter.mpr ⟨h, hw⟩)
          exact hno_cross_CD u huC huD w hw hwC hadj
        · have hwz := (hcross w (hDsdiff_sub hw_sd) u (Finset.mem_compl.mpr huB) hadj.symm).1
          exact hz_not (hwz ▸ hw_sd)
    exact hGsep.not_isVertexConnected_three h3
  have hzD : z ∈ D := (Finset.mem_sdiff.mp hz_in_Dsdiff).1
  have haz : a ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Dsdiff).2 (by simp [h])
  have hbz : b ≠ z := fun h ↦ (Finset.mem_sdiff.mp hz_in_Dsdiff).2 (by simp [h])
  -- Notice `((H_B.addEdge a' b').induce D') ≃g ((G.addEdge a b).induce D)` unconditionally!
  have hisoD : ((((G.addEdge p q).induce (B : Set V)).addEdge a' b').induce (D' : Set _)) ≃g
      (G.addEdge a b).induce (D : Set V) :=
    { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
      invFun := fun y ↦
        have hy : ∃ x ∈ D', x.1 = y.1 := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
        ⟨⟨y.1, hDsubB (Finset.mem_coe.mp y.2)⟩, Finset.mem_coe.mpr (by
          obtain ⟨x, hx, hxy⟩ := hy
          exact (Subtype.ext hxy.symm : (⟨y.1, hDsubB (Finset.mem_coe.mp y.2)⟩ : ↥(B : Set V)) = x)
            ▸ hx)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by
        intro u w
        change (G.addEdge a b).Adj u.1.1 w.1.1 ↔
          (((G.addEdge p q).induce (B : Set V)).addEdge a' b').Adj u.1 w.1
        simp only [addEdge_adj, SimpleGraph.induce_adj, Sym2.eq_iff]
        constructor
        · rintro (hG | ⟨hne, hpair⟩)
          · exact Or.inl (Or.inl hG)
          · refine Or.inr ⟨fun heq ↦ hne (congrArg Subtype.val heq), ?_⟩
            rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
        · rintro ((hG | ⟨hne, hpq'⟩) | ⟨hne, hab'⟩)
          · exact Or.inl hG
          · -- `u, w ∈ D'` and `{u, w} = {p', q'}` implies `{p', q'} ⊆ C' ∩ D' = {a', b'}`!
            have hup : u.1 ∈ ({a', b'} : Finset _) ∧ w.1 ∈ ({a', b'} : Finset _) := by
              rcases hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨hsep.2.1 ▸ Finset.mem_inter.mpr
                    ⟨(Subtype.ext h1 : u.1 = p') ▸ hpC', Finset.mem_coe.mp u.2⟩,
                  hsep.2.1 ▸ Finset.mem_inter.mpr
                    ⟨(Subtype.ext h2 : w.1 = q') ▸ hqC', Finset.mem_coe.mp w.2⟩⟩
              · exact ⟨hsep.2.1 ▸ Finset.mem_inter.mpr
                    ⟨(Subtype.ext h1 : u.1 = q') ▸ hqC', Finset.mem_coe.mp u.2⟩,
                  hsep.2.1 ▸ Finset.mem_inter.mpr
                    ⟨(Subtype.ext h2 : w.1 = p') ▸ hpC', Finset.mem_coe.mp w.2⟩⟩
            refine Or.inr ⟨hne, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hup
            rcases hup.1 with hu1 | hu1 <;> rcases hup.2 with hw1 | hw1
            · exact (hne (congrArg Subtype.val (hu1.trans hw1.symm))).elim
            · exact Or.inl ⟨congrArg Subtype.val hu1, congrArg Subtype.val hw1⟩
            · exact Or.inr ⟨congrArg Subtype.val hu1, congrArg Subtype.val hw1⟩
            · exact (hne (congrArg Subtype.val (hu1.trans hw1.symm))).elim
          · refine Or.inr ⟨fun heq ↦ hne (Subtype.ext heq), ?_⟩
            rcases hab' with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
            · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩ }
  have hGD : ((G.addEdge a b).induce (D : Set V)).IsMConnected :=
    (Iso.isMConnected_iff hisoD).mp hGD'
  have hcrossD : ∀ u ∈ D \ {a, b}, ∀ w ∈ Dᶜ, G.Adj u w → u = z ∧ w = v := by
    intro u hu w hw hadj
    obtain ⟨huD, huab⟩ := Finset.mem_sdiff.mp hu
    have hwD : w ∉ D := Finset.mem_compl.mp hw
    by_cases hwB : w ∈ B
    · have hwC : w ∈ C := (Finset.mem_union.mp (hCD_union.symm ▸ hwB)).resolve_right hwD
      have huC : u ∉ C := fun h ↦ huab (hCD_inter ▸ Finset.mem_inter.mpr ⟨h, huD⟩)
      exact (hno_cross_CD w hwC hwD u huD huC hadj.symm).elim
    · exact hcross u (hDsdiff_sub hu) w (Finset.mem_compl.mpr hwB) hadj
  -- External degree ≥ 2 at `a` and `b` in `Dᶜ`
  have hextD : ∀ r' : ↥(B : Set V),
      2 ≤ (((G.addEdge p q).induce (B : Set V)).neighborFinset r' ∩ (C' \ D')).card →
      2 ≤ (G.neighborFinset r'.1 ∩ Dᶜ).card := by
    intro r' h2
    by_cases hrp : r'.1 = p
    · exact hp_ext.trans (Finset.card_le_card (Finset.inter_subset_inter
        (by rw [hrp]) (Finset.compl_subset_compl.mpr hDsubB)))
    · by_cases hrq : r'.1 = q
      · exact hq_ext.trans (Finset.card_le_card (Finset.inter_subset_inter
          (by rw [hrq]) (Finset.compl_subset_compl.mpr hDsubB)))
      · refine h2.trans (Finset.card_le_card_of_injOn Subtype.val (fun u' hu' ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h))
        obtain ⟨hnbr, hCD⟩ := Finset.mem_inter.mp hu'
        have hadj : ((G.addEdge p q).induce (B : Set V)).Adj r' u' :=
          (SimpleGraph.mem_neighborFinset _ _ _).mp hnbr
        have hGadj : G.Adj r'.1 u'.1 := by
          rcases (G.addEdge_adj p q r'.1 u'.1).mp hadj with hG | ⟨_, hpair⟩
          · exact hG
          · rcases Sym2.eq_iff.mp hpair with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hrp h1).elim
            · exact (hrq h1).elim
        have hu'c : u'.1 ∈ Dᶜ := Finset.mem_compl.mpr fun huD ↦
          (Finset.mem_sdiff.mp hCD).2 (by
            obtain ⟨w', hw', hweq⟩ := Finset.mem_map.mp huD
            exact (Subtype.ext hweq.symm : u' = w') ▸ hw')
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r'.1 u'.1).mpr hGadj, hu'c⟩
  have ha_ext := hextD a' (hGB.two_le_card_nbrs_sdiff hsep)
  have hsep_sw : IsTwoSep ((G.addEdge p q).induce (B : Set V)) C' D' b' a' := by
    obtain ⟨h1, h2, h3', h4'', h5', h6⟩ := hsep
    exact ⟨h1, by rwa [Finset.pair_comm], h3'.symm, h4'', h5', h6⟩
  have hb_ext := hextD b' (hGB.two_le_card_nbrs_sdiff hsep_sw)
  have hD_P : P D.card :=
    ⟨D, a, b, z, rfl, hDsubB.trans hBsub, hDsdiff_sub.trans hBsdiff_sub,
      ⟨by omega, by omega, haD, hbD, hzD, hab, haz, hbz, hvD, hzv, hGD, hcrossD⟩, ha_ext, hb_ext⟩
  exact Nat.find_min hex hDlt hD_P

/-- A $2$-separation `(A, B, p, q)` of `K := G - ab` (with `K.IsMConnected`, `a ∈ A \ {p, q}`,
`b ∈ B \ {p, q}`) yields an `IsMPendant` `(B, p, q, b, a)` in `G`. -/
theorem isMPendant_of_twoSep_deleteEdge {G : SimpleGraph V} {a b : V} (hab : G.Adj a b)
    (hKM : (G.deleteEdges {s(a, b)}).IsMConnected)
    {A B : Finset V} {p q : V} (hsep : IsTwoSep (G.deleteEdges {s(a, b)}) A B p q)
    (haA : a ∈ A \ {p, q}) (hbB : b ∈ B \ {p, q}) :
    G.IsMPendant B p q b a := by
  classical
  let K := G.deleteEdges {s(a, b)}
  have ⟨hKA, hKB⟩ := hKM.cleave_twoSep hsep
  have hA4 : 4 ≤ A.card := by
    have := hKA.four_le_card; rwa [card_coe_set] at this
  have hB4 : 4 ≤ B.card := by
    have := hKB.four_le_card; rwa [card_coe_set] at this
  have hpq : p ≠ q := hsep.2.2.1
  have hAB_card : A.card + B.card = Fintype.card V + 2 := by
    have h1 := Finset.card_union_add_card_inter A B
    rw [hsep.1, hsep.2.1, Finset.card_univ, Finset.card_pair hpq] at h1; omega
  have hpB : p ∈ B := (Finset.mem_inter.mp (hsep.2.1.symm ▸ Finset.mem_insert_self p {q})).2
  have hqB : q ∈ B := (Finset.mem_inter.mp
    (hsep.2.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).2
  have hbB' : b ∈ B := (Finset.mem_sdiff.mp hbB).1
  have hpb : p ≠ b := fun h ↦ (Finset.mem_sdiff.mp hbB).2 (by simp [h])
  have hqb : q ≠ b := fun h ↦ (Finset.mem_sdiff.mp hbB).2 (by simp [h])
  have haB : a ∉ B := fun h ↦
    (Finset.mem_sdiff.mp haA).2 (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp haA).1, h⟩)
  have hGB : ((G.addEdge p q).induce (B : Set V)).IsMConnected :=
    hKB.of_le fun u w h ↦ by
      rcases (K.addEdge_adj p q u.1 w.1).mp h with h1 | ⟨hne, h2⟩
      · exact (G.addEdge_adj p q u.1 w.1).mpr (Or.inl (G.deleteEdges_le _ h1))
      · exact (G.addEdge_adj p q u.1 w.1).mpr (Or.inr ⟨hne, h2⟩)
  refine ⟨hB4, by omega, hpB, hqB, hbB', hpq, hpb, hqb, haB, hab.symm, hGB, ?_⟩
  intro x hx y hy hadj
  have hxB : x ∈ B := (Finset.mem_sdiff.mp hx).1
  have hxA : x ∉ A := fun h ↦ (Finset.mem_sdiff.mp hx).2 (hsep.2.1 ▸ Finset.mem_inter.mpr ⟨h, hxB⟩)
  have hyB : y ∉ B := Finset.mem_compl.mp hy
  have hyA : y ∈ A := (Finset.mem_union.mp (hsep.1.symm ▸ Finset.mem_univ y)).resolve_right hyB
  have hnotK : ¬ K.Adj y x := hsep.2.2.2.2.2 y hyA hyB x hxB hxA
  have heq : s(y, x) = s(a, b) := by
    by_contra hne; exact hnotK (deleteEdges_adj.mpr ⟨hadj.symm, hne⟩)
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact (haB hxB).elim

end MPendantCreation

end SimpleGraph
