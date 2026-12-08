module

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.PlanarJordan
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Thomassen's Contraction Lemma, $K_4$ Base Map, and Cyclic Minor Obstructions

This module establishes the graph-minor and finite-connectivity pillars for the existence of
genus-0 planar maps on finite 3-connected Wagner-planar graphs:

1. **Thomassen's Contraction Lemma (`SimpleGraph.exists_contractEdge_threeConnected`)**: every
   finite 3-connected graph on at least 5 vertices admits an edge `s(u, v)` whose contraction
   `G.contractEdge s(u, v)` remains 3-connected.
2. **Base case $K_4$ (`SimpleGraph.exists_isPlanarMap_of_threeConnected_card_le_four`)**: an
   explicit genus-0 tetrahedral rotation scheme on `completeGraph (Fin 4)`, yielding a planar map
   for every finite 3-connected graph on at most 4 vertices.
3. **Cyclic-order trichotomy and $K_5$ / $K_{3,3}$ minor constructions**: for two neighbor index
   sets `A, B ⊆ Fin n` (`|A|, |B| ≥ 2`) on a simple cycle `L` off an edge `s(x, y)`, either
   `|A ∩ B| ≥ 3` (yielding a $K_5$ minor), or `(A, B)` has an alternating 4-tuple (yielding a
   $K_{3,3}$ minor), or `A` and `B` separate into two complementary closed cyclic arcs.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Thomassen's Contraction Lemma -/

section ThomassenContraction

variable {V : Type*}

/-- Walking from a vertex in a component `c` of `G.induce Sᶜ` to a vertex outside `c` along a walk
avoiding `S \ {s}` must enter `s` from a vertex of `c`. -/
private lemma walk_exists_adj_in_comp_of_avoid_diff {G : SimpleGraph V} {S : Set V} {s : V}
    {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∉ S \ {s})
    (hu : u ∉ S) (hv : v ∉ S)
    (hne : (G.induce Sᶜ).connectedComponentMk ⟨u, hu⟩ ≠
      (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩) :
    ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w =
      (G.induce Sᶜ).connectedComponentMk ⟨u, hu⟩ ∧ G.Adj w.1 s := by
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c hab q ih =>
    have hb_not_diff : b ∉ S \ {s} := hp b (by simp [Walk.start_mem_support])
    by_cases hbs : b = s
    · subst hbs
      exact ⟨⟨a, hu⟩, rfl, hab⟩
    · have hbS : b ∉ S := fun hb ↦ hb_not_diff ⟨hb, hbs⟩
      have hreach_ab : (G.induce Sᶜ).Reachable ⟨a, hu⟩ ⟨b, hbS⟩ :=
        Adj.reachable (show (G.induce Sᶜ).Adj ⟨a, hu⟩ ⟨b, hbS⟩ from hab)
      have hmk_eq : (G.induce Sᶜ).connectedComponentMk ⟨a, hu⟩ =
          (G.induce Sᶜ).connectedComponentMk ⟨b, hbS⟩ :=
        ConnectedComponent.eq.mpr hreach_ab
      obtain ⟨w, hw, hadj⟩ := ih (fun x hx ↦ hp x (by simp [hx])) hbS hv (hmk_eq ▸ hne)
      exact ⟨w, hw.trans hmk_eq.symm, hadj⟩

/-- In a 3-connected graph, every vertex of a separator `S` of size at most 3 has a neighbor in
every connected component of `G.induce Sᶜ` when `G.induce Sᶜ` has at least two components. -/
lemma IsVertexConnected.exists_adj_of_threeSep {G : SimpleGraph V} (h3 : G.IsVertexConnected 3)
    {S : Set V} (hS : S.encard ≤ 3) {s : V} (hs : s ∈ S)
    {c d : (G.induce Sᶜ).ConnectedComponent} (hcd : c ≠ d) :
    ∃ w : (Sᶜ : Set V), (G.induce Sᶜ).connectedComponentMk w = c ∧ G.Adj s w.1 := by
  obtain ⟨u, rfl⟩ := c.exists_rep
  obtain ⟨v, rfl⟩ := d.exists_rep
  have hdiff_lt : (S \ {s}).encard < 3 := by
    have hadd : (S \ {s}).encard + 1 = S.encard := Set.encard_sdiff_singleton_add_one hs
    have hlt_top : (S \ {s}).encard ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at hadd
      have h3top : (⊤ : ENat) ≤ 3 := hadd ▸ hS
      exact (by decide : ¬ (⊤ : ENat) ≤ 3) h3top
    lift (S \ {s}).encard to ℕ using hlt_top with m hm
    rw [← hadd] at hS
    exact_mod_cast hS
  have hu' : u.1 ∉ S \ {s} := fun h ↦ u.2 h.1
  have hv' : v.1 ∉ S \ {s} := fun h ↦ v.2 h.1
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h3.isVertexReachable u.1 v.1)
    hdiff_lt hu' hv'
  obtain ⟨w, hw, hadj⟩ := walk_exists_adj_in_comp_of_avoid_diff p hp u.2 v.2 hcd
  exact ⟨w, hw, hadj.symm⟩

/-- Pushing a walk in `G.induce (contractProj e ⁻¹' T)ᶜ` to `(G.contractEdge e).induce Tᶜ`. -/
private lemma reachable_contractEdge_induce_of_walk {G : SimpleGraph V} {e : Sym2 V}
    {T : Set (Quotient (edgeSetoid e))} {u v : V} (p : G.Walk u v)
    (hp : ∀ x ∈ p.support, contractProj e x ∉ T) :
    ((G.contractEdge e).induce Tᶜ).Reachable
      ⟨contractProj e u, hp u (Walk.start_mem_support p)⟩
      ⟨contractProj e v, hp v (Walk.end_mem_support p)⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab q ih =>
    have haT : contractProj e a ∉ T := hp a (by simp)
    have hbT : contractProj e b ∉ T := hp b (by simp [Walk.start_mem_support])
    have htail := ih (fun x hx ↦ hp x (by simp [hx]))
    by_cases hEq : contractProj e a = contractProj e b
    · have hsub : (⟨contractProj e a, haT⟩ : (Tᶜ : Set _)) = ⟨contractProj e b, hbT⟩ :=
        Subtype.ext hEq
      exact hsub ▸ htail
    · have hadjH : ((G.contractEdge e).induce Tᶜ).Adj
          ⟨contractProj e a, haT⟩ ⟨contractProj e b, hbT⟩ :=
        contractEdge_adj_iff.mpr ⟨hEq, a, b, hab, rfl, rfl⟩
      exact hadjH.reachable.trans htail

/-- If contracting an edge `s(x, y)` in a finite 3-connected graph on ≥ 5 vertices destroys
3-connectivity, there is a vertex `z ∉ {x, y}` such that `{x, y, z}` separates `G`. -/
private lemma exists_threeSep_of_not_threeConnected_contractEdge [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Nat.card V) {x y : V} (hadj : G.Adj x y)
    (hnot : ¬ (G.contractEdge s(x, y)).IsVertexConnected 3) :
    ∃ z : V, z ≠ x ∧ z ≠ y ∧ ¬ (G.induce ({x, y, z}ᶜ : Set V)).Preconnected := by
  have hcardH : 4 ≤ Nat.card (Quotient (edgeSetoid s(x, y))) := by
    have h1 := hadj.natCard_quotient_edgeSetoid_add_one
    omega
  have h4H : (3 : ENat) + 1 ≤ ENat.card (Quotient (edgeSetoid s(x, y))) := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcardH
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT_lt, hT_disc⟩ := hnot h4H
  have hpre_disc : ¬ (G.induce (contractProj s(x, y) ⁻¹' T)ᶜ).Preconnected := by
    intro hpre
    apply hT_disc
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨v, rfl⟩ := Quotient.exists_rep c₂
    exact (hpre ⟨u, hc₁⟩ ⟨v, hc₂⟩).elim fun p ↦
      reachable_contractEdge_induce_of_walk
        (p.map (Embedding.induce (contractProj s(x, y) ⁻¹' T)ᶜ).toHom) fun w hw ↦ by
        simp only [Walk.support_map, List.mem_map] at hw
        obtain ⟨⟨w', hw'⟩, _, rfl⟩ := hw
        exact hw'
  have hπx_mem : contractProj s(x, y) x ∈ T := by
    by_contra hxT
    have hinj : Set.InjOn (contractProj s(x, y)) (contractProj s(x, y) ⁻¹' T) := by
      intro a ha b hb hab
      rcases contractProj_eq_iff.mp hab with rfl | hpair
      · rfl
      · exfalso
        have hax : a = x ∨ a = y := by
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hπa : contractProj s(x, y) a = contractProj s(x, y) x := by
          rcases hax with rfl | rfl
          · rfl
          · exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
        exact hxT (hπa ▸ ha)
    have hcard_pre : (contractProj s(x, y) ⁻¹' T).encard ≤ T.encard :=
      Set.encard_le_encard_of_injOn (Set.mapsTo_preimage (contractProj s(x, y)) T) hinj
    exact hpre_disc ((isVertexConnected_iff.mp h3).2 (hcard_pre.trans_lt hT_lt))
  have hdiff_ne : (T \ {contractProj s(x, y) x}).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hT_eq : T = {contractProj s(x, y) x} := by
      ext c
      constructor
      · intro hc
        by_contra hne
        have : c ∈ T \ {contractProj s(x, y) x} := ⟨hc, hne⟩
        rw [hemp] at this; exact this
      · intro hc; rw [Set.mem_singleton_iff.mp hc]; exact hπx_mem
    have hpre_eq : contractProj s(x, y) ⁻¹' T = {x, y} := by
      ext w
      simp only [Set.mem_preimage, hT_eq, Set.mem_singleton_iff, contractProj_eq_iff,
        Set.mem_insert_iff]
      constructor
      · rintro (rfl | hpair)
        · exact Or.inl rfl
        · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr Sym2.eq_swap
    have hlt3 : (contractProj s(x, y) ⁻¹' T).encard < 3 := by
      rw [hpre_eq]
      exact (Set.encard_insert_le {y} x).trans_lt (by rw [Set.encard_singleton]; decide)
    exact hpre_disc ((isVertexConnected_iff.mp h3).2 hlt3)
  obtain ⟨c, hcT, hcne⟩ := hdiff_ne
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  have hzx : z ≠ x := fun h ↦ hcne (congrArg (contractProj s(x, y)) h)
  have hzy : z ≠ y := fun h ↦ hcne (by
    subst h; exact contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap))
  have hne_xz : contractProj s(x, y) x ≠ contractProj s(x, y) z := fun h ↦ hcne h.symm
  have hT_le2 : T.encard ≤ 2 := Order.le_of_lt_add_one hT_lt
  have hT_eq : T = {contractProj s(x, y) x, contractProj s(x, y) z} := by
    ext t
    constructor
    · intro ht
      by_contra hnt
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnt
      have hsub : ({t, contractProj s(x, y) x, contractProj s(x, y) z} : Set _) ⊆ T :=
        Set.insert_subset ht (Set.insert_subset hπx_mem (Set.singleton_subset_iff.mpr hcT))
      have h3le : (3 : ENat) ≤ T.encard := by
        have h3eq : ({t, contractProj s(x, y) x, contractProj s(x, y) z} : Set _).encard = 3 := by
          rw [Set.encard_insert_of_notMem, Set.encard_pair hne_xz]
          · decide
          · simp [hnt.1, hnt.2]
        exact h3eq ▸ Set.encard_le_encard hsub
      exact (by decide : ¬ (3 : ENat) ≤ 2) (h3le.trans hT_le2)
    · intro ht
      rcases ht with rfl | rfl
      · exact hπx_mem
      · exact hcT
  have hpre_eq : contractProj s(x, y) ⁻¹' T = {x, y, z} := by
    ext w
    simp only [Set.mem_preimage, hT_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      contractProj_eq_iff]
    constructor
    · rintro ((rfl | hpair) | (rfl | hpair))
      · exact Or.inl rfl
      · rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases Sym2.eq_iff.mp hpair with ⟨_, hz'⟩ | ⟨_, hz'⟩
        · exact (hzy hz').elim
        · exact (hzx hz').elim
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr Sym2.eq_swap)
      · exact Or.inr (Or.inl rfl)
  exact ⟨z, hzx, hzy, hpre_eq ▸ hpre_disc⟩

/-- **Thomassen's Contraction Lemma**: every finite 3-connected simple graph on at least 5 vertices
contains an edge whose single-edge contraction remains 3-connected. -/
theorem exists_contractEdge_threeConnected [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (h5 : 5 ≤ Nat.card V) :
    ∃ u v : V, G.Adj u v ∧ (G.contractEdge s(u, v)).IsVertexConnected 3 := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ x y : V, G.Adj x y →
      ∃ z : V, z ≠ x ∧ z ≠ y ∧ ¬ (G.induce ({x, y, z}ᶜ : Set V)).Preconnected :=
    fun x y hadj ↦ exists_threeSep_of_not_threeConnected_contractEdge h3 h5 hadj (hnone x y hadj)
  -- Existence of at least one edge in a 3-connected graph
  have hex_edge : ∃ x y : V, G.Adj x y := by
    have hconn := h3.connected (by decide)
    have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, y, hxy⟩ := hnt
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact (hxy rfl).elim
    | cons hadj _ => exact ⟨_, _, hadj⟩
  let P : ℕ → Prop := fun k ↦
    ∃ (x y z : V), G.Adj x y ∧ z ≠ x ∧ z ≠ y ∧
      ∃ (c d : (G.induce ({x, y, z}ᶜ : Set V)).ConnectedComponent),
        c ≠ d ∧ Nat.card {v : ({x, y, z}ᶜ : Set V) |
          (G.induce ({x, y, z}ᶜ : Set V)).connectedComponentMk v = c} = k
  have hP_ex : ∃ k, P k := by
    obtain ⟨x, y, hadj⟩ := hex_edge
    obtain ⟨z, hzx, hzy, hdisc⟩ := hall x y hadj
    rw [Preconnected] at hdisc
    push Not at hdisc
    obtain ⟨u, v, hnr⟩ := hdisc
    refine ⟨_, x, y, z, hadj, hzx, hzy,
      (G.induce _).connectedComponentMk u, (G.induce _).connectedComponentMk v,
      fun heq ↦ hnr (ConnectedComponent.eq.mp heq), rfl⟩
  let hdec : DecidablePred P := Classical.decPred P
  obtain ⟨x, y, z, hxy, hzx, hzy, c, d, hcd, hcard_c⟩ := @Nat.find_spec P hdec hP_ex
  have hS3 : ({x, y, z} : Set V).encard ≤ 3 :=
    calc ({x, y, z} : Set V).encard
        ≤ ({y, z} : Set V).encard + 1 := Set.encard_insert_le _ _
      _ ≤ ({z} : Set V).encard + 1 + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
      _ = 3 := by simp [show (1 : ENat) + 1 + 1 = 3 from rfl]
  obtain ⟨w, hw_comp, hzw⟩ := h3.exists_adj_of_threeSep hS3
    (show z ∈ ({x, y, z} : Set V) by simp) hcd
  have hw_not : w.1 ≠ x ∧ w.1 ≠ y ∧ w.1 ≠ z := by
    have hwS : w.1 ∉ ({x, y, z} : Set V) := w.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hwS
    exact hwS
  obtain ⟨u, huz, huw, hdisc_u⟩ := hall z w.1 hzw
  let S' : Set V := {z, w.1, u}
  have hS'3 : S'.encard ≤ 3 :=
    calc ({z, w.1, u} : Set V).encard
        ≤ ({w.1, u} : Set V).encard + 1 := Set.encard_insert_le _ _
      _ ≤ ({u} : Set V).encard + 1 + 1 := add_le_add (Set.encard_insert_le _ _) le_rfl
      _ = 3 := by simp [show (1 : ENat) + 1 + 1 = 3 from rfl]
  -- `{x, y} \ {u}` is nonempty and lies in a single component `K` of `G.induce S'ᶜ`
  have hx_not_zw : x ≠ z ∧ x ≠ w.1 := ⟨hzx.symm, hw_not.1.symm⟩
  have hy_not_zw : y ≠ z ∧ y ≠ w.1 := ⟨hzy.symm, hw_not.2.1.symm⟩
  have hex_K : ∃ K : (G.induce S'ᶜ).ConnectedComponent,
      (∀ (hx' : x ∈ S'ᶜ), (G.induce S'ᶜ).connectedComponentMk ⟨x, hx'⟩ = K) ∧
      (∀ (hy' : y ∈ S'ᶜ), (G.induce S'ᶜ).connectedComponentMk ⟨y, hy'⟩ = K) := by
    by_cases hxu : x = u
    · have hyu : y ≠ u := fun h ↦ hxy.ne (hxu.trans h.symm)
      have hyS' : y ∈ S'ᶜ := by
        simp only [S', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hy_not_zw.1, hy_not_zw.2, hyu⟩
      refine ⟨(G.induce S'ᶜ).connectedComponentMk ⟨y, hyS'⟩, fun hx' ↦ ?_, fun _ ↦ rfl⟩
      exact (hx' (by simp [S', hxu])).elim
    · have hxS' : x ∈ S'ᶜ := by
        simp only [S', Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hx_not_zw.1, hx_not_zw.2, hxu⟩
      refine ⟨(G.induce S'ᶜ).connectedComponentMk ⟨x, hxS'⟩, fun _ ↦ rfl, fun hy' ↦ ?_⟩
      exact ConnectedComponent.eq.mpr
        (Adj.reachable (show (G.induce S'ᶜ).Adj ⟨y, hy'⟩ ⟨x, hxS'⟩ from hxy.symm))
  obtain ⟨K, hKx, hKy⟩ := hex_K
  -- Pick a component `c' ≠ K` of `G.induce S'ᶜ`
  have hex_c' : ∃ c' : (G.induce S'ᶜ).ConnectedComponent, c' ≠ K := by
    rw [Preconnected] at hdisc_u
    push Not at hdisc_u
    obtain ⟨a, b, hnr⟩ := hdisc_u
    by_cases ha : (G.induce S'ᶜ).connectedComponentMk a = K
    · exact ⟨(G.induce S'ᶜ).connectedComponentMk b, fun hb ↦
        hnr (ConnectedComponent.eq.mp (ha.trans hb.symm))⟩
    · exact ⟨(G.induce S'ᶜ).connectedComponentMk a, ha⟩
  obtain ⟨c', hc'K⟩ := hex_c'
  -- Every vertex in `c'` avoids `{x, y, z}`
  have hc'_avoid : ∀ t : (S'ᶜ : Set V), (G.induce S'ᶜ).connectedComponentMk t = c' →
      t.1 ∉ ({x, y, z} : Set V) := by
    intro t ht hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with htx | hty | htz
    · have hsub : t = ⟨x, htx ▸ t.2⟩ := Subtype.ext htx
      exact hc'K (ht.symm.trans (hsub ▸ hKx (htx ▸ t.2)))
    · have hsub : t = ⟨y, hty ▸ t.2⟩ := Subtype.ext hty
      exact hc'K (ht.symm.trans (hsub ▸ hKy (hty ▸ t.2)))
    · exact t.2 (by simp [S', htz])
  -- By 3-connectivity, `w` has a neighbor `v` in `c'`
  obtain ⟨v, hv_comp, hwv⟩ := h3.exists_adj_of_threeSep hS'3
    (show w.1 ∈ S' by simp [S']) hc'K
  have hv_avoid : v.1 ∉ ({x, y, z} : Set V) := hc'_avoid v hv_comp
  have hv_in_c : (G.induce ({x, y, z}ᶜ : Set V)).connectedComponentMk ⟨v.1, hv_avoid⟩ = c := by
    rw [← hw_comp]
    exact ConnectedComponent.eq.mpr (Adj.reachable
      (show (G.induce ({x, y, z}ᶜ : Set V)).Adj ⟨v.1, hv_avoid⟩ w from hwv.symm))
  -- Every vertex `t ∈ c'` is reachable from `v` inside `c'`, hence lies in `c`
  have hreach_sup : ∀ {a b : (S'ᶜ : Set V)} (q : (G.induce S'ᶜ).Walk a b) (m : (S'ᶜ : Set V)),
      m ∈ q.support → (G.induce S'ᶜ).Reachable a m := by
    intro a b q
    induction q with
    | nil => intro m hm; simp only [Walk.support_nil, List.mem_singleton] at hm; exact hm ▸ .rfl
    | cons hadj _ ih =>
      intro m hm
      simp only [Walk.support_cons, List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact .rfl
      · exact hadj.reachable.trans (ih m hm')
  have hc'_sub_c : ∀ t : (S'ᶜ : Set V), (G.induce S'ᶜ).connectedComponentMk t = c' →
      ∃ ht : t.1 ∈ ({x, y, z}ᶜ : Set V),
        (G.induce ({x, y, z}ᶜ : Set V)).connectedComponentMk ⟨t.1, ht⟩ = c := by
    intro t ht
    have ht_av : t.1 ∈ ({x, y, z}ᶜ : Set V) := hc'_avoid t ht
    refine ⟨ht_av, ?_⟩
    rw [← hv_in_c]
    obtain ⟨p⟩ := ConnectedComponent.eq.mp (ht.trans hv_comp.symm)
    refine ConnectedComponent.eq.mpr ⟨?_⟩
    exact (p.map (Embedding.induce S'ᶜ).toHom).induce ({x, y, z}ᶜ : Set V) fun a ha ↦ by
      simp only [Walk.support_map, List.mem_map] at ha
      obtain ⟨b, hb_sup, rfl⟩ := ha
      have hreach_tb : (G.induce S'ᶜ).Reachable t b := hreach_sup p b hb_sup
      exact hc'_avoid b ((ConnectedComponent.eq.mpr hreach_tb.symm).trans ht)
  -- Strictly smaller cardinality contradicts minimality of `Nat.find`
  let A' := {t : (S'ᶜ : Set V) | (G.induce S'ᶜ).connectedComponentMk t = c'}
  let A := {t : ({x, y, z}ᶜ : Set V) | (G.induce ({x, y, z}ᶜ : Set V)).connectedComponentMk t = c}
  let f : A' → A := fun ⟨t, ht⟩ ↦ ⟨⟨t.1, (hc'_sub_c t ht).1⟩, (hc'_sub_c t ht).2⟩
  have hf_inj : Function.Injective f := fun ⟨t₁, _⟩ ⟨t₂, _⟩ heq ↦
    Subtype.ext (Subtype.ext (congrArg (fun q : A ↦ q.1.1) heq))
  have hw_not_mem : ⟨w, hw_comp⟩ ∉ Set.range f := by
    rintro ⟨⟨t, _⟩, heq⟩
    have htw : t.1 = w.1 := congrArg (fun q : A ↦ q.1.1) heq
    exact t.2 (by simp [S', htw])
  have hlt_card : Nat.card A' < Nat.card A := by
    have hle : Nat.card (Set.range f) < Nat.card A := by
      have hss : Set.range f ⊂ Set.univ :=
        Set.ssubset_univ_iff.mpr fun huniv ↦ hw_not_mem (huniv ▸ Set.mem_univ _)
      have hfin : (Set.univ : Set A).Finite := Set.finite_univ
      have hnc := Set.ncard_lt_ncard hss hfin
      simpa [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card, Set.ncard_univ] using hnc
    rwa [Nat.card_congr (Equiv.ofInjective f hf_inj)]
  exact @Nat.find_min P hdec hP_ex _ (hcard_c ▸ hlt_card)
    ⟨z, w.1, u, hzw, huz, huw, c', K, hc'K, rfl⟩

end ThomassenContraction

/-! ### 2. Base Case: Explicit Genus-0 Planar Map on $K_4$ -/

section BaseCaseK4

/-- Cyclic next-neighbor table for the standard tetrahedral embedding of `K₄`. -/
def k4Next (u v : Fin 4) : Fin 4 :=
  match u.1, v.1 with
  | 0, 1 => 2 | 0, 2 => 3 | 0, 3 => 1
  | 1, 0 => 3 | 1, 3 => 2 | 1, 2 => 0
  | 2, 0 => 1 | 2, 1 => 3 | 2, 3 => 0
  | 3, 0 => 2 | 3, 2 => 1 | 3, 1 => 0
  | _, _ => v

@[simp]
lemma k4Next_ne_self {u v : Fin 4} (h : u ≠ v) : u ≠ k4Next u v := by
  fin_cases u <;> fin_cases v <;> simp_all [k4Next]

lemma k4Next_cubed (u v : Fin 4) : k4Next u (k4Next u (k4Next u v)) = v := by
  fin_cases u <;> fin_cases v <;> decide

private lemma k4Next_exhaustive (u v w : Fin 4) (hv : u ≠ v) (hw : u ≠ w) :
    w = v ∨ w = k4Next u v ∨ w = k4Next u (k4Next u v) := by
  revert hv hw
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- Local rotation permutation of darts on `completeGraph (Fin 4)` for the tetrahedron. -/
def k4RotPerm : Equiv.Perm (completeGraph (Fin 4)).Dart where
  toFun d := ⟨(d.fst, k4Next d.fst d.snd), k4Next_ne_self d.adj⟩
  invFun d := ⟨(d.fst, k4Next d.fst (k4Next d.fst d.snd)),
    k4Next_ne_self (k4Next_ne_self d.adj)⟩
  left_inv d := Dart.ext _ _ (Prod.ext rfl (k4Next_cubed d.fst d.snd))
  right_inv d := Dart.ext _ _ (Prod.ext rfl (k4Next_cubed d.fst d.snd))

/-- The tetrahedral rotation system on `completeGraph (Fin 4)`. -/
def k4RotationScheme : (completeGraph (Fin 4)).RotationScheme where
  rot := k4RotPerm
  fst_rot _ := rfl
  sameCycle_of_fst_eq {d₁ d₂} hfst := by
    rcases d₁ with ⟨⟨u₁, v₁⟩, h₁⟩
    rcases d₂ with ⟨⟨u₂, v₂⟩, h₂⟩
    dsimp only at hfst
    subst hfst
    rcases k4Next_exhaustive u₁ v₁ v₂ h₁ h₂ with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by rw [zpow_one]; rfl⟩
    · exact ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]; rfl⟩

/-- Opposite vertex of a tetrahedral face of `k4RotationScheme` (on raw pairs). -/
def k4FaceOppProd (p : Fin 4 × Fin 4) : Fin 4 :=
  match p.1.1, p.2.1 with
  | 0, 1 | 1, 3 | 3, 0 => 2
  | 0, 2 | 2, 1 | 1, 0 => 3
  | 0, 3 | 3, 2 | 2, 0 => 1
  | _, _ => 0

private def k4FaceNextProd (p : Fin 4 × Fin 4) : Fin 4 × Fin 4 :=
  (p.2, k4Next p.2 p.1)

private lemma k4FaceOppProd_next (u v : Fin 4) (h : u ≠ v) :
    k4FaceOppProd (k4FaceNextProd (u, v)) = k4FaceOppProd (u, v) := by
  revert h
  fin_cases u <;> fin_cases v <;> decide

private lemma k4Face_exhaustive (u₁ v₁ u₂ v₂ : Fin 4) (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂)
    (hopp : k4FaceOppProd (u₁, v₁) = k4FaceOppProd (u₂, v₂)) :
    (u₂, v₂) = (u₁, v₁) ∨ (u₂, v₂) = k4FaceNextProd (u₁, v₁) ∨
      (u₂, v₂) = k4FaceNextProd (k4FaceNextProd (u₁, v₁)) := by
  revert h1 h2 hopp
  fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> decide

/-- Opposite vertex of a tetrahedral face of `k4RotationScheme` (unique vertex of `Fin 4` absent
from the triangle face). -/
def k4FaceOpp (d : (completeGraph (Fin 4)).Dart) : Fin 4 := k4FaceOppProd d.toProd

private lemma k4FaceOpp_facePerm (d : (completeGraph (Fin 4)).Dart) :
    k4FaceOpp (k4RotationScheme.facePerm d) = k4FaceOpp d :=
  k4FaceOppProd_next d.fst d.snd d.adj

private lemma k4FaceOpp_sameCycle_iff (d₁ d₂ : (completeGraph (Fin 4)).Dart) :
    k4RotationScheme.facePerm.SameCycle d₁ d₂ ↔ k4FaceOpp d₁ = k4FaceOpp d₂ := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, k4FaceOpp_facePerm, ih]
    | pred n ih =>
      have h1 : k4FaceOpp ((k4RotationScheme.facePerm ^ (-↑n - 1 : ℤ)) d₁) =
          k4FaceOpp (k4RotationScheme.facePerm ((k4RotationScheme.facePerm ^ (-↑n - 1 : ℤ)) d₁)) :=
        (k4FaceOpp_facePerm _).symm
      rw [h1, ← Equiv.Perm.mul_apply, ← zpow_one_add, show (1 : ℤ) + (-↑n - 1) = -↑n by omega]
      exact ih
  · intro heq
    rcases d₁ with ⟨⟨u₁, v₁⟩, h₁⟩
    rcases d₂ with ⟨⟨u₂, v₂⟩, h₂⟩
    rcases k4Face_exhaustive u₁ v₁ u₂ v₂ h₁ h₂ heq with hp | hp | hp
    · exact ⟨0, Dart.ext _ _ hp.symm⟩
    · exact ⟨1, by rw [zpow_one]; exact Dart.ext _ _ hp.symm⟩
    · exact ⟨2, by
        rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, pow_two]
        exact Dart.ext _ _ hp.symm⟩

/-- The tetrahedral rotation system on `completeGraph (Fin 4)` is a genus-0 planar map. -/
theorem isPlanarMap_k4RotationScheme : k4RotationScheme.IsPlanarMap := by
  rw [isPlanarMap_iff]
  have hV : Nat.card (Fin 4) = 4 := by simp
  have hE : Nat.card (completeGraph (Fin 4)).edgeSet = 6 := by
    let eList : Fin 6 → (completeGraph (Fin 4)).edgeSet := fun i ↦
      match i.1 with
      | 0 => ⟨s(0, 1), by decide⟩ | 1 => ⟨s(0, 2), by decide⟩ | 2 => ⟨s(0, 3), by decide⟩
      | 3 => ⟨s(1, 2), by decide⟩ | 4 => ⟨s(1, 3), by decide⟩ | _ => ⟨s(2, 3), by decide⟩
    have hbij : Function.Bijective eList := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [eList]
      · induction e using Sym2.ind with
        | _ u v =>
          fin_cases u <;> fin_cases v
          · exact (he rfl).elim
          · exact ⟨0, Subtype.ext rfl⟩
          · exact ⟨1, Subtype.ext rfl⟩
          · exact ⟨2, Subtype.ext rfl⟩
          · exact ⟨0, Subtype.ext Sym2.eq_swap⟩
          · exact (he rfl).elim
          · exact ⟨3, Subtype.ext rfl⟩
          · exact ⟨4, Subtype.ext rfl⟩
          · exact ⟨1, Subtype.ext Sym2.eq_swap⟩
          · exact ⟨3, Subtype.ext Sym2.eq_swap⟩
          · exact (he rfl).elim
          · exact ⟨5, Subtype.ext rfl⟩
          · exact ⟨2, Subtype.ext Sym2.eq_swap⟩
          · exact ⟨4, Subtype.ext Sym2.eq_swap⟩
          · exact ⟨5, Subtype.ext Sym2.eq_swap⟩
          · exact (he rfl).elim
    rw [← Nat.card_congr (Equiv.ofBijective eList hbij), Nat.card_fin]
  have hF : permOrbitCount k4RotationScheme.facePerm = 4 := by
    let qMap : Quotient (Equiv.Perm.SameCycle.setoid k4RotationScheme.facePerm) → Fin 4 :=
      Quotient.lift k4FaceOpp fun d₁ d₂ hsc ↦ (k4FaceOpp_sameCycle_iff d₁ d₂).mp hsc
    have hbij : Function.Bijective qMap := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨d₁, rfl⟩ := Quotient.exists_rep q₁
        obtain ⟨d₂, rfl⟩ := Quotient.exists_rep q₂
        exact Quotient.sound ((k4FaceOpp_sameCycle_iff d₁ d₂).mpr hq)
      · fin_cases k
        · exact ⟨⟦⟨(1, 2), by decide⟩⟧, rfl⟩
        · exact ⟨⟦⟨(0, 3), by decide⟩⟧, rfl⟩
        · exact ⟨⟦⟨(0, 1), by decide⟩⟧, rfl⟩
        · exact ⟨⟦⟨(0, 2), by decide⟩⟧, rfl⟩
    rw [permOrbitCount_def, Nat.card_congr (Equiv.ofBijective qMap hbij), Nat.card_fin]
  have hiso : isoCount (completeGraph (Fin 4)) = 0 := by
    change Nat.card {v : Fin 4 // ∀ w, ¬ (completeGraph (Fin 4)).Adj v w} = 0
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨v, hv⟩ ↦ by
      fin_cases v
      · exact hv 1 (by decide)
      · exact hv 0 (by decide)
      · exact hv 0 (by decide)
      · exact hv 0 (by decide)⟩
  have hcomp : compCount (completeGraph (Fin 4)) = 1 := by
    change Nat.card (completeGraph (Fin 4)).ConnectedComponent = 1
    have hconn : (completeGraph (Fin 4)).Connected := by
      rw [connected_iff]
      refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
      by_cases huv : u = v
      · exact huv ▸ Reachable.rfl
      · exact Adj.reachable huv
    have hsub : Subsingleton (completeGraph (Fin 4)).ConnectedComponent :=
      ⟨fun c₁ c₂ ↦ by
        obtain ⟨u, rfl⟩ := c₁.exists_rep
        obtain ⟨v, rfl⟩ := c₂.exists_rep
        exact ConnectedComponent.eq.mpr (hconn u v)⟩
    exact @Nat.card_unique _ ⟨(completeGraph (Fin 4)).connectedComponentMk 0⟩ hsub
  change (Nat.card (Fin 4) : ℤ) - (Nat.card (completeGraph (Fin 4)).edgeSet : ℤ) +
    ((permOrbitCount k4RotationScheme.facePerm + isoCount (completeGraph (Fin 4)) : ℕ) : ℤ) =
    2 * (compCount (completeGraph (Fin 4)) : ℤ)
  rw [hV, hE, hF, hiso, hcomp]
  norm_num

/-- Every finite 3-connected graph on at most 4 vertices is isomorphic to `K₄` and therefore
admits a genus-0 planar map. -/
theorem exists_isPlanarMap_of_threeConnected_card_le_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (h3 : G.IsVertexConnected 3) (h4 : Nat.card V ≤ 4) :
    ∃ R : G.RotationScheme, R.IsPlanarMap := by
  have hge4 : 4 ≤ Nat.card V := h3.add_one_le_natCard
  have hcard : Nat.card V = 4 := by omega
  have htop : G = ⊤ := by
    ext u v
    simp only [top_adj]
    refine ⟨fun h ↦ h.ne, fun huv ↦ ?_⟩
    by_contra hnot
    let S : Set V := ({u, v} : Set V)ᶜ
    have hS_lt : S.encard < 3 := by
      have hcompl : S.encard + ({u, v} : Set V).encard = ENat.card V := by
        rw [← Set.encard_union_eq disjoint_compl_left, Set.compl_union_self, Set.encard_univ]
      rw [Set.encard_pair huv, ENat.card_eq_coe_natCard, hcard] at hcompl
      have hS_eq : S.encard = 2 := by
        have hfin : S.encard ≠ ⊤ := fun htop ↦ by
          rw [htop, top_add] at hcompl; exact (by decide : (⊤ : ENat) ≠ 4) hcompl
        lift S.encard to ℕ using hfin with m
        norm_cast at hcompl ⊢; omega
      rw [hS_eq]; decide
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h3.isVertexReachable u v)
      hS_lt (by simp [S]) (by simp [S])
    cases p with
    | nil => exact huv rfl
    | @cons _ w _ haw q =>
      have hw : w ∈ ({u, v} : Set V) := not_not.mp (hp w (by simp [Walk.start_mem_support]))
      rcases hw with rfl | rfl
      · exact haw.ne rfl
      · exact hnot haw
  let eV : V ≃ Fin 4 := Finite.equivFinOfCardEq hcard
  let eG : completeGraph (Fin 4) ≃g G :=
    { toEquiv := eV.symm
      map_rel_iff' := fun {a b} ↦ by
        rw [htop]; simp only [top_adj, eV.symm.injective.ne_iff] }
  exact ⟨eG.mapRotationScheme k4RotationScheme,
    (eG.isPlanarMap_mapRotationScheme (R := k4RotationScheme)).mpr isPlanarMap_k4RotationScheme⟩

end BaseCaseK4

/-! ### 3. Cyclic-Order Trichotomy and $K_5$ / $K_{3,3}$ Minor Obstructions -/

section CyclicTrichotomy

/-- Closed cyclic interval from `p` to `q` in `Fin n` (inclusive of both endpoints `p` and `q`). -/
def InCyclicArc (n : ℕ) (p q i : Fin n) : Prop :=
  (i.1 + n - p.1) % n ≤ (q.1 + n - p.1) % n

lemma inCyclicArc_iff (n : ℕ) (p q i : Fin n) :
    InCyclicArc n p q i ↔ (i.1 + n - p.1) % n ≤ (q.1 + n - p.1) % n := Iff.rfl

lemma inCyclicArc_iff_of_lt {n : ℕ} {p q i : Fin n} (hpq : p < q) :
    InCyclicArc n p q i ↔ p ≤ i ∧ i ≤ q := by
  have hqp : (q.1 + n - p.1) % n = q.1 - p.1 := by
    rw [show q.1 + n - p.1 = (q.1 - p.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  unfold InCyclicArc
  rw [hqp]
  by_cases hpi : p.1 ≤ i.1
  · have hip : (i.1 + n - p.1) % n = i.1 - p.1 := by
      rw [show i.1 + n - p.1 = (i.1 - p.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hip]
    constructor <;> intro h <;> simp only [Fin.le_def] at h ⊢ <;> omega
  · have hip : (i.1 + n - p.1) % n = i.1 + n - p.1 := Nat.mod_eq_of_lt (by omega)
    rw [hip]
    constructor <;> intro h <;> simp only [Fin.le_def] at h ⊢ <;> omega

lemma inCyclicArc_iff_of_gt {n : ℕ} {p q i : Fin n} (hqp : q < p) :
    InCyclicArc n p q i ↔ p ≤ i ∨ i ≤ q := by
  have hqp' : (q.1 + n - p.1) % n = q.1 + n - p.1 := Nat.mod_eq_of_lt (by omega)
  unfold InCyclicArc
  rw [hqp']
  by_cases hpi : p.1 ≤ i.1
  · have hip : (i.1 + n - p.1) % n = i.1 - p.1 := by
      rw [show i.1 + n - p.1 = (i.1 - p.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hip]
    constructor <;> intro h <;> simp only [Fin.le_def] at h ⊢ <;> omega
  · have hip : (i.1 + n - p.1) % n = i.1 + n - p.1 := Nat.mod_eq_of_lt (by omega)
    rw [hip]
    constructor <;> intro h <;> simp only [Fin.le_def] at h ⊢ <;> omega

/-- **Cyclic-Order Trichotomy**: given two subsets `A, B ⊆ Fin n` (`|A|, |B| ≥ 2`), either they
share 3 elements, or they contain an alternating 4-tuple, or they lie in complementary closed
cyclic arcs `[p, q]` and `[q, p]` with `p ≠ q`. -/
theorem cyclic_split_or_obstruction {n : ℕ} (A B : Finset (Fin n))
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) :
    (∃ i₁ i₂ i₃ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧
      i₁ ∈ A ∩ B ∧ i₂ ∈ A ∩ B ∧ i₃ ∈ A ∩ B) ∨
    (∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
      ((i₁ ∈ A ∧ i₂ ∈ B ∧ i₃ ∈ A ∧ i₄ ∈ B) ∨ (i₁ ∈ B ∧ i₂ ∈ A ∧ i₃ ∈ B ∧ i₄ ∈ A))) ∨
    (∃ p q : Fin n, p ≠ q ∧
      (∀ i ∈ A, InCyclicArc n p q i) ∧ (∀ j ∈ B, InCyclicArc n q p j)) := by
  by_cases h3 : 3 ≤ (A ∩ B).card
  · -- Case 1: `|A ∩ B| ≥ 3`
    left
    have hAB_ne : (A ∩ B).Nonempty := Finset.card_pos.mp (by omega)
    let i₁ := (A ∩ B).min' hAB_ne
    have hi₁_mem : i₁ ∈ A ∩ B := Finset.min'_mem _ hAB_ne
    have h1_card : 2 ≤ ((A ∩ B).erase i₁).card := by
      rw [Finset.card_erase_of_mem hi₁_mem]; omega
    have h1_ne : ((A ∩ B).erase i₁).Nonempty := Finset.card_pos.mp (by omega)
    let i₂ := ((A ∩ B).erase i₁).min' h1_ne
    have hi₂_e : i₂ ∈ (A ∩ B).erase i₁ := Finset.min'_mem _ h1_ne
    have hi₂_mem : i₂ ∈ A ∩ B := (Finset.mem_erase.mp hi₂_e).2
    have h12 : i₁ < i₂ := lt_of_le_of_ne (Finset.min'_le _ _ hi₂_mem)
      (Finset.mem_erase.mp hi₂_e).1.symm
    have h2_card : 1 ≤ (((A ∩ B).erase i₁).erase i₂).card := by
      rw [Finset.card_erase_of_mem hi₂_e]; omega
    have h2_ne : (((A ∩ B).erase i₁).erase i₂).Nonempty := Finset.card_pos.mp (by omega)
    let i₃ := (((A ∩ B).erase i₁).erase i₂).min' h2_ne
    have hi₃_e2 : i₃ ∈ ((A ∩ B).erase i₁).erase i₂ := Finset.min'_mem _ h2_ne
    have hi₃_e1 : i₃ ∈ (A ∩ B).erase i₁ := (Finset.mem_erase.mp hi₃_e2).2
    have hi₃_mem : i₃ ∈ A ∩ B := (Finset.mem_erase.mp hi₃_e1).2
    have h23 : i₂ < i₃ := lt_of_le_of_ne (Finset.min'_le _ _ hi₃_e1)
      (Finset.mem_erase.mp hi₃_e2).1.symm
    exact ⟨i₁, i₂, i₃, h12, h23, hi₁_mem, hi₂_mem, hi₃_mem⟩
  · -- Now `|A ∩ B| ≤ 2`
    by_cases halt : ∃ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ < i₄ ∧
        ((i₁ ∈ A ∧ i₂ ∈ B ∧ i₃ ∈ A ∧ i₄ ∈ B) ∨ (i₁ ∈ B ∧ i₂ ∈ A ∧ i₃ ∈ B ∧ i₄ ∈ A))
    · exact Or.inr (Or.inl halt)
    · right; right
      have hnoABAB : ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
          i₁ ∈ A → i₂ ∈ B → i₃ ∈ A → i₄ ∈ B → False :=
        fun i₁ i₂ i₃ i₄ h12 h23 h34 ha1 hb2 ha3 hb4 ↦
          halt ⟨i₁, i₂, i₃, i₄, h12, h23, h34, Or.inl ⟨ha1, hb2, ha3, hb4⟩⟩
      have hnoBABA : ∀ i₁ i₂ i₃ i₄ : Fin n, i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
          i₁ ∈ B → i₂ ∈ A → i₃ ∈ B → i₄ ∈ A → False :=
        fun i₁ i₂ i₃ i₄ h12 h23 h34 hb1 ha2 hb3 ha4 ↦
          halt ⟨i₁, i₂, i₃, i₄, h12, h23, h34, Or.inr ⟨hb1, ha2, hb3, ha4⟩⟩
      have hcard_le2 : (A ∩ B).card ≤ 2 := by omega
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
      let aMin := A.min' hA_ne
      let aMax := A.max' hA_ne
      let bMin := B.min' hB_ne
      let bMax := B.max' hB_ne
      have haMin_lt_max : aMin < aMax := by
        by_contra hge
        have heq : aMin = aMax := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem A hA_ne))
          (le_of_not_gt hge)
        have hsub : A ⊆ {aMin} := fun x hx ↦ Finset.mem_singleton.mpr
          (le_antisymm (heq ▸ Finset.le_max' A x hx) (Finset.min'_le A x hx))
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton aMin).le
        omega
      have hbMin_lt_max : bMin < bMax := by
        by_contra hge
        have heq : bMin = bMax := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem B hB_ne))
          (le_of_not_gt hge)
        have hsub : B ⊆ {bMin} := fun x hx ↦ Finset.mem_singleton.mpr
          (le_antisymm (heq ▸ Finset.le_max' B x hx) (Finset.min'_le B x hx))
        have := (Finset.card_le_card hsub).trans (Finset.card_singleton bMin).le
        omega
      -- Subcase A: no element of `B` lies strictly inside `(aMin, aMax)`
      by_cases hB_in_A : ∃ b ∈ B, aMin < b ∧ b < aMax
      · -- Subcase B: no element of `A` lies strictly inside `(bMin, bMax)`
        by_cases hA_in_B : ∃ a ∈ A, bMin < a ∧ a < bMax
        · -- Both intervals overlap strictly; check all elements in the overlap
          obtain ⟨b₀, hb₀B, hab₀, hb₀a⟩ := hB_in_A
          obtain ⟨a₀, ha₀A, hba₀, ha₀b⟩ := hA_in_B
          -- Check if `aMin < bMin` or `bMin < aMin` or `aMin = bMin`
          by_cases hlt1 : aMin < bMin
          · -- `aMin < bMin`: can `aMax < bMax`? No, else `aMin < bMin < aMax < bMax` (ABAB)!
            have hba_max : bMax ≤ aMax := by
              by_contra hgt
              have hlt2 : aMax < bMax := lt_of_not_ge hgt
              by_cases hbMin_lt : bMin < aMax
              · exact hnoABAB aMin bMin aMax bMax hlt1 hbMin_lt hlt2
                  (Finset.min'_mem A hA_ne) (Finset.min'_mem B hB_ne)
                  (Finset.max'_mem A hA_ne) (Finset.max'_mem B hB_ne)
              · exact (lt_irrefl b₀) ((lt_of_lt_of_le hb₀a (le_of_not_gt hbMin_lt)).trans_le
                  (Finset.min'_le B b₀ hb₀B))
            -- So `aMin < bMin < bMax ≤ aMax`; `a₀ ∈ (bMin, bMax)` gives ABAB!
            exact (hnoABAB aMin bMin a₀ bMax hlt1 hba₀ ha₀b
              (Finset.min'_mem A hA_ne) (Finset.min'_mem B hB_ne)
              ha₀A (Finset.max'_mem B hB_ne)).elim
          · by_cases hlt2 : bMin < aMin
            · -- Symmetric: `bMin < aMin`
              have hab_max : aMax ≤ bMax := by
                by_contra hgt
                have hlt3 : bMax < aMax := lt_of_not_ge hgt
                by_cases haMin_lt : aMin < bMax
                · exact hnoBABA bMin aMin bMax aMax hlt2 haMin_lt hlt3
                    (Finset.min'_mem B hB_ne) (Finset.min'_mem A hA_ne)
                    (Finset.max'_mem B hB_ne) (Finset.max'_mem A hA_ne)
                · exact (lt_irrefl a₀) ((lt_of_lt_of_le ha₀b (le_of_not_gt haMin_lt)).trans_le
                    (Finset.min'_le A a₀ ha₀A))
              exact (hnoBABA bMin aMin b₀ aMax hlt2 hab₀ hb₀a
                (Finset.min'_mem B hB_ne) (Finset.min'_mem A hA_ne)
                hb₀B (Finset.max'_mem A hA_ne)).elim
            · -- `aMin = bMin` (`∈ A ∩ B`)!
              have hmin_eq : aMin = bMin := le_antisymm (le_of_not_gt hlt2) (le_of_not_gt hlt1)
              have hmin_AB : aMin ∈ A ∩ B :=
                Finset.mem_inter.mpr ⟨Finset.min'_mem A hA_ne, hmin_eq ▸ Finset.min'_mem B hB_ne⟩
              -- Now check if all of `A \ {aMin}` < all of `B \ {aMin}` or vice versa
              by_cases horder : ∀ a ∈ A, aMin < a → ∀ b ∈ B, aMin < b → a ≤ b
              · -- `A \ {aMin}` precedes `B \ {aMin}`: take `p = aMin`, `q = aMax`
                refine ⟨aMin, aMax, haMin_lt_max.ne, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
                · exact (inCyclicArc_iff_of_lt haMin_lt_max).mpr
                    ⟨Finset.min'_le A i hi, Finset.le_max' A i hi⟩
                · rw [inCyclicArc_iff_of_gt haMin_lt_max]
                  by_cases hj0 : j = aMin
                  · exact Or.inr (hj0 ▸ le_rfl)
                  · have hltj : aMin < j :=
                      lt_of_le_of_ne (hmin_eq ▸ Finset.min'_le B j hj) (Ne.symm hj0)
                    exact Or.inl (horder aMax (Finset.max'_mem A hA_ne) haMin_lt_max j hj hltj)
              · by_cases horder' : ∀ b ∈ B, aMin < b → ∀ a ∈ A, aMin < a → b ≤ a
                · -- `B \ {aMin}` precedes `A \ {aMin}`: take `p = bMax`, `q = aMin`
                  have hltbm : aMin < bMax := hmin_eq ▸ hbMin_lt_max
                  refine ⟨bMax, aMin, hltbm.ne', fun i hi ↦ ?_, fun j hj ↦ ?_⟩
                  · rw [inCyclicArc_iff_of_gt hltbm]
                    by_cases hi0 : i = aMin
                    · exact Or.inr (hi0 ▸ le_rfl)
                    · have hlti : aMin < i :=
                        lt_of_le_of_ne (Finset.min'_le A i hi) (Ne.symm hi0)
                      exact Or.inl (horder' bMax (Finset.max'_mem B hB_ne) hltbm i hi hlti)
                  · exact (inCyclicArc_iff_of_lt hltbm).mpr
                      ⟨hmin_eq ▸ Finset.min'_le B j hj, Finset.le_max' B j hj⟩
                · -- Both fail: there are `a₁ > b₁ > aMin` AND `b₂ > a₂ > aMin`
                  push Not at horder horder'
                  obtain ⟨a₁, ha₁A, hlt_a1, b₁, hb₁B, hlt_b1, hb1_lt_a1⟩ := horder
                  obtain ⟨b₂, hb₂B, hlt_b2, a₂, ha₂A, hlt_a2, ha2_lt_b2⟩ := horder'
                  exfalso
                  -- Compare `a₁` with `b₂` and `b₁` with `a₂`
                  rcases lt_trichotomy a₁ b₂ with h1 | rfl | h1
                  · exact hnoABAB aMin b₁ a₁ b₂ hlt_b1 hb1_lt_a1 h1
                      (Finset.min'_mem A hA_ne) hb₁B ha₁A hb₂B
                  · -- `a₁ = b₂ ∈ A ∩ B`
                    rcases lt_trichotomy b₁ a₂ with h2 | rfl | h2
                    · exact hnoABAB aMin b₁ a₂ a₁ hlt_b1 h2 ha2_lt_b2
                        (Finset.min'_mem A hA_ne) hb₁B ha₂A hb₂B
                    · -- `b₁ = a₂ ∈ A ∩ B`, so `{aMin, b₁, a₁} ⊆ A ∩ B`, contradicting `≤ 2`!
                      have hsub : ({aMin, b₁, a₁} : Finset (Fin n)) ⊆ A ∩ B := by
                        intro t ht
                        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                        rcases ht with rfl | rfl | rfl
                        · exact hmin_AB
                        · exact Finset.mem_inter.mpr ⟨ha₂A, hb₁B⟩
                        · exact Finset.mem_inter.mpr ⟨ha₁A, hb₂B⟩
                      have hcard3 : ({aMin, b₁, a₁} : Finset (Fin n)).card = 3 := by
                        rw [Finset.card_insert_of_notMem, Finset.card_pair hb1_lt_a1.ne]
                        simp [hlt_b1.ne, hlt_a1.ne]
                      have := (Finset.card_le_card hsub).trans hcard_le2
                      omega
                    · exact hnoBABA aMin a₂ b₁ a₁ hlt_a2 h2 hb1_lt_a1
                        (hmin_eq ▸ Finset.min'_mem B hB_ne) ha₂A hb₁B ha₁A
                  · exact hnoBABA aMin a₂ b₂ a₁ hlt_a2 ha2_lt_b2 h1
                      (hmin_eq ▸ Finset.min'_mem B hB_ne) ha₂A hb₂B ha₁A
        · -- No element of `A` lies strictly inside `(bMin, bMax)`! Take `p = bMax`, `q = bMin`
          push Not at hA_in_B
          refine ⟨bMax, bMin, hbMin_lt_max.ne', fun i hi ↦ ?_, fun j hj ↦ ?_⟩
          · rw [inCyclicArc_iff_of_gt hbMin_lt_max]
            by_cases hlt : bMin < i
            · exact Or.inl (hA_in_B i hi hlt)
            · exact Or.inr (le_of_not_gt hlt)
          · exact (inCyclicArc_iff_of_lt hbMin_lt_max).mpr
              ⟨Finset.min'_le B j hj, Finset.le_max' B j hj⟩
      · -- No element of `B` lies strictly inside `(aMin, aMax)`! Take `p = aMin`, `q = aMax`
        push Not at hB_in_A
        refine ⟨aMin, aMax, haMin_lt_max.ne, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · exact (inCyclicArc_iff_of_lt haMin_lt_max).mpr
            ⟨Finset.min'_le A i hi, Finset.le_max' A i hi⟩
        · rw [inCyclicArc_iff_of_gt haMin_lt_max]
          by_cases hlt : aMin < j
          · exact Or.inl (hB_in_A j hj hlt)
          · exact Or.inr (le_of_not_gt hlt)

/-- Half-open cyclic arc `[a, b)` of vertices on a list `L` (for `a ≠ b : Fin L.length`). -/
def cycleHalfOpen {V : Type*} (L : List V) (a b : Fin L.length) : Set V :=
  {v | ∃ (t : ℕ), t < (b.1 + L.length - a.1) % L.length ∧
    v = L[(a.1 + t) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.1) a.2))}

private lemma cycleHalfOpen_len_pos {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    0 < (b.1 + n - a.1) % n := by
  have hne : a.1 ≠ b.1 := fun h ↦ hab (Fin.ext h)
  by_cases hlt : a.1 < b.1
  · rw [show b.1 + n - a.1 = (b.1 - a.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma start_mem_cycleHalfOpen {V : Type*} {L : List V} {a b : Fin L.length}
    (hab : a ≠ b) : L[a.1]'a.2 ∈ cycleHalfOpen L a b :=
  ⟨0, cycleHalfOpen_len_pos hab, by simp [Nat.mod_eq_of_lt a.2]⟩

private lemma cycleHalfOpen_connected {V : Type*} {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {a b : Fin L.length} (hab : a ≠ b) :
    (G.induce (cycleHalfOpen L a b)).Connected := by
  have hlen_pos : 0 < (b.1 + L.length - a.1) % L.length := cycleHalfOpen_len_pos hab
  have hmem : ∀ (t : ℕ) (ht : t < (b.1 + L.length - a.1) % L.length),
      L[(a.1 + t) % L.length]'(Nat.mod_lt _ (by omega)) ∈ cycleHalfOpen L a b :=
    fun t ht ↦ ⟨t, ht, rfl⟩
  have hreach0 : ∀ (t : ℕ) (ht : t < (b.1 + L.length - a.1) % L.length),
      (G.induce (cycleHalfOpen L a b)).Reachable
        ⟨L[(a.1 + 0) % L.length]'(Nat.mod_lt _ (by omega)), hmem 0 hlen_pos⟩
        ⟨L[(a.1 + t) % L.length]'(Nat.mod_lt _ (by omega)), hmem t ht⟩ := by
    intro t
    induction t with
    | zero => intro _; exact Reachable.rfl
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      let k := (a.1 + t) % L.length
      have hk : k < L.length := Nat.mod_lt _ (by omega)
      have hk1 : (k + 1) % L.length = (a.1 + (t + 1)) % L.length := by
        dsimp [k]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      have hadj : G.Adj (L[k]'hk) (L[(a.1 + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega))) :=
        cycleEdgeSet_subset_edgeSet hcl hnd hlen
          ⟨(L[k]'hk, L[(a.1 + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega))),
            ⟨k, hk, Prod.ext rfl (by simp only [hk1])⟩, rfl⟩
      exact hprev.trans (Adj.reachable (show (G.induce (cycleHalfOpen L a b)).Adj _ _ from hadj))
  rw [connected_iff]
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨_, hmem 0 hlen_pos⟩⟩⟩
  obtain ⟨t₁, ht₁, rfl⟩ := hu
  obtain ⟨t₂, ht₂, rfl⟩ := hv
  exact (hreach0 t₁ ht₁).symm.trans (hreach0 t₂ ht₂)

private lemma cycleHalfOpen_adj_next {V : Type*} {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {a b c : Fin L.length} (hab : a ≠ b) (hbc : b ≠ c) :
    ∃ u ∈ cycleHalfOpen L a b, ∃ v ∈ cycleHalfOpen L b c, G.Adj u v := by
  let m := (b.1 + L.length - a.1) % L.length
  have hm_pos : 0 < m := cycleHalfOpen_len_pos hab
  let u := L[(a.1 + (m - 1)) % L.length]'(Nat.mod_lt _ (by omega))
  have hu : u ∈ cycleHalfOpen L a b := ⟨m - 1, by omega, rfl⟩
  have hv : L[b.1]'b.2 ∈ cycleHalfOpen L b c := start_mem_cycleHalfOpen hbc
  have hk1 : ((a.1 + (m - 1)) % L.length + 1) % L.length = b.1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.sub_add_cancel hm_pos]
    dsimp [m]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    by_cases hlt : a.1 < b.1
    · rw [show a.1 + (b.1 + L.length - a.1) = b.1 + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.2]
    · rw [show a.1 + (b.1 + L.length - a.1) = b.1 + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt b.2]
  have hadj : G.Adj u (L[b.1]'b.2) :=
    cycleEdgeSet_subset_edgeSet hcl hnd hlen
      ⟨(u, L[b.1]'b.2), ⟨(a.1 + (m - 1)) % L.length, Nat.mod_lt _ (by omega),
        Prod.ext rfl (by simp only [hk1])⟩, rfl⟩
  exact ⟨u, hu, L[b.1]'b.2, hv, hadj⟩

private lemma mem_cycleHalfOpen_iff_of_lt {V : Type*} {L : List V}
    {a b : Fin L.length} (hab : a < b) {v : V} :
    v ∈ cycleHalfOpen L a b ↔ ∃ k, ∃ hk : k < L.length, a.1 ≤ k ∧ k < b.1 ∧ v = L[k]'hk := by
  have hm : (b.1 + L.length - a.1) % L.length = b.1 - a.1 := by
    rw [show b.1 + L.length - a.1 = (b.1 - a.1) + L.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hm] at ht
    refine ⟨a.1 + t, by omega, by omega, by omega, ?_⟩
    simp only [Nat.mod_eq_of_lt (show a.1 + t < L.length by omega)]
  · rintro ⟨k, hk, hak, hkb, rfl⟩
    refine ⟨k - a.1, by rw [hm]; omega, ?_⟩
    simp only [Nat.add_sub_cancel' hak, Nat.mod_eq_of_lt hk]

private lemma mem_cycleHalfOpen_iff_of_gt {V : Type*} {L : List V}
    {a b : Fin L.length} (hba : b < a) {v : V} :
    v ∈ cycleHalfOpen L a b ↔
      ∃ k, ∃ hk : k < L.length, (a.1 ≤ k ∨ k < b.1) ∧ v = L[k]'hk := by
  have hm : (b.1 + L.length - a.1) % L.length = b.1 + L.length - a.1 :=
    Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hm] at ht
    by_cases hlt : a.1 + t < L.length
    · exact ⟨a.1 + t, hlt, Or.inl (by omega), by simp only [Nat.mod_eq_of_lt hlt]⟩
    · refine ⟨a.1 + t - L.length, by omega, Or.inr (by omega), ?_⟩
      congr 1
      have hmod : (a.1 + t) % L.length = ((a.1 + t - L.length) + L.length) % L.length :=
        congrArg (· % L.length) (by omega)
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨k, hk, hord, rfl⟩
    rcases hord with hge | hlt
    · refine ⟨k - a.1, by rw [hm]; omega, ?_⟩
      simp only [Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt hk]
    · refine ⟨L.length - a.1 + k, by rw [hm]; omega, ?_⟩
      congr 1
      have hmod : (a.1 + (L.length - a.1 + k)) % L.length = (k + L.length) % L.length :=
        congrArg (· % L.length) (by omega)
      rw [hmod, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

private lemma cycleHalfOpen_subset_mem {V : Type*} {L : List V} {a b : Fin L.length}
    {v : V} (hv : v ∈ cycleHalfOpen L a b) : v ∈ L := by
  obtain ⟨t, _, rfl⟩ := hv
  exact List.getElem_mem _

private lemma connected_singleton_induce {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  rw [connected_iff]
  exact ⟨Preconnected.of_subsingleton, ⟨⟨x, Set.mem_singleton x⟩⟩⟩

/-- Three common neighbors of `x` and `y` on a simple cycle `L` avoiding `{x, y}` with `G.Adj x y`
yield a `K₅` minor of `G`. -/
theorem isMinor_completeGraph_fin5_of_cycle_common_triple {V : Type*} {G : SimpleGraph V}
    {L : List V} (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {x y : V} (hxy : G.Adj x y) (hxL : x ∉ L) (hyL : y ∉ L)
    {i₁ i₂ i₃ : Fin L.length} (h12 : i₁ < i₂) (h23 : i₂ < i₃)
    (hx1 : G.Adj x (L[i₁.1]'i₁.2)) (hx2 : G.Adj x (L[i₂.1]'i₂.2)) (hx3 : G.Adj x (L[i₃.1]'i₃.2))
    (hy1 : G.Adj y (L[i₁.1]'i₁.2)) (hy2 : G.Adj y (L[i₂.1]'i₂.2)) (hy3 : G.Adj y (L[i₃.1]'i₃.2)) :
    IsMinor (completeGraph (Fin 5)) G := by
  let B : Fin 5 → Set V := fun k ↦
    match k.1 with
    | 0 => {x}
    | 1 => {y}
    | 2 => cycleHalfOpen L i₁ i₂
    | 3 => cycleHalfOpen L i₂ i₃
    | _ => cycleHalfOpen L i₃ i₁
  have h13 : i₁ < i₃ := h12.trans h23
  have hdisj_arc : ∀ (S₁ S₂ : Set V),
      (∀ v ∈ S₁, ∀ w ∈ S₂, v ≠ w) → Disjoint S₁ S₂ :=
    fun S₁ S₂ h ↦ Set.disjoint_left.mpr fun v hv1 hv2 ↦ h v hv1 v hv2 rfl
  refine ⟨B, fun k ↦ ?_, fun k ↦ ?_, fun a b hab ↦ ?_, fun {a b} hab ↦ ?_⟩
  · fin_cases k
    · exact Set.singleton_nonempty x
    · exact Set.singleton_nonempty y
    · exact ⟨_, start_mem_cycleHalfOpen h12.ne⟩
    · exact ⟨_, start_mem_cycleHalfOpen h23.ne⟩
    · exact ⟨_, start_mem_cycleHalfOpen h13.ne'⟩
  · fin_cases k
    · exact connected_singleton_induce G x
    · exact connected_singleton_induce G y
    · exact cycleHalfOpen_connected hcl hnd hlen h12.ne
    · exact cycleHalfOpen_connected hcl hnd hlen h23.ne
    · exact cycleHalfOpen_connected hcl hnd hlen h13.ne'
  · have hd23 : Disjoint (cycleHalfOpen L i₁ i₂) (cycleHalfOpen L i₂ i₃) := by
      rw [Set.disjoint_left]; intro v hv1 hv2
      obtain ⟨k₁, _, _, hlt1, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h12).mp hv1
      obtain ⟨k₂, _, hge2, _, heq⟩ := (mem_cycleHalfOpen_iff_of_lt h23).mp hv2
      have := hnd.getElem_inj_iff.mp heq; omega
    have hd24 : Disjoint (cycleHalfOpen L i₁ i₂) (cycleHalfOpen L i₃ i₁) := by
      rw [Set.disjoint_left]; intro v hv1 hv2
      obtain ⟨k₁, _, hge1, hlt1, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h12).mp hv1
      obtain ⟨k₂, _, hord, heq⟩ := (mem_cycleHalfOpen_iff_of_gt h13).mp hv2
      have := hnd.getElem_inj_iff.mp heq; omega
    have hd34 : Disjoint (cycleHalfOpen L i₂ i₃) (cycleHalfOpen L i₃ i₁) := by
      rw [Set.disjoint_left]; intro v hv1 hv2
      obtain ⟨k₁, _, hge1, hlt1, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h23).mp hv1
      obtain ⟨k₂, _, hord, heq⟩ := (mem_cycleHalfOpen_iff_of_gt h13).mp hv2
      have := hnd.getElem_inj_iff.mp heq; omega
    have hdx : ∀ S : Set V, (∀ v ∈ S, v ∈ L) → Disjoint ({x} : Set V) S :=
      fun S hS ↦ Set.disjoint_singleton_left.mpr fun hxS ↦ hxL (hS x hxS)
    have hdy : ∀ S : Set V, (∀ v ∈ S, v ∈ L) → Disjoint ({y} : Set V) S :=
      fun S hS ↦ Set.disjoint_singleton_left.mpr fun hyS ↦ hyL (hS y hyS)
    fin_cases a <;> fin_cases b <;> simp only [B]
    · exact (hab rfl).elim
    · exact Set.disjoint_singleton.mpr hxy.ne
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact Set.disjoint_singleton.mpr hxy.ne'
    · exact (hab rfl).elim
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact (hab rfl).elim
    · exact hd23
    · exact hd24
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd23.symm
    · exact (hab rfl).elim
    · exact hd34
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd24.symm
    · exact hd34.symm
    · exact (hab rfl).elim
  · have h23_adj := cycleHalfOpen_adj_next hcl hnd hlen h12.ne h23.ne
    have h34_adj := cycleHalfOpen_adj_next hcl hnd hlen h23.ne h13.ne'
    have h42_adj := cycleHalfOpen_adj_next hcl hnd hlen h13.ne' h12.ne
    have sym_adj : ∀ {S₁ S₂ : Set V},
        (∃ u ∈ S₁, ∃ v ∈ S₂, G.Adj u v) → ∃ u ∈ S₂, ∃ v ∈ S₁, G.Adj u v :=
      fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩
    fin_cases a <;> fin_cases b <;> simp only [B]
    · exact (hab rfl).elim
    · exact ⟨x, rfl, y, rfl, hxy⟩
    · exact ⟨x, rfl, _, start_mem_cycleHalfOpen h12.ne, hx1⟩
    · exact ⟨x, rfl, _, start_mem_cycleHalfOpen h23.ne, hx2⟩
    · exact ⟨x, rfl, _, start_mem_cycleHalfOpen h13.ne', hx3⟩
    · exact ⟨y, rfl, x, rfl, hxy.symm⟩
    · exact (hab rfl).elim
    · exact ⟨y, rfl, _, start_mem_cycleHalfOpen h12.ne, hy1⟩
    · exact ⟨y, rfl, _, start_mem_cycleHalfOpen h23.ne, hy2⟩
    · exact ⟨y, rfl, _, start_mem_cycleHalfOpen h13.ne', hy3⟩
    · exact ⟨_, start_mem_cycleHalfOpen h12.ne, x, rfl, hx1.symm⟩
    · exact ⟨_, start_mem_cycleHalfOpen h12.ne, y, rfl, hy1.symm⟩
    · exact (hab rfl).elim
    · exact h23_adj
    · exact sym_adj h42_adj
    · exact ⟨_, start_mem_cycleHalfOpen h23.ne, x, rfl, hx2.symm⟩
    · exact ⟨_, start_mem_cycleHalfOpen h23.ne, y, rfl, hy2.symm⟩
    · exact sym_adj h23_adj
    · exact (hab rfl).elim
    · exact h34_adj
    · exact ⟨_, start_mem_cycleHalfOpen h13.ne', x, rfl, hx3.symm⟩
    · exact ⟨_, start_mem_cycleHalfOpen h13.ne', y, rfl, hy3.symm⟩
    · exact h42_adj
    · exact sym_adj h34_adj
    · exact (hab rfl).elim

/-- An alternating 4-tuple `(i₁ < i₂ < i₃ < i₄)` of neighbors of `x` (`i₁, i₃`) and `y` (`i₂, i₄`)
on a simple cycle `L` avoiding `{x, y}` with `G.Adj x y` yields a `K₃,₃` minor of `G`. -/
theorem isMinor_completeBipartiteGraph_fin3_of_cycle_alternating {V : Type*} {G : SimpleGraph V}
    {L : List V} (hcl : G.IsClosedSeqWalk L) (hnd : L.Nodup) (hlen : 3 ≤ L.length)
    {x y : V} (hxy : G.Adj x y) (hxL : x ∉ L) (hyL : y ∉ L)
    {i₁ i₂ i₃ i₄ : Fin L.length} (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄)
    (hx1 : G.Adj x (L[i₁.1]'i₁.2)) (hy2 : G.Adj y (L[i₂.1]'i₂.2))
    (hx3 : G.Adj x (L[i₃.1]'i₃.2)) (hy4 : G.Adj y (L[i₄.1]'i₄.2)) :
    IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  -- Left part: `{x}`, `[i₂, i₃)`, `[i₄, i₁)`; Right part: `{y}`, `[i₁, i₂)`, `[i₃, i₄)`
  let A₁ := cycleHalfOpen L i₁ i₂
  let A₂ := cycleHalfOpen L i₂ i₃
  let A₃ := cycleHalfOpen L i₃ i₄
  let A₄ := cycleHalfOpen L i₄ i₁
  have h14 : i₁ < i₄ := (h12.trans h23).trans h34
  let B : Fin 3 ⊕ Fin 3 → Set V := fun s ↦
    match s with
    | Sum.inl k => match k.1 with | 0 => {x} | 1 => A₂ | _ => A₄
    | Sum.inr k => match k.1 with | 0 => {y} | 1 => A₁ | _ => A₃
  have hdx : ∀ S : Set V, (∀ v ∈ S, v ∈ L) → Disjoint ({x} : Set V) S :=
    fun S hS ↦ Set.disjoint_singleton_left.mpr fun hxS ↦ hxL (hS x hxS)
  have hdy : ∀ S : Set V, (∀ v ∈ S, v ∈ L) → Disjoint ({y} : Set V) S :=
    fun S hS ↦ Set.disjoint_singleton_left.mpr fun hyS ↦ hyL (hS y hyS)
  have hd12 : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨k₁, _, _, hlt, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h12).mp hv1
    obtain ⟨k₂, _, hge, _, heq⟩ := (mem_cycleHalfOpen_iff_of_lt h23).mp hv2
    have := hnd.getElem_inj_iff.mp heq; omega
  have hd13 : Disjoint A₁ A₃ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨k₁, _, _, hlt, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h12).mp hv1
    obtain ⟨k₂, _, hge, _, heq⟩ := (mem_cycleHalfOpen_iff_of_lt h34).mp hv2
    have := hnd.getElem_inj_iff.mp heq; omega
  have hd14 : Disjoint A₁ A₄ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨k₁, _, hge, hlt, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h12).mp hv1
    obtain ⟨k₂, _, hord, heq⟩ := (mem_cycleHalfOpen_iff_of_gt h14).mp hv2
    have := hnd.getElem_inj_iff.mp heq; omega
  have hd23 : Disjoint A₂ A₃ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨k₁, _, _, hlt, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h23).mp hv1
    obtain ⟨k₂, _, hge, _, heq⟩ := (mem_cycleHalfOpen_iff_of_lt h34).mp hv2
    have := hnd.getElem_inj_iff.mp heq; omega
  have hd24 : Disjoint A₂ A₄ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨k₁, _, hge, hlt, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h23).mp hv1
    obtain ⟨k₂, _, hord, heq⟩ := (mem_cycleHalfOpen_iff_of_gt h14).mp hv2
    have := hnd.getElem_inj_iff.mp heq; omega
  have hd34 : Disjoint A₃ A₄ := by
    rw [Set.disjoint_left]; intro v hv1 hv2
    obtain ⟨k₁, _, hge, hlt, rfl⟩ := (mem_cycleHalfOpen_iff_of_lt h34).mp hv1
    obtain ⟨k₂, _, hord, heq⟩ := (mem_cycleHalfOpen_iff_of_gt h14).mp hv2
    have := hnd.getElem_inj_iff.mp heq; omega
  have h12_adj := cycleHalfOpen_adj_next hcl hnd hlen h12.ne h23.ne
  have h23_adj := cycleHalfOpen_adj_next hcl hnd hlen h23.ne h34.ne
  have h34_adj := cycleHalfOpen_adj_next hcl hnd hlen h34.ne h14.ne'
  have h41_adj := cycleHalfOpen_adj_next hcl hnd hlen h14.ne' h12.ne
  have sym_adj : ∀ {S₁ S₂ : Set V},
      (∃ u ∈ S₁, ∃ v ∈ S₂, G.Adj u v) → ∃ u ∈ S₂, ∃ v ∈ S₁, G.Adj u v :=
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.symm⟩
  refine ⟨B, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_, fun {s t} hst ↦ ?_⟩
  · rcases s with k | k <;> fin_cases k
    · exact Set.singleton_nonempty x
    · exact ⟨_, start_mem_cycleHalfOpen h23.ne⟩
    · exact ⟨_, start_mem_cycleHalfOpen h14.ne'⟩
    · exact Set.singleton_nonempty y
    · exact ⟨_, start_mem_cycleHalfOpen h12.ne⟩
    · exact ⟨_, start_mem_cycleHalfOpen h34.ne⟩
  · rcases s with k | k <;> fin_cases k
    · exact connected_singleton_induce G x
    · exact cycleHalfOpen_connected hcl hnd hlen h23.ne
    · exact cycleHalfOpen_connected hcl hnd hlen h14.ne'
    · exact connected_singleton_induce G y
    · exact cycleHalfOpen_connected hcl hnd hlen h12.ne
    · exact cycleHalfOpen_connected hcl hnd hlen h34.ne
  · rcases s with a | a <;> fin_cases a <;> rcases t with b | b <;> fin_cases b <;>
      simp only [B]
    · exact (hst rfl).elim
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact Set.disjoint_singleton.mpr hxy.ne
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdx _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact (hst rfl).elim
    · exact hd24
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd12.symm
    · exact hd23
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd24.symm
    · exact (hst rfl).elim
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd14.symm
    · exact hd34.symm
    · exact Set.disjoint_singleton.mpr hxy.ne'
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact (hst rfl).elim
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact hdy _ fun _ ↦ cycleHalfOpen_subset_mem
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd12
    · exact hd14
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact (hst rfl).elim
    · exact hd13
    · exact (hdx _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd23.symm
    · exact hd34
    · exact (hdy _ fun _ ↦ cycleHalfOpen_subset_mem).symm
    · exact hd13.symm
    · exact (hst rfl).elim
  · rcases s with a | a <;> rcases t with b | b <;>
      simp only [completeBipartiteGraph_adj] at hst
    · simp at hst
    · fin_cases a <;> fin_cases b <;> simp only [B]
      · exact ⟨x, rfl, y, rfl, hxy⟩
      · exact ⟨x, rfl, _, start_mem_cycleHalfOpen h12.ne, hx1⟩
      · exact ⟨x, rfl, _, start_mem_cycleHalfOpen h34.ne, hx3⟩
      · exact ⟨_, start_mem_cycleHalfOpen h23.ne, y, rfl, hy2.symm⟩
      · exact sym_adj h12_adj
      · exact h23_adj
      · exact ⟨_, start_mem_cycleHalfOpen h14.ne', y, rfl, hy4.symm⟩
      · exact h41_adj
      · exact sym_adj h34_adj
    · fin_cases a <;> fin_cases b <;> simp only [B]
      · exact ⟨y, rfl, x, rfl, hxy.symm⟩
      · exact ⟨y, rfl, _, start_mem_cycleHalfOpen h23.ne, hy2⟩
      · exact ⟨y, rfl, _, start_mem_cycleHalfOpen h14.ne', hy4⟩
      · exact ⟨_, start_mem_cycleHalfOpen h12.ne, x, rfl, hx1.symm⟩
      · exact h12_adj
      · exact sym_adj h41_adj
      · exact ⟨_, start_mem_cycleHalfOpen h34.ne, x, rfl, hx3.symm⟩
      · exact sym_adj h23_adj
      · exact h34_adj
    · simp at hst

end CyclicTrichotomy

end SimpleGraph
