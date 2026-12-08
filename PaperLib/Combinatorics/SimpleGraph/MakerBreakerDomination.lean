module

public import PaperLib.Combinatorics.Domination.MakerBreaker
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# Maker–Breaker Domination Games: Pairing, Disjoint Unions, and Products

Structural strategy theorems and exact graph-operation formulas for the Maker–Breaker domination
game on canonical `SimpleGraph` carriers, proved in Lean with standard axioms on top of
`PaperLib.Combinatorics.Domination.MakerBreaker`.

## Main declarations

- **Generalized pairing strategy**: `SimpleGraph.stallerTurnDomWinsIn_of_isMatching`,
  `SimpleGraph.dominatorWinsIn_of_isMatching`,
  `SimpleGraph.mbdSecondNumber_le_of_isPerfectMatching`,
  `SimpleGraph.mbdOutcome_eq_D_of_isPerfectMatching`.
- **Disjoint unions**: `SimpleGraph.isStallerWinningSet_sum_iff`,
  `SimpleGraph.mbdNumber_add_mbdNumber_le_sum`, `SimpleGraph.mbdNumber_sum_le_min`,
  `SimpleGraph.max_le_mbdSecondNumber_sum`, `SimpleGraph.mbdSecondNumber_sum_le`,
  `SimpleGraph.GameOutcome.combine`, `SimpleGraph.mbdOutcome_sum_eq_S_of_or`,
  `SimpleGraph.mbdOutcome_sum_eq_S_of_N`, `SimpleGraph.mbdOutcome_sum_eq_D`,
  `SimpleGraph.mbdOutcome_sum_eq_N`, `SimpleGraph.mbdOutcome_sum`,
  `SimpleGraph.mbdOutcome_sigmaGraph_eq_D`.
- **Cartesian products and benchmarks**: `SimpleGraph.stallerTurnDomWinsIn_boxProd_left`,
  `SimpleGraph.mbdSecondNumber_boxProd_le_left`, `SimpleGraph.mbdSecondNumber_boxProd_le_right`,
  `SimpleGraph.mbdOutcome_boxProd_eq_D`, `SimpleGraph.mbdNumber_of_isEmpty`,
  `SimpleGraph.mbdSecondNumber_of_isEmpty`, `SimpleGraph.mbdOutcome_of_isEmpty`,
  `SimpleGraph.mbdNumber_of_unique`, `SimpleGraph.mbdSecondNumber_of_unique`,
  `SimpleGraph.smbdNumber_of_unique`, `SimpleGraph.smbdSecondNumber_of_unique`,
  `SimpleGraph.mbdOutcome_of_unique`, `SimpleGraph.mbd_bot_fin_one`,
  `SimpleGraph.mbdSecondNumber_pathGraph_two`, `SimpleGraph.mbdNumber_pathGraph_two`,
  `SimpleGraph.mbdOutcome_pathGraph_two`, `SimpleGraph.mbdOutcome_sum_bot_fin_one`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. The Generalized Pairing Strategy -/

section PairingStrategy
variable {V : Type*}

private lemma not_isStallerWinningSet_of_matching_cover {G : SimpleGraph V} {X Y : Set V}
    {M : G.Subgraph} (hXY : Disjoint X Y)
    (hverts : M.verts ⊆ (X ∪ Y)ᶜ) (hdom : (M.verts)ᶜ ⊆ G.setClosedNeighborSet X) :
    ¬ G.IsStallerWinningSet Y := by
  rintro ⟨v, hv⟩
  have hvY : v ∈ Y := hv (G.self_mem_closedNeighborSet v)
  rcases (G.mem_setClosedNeighborSet X v).mp (hdom fun hm ↦ hverts hm (Or.inr hvY)) with
    hvX | ⟨x, hxX, hadj⟩
  · exact hXY.le_bot ⟨hvX, hvY⟩
  · exact hXY.le_bot ⟨hxX, hv (Or.inr hadj.symm)⟩

private lemma not_isStallerWinningSet_insert_of_matching_cover {G : SimpleGraph V} {X Y : Set V}
    {M : G.Subgraph} {s : V} (hXY : Disjoint X Y) (hs : s ∉ X ∪ Y) (hM : M.IsMatching)
    (hverts : M.verts ⊆ (X ∪ Y)ᶜ) (hdom : (M.verts)ᶜ ⊆ G.setClosedNeighborSet X) :
    ¬ G.IsStallerWinningSet (insert s Y) := by
  rintro ⟨v, hv⟩
  by_cases hvM : v ∈ M.verts
  · obtain ⟨w, hvw, _⟩ := hM hvM
    have hv_eq : v = s := (hv (G.self_mem_closedNeighborSet v)).resolve_right
      fun hvY ↦ hverts hvM (Or.inr hvY)
    have hw_eq : w = s := (hv (Or.inr (M.adj_sub hvw))).resolve_right
      fun hwY ↦ hverts (M.edge_vert hvw.symm) (Or.inr hwY)
    exact (M.adj_sub hvw).ne (hv_eq.trans hw_eq.symm)
  · rcases (G.mem_setClosedNeighborSet X v).mp (hdom hvM) with hvX | ⟨x, hxX, hadj⟩
    · exact (hv (G.self_mem_closedNeighborSet v)).elim
        (fun hvs ↦ hs (Or.inl (hvs ▸ hvX))) (fun hvY ↦ hXY.le_bot ⟨hvX, hvY⟩)
    · exact (hv (Or.inr hadj.symm)).elim
        (fun hxs ↦ hs (Or.inl (hxs ▸ hxX))) (fun hxY ↦ hXY.le_bot ⟨hxX, hxY⟩)

private lemma deleteVerts_pair_isMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {d w : V} (hdw : M.Adj d w) :
    (M.deleteVerts ({d, w} : Set V)).IsMatching := by
  intro u hu
  simp only [Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hu
  obtain ⟨z, huz, huniq⟩ := hM hu.1
  have hzd : z ≠ d := fun h ↦ hu.2.2 (hM.eq_of_adj_left hdw (h ▸ huz).symm).symm
  have hzw : z ≠ w := fun h ↦ hu.2.1 (hM.eq_of_adj_left hdw.symm (h ▸ huz).symm).symm
  refine ⟨z, ?_, fun y hy ↦ huniq y hy.2.2⟩
  simp [hu.1, hu.2.1, hu.2.2, M.edge_vert huz.symm, hzd, hzw, huz]

private lemma deleteVerts_pair_edgeSet {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {d w : V} (hdw : M.Adj d w) :
    (M.deleteVerts ({d, w} : Set V)).edgeSet = M.edgeSet \ {s(d, w)} := by
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [Subgraph.mem_edgeSet, Subgraph.deleteVerts_adj, Set.mem_sdiff,
      Set.mem_singleton_iff, Set.mem_insert_iff, Sym2.eq_iff]
    refine ⟨fun ⟨_, hxdw, _, _, hxy⟩ ↦
      ⟨hxy, fun h ↦ h.elim (fun h1 ↦ hxdw (Or.inl h1.1)) fun h2 ↦ hxdw (Or.inr h2.1)⟩, ?_⟩
    rintro ⟨hxy, hne⟩; refine ⟨M.edge_vert hxy, ?_, M.edge_vert hxy.symm, ?_, hxy⟩
    · rintro (rfl | rfl)
      · exact hne (Or.inl ⟨rfl, (hM.eq_of_adj_left hdw hxy).symm⟩)
      · exact hne (Or.inr ⟨rfl, (hM.eq_of_adj_left hdw.symm hxy).symm⟩)
    · rintro (rfl | rfl)
      · exact hne (Or.inr ⟨(hM.eq_of_adj_left hdw hxy.symm).symm, rfl⟩)
      · exact hne (Or.inl ⟨(hM.eq_of_adj_left hdw.symm hxy.symm).symm, rfl⟩)

/-- **Generalized Pairing Strategy (S-turn)**: if `M` is a matching of `G` in `(X ∪ Y)ᶜ` with
`(M.verts)ᶜ ⊆ G.setClosedNeighborSet X`, Dominator wins on Staller's turn in `|E(M)|` moves. -/
theorem stallerTurnDomWinsIn_of_isMatching [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : Disjoint X Y) (M : G.Subgraph) (hM : M.IsMatching)
    (hverts : M.verts ⊆ (X ∪ Y)ᶜ) (hdom : (M.verts)ᶜ ⊆ G.setClosedNeighborSet X) :
    G.StallerTurnDomWinsIn M.edgeSet.ncard X Y := by
  generalize hm : M.edgeSet.ncard = m
  induction m generalizing X Y M with
  | zero =>
    have hempty : M.verts = ∅ := by
      ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hv
      obtain ⟨w, hvw, _⟩ := hM hv
      have hmem_vw : s(v, w) ∈ M.edgeSet := hvw
      have hne : M.edgeSet.ncard ≠ 0 := Set.ncard_ne_zero_of_mem hmem_vw
      exact hne hm
    rw [hempty, Set.compl_empty] at hdom
    exact Or.inl ((G.isDominatingSet_iff_setClosedNeighborSet_eq_univ X).mpr
      (Set.eq_univ_of_univ_subset hdom))
  | succ k ih =>
    by_cases hXdom : G.IsDominatingSet X
    · exact Or.inl hXdom
    · have hY := not_isStallerWinningSet_of_matching_cover hXY hverts hdom
      have he_ne : M.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      refine Or.inr ⟨hY, exists_notMem_union_of_not_dom_not_staller hXdom hY, fun s hs ↦ ?_⟩
      have hYs := not_isStallerWinningSet_insert_of_matching_cover hXY hs hM hverts hdom
      have hex_pair : ∃ d w : V, M.Adj d w ∧ d ≠ s ∧ (s ∈ M.verts → w = s) := by
        by_cases hsM : s ∈ M.verts
        · obtain ⟨d, hsd, _⟩ := hM hsM
          exact ⟨d, s, hsd.symm, (M.adj_sub hsd.symm).ne, fun _ ↦ rfl⟩
        · obtain ⟨e, he⟩ := he_ne; induction e using Sym2.ind with
          | _ d w =>
            exact ⟨d, w, he, fun hds ↦ hsM (hds ▸ M.edge_vert he), fun hsM' ↦ absurd hsM' hsM⟩
      obtain ⟨d, w, hdw, hds, hws⟩ := hex_pair
      have hd_un : d ∉ X ∪ insert s Y := by
        rintro (hdX | rfl | hdY)
        · exact hverts (M.edge_vert hdw) (Or.inl hdX)
        · exact hds rfl
        · exact hverts (M.edge_vert hdw) (Or.inr hdY)
      let M' := M.deleteVerts ({d, w} : Set V)
      have hXY' : Disjoint (insert d X) (insert s Y) :=
        Set.disjoint_insert_left.mpr ⟨fun hm' ↦ hd_un (Or.inr hm'),
          Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩⟩
      have hverts' : M'.verts ⊆ (insert d X ∪ insert s Y)ᶜ := by
        intro u hu hmem
        simp only [M', Subgraph.deleteVerts_verts, Set.mem_sdiff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hu
        rcases hmem with (rfl | huX) | (rfl | huY)
        · exact hu.2.1 rfl
        · exact hverts hu.1 (Or.inl huX)
        · exact hu.2.2 (hws hu.1).symm
        · exact hverts hu.1 (Or.inr huY)
      have hdom' : (M'.verts)ᶜ ⊆ G.setClosedNeighborSet (insert d X) := by
        intro u hu
        simp only [M', Subgraph.deleteVerts_verts, Set.mem_compl_iff, Set.mem_sdiff,
          Set.mem_insert_iff, Set.mem_singleton_iff, not_and, not_not] at hu
        by_cases huM : u ∈ M.verts
        · rcases hu huM with rfl | rfl
          · exact (G.mem_setClosedNeighborSet _ _).mpr (Or.inl (Set.mem_insert u X))
          · exact (G.mem_setClosedNeighborSet _ _).mpr
              (Or.inr ⟨d, Set.mem_insert d X, M.adj_sub hdw⟩)
        · exact (G.mem_setClosedNeighborSet _ _).mpr <|
            ((G.mem_setClosedNeighborSet X u).mp (hdom huM)).imp
              (Set.mem_insert_of_mem d) fun ⟨x, hxX, hadj⟩ ↦
                ⟨x, Set.mem_insert_of_mem d hxX, hadj⟩
      have hm' : M'.edgeSet.ncard = k := by
        have hmem_e : s(d, w) ∈ M.edgeSet := hdw
        rw [show M'.edgeSet = M.edgeSet \ {s(d, w)} from deleteVerts_pair_edgeSet hM hdw,
          Set.ncard_sdiff_singleton_of_mem hmem_e, hm]; omega
      exact Or.inr ⟨hYs, d, hd_un, ih hXY' M' (deleteVerts_pair_isMatching hM hdw)
        hverts' hdom' hm'⟩

/-- **Generalized Pairing Strategy (D-turn)**: if `M` is a matching of `G` in `(X ∪ Y)ᶜ` with
`(M.verts)ᶜ ⊆ G.setClosedNeighborSet X`, Dominator wins on Dominator's turn in `|E(M)|` moves. -/
theorem dominatorWinsIn_of_isMatching [Finite V] {G : SimpleGraph V} {X Y : Set V}
    (hXY : Disjoint X Y) (M : G.Subgraph) (hM : M.IsMatching)
    (hverts : M.verts ⊆ (X ∪ Y)ᶜ) (hdom : (M.verts)ᶜ ⊆ G.setClosedNeighborSet X) :
    G.DominatorWinsIn M.edgeSet.ncard X Y :=
  (stallerTurnDomWinsIn_of_isMatching hXY M hM hverts hdom).to_dominatorWinsIn

/-- Perfect-matching upper bound $\gamma_{\mathrm{MB}}'(G) \le |E(M)|$. -/
theorem mbdSecondNumber_le_of_isPerfectMatching [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : G.mbdSecondNumber ≤ ↑M.edgeSet.ncard := by
  rw [mbdSecondNumber_le_natCast_iff]
  refine stallerTurnDomWinsIn_of_isMatching disjoint_bot_left M hM.1 (by simp) ?_
  rw [hM.2.verts_eq_univ, Set.compl_univ]; exact Set.empty_subset _

/-- Every finite graph admitting a perfect matching has Maker–Breaker domination outcome
$\mathcal{D}$. -/
theorem mbdOutcome_eq_D_of_isPerfectMatching [Finite V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) : G.mbdOutcome = .D := by
  let _ := Fintype.ofFinite V
  exact (G.mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top).mpr
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (mbdSecondNumber_le_of_isPerfectMatching hM))

end PairingStrategy

/-! ### 2. Disjoint Union Outcome and MBD-Number Bounds -/

section DisjointUnion
variable {V W : Type*}

/-- Staller wins on `G ⊕g H` iff Staller wins on `G` or on `H`. -/
@[simp] theorem isStallerWinningSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) : (G ⊕g H).IsStallerWinningSet S ↔
      G.IsStallerWinningSet (Sum.inl ⁻¹' S) ∨ H.IsStallerWinningSet (Sum.inr ⁻¹' S) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u | w, hsub⟩
    · exact Or.inl ⟨u, fun u' hu' ↦ hsub (hu'.imp (congrArg Sum.inl) (sum_adj_inl (H := H)).mpr)⟩
    · exact Or.inr ⟨w, fun w' hw' ↦ hsub (hw'.imp (congrArg Sum.inr) (sum_adj_inr (G := G)).mpr)⟩
  · rintro (⟨u, hu⟩ | ⟨w, hw⟩)
    · refine ⟨.inl u, fun x hx ↦ ?_⟩; rcases x with u' | w'
      · exact hu (hx.imp Sum.inl.inj (sum_adj_inl (H := H)).mp)
      · rcases hx with h | hadj <;> [simp at h; simp at hadj]
    · refine ⟨.inr w, fun x hx ↦ ?_⟩; rcases x with u' | w'
      · rcases hx with h | hadj <;> [simp at h; simp at hadj]
      · exact hw (hx.imp Sum.inr.inj (sum_adj_inr (G := G)).mp)

@[simp] private lemma preimage_inl_insert_inl (u : V) (S : Set (V ⊕ W)) :
    Sum.inl ⁻¹' (insert (.inl u) S) = insert u (Sum.inl ⁻¹' S) := by ext; simp

@[simp] private lemma preimage_inr_insert_inl (u : V) (S : Set (V ⊕ W)) :
    Sum.inr ⁻¹' (insert (.inl u) S) = Sum.inr ⁻¹' S := by ext; simp

@[simp] private lemma preimage_inl_insert_inr (w : W) (S : Set (V ⊕ W)) :
    Sum.inl ⁻¹' (insert (.inr w) S) = Sum.inl ⁻¹' S := by ext; simp

@[simp] private lemma preimage_inr_insert_inr (w : W) (S : Set (V ⊕ W)) :
    Sum.inr ⁻¹' (insert (.inr w) S) = insert w (Sum.inr ⁻¹' S) := by ext; simp

private lemma preimage_inl_sumComm_image {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set (V ⊕ W)) : Sum.inl ⁻¹' ((Iso.sumComm : G ⊕g H ≃g H ⊕g G) '' S) = Sum.inr ⁻¹' S := by
  ext; simp [Iso.sumComm]

private lemma preimage_inr_sumComm_image {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set (V ⊕ W)) : Sum.inr ⁻¹' ((Iso.sumComm : G ⊕g H ≃g H ⊕g G) '' S) = Sum.inl ⁻¹' S := by
  ext; simp [Iso.sumComm]

private lemma preimage_inl_sumComm_symm_image {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set (W ⊕ V)) :
    Sum.inl ⁻¹' ((Iso.sumComm : G ⊕g H ≃g H ⊕g G).symm '' S) = Sum.inr ⁻¹' S := by
  ext; simp [Iso.sumComm]

private lemma preimage_inr_sumComm_symm_image {G : SimpleGraph V} {H : SimpleGraph W}
    (S : Set (W ⊕ V)) :
    Sum.inr ⁻¹' ((Iso.sumComm : G ⊕g H ≃g H ⊕g G).symm '' S) = Sum.inl ⁻¹' S := by
  ext; simp [Iso.sumComm]

private lemma sum_add_inl_step {G : SimpleGraph V} {H : SimpleGraph W}
    {n k₁ k₂ : ℕ} {X Y : Set (V ⊕ W)} {u : V}
    (ih : ∀ m < n, ∀ {a b : ℕ} {X' Y' : Set (V ⊕ W)}, a + b = m → Disjoint X' Y' →
      G.StallerTurnDomWinsIn a (Sum.inl ⁻¹' X') (Sum.inl ⁻¹' Y') →
      H.StallerTurnDomWinsIn b (Sum.inr ⁻¹' X') (Sum.inr ⁻¹' Y') →
      (G ⊕g H).StallerTurnDomWinsIn m X' Y')
    (hn : k₁ + k₂ = n) (hdom : ¬ (G ⊕g H).IsDominatingSet X)
    (hXY_s : Disjoint X (insert (.inl u) Y)) (hY₂ : ¬ H.IsStallerWinningSet (Sum.inr ⁻¹' Y))
    (hu : u ∉ Sum.inl ⁻¹' X ∪ Sum.inl ⁻¹' Y)
    (hG : G.StallerTurnDomWinsIn k₁ (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' Y))
    (hH : H.StallerTurnDomWinsIn k₂ (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' Y)) :
    (G ⊕g H).DominatorWinsIn n X (insert (.inl u) Y) := by
  by_cases hdom₁ : G.IsDominatingSet (Sum.inl ⁻¹' X)
  · have hndom₂ : ¬ H.IsDominatingSet (Sum.inr ⁻¹' X) :=
      fun hd₂ ↦ hdom ((G.isDominatingSet_sum_iff H X).mpr ⟨hdom₁, hd₂⟩)
    have hD₂ := hH.to_dominatorWinsIn
    cases k₂ with
    | zero => exact absurd hD₂ hndom₂
    | succ k₂' =>
      rcases hD₂ with hx₂ | ⟨_, d₂, hd₂, hnext₂⟩
      · exact absurd hx₂ hndom₂
      · have hdisj₁ : Disjoint (Sum.inl ⁻¹' X) (insert u (Sum.inl ⁻¹' Y)) := by
          simpa using hXY_s.preimage Sum.inl
        have hYs : ¬ (G ⊕g H).IsStallerWinningSet (insert (.inl u) Y) := by
          rw [isStallerWinningSet_sum_iff, preimage_inl_insert_inl, preimage_inr_insert_inl]
          exact not_or.mpr ⟨hdom₁.not_isStallerWinningSet_of_disjoint hdisj₁, hY₂⟩
        have hd₂_un : Sum.inr d₂ ∉ X ∪ insert (.inl u) Y := by
          rintro (hx | h | hy) <;> [exact hd₂ (Or.inl hx); simp at h; exact hd₂ (Or.inr hy)]
        rw [show n = (k₁ + k₂') + 1 by omega]
        refine Or.inr ⟨hYs, .inr d₂, hd₂_un, ih (k₁ + k₂') (by omega) rfl
          (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₂_un (Or.inr hm), hXY_s⟩) ?_ ?_⟩
        · rw [preimage_inl_insert_inr, preimage_inl_insert_inl]; exact Or.inl hdom₁
        · rw [preimage_inr_insert_inr, preimage_inr_insert_inl]; exact hnext₂
  · rcases hG with hx₁ | ⟨_, _, hall₁⟩
    · exact absurd hx₁ hdom₁
    · have hD₁ := hall₁ u hu
      cases k₁ with
      | zero => exact absurd hD₁ hdom₁
      | succ k₁' =>
        rcases hD₁ with hx₁ | ⟨hY₁u, d₁, hd₁, hnext₁⟩
        · exact absurd hx₁ hdom₁
        · have hYs : ¬ (G ⊕g H).IsStallerWinningSet (insert (.inl u) Y) := by
            rw [isStallerWinningSet_sum_iff, preimage_inl_insert_inl, preimage_inr_insert_inl]
            exact not_or.mpr ⟨hY₁u, hY₂⟩
          have hd₁_un : Sum.inl d₁ ∉ X ∪ insert (.inl u) Y := by
            simpa [Set.preimage_union] using hd₁
          rw [show n = (k₁' + k₂) + 1 by omega]
          refine Or.inr ⟨hYs, .inl d₁, hd₁_un, ih (k₁' + k₂) (by omega) rfl
            (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd₁_un (Or.inr hm), hXY_s⟩) ?_ ?_⟩
          · rw [preimage_inl_insert_inl, preimage_inl_insert_inl]; exact hnext₁
          · rw [preimage_inr_insert_inl, preimage_inr_insert_inl]; exact hH

private theorem sum_stallerTurnDomWinsIn_add {G : SimpleGraph V} {H : SimpleGraph W} (n : ℕ) :
    ∀ {k₁ k₂ : ℕ} {X Y : Set (V ⊕ W)}, k₁ + k₂ = n → Disjoint X Y →
      G.StallerTurnDomWinsIn k₁ (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' Y) →
      H.StallerTurnDomWinsIn k₂ (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' Y) →
      (G ⊕g H).StallerTurnDomWinsIn n X Y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k₁ k₂ X Y hn hXY hG hH
    by_cases hdom : (G ⊕g H).IsDominatingSet X
    · exact Or.inl hdom
    · have hY₁ : ¬ G.IsStallerWinningSet (Sum.inl ⁻¹' Y) :=
        hG.elim (fun hx ↦ hx.not_isStallerWinningSet_of_disjoint (hXY.preimage _)) And.left
      have hY₂ : ¬ H.IsStallerWinningSet (Sum.inr ⁻¹' Y) :=
        hH.elim (fun hx ↦ hx.not_isStallerWinningSet_of_disjoint (hXY.preimage _)) And.left
      have hY : ¬ (G ⊕g H).IsStallerWinningSet Y := by
        rw [isStallerWinningSet_sum_iff]; exact not_or.mpr ⟨hY₁, hY₂⟩
      refine Or.inr ⟨hY, exists_notMem_union_of_not_dom_not_staller hdom hY, fun s hs ↦ ?_⟩
      have hXY_s := Set.disjoint_insert_right.mpr ⟨fun hsX ↦ hs (Or.inl hsX), hXY⟩
      rcases s with u | w
      · exact sum_add_inl_step ih hn hdom hXY_s hY₂ hs hG hH
      · let e : G ⊕g H ≃g H ⊕g G := Iso.sumComm
        have ih_sw : ∀ m < n, ∀ {a b : ℕ} {X' Y' : Set (W ⊕ V)}, a + b = m → Disjoint X' Y' →
            H.StallerTurnDomWinsIn a (Sum.inl ⁻¹' X') (Sum.inl ⁻¹' Y') →
            G.StallerTurnDomWinsIn b (Sum.inr ⁻¹' X') (Sum.inr ⁻¹' Y') →
            (H ⊕g G).StallerTurnDomWinsIn m X' Y' := fun m hm a b X' Y' hab hXY' hH' hG' ↦
          (e.symm.stallerTurnDomWinsIn_image_iff m X' Y').mp <|
            ih m hm (k₁ := b) (k₂ := a) (by omega)
              (Set.disjoint_image_of_injective e.symm.injective hXY')
              (by rwa [preimage_inl_sumComm_symm_image, preimage_inl_sumComm_symm_image])
              (by rwa [preimage_inr_sumComm_symm_image, preimage_inr_sumComm_symm_image])
        have hXY_sw : Disjoint (e '' X) (insert (.inl w) (e '' Y)) := by
          simpa [Set.image_insert_eq, e] using Set.disjoint_image_of_injective e.injective hXY_s
        have hwin := sum_add_inl_step ih_sw (by omega : k₂ + k₁ = n)
          (mt (e.isDominatingSet_image_iff X).mp hdom) hXY_sw
          (by rwa [preimage_inr_sumComm_image])
          (by simpa [e, preimage_inl_sumComm_image] using hs)
          (by rwa [preimage_inl_sumComm_image, preimage_inl_sumComm_image])
          (by rwa [preimage_inr_sumComm_image, preimage_inr_sumComm_image])
        have himg : e '' insert (.inr w) Y = insert (.inl w) (e '' Y) := by
          rw [Set.image_insert_eq]; rfl
        rw [← himg] at hwin; exact (e.dominatorWinsIn_image_iff n X (insert (.inr w) Y)).mp hwin

private lemma sum_decomp_inl_step [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} {X Y : Set (V ⊕ W)} {d₁ : V}
    (ih : ∀ {X' Y' : Set (V ⊕ W)}, Disjoint X' Y' → (G ⊕g H).DominatorWinsIn k X' Y' →
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧
        G.DominatorWinsIn k₁ (Sum.inl ⁻¹' X') (Sum.inl ⁻¹' Y') ∧
        H.DominatorWinsIn k₂ (Sum.inr ⁻¹' X') (Sum.inr ⁻¹' Y'))
    (hXY_d : Disjoint (insert (.inl d₁) X) Y)
    (hY₁ : ¬ G.IsStallerWinningSet (Sum.inl ⁻¹' Y))
    (hY₂ : ¬ H.IsStallerWinningSet (Sum.inr ⁻¹' Y))
    (hd₁ : d₁ ∉ Sum.inl ⁻¹' X ∪ Sum.inl ⁻¹' Y)
    (hnext : (G ⊕g H).StallerTurnDomWinsIn k (insert (.inl d₁) X) Y) :
    ∃ k₁ k₂ : ℕ, k₁ + k₂ = k + 1 ∧
      G.DominatorWinsIn k₁ (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' Y) ∧
      H.DominatorWinsIn k₂ (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' Y) := by
  cases nonempty_fintype V; classical
  by_cases hfull : (G ⊕g H).IsDominatingSet (insert (.inl d₁) X)
  · obtain ⟨h₁, h₂⟩ := (G.isDominatingSet_sum_iff H _).mp hfull
    rw [preimage_inl_insert_inl] at h₁; rw [preimage_inr_insert_inl] at h₂
    exact ⟨1, k, by omega, Or.inr ⟨hY₁, d₁, hd₁, Or.inl h₁⟩, .of_isDominatingSet h₂ k⟩
  · rcases hnext with hx | ⟨_, _, hall⟩
    · exact absurd hx hfull
    · by_cases hdom₁ : G.IsDominatingSet (insert d₁ (Sum.inl ⁻¹' X))
      · have hndom₂ : ¬ H.IsDominatingSet (Sum.inr ⁻¹' X) := fun hd₂ ↦ hfull
          ((G.isDominatingSet_sum_iff H _).mpr
            ⟨by rwa [preimage_inl_insert_inl], by rwa [preimage_inr_insert_inl]⟩)
        obtain ⟨s₂, hs₂⟩ := exists_notMem_union_of_not_dom_not_staller hndom₂ hY₂
        have hs₂_un : Sum.inr s₂ ∉ insert (.inl d₁) X ∪ Y := by
          rintro ((h | hx) | hy) <;> [simp at h; exact hs₂ (Or.inl hx); exact hs₂ (Or.inr hy)]
        obtain ⟨a, b, hab, _, hb⟩ := ih
          (Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs₂_un (Or.inl hm), hXY_d⟩)
          (hall (.inr s₂) hs₂_un)
        rw [preimage_inr_insert_inl, preimage_inr_insert_inr] at hb
        exact ⟨1, k, by omega, Or.inr ⟨hY₁, d₁, hd₁, Or.inl hdom₁⟩,
          (hb.mono Set.Subset.rfl (Set.subset_insert _ _)).mono_steps (by omega)⟩
      · obtain ⟨s₁₀, hs₁₀⟩ := exists_notMem_union_of_not_dom_not_staller hdom₁ hY₁
        let U : Finset V := Finset.univ.filter (· ∉ insert d₁ (Sum.inl ⁻¹' X) ∪ Sum.inl ⁻¹' Y)
        have hUne : (Finset.univ : Finset U).Nonempty :=
          ⟨⟨s₁₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁₀⟩⟩, Finset.mem_univ _⟩
        have hex : ∀ u : U, ∃ ab : ℕ × ℕ, ab.1 + ab.2 = k ∧
            G.DominatorWinsIn ab.1 (insert d₁ (Sum.inl ⁻¹' X)) (insert u.1 (Sum.inl ⁻¹' Y)) ∧
            H.DominatorWinsIn ab.2 (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' Y) := fun u ↦ by
          have hu_p := (Finset.mem_filter.mp u.2).2
          have hu_un : Sum.inl u.1 ∉ insert (.inl d₁) X ∪ Y := by
            rintro ((h | hx) | hy)
            · exact hu_p (Or.inl (Or.inl (Sum.inl.inj h)))
            · exact hu_p (Or.inl (Or.inr hx))
            · exact hu_p (Or.inr hy)
          obtain ⟨a, b, hab, ha, hb⟩ := ih
            (Set.disjoint_insert_right.mpr ⟨fun hm ↦ hu_un (Or.inl hm), hXY_d⟩)
            (hall (.inl u.1) hu_un)
          rw [preimage_inl_insert_inl, preimage_inl_insert_inl] at ha
          rw [preimage_inr_insert_inl, preimage_inr_insert_inl] at hb
          exact ⟨(a, b), hab, ha, hb⟩
        choose f hf using hex
        obtain ⟨u₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun u : U ↦ (f u).2) hUne
        refine ⟨(f u₀).1 + 1, (f u₀).2, by have := (hf u₀).1; omega,
          Or.inr ⟨hY₁, d₁, hd₁, Or.inr ⟨hY₁, ⟨s₁₀, hs₁₀⟩, fun s₁ hs₁ ↦ ?_⟩⟩, (hf u₀).2.2⟩
        let u : U := ⟨s₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁⟩⟩
        have hble : (f u₀).2 ≤ (f u).2 := hmin u (Finset.mem_univ u)
        have h1 := (hf u).1; have h2 := (hf u₀).1; exact (hf u).2.1.mono_steps (by omega)

private theorem sum_dominatorWinsIn_decomp [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} :
    ∀ k : ℕ, ∀ {X Y : Set (V ⊕ W)}, Disjoint X Y → (G ⊕g H).DominatorWinsIn k X Y →
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧
        G.DominatorWinsIn k₁ (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' Y) ∧
        H.DominatorWinsIn k₂ (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' Y)
  | 0, X, _, _, h => let ⟨h₁, h₂⟩ := (G.isDominatingSet_sum_iff H X).mp h; ⟨0, 0, rfl, h₁, h₂⟩
  | k + 1, X, Y, hXY, h => by
    by_cases hdom : (G ⊕g H).IsDominatingSet X
    · obtain ⟨h₁, h₂⟩ := (G.isDominatingSet_sum_iff H X).mp hdom
      exact ⟨0, k + 1, by omega, h₁, .of_isDominatingSet h₂ _⟩
    · rcases h with hx | ⟨hY, d, hd, hnext⟩
      · exact absurd hx hdom
      · obtain ⟨hY₁, hY₂⟩ := not_or.mp ((G.isStallerWinningSet_sum_iff H Y).not.mp hY)
        have hXY_d := Set.disjoint_insert_left.mpr ⟨fun hdY ↦ hd (Or.inr hdY), hXY⟩
        rcases d with d₁ | d₂
        · exact sum_decomp_inl_step (fun hXY' h' ↦ sum_dominatorWinsIn_decomp k hXY' h')
            hXY_d hY₁ hY₂ hd hnext
        · let e : G ⊕g H ≃g H ⊕g G := Iso.sumComm
          have ih_sw : ∀ {X' Y' : Set (W ⊕ V)}, Disjoint X' Y' →
              (H ⊕g G).DominatorWinsIn k X' Y' →
              ∃ k₂ k₁ : ℕ, k₂ + k₁ = k ∧
                H.DominatorWinsIn k₂ (Sum.inl ⁻¹' X') (Sum.inl ⁻¹' Y') ∧
                G.DominatorWinsIn k₁ (Sum.inr ⁻¹' X') (Sum.inr ⁻¹' Y') := fun hXY' h' ↦ by
            obtain ⟨k₁, k₂, hsum, h₁, h₂⟩ := sum_dominatorWinsIn_decomp k
              (Set.disjoint_image_of_injective e.symm.injective hXY')
              ((e.symm.dominatorWinsIn_image_iff k _ _).mpr h')
            rw [preimage_inl_sumComm_symm_image, preimage_inl_sumComm_symm_image] at h₁
            rw [preimage_inr_sumComm_symm_image, preimage_inr_sumComm_symm_image] at h₂
            exact ⟨k₂, k₁, by omega, h₂, h₁⟩
          have hnext_fold : (G ⊕g H).StallerTurnDomWinsIn k (insert (.inr d₂) X) Y := hnext
          have himg_ins : e '' insert (.inr d₂) X = insert (.inl d₂) (e '' X) := by
            rw [Set.image_insert_eq]; rfl
          have hnext_sw : (H ⊕g G).StallerTurnDomWinsIn k (insert (.inl d₂) (e '' X)) (e '' Y) :=
            himg_ins ▸ (e.stallerTurnDomWinsIn_image_iff k (insert (.inr d₂) X) Y).mpr hnext_fold
          obtain ⟨k₂, k₁, hsum, h₂, h₁⟩ := sum_decomp_inl_step ih_sw
            (himg_ins ▸ Set.disjoint_image_of_injective e.injective hXY_d)
            (by rwa [preimage_inl_sumComm_image]) (by rwa [preimage_inr_sumComm_image])
            (by simpa [e, preimage_inl_sumComm_image] using hd) hnext_sw
          rw [preimage_inl_sumComm_image, preimage_inl_sumComm_image] at h₂
          rw [preimage_inr_sumComm_image, preimage_inr_sumComm_image] at h₁
          exact ⟨k₁, k₂, by omega, h₁, h₂⟩

/-- D-game superadditivity across disjoint unions:
$\gamma_{\mathrm{MB}}(G) + \gamma_{\mathrm{MB}}(H) \le \gamma_{\mathrm{MB}}(G \oplus H)$. -/
theorem mbdNumber_add_mbdNumber_le_sum [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.mbdNumber + H.mbdNumber ≤ (G ⊕g H).mbdNumber := by
  rw [(G ⊕g H).mbdNumber_eq_iInf]
  refine le_iInf₂ fun k hk ↦ ?_
  obtain ⟨k₁, k₂, rfl, h₁, h₂⟩ := sum_dominatorWinsIn_decomp k disjoint_bot_left hk
  exact add_le_add ((G.mbdNumber_le_natCast_iff k₁).mpr h₁)
    ((H.mbdNumber_le_natCast_iff k₂).mpr h₂)

private lemma mbdNumber_sum_le_add_right [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).mbdNumber ≤ G.mbdNumber + H.mbdSecondNumber := by
  by_cases hG : G.mbdNumber = ⊤
  · simp [hG]
  · by_cases hH : H.mbdSecondNumber = ⊤
    · simp [hH]
    · obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hG
      obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hH
      rw [← hk₁, ← hk₂, ← Nat.cast_add, mbdNumber_le_natCast_iff]
      have h₁ := (G.mbdNumber_le_natCast_iff k₁).mp hk₁.symm.le
      have h₂ := (H.mbdSecondNumber_le_natCast_iff k₂).mp hk₂.symm.le
      by_cases hdom₁ : G.IsDominatingSet ∅
      · exact (sum_stallerTurnDomWinsIn_add (k₁ + k₂) rfl disjoint_bot_left
          (StallerTurnDomWinsIn.of_isDominatingSet (by simpa using hdom₁) k₁) h₂).to_dominatorWinsIn
      · cases k₁ with
        | zero => exact absurd h₁ hdom₁
        | succ k₁' =>
          rcases h₁ with hx | ⟨_, d₁, _, hnext₁⟩
          · exact absurd hx hdom₁
          · have hnext₁_fold : G.StallerTurnDomWinsIn k₁' (insert d₁ ∅) ∅ := hnext₁
            have hstep : (G ⊕g H).StallerTurnDomWinsIn (k₁' + k₂) (insert (.inl d₁) ∅) ∅ := by
              refine sum_stallerTurnDomWinsIn_add (k₁' + k₂) rfl disjoint_bot_right ?_ ?_
              · rw [preimage_inl_insert_inl, Set.preimage_empty]; exact hnext₁_fold
              · rw [preimage_inr_insert_inl, Set.preimage_empty]; exact h₂
            rw [show k₁' + 1 + k₂ = (k₁' + k₂) + 1 by omega, dominatorWinsIn_succ]
            exact Or.inr ⟨not_isStallerWinningSet_empty _, .inl d₁, by simp, hstep⟩

/-- D-game upper bound across disjoint unions:
$\gamma_{\mathrm{MB}}(G \oplus H) \le
\min\{\gamma_{\mathrm{MB}}'(G) + \gamma_{\mathrm{MB}}(H),
\gamma_{\mathrm{MB}}(G) + \gamma_{\mathrm{MB}}'(H)\}$. -/
theorem mbdNumber_sum_le_min [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).mbdNumber ≤
      min (G.mbdSecondNumber + H.mbdNumber) (G.mbdNumber + H.mbdSecondNumber) := by
  refine le_min ?_ (mbdNumber_sum_le_add_right G H)
  rw [(Iso.sumComm (G := G) (H := H)).mbdNumber_eq, add_comm]; exact mbdNumber_sum_le_add_right H G

private lemma add_le_mbdSecondNumber_sum_left [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.mbdSecondNumber + H.mbdNumber ≤ (G ⊕g H).mbdSecondNumber := by
  classical
  rw [(G ⊕g H).mbdSecondNumber_eq_iInf]
  refine le_iInf₂ fun k hk ↦ ?_
  by_cases hdom₁ : G.IsDominatingSet ∅
  · have hk₁ : G.mbdSecondNumber ≤ (0 : ℕ∞) :=
      (G.mbdSecondNumber_le_natCast_iff 0).mpr (StallerTurnDomWinsIn.of_isDominatingSet hdom₁ 0)
    obtain ⟨a, b, rfl, _, hb⟩ := sum_dominatorWinsIn_decomp k disjoint_bot_left
      hk.to_dominatorWinsIn
    calc G.mbdSecondNumber + H.mbdNumber
        ≤ 0 + (b : ℕ∞) := add_le_add hk₁ ((H.mbdNumber_le_natCast_iff b).mpr hb)
      _ ≤ ((a + b : ℕ) : ℕ∞) := by simp
  · rcases hk with hdom | ⟨_, _, hall⟩
    · exact absurd ((G.isDominatingSet_sum_iff H ∅).mp hdom).1 hdom₁
    · obtain ⟨s₁₀, _⟩ := exists_notMem_union_of_not_dom_not_staller hdom₁
        (not_isStallerWinningSet_empty G)
      let _ : Nonempty V := ⟨s₁₀⟩
      have hex : ∀ u : V, ∃ ab : ℕ × ℕ, ab.1 + ab.2 = k ∧
          G.DominatorWinsIn ab.1 ∅ (insert u ∅) ∧ H.DominatorWinsIn ab.2 ∅ ∅ := fun u ↦ by
        obtain ⟨a, b, hab, ha, hb⟩ := sum_dominatorWinsIn_decomp k (X := ∅) disjoint_bot_left
          (hall (.inl u) (by simp))
        rw [Set.preimage_empty, preimage_inl_insert_inl, Set.preimage_empty] at ha
        rw [Set.preimage_empty, preimage_inr_insert_inl, Set.preimage_empty] at hb
        exact ⟨(a, b), hab, ha, hb⟩
      choose f hf using hex
      obtain ⟨u₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun u : V ↦ (f u).2)
        Finset.univ_nonempty
      have hG' : G.StallerTurnDomWinsIn (f u₀).1 ∅ ∅ := by
        refine Or.inr ⟨not_isStallerWinningSet_empty G, ⟨s₁₀, by simp⟩, fun u _ ↦ ?_⟩
        have hble : (f u₀).2 ≤ (f u).2 := hmin u (Finset.mem_univ u)
        have h1 := (hf u).1; have h2 := (hf u₀).1; exact (hf u).2.1.mono_steps (by omega)
      rw [← (hf u₀).1, Nat.cast_add]
      exact add_le_add ((G.mbdSecondNumber_le_natCast_iff _).mpr hG')
        ((H.mbdNumber_le_natCast_iff _).mpr (hf u₀).2.2)

/-- S-game lower bound across disjoint unions:
$\max\{\gamma_{\mathrm{MB}}'(G) + \gamma_{\mathrm{MB}}(H),
\gamma_{\mathrm{MB}}(G) + \gamma_{\mathrm{MB}}'(H)\} \le \gamma_{\mathrm{MB}}'(G \oplus H)$. -/
theorem max_le_mbdSecondNumber_sum [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (G.mbdSecondNumber + H.mbdNumber) (G.mbdNumber + H.mbdSecondNumber) ≤
      (G ⊕g H).mbdSecondNumber := by
  refine max_le (add_le_mbdSecondNumber_sum_left G H) ?_
  rw [(Iso.sumComm (G := G) (H := H)).mbdSecondNumber_eq, add_comm]
  exact add_le_mbdSecondNumber_sum_left H G

/-- S-game subadditivity across disjoint unions:
$\gamma_{\mathrm{MB}}'(G \oplus H) \le \gamma_{\mathrm{MB}}'(G) + \gamma_{\mathrm{MB}}'(H)$. -/
theorem mbdSecondNumber_sum_le [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).mbdSecondNumber ≤ G.mbdSecondNumber + H.mbdSecondNumber := by
  by_cases hG : G.mbdSecondNumber = ⊤
  · simp [hG]
  · by_cases hH : H.mbdSecondNumber = ⊤
    · simp [hH]
    · obtain ⟨k₁, hk₁⟩ := ENat.ne_top_iff_exists.mp hG
      obtain ⟨k₂, hk₂⟩ := ENat.ne_top_iff_exists.mp hH
      rw [← hk₁, ← hk₂, ← Nat.cast_add, mbdSecondNumber_le_natCast_iff]
      exact sum_stallerTurnDomWinsIn_add (k₁ + k₂) rfl disjoint_bot_left
        ((G.mbdSecondNumber_le_natCast_iff k₁).mp hk₁.symm.le)
        ((H.mbdSecondNumber_le_natCast_iff k₂).mp hk₂.symm.le)

/-- Outcome combination table for binary disjoint unions (Duchêne–Gledel–Parreau–Renault). -/
@[simp] def GameOutcome.combine : GameOutcome → GameOutcome → GameOutcome
  | .S, _ => .S | _, .S => .S | .N, .N => .S | .D, .D => .D | .D, .N => .N | .N, .D => .N

/-- If $o(G) = \mathcal{S}$ or $o(H) = \mathcal{S}$, then $o(G \oplus H) = \mathcal{S}$. -/
theorem mbdOutcome_sum_eq_S_of_or [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.mbdOutcome = .S ∨ H.mbdOutcome = .S) : (G ⊕g H).mbdOutcome = .S := by
  cases nonempty_fintype V; cases nonempty_fintype W
  rw [mbdOutcome_eq_S_iff_mbdNumber_eq_top, ← top_le_iff]
  refine le_trans ?_ (mbdNumber_add_mbdNumber_le_sum G H)
  rcases h with hG | hH
  · simp [(G.mbdOutcome_eq_S_iff_mbdNumber_eq_top).mp hG]
  · simp [(H.mbdOutcome_eq_S_iff_mbdNumber_eq_top).mp hH]

private lemma not_stallerTurnDomWinsIn_sum_inl_empty [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hnSH : ¬ H.DominatorWinsSGame) (k : ℕ) (d₁ : V) :
    ¬ (G ⊕g H).StallerTurnDomWinsIn k (insert (.inl d₁) ∅) ∅ := by
  have hndomH : ¬ H.IsDominatingSet ∅ := fun hd ↦ hnSH ⟨0, .of_isDominatingSet hd 0⟩
  obtain ⟨w₀, _⟩ := exists_notMem_union_of_not_dom_not_staller hndomH
    (not_isStallerWinningSet_empty H)
  rintro (hdom' | ⟨_, _, hall⟩)
  · have h₂ := ((G.isDominatingSet_sum_iff H _).mp hdom').2
    rw [preimage_inr_insert_inl, Set.preimage_empty] at h₂; exact hndomH h₂
  · refine hnSH ⟨k, Or.inr ⟨not_isStallerWinningSet_empty H, ⟨w₀, by simp⟩, fun w _ ↦ ?_⟩⟩
    obtain ⟨a, b, hab, _, hb⟩ := sum_dominatorWinsIn_decomp k (by simp) (hall (.inr w) (by simp))
    rw [preimage_inr_insert_inl, Set.preimage_empty, preimage_inr_insert_inr,
      Set.preimage_empty] at hb
    exact hb.mono_steps (by omega)

/-- If $o(G) = \mathcal{N}$ and $o(H) = \mathcal{N}$, then $o(G \oplus H) = \mathcal{S}$. -/
theorem mbdOutcome_sum_eq_S_of_N [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.mbdOutcome = .N) (hH : H.mbdOutcome = .N) : (G ⊕g H).mbdOutcome = .S := by
  cases nonempty_fintype V; cases nonempty_fintype W
  rw [mbdOutcome_eq_S_iff_dGame, stallerWinsDGame_iff_not_dominatorWinsDGame]
  have hnSG := G.mbdSecondNumber_eq_top_iff_not_dominatorWinsSGame.mp
    ((G.mbdOutcome_eq_N_iff_mbdNumber.mp hG).2)
  have hnSH := H.mbdSecondNumber_eq_top_iff_not_dominatorWinsSGame.mp
    ((H.mbdOutcome_eq_N_iff_mbdNumber.mp hH).2)
  have hndomG : ¬ G.IsDominatingSet ∅ := fun hd ↦ hnSG ⟨0, .of_isDominatingSet hd 0⟩
  rintro ⟨k, hk⟩; cases k with
  | zero => exact hndomG ((G.isDominatingSet_sum_iff H ∅).mp hk).1
  | succ k' =>
    rcases hk with hdom | ⟨_, d₁ | d₂, _, hnext⟩
    · exact hndomG ((G.isDominatingSet_sum_iff H ∅).mp hdom).1
    · exact not_stallerTurnDomWinsIn_sum_inl_empty hnSH k' d₁ hnext
    · let e : G ⊕g H ≃g H ⊕g G := Iso.sumComm
      have hnext_fold : (G ⊕g H).StallerTurnDomWinsIn k' (insert (.inr d₂) ∅) ∅ := hnext
      have hsw := (e.stallerTurnDomWinsIn_image_iff k' (insert (.inr d₂) ∅) ∅).mpr hnext_fold
      rw [Set.image_insert_eq, Set.image_empty] at hsw
      exact not_stallerTurnDomWinsIn_sum_inl_empty hnSG k' d₂ hsw

/-- If $o(G) = \mathcal{D}$ and $o(H) = \mathcal{D}$, then $o(G \oplus H) = \mathcal{D}$. -/
theorem mbdOutcome_sum_eq_D {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.mbdOutcome = .D) (hH : H.mbdOutcome = .D) : (G ⊕g H).mbdOutcome = .D := by
  rw [mbdOutcome_eq_D_iff_sGame] at hG hH ⊢
  obtain ⟨k₁, hk₁⟩ := hG
  obtain ⟨k₂, hk₂⟩ := hH
  exact ⟨k₁ + k₂, sum_stallerTurnDomWinsIn_add (k₁ + k₂) rfl disjoint_bot_left hk₁ hk₂⟩

private lemma mbdOutcome_sum_eq_N_left [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.mbdOutcome = .D) (hH : H.mbdOutcome = .N) : (G ⊕g H).mbdOutcome = .N := by
  cases nonempty_fintype V; cases nonempty_fintype W
  rw [mbdOutcome_eq_N_iff_mbdNumber]
  have hG' := (G.mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top).mp hG
  obtain ⟨hHd, hHs⟩ := (H.mbdOutcome_eq_N_iff_mbdNumber).mp hH
  refine ⟨ne_top_of_le_ne_top (by simp [hG', hHd])
    ((mbdNumber_sum_le_min G H).trans (min_le_left _ _)), top_le_iff.mp ?_⟩
  calc (⊤ : ℕ∞) = G.mbdNumber + H.mbdSecondNumber := by simp [hHs]
    _ ≤ max (G.mbdSecondNumber + H.mbdNumber) (G.mbdNumber + H.mbdSecondNumber) := le_max_right _ _
    _ ≤ (G ⊕g H).mbdSecondNumber := max_le_mbdSecondNumber_sum G H

/-- If $\{o(G), o(H)\} = \{\mathcal{D}, \mathcal{N}\}$, then $o(G \oplus H) = \mathcal{N}$. -/
theorem mbdOutcome_sum_eq_N [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : (G.mbdOutcome = .D ∧ H.mbdOutcome = .N) ∨ (G.mbdOutcome = .N ∧ H.mbdOutcome = .D)) :
    (G ⊕g H).mbdOutcome = .N := by
  rcases h with ⟨hG, hH⟩ | ⟨hG, hH⟩
  · exact mbdOutcome_sum_eq_N_left hG hH
  · rw [(Iso.sumComm (G := G) (H := H)).mbdOutcome_eq]; exact mbdOutcome_sum_eq_N_left hH hG

/-- Exact disjoint-union outcome formula (Duchêne–Gledel–Parreau–Renault). -/
@[simp] theorem mbdOutcome_sum [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).mbdOutcome = GameOutcome.combine G.mbdOutcome H.mbdOutcome := by
  cases hG : G.mbdOutcome <;> cases hH : H.mbdOutcome
  · exact mbdOutcome_sum_eq_D hG hH
  · exact mbdOutcome_sum_eq_S_of_or (Or.inr hH)
  · exact mbdOutcome_sum_eq_N (Or.inl ⟨hG, hH⟩)
  · exact mbdOutcome_sum_eq_S_of_or (Or.inl hG)
  · exact mbdOutcome_sum_eq_S_of_or (Or.inl hG)
  · exact mbdOutcome_sum_eq_S_of_or (Or.inl hG)
  · exact mbdOutcome_sum_eq_N (Or.inr ⟨hG, hH⟩)
  · exact mbdOutcome_sum_eq_S_of_or (Or.inr hH)
  · exact mbdOutcome_sum_eq_S_of_N hG hH

/-- A finite indexed disjoint union of outcome-$\mathcal{D}$ graphs has outcome $\mathcal{D}$. -/
theorem mbdOutcome_sigmaGraph_eq_D {ι : Type*} [Finite ι] {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)}
    (h : ∀ i, (G i).mbdOutcome = .D) : (sigmaGraph G).mbdOutcome = .D := by
  cases nonempty_fintype ι; classical
  have hsub : ∀ s : Finset ι, (sigmaGraph (fun x : s ↦ G x.1)).mbdOutcome = .D := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      exact ((sigmaGraph _).mbdOutcome_eq_D_iff_sGame).mpr
        ⟨0, .of_isDominatingSet ((sigmaGraph _).isDominatingSet_empty_iff.mpr inferInstance) 0⟩
    | insert a s ha ih =>
      let eqv : Option s ≃ ↑(insert a s) :=
        { toFun := fun o ↦ o.elim ⟨a, Finset.mem_insert_self a s⟩
            fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩
          invFun := fun y ↦ if hy : y.1 = a then none
            else some ⟨y.1, (Finset.mem_insert.mp y.2).resolve_left hy⟩
          left_inv := fun o ↦ by cases o with
            | none => simp
            | some x => simp [ne_of_mem_of_not_mem x.2 ha]
          right_inv := fun y ↦ by
            dsimp only; split_ifs with hy
            · exact Subtype.ext hy.symm
            · rfl }
      let iso₁ : sigmaGraph (fun x : ↑(insert a s) ↦ G x.1) ≃g
          sigmaGraph (fun o : Option s ↦ G (eqv o).1) :=
        (sigmaGraphCongrIso eqv fun _ ↦ Iso.refl).symm
      rw [iso₁.mbdOutcome_eq, (sigmaGraphOptionIso (fun o : Option s ↦ G (eqv o).1)).mbdOutcome_eq]
      exact mbdOutcome_sum_eq_D (h a) ih
  let eqvUniv : (Finset.univ : Finset ι) ≃ ι :=
    { toFun := Subtype.val, invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (sigmaGraphCongrIso eqvUniv fun _ ↦ (Iso.refl : G _ ≃g G _)).mbdOutcome_eq.symm.trans
    (hsub Finset.univ)

end DisjointUnion

/-! ### 3. Cartesian Product Outcome Theorem and Concrete Benchmarks -/

section BoxProdAndBenchmarks
variable {V W : Type*}

private lemma isDominatingSet_boxProd_of_forall_fiber {G : SimpleGraph V} {H : SimpleGraph W}
    {X : Set (V × W)} (hfiber : ∀ w : W, G.IsDominatingSet ((·, w) ⁻¹' X)) :
    (G □ H).IsDominatingSet X :=
  isDominatingSet_iff.mpr fun ⟨u, w⟩ ↦
    (isDominatingSet_iff.mp (hfiber w) u).imp id fun ⟨v, hv, hadj⟩ ↦
      ⟨(v, w), hv, boxProd_adj_left.mpr hadj⟩

private lemma not_isStallerWinningSet_boxProd_of_forall_fiber
    {G : SimpleGraph V} {H : SimpleGraph W} {Y : Set (V × W)}
    (hfiber : ∀ w : W, ¬ G.IsStallerWinningSet ((·, w) ⁻¹' Y)) :
    ¬ (G □ H).IsStallerWinningSet Y := fun ⟨⟨v, w⟩, hsub⟩ ↦
  hfiber w ⟨v, fun _ hu ↦ hsub (hu.imp (fun h ↦ Prod.ext h rfl) boxProd_adj_left.mpr)⟩

private theorem boxProd_stallerTurnDomWinsIn_sum [Fintype W]
    {G : SimpleGraph V} (H : SimpleGraph W) (N : ℕ) :
    ∀ (f : W → ℕ) {X Y : Set (V × W)}, (∑ w : W, f w) = N → Disjoint X Y →
      (∀ w : W, G.StallerTurnDomWinsIn (f w) ((·, w) ⁻¹' X) ((·, w) ⁻¹' Y)) →
      (G □ H).StallerTurnDomWinsIn N X Y := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro f X Y hsum hXY hfib; classical
    by_cases hdom : (G □ H).IsDominatingSet X
    · exact Or.inl hdom
    · have hex_ndom : ∃ w₀ : W, ¬ G.IsDominatingSet ((·, w₀) ⁻¹' X) := by
        by_contra hall; push Not at hall; exact hdom (isDominatingSet_boxProd_of_forall_fiber hall)
      obtain ⟨w₀, hw₀⟩ := hex_ndom
      have hY_fib : ∀ w : W, ¬ G.IsStallerWinningSet ((·, w) ⁻¹' Y) := fun w ↦
        (hfib w).elim (fun hx ↦ hx.not_isStallerWinningSet_of_disjoint (hXY.preimage _)) And.left
      have hY := not_isStallerWinningSet_boxProd_of_forall_fiber (H := H) hY_fib
      refine Or.inr ⟨hY, exists_notMem_union_of_not_dom_not_staller hdom hY, fun ⟨u, w₁⟩ hs ↦ ?_⟩
      have hXY_s := Set.disjoint_insert_right.mpr ⟨fun hm ↦ hs (Or.inl hm), hXY⟩
      have step_at : ∀ (w_star : W) (k_star : ℕ) (d : V), f w_star = k_star + 1 →
          ¬ G.IsStallerWinningSet ((·, w₁) ⁻¹' insert (u, w₁) Y) →
          (d, w_star) ∉ X ∪ insert (u, w₁) Y →
          (∀ w : W, G.StallerTurnDomWinsIn (Function.update f w_star k_star w)
            ((·, w) ⁻¹' insert (d, w_star) X) ((·, w) ⁻¹' insert (u, w₁) Y)) →
          (G □ H).DominatorWinsIn N X (insert (u, w₁) Y) := by
        intro w_star k_star d hfw hYw₁ hd_un hfib'
        have hYs : ¬ (G □ H).IsStallerWinningSet (insert (u, w₁) Y) := by
          refine not_isStallerWinningSet_boxProd_of_forall_fiber fun w ↦ ?_
          by_cases hw : w = w₁
          · exact hw ▸ hYw₁
          · have hpre : (·, w) ⁻¹' insert (u, w₁) Y = (·, w) ⁻¹' Y := by ext; simp [hw]
            exact hpre ▸ hY_fib w
        let f' := Function.update f w_star k_star
        have hsum' : N = (∑ w : W, f' w) + 1 := by
          have hup := Finset.sum_update_of_mem (Finset.mem_univ w_star) f k_star
          have her := Finset.add_sum_erase Finset.univ f (Finset.mem_univ w_star)
          rw [Finset.sdiff_singleton_eq_erase] at hup
          change N = (∑ w : W, Function.update f w_star k_star w) + 1; omega
        rw [hsum', dominatorWinsIn_succ]
        exact Or.inr ⟨hYs, (d, w_star), hd_un, ih (∑ w, f' w) (by omega) f' rfl
          (Set.disjoint_insert_left.mpr ⟨fun hm ↦ hd_un (Or.inr hm), hXY_s⟩) hfib'⟩
      by_cases hdom₁ : G.IsDominatingSet ((·, w₁) ⁻¹' X)
      · have hne_w : w₀ ≠ w₁ := fun heq ↦ hw₀ (heq ▸ hdom₁)
        have hD₀ := (hfib w₀).to_dominatorWinsIn
        cases hfw₀ : f w₀ with
        | zero => rw [hfw₀] at hD₀; exact absurd hD₀ hw₀
        | succ k₀ =>
          rw [hfw₀] at hD₀
          rcases hD₀ with hx₀ | ⟨_, d₀, hd₀, hnext₀⟩
          · exact absurd hx₀ hw₀
          · refine step_at w₀ k₀ d₀ hfw₀
              (hdom₁.not_isStallerWinningSet_of_disjoint (hXY_s.preimage _)) ?_ fun w ↦ ?_
            · rintro (hx | h | hy)
              · exact hd₀ (Or.inl hx)
              · exact hne_w (Prod.ext_iff.mp h).2
              · exact hd₀ (Or.inr hy)
            · by_cases hw : w = w₀
              · subst hw
                have hX' : (·, w) ⁻¹' insert (d₀, w) X = insert d₀ ((·, w) ⁻¹' X) := by ext; simp
                have hY' : (·, w) ⁻¹' insert (u, w₁) Y = (·, w) ⁻¹' Y := by ext; simp [hne_w]
                rw [Function.update_self, hX', hY']; exact hnext₀
              · have hX' : (·, w) ⁻¹' insert (d₀, w₀) X = (·, w) ⁻¹' X := by ext; simp [hw]
                rw [Function.update_of_ne hw, hX']
                by_cases hw₁ : w = w₁
                · subst hw₁; exact StallerTurnDomWinsIn.of_isDominatingSet hdom₁ (f w)
                · have hY' : (·, w) ⁻¹' insert (u, w₁) Y = (·, w) ⁻¹' Y := by ext; simp [hw₁]
                  rw [hY']; exact hfib w
      · rcases hfib w₁ with hx₁ | ⟨_, _, hall₁⟩
        · exact absurd hx₁ hdom₁
        · have hD₁ := hall₁ u hs
          cases hfw₁ : f w₁ with
          | zero => rw [hfw₁] at hD₁; exact absurd hD₁ hdom₁
          | succ k₁ =>
            rw [hfw₁] at hD₁
            rcases hD₁ with hx₁ | ⟨hY₁u, d₁, hd₁, hnext₁⟩
            · exact absurd hx₁ hdom₁
            · have hY₁' : (·, w₁) ⁻¹' insert (u, w₁) Y = insert u ((·, w₁) ⁻¹' Y) := by ext; simp
              refine step_at w₁ k₁ d₁ hfw₁ (hY₁' ▸ hY₁u) ?_ fun w ↦ ?_
              · rintro (hx | h | hy)
                · exact hd₁ (Or.inl hx)
                · exact hd₁ (Or.inr (Set.mem_insert_iff.mpr (Or.inl (Prod.ext_iff.mp h).1)))
                · exact hd₁ (Or.inr (Set.mem_insert_of_mem u hy))
              · by_cases hw : w = w₁
                · subst hw
                  have hX' : (·, w) ⁻¹' insert (d₁, w) X = insert d₁ ((·, w) ⁻¹' X) := by ext; simp
                  rw [Function.update_self, hX', hY₁']; exact hnext₁
                · have hX' : (·, w) ⁻¹' insert (d₁, w₁) X = (·, w) ⁻¹' X := by ext; simp [hw]
                  have hY' : (·, w) ⁻¹' insert (u, w₁) Y = (·, w) ⁻¹' Y := by ext; simp [hw]
                  rw [Function.update_of_ne hw, hX', hY']; exact hfib w

/-- Playing Dominator's `k`-move S-game strategy independently on each `G`-fiber of `G □ H` wins
the S-game in `|W| * k` moves. -/
theorem stallerTurnDomWinsIn_boxProd_left [Fintype W] {G : SimpleGraph V} (H : SimpleGraph W)
    {k : ℕ} (hG : G.StallerTurnDomWinsIn k ∅ ∅) :
    (G □ H).StallerTurnDomWinsIn (Fintype.card W * k) ∅ ∅ :=
  boxProd_stallerTurnDomWinsIn_sum H (Fintype.card W * k) (fun _ ↦ k)
    (by simp) disjoint_bot_left fun _ ↦ hG

/-- Left-factor S-game Cartesian product bound
$\gamma_{\mathrm{MB}}'(G \mathbin{\square} H) \le |W| \cdot \gamma_{\mathrm{MB}}'(G)$. -/
theorem mbdSecondNumber_boxProd_le_left [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).mbdSecondNumber ≤ (Fintype.card W : ℕ∞) * G.mbdSecondNumber := by
  rcases isEmpty_or_nonempty W with hW | hW
  · have h0 : (G □ H).mbdSecondNumber ≤ (0 : ℕ∞) := ((G □ H).mbdSecondNumber_le_natCast_iff 0).mpr
      (.of_isDominatingSet ((G □ H).isDominatingSet_empty_iff.mpr inferInstance) 0)
    simpa [Fintype.card_eq_zero] using h0
  · by_cases htop : G.mbdSecondNumber = ⊤
    · have hne : (Fintype.card W : ℕ∞) ≠ 0 := by simp [Fintype.card_ne_zero]
      simp [htop, ENat.mul_top hne]
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
      rw [← hk, ← Nat.cast_mul, mbdSecondNumber_le_natCast_iff]
      exact stallerTurnDomWinsIn_boxProd_left H
        ((G.mbdSecondNumber_le_natCast_iff k).mp hk.symm.le)

/-- Right-factor S-game Cartesian product bound
$\gamma_{\mathrm{MB}}'(G \mathbin{\square} H) \le |V| \cdot \gamma_{\mathrm{MB}}'(H)$. -/
theorem mbdSecondNumber_boxProd_le_right [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).mbdSecondNumber ≤ (Fintype.card V : ℕ∞) * H.mbdSecondNumber := by
  rw [(boxProdComm G H).mbdSecondNumber_eq]; exact mbdSecondNumber_boxProd_le_left H G

/-- **Cartesian Product Outcome Theorem** (Forcan–Qi): if $o(G) = \mathcal{D}$ or
$o(H) = \mathcal{D}$, then $o(G \mathbin{\square} H) = \mathcal{D}$. -/
theorem mbdOutcome_boxProd_eq_D [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.mbdOutcome = .D ∨ H.mbdOutcome = .D) : (G □ H).mbdOutcome = .D := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top]
  rcases h with hG | hH
  · exact ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top _)
      ((G.mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top).mp hG)) (mbdSecondNumber_boxProd_le_left G H)
  · exact ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top _)
      ((H.mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top).mp hH))
      (mbdSecondNumber_boxProd_le_right G H)

@[simp] theorem mbdNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.mbdNumber = 0 :=
  nonpos_iff_eq_zero.mp ((G.mbdNumber_le_natCast_iff 0).mpr (G.isDominatingSet_empty_iff.mpr ‹_›))

@[simp] theorem mbdSecondNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.mbdSecondNumber = 0 :=
  nonpos_iff_eq_zero.mp ((G.mbdSecondNumber_le_natCast_iff 0).mpr
    (.of_isDominatingSet (G.isDominatingSet_empty_iff.mpr ‹_›) 0))

@[simp] theorem mbdOutcome_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.mbdOutcome = .D :=
  (G.mbdOutcome_eq_D_iff_sGame).mpr
    ⟨0, .of_isDominatingSet (G.isDominatingSet_empty_iff.mpr ‹_›) 0⟩

@[simp] theorem mbdNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    G.mbdNumber = 1 := by
  refine le_antisymm ?_ (one_le_mbdNumber G)
  have hdom : G.IsDominatingSet (insert default ∅) :=
    isDominatingSet_iff.mpr fun u ↦ Or.inl (Set.mem_insert_iff.mpr (Or.inl (Unique.eq_default u)))
  exact (G.mbdNumber_le_natCast_iff 1).mpr
    (Or.inr ⟨not_isStallerWinningSet_empty G, default, by simp, Or.inl hdom⟩)

@[simp] theorem mbdSecondNumber_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    G.mbdSecondNumber = ⊤ := by
  rw [mbdSecondNumber_eq_top_iff_not_dominatorWinsSGame]; rintro ⟨k, hk⟩
  have hndom : ¬ G.IsDominatingSet ∅ := by simp
  rcases hk with hd | ⟨_, _, hall⟩
  · exact hndom hd
  · have hwin : G.IsStallerWinningSet (insert default ∅) :=
      ⟨default, fun u _ ↦ Set.mem_insert_iff.mpr (Or.inl (Unique.eq_default u))⟩
    cases k with
    | zero => exact hndom (hall default (by simp))
    | succ _ => exact (hall default (by simp)).elim hndom fun ⟨hY, _⟩ ↦ hY hwin

@[simp] theorem smbdNumber_of_unique [Unique V] (G : SimpleGraph V) : G.smbdNumber = ⊤ := by
  let _ : Fintype V := Fintype.ofSubsingleton default
  rw [smbdNumber_eq_top_iff, stallerWinsDGame_iff_not_dominatorWinsDGame, not_not,
    ← mbdNumber_ne_top_iff]; simp

@[simp] theorem smbdSecondNumber_of_unique [Unique V] (G : SimpleGraph V) :
    G.smbdSecondNumber = 1 := by
  refine le_antisymm ?_ (one_le_smbdSecondNumber G)
  have hwin : G.IsStallerWinningSet (insert default ∅) :=
    ⟨default, fun u _ ↦ Set.mem_insert_iff.mpr (Or.inl (Unique.eq_default u))⟩
  exact (G.smbdSecondNumber_le_natCast_iff 1).mpr (Or.inr ⟨by simp, default, by simp, Or.inl hwin⟩)

@[simp] theorem mbdOutcome_of_unique [Unique V] (G : SimpleGraph V) :
    G.mbdOutcome = .N := by
  let _ : Fintype V := Fintype.ofSubsingleton default
  exact (G.mbdOutcome_eq_N_iff_mbdNumber).mpr ⟨by simp, by simp⟩

/-- Complete Maker–Breaker domination profile of $K_1$. -/
theorem mbd_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).mbdOutcome = .N ∧ (⊥ : SimpleGraph (Fin 1)).mbdNumber = 1 ∧
    (⊥ : SimpleGraph (Fin 1)).mbdSecondNumber = ⊤ ∧ (⊥ : SimpleGraph (Fin 1)).smbdNumber = ⊤ ∧
    (⊥ : SimpleGraph (Fin 1)).smbdSecondNumber = 1 := by simp

@[simp] theorem mbdSecondNumber_pathGraph_two : (pathGraph 2).mbdSecondNumber = 1 := by
  refine le_antisymm ?_ (one_le_mbdSecondNumber (pathGraph 2))
  have hadj : (pathGraph 2).Adj 0 1 := by simp [pathGraph_adj]
  let M := (pathGraph 2).subgraphOfAdj hadj
  have hperf : M.IsPerfectMatching :=
    ⟨Subgraph.IsMatching.subgraphOfAdj hadj, fun v ↦ by fin_cases v <;> simp [M]⟩
  have hedge : M.edgeSet = {s((0 : Fin 2), 1)} := by ext e; induction e using Sym2.ind; simp [M]
  exact (mbdSecondNumber_le_of_isPerfectMatching hperf).trans (by simp [hedge])

@[simp] theorem mbdNumber_pathGraph_two : (pathGraph 2).mbdNumber = 1 :=
  le_antisymm ((pathGraph 2).mbdNumber_le_mbdSecondNumber.trans_eq mbdSecondNumber_pathGraph_two)
    (one_le_mbdNumber (pathGraph 2))

@[simp] theorem mbdOutcome_pathGraph_two : (pathGraph 2).mbdOutcome = .D :=
  ((pathGraph 2).mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top).mpr (by simp)

/-- Complete outcome benchmark $o(K_1 \oplus K_1) = \mathcal{S}$. -/
theorem mbdOutcome_sum_bot_fin_one :
    ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊥ : SimpleGraph (Fin 1))).mbdOutcome = .S := by simp

end BoxProdAndBenchmarks

end SimpleGraph
