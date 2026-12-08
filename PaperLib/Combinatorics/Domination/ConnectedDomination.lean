module

public import PaperLib.Combinatorics.Domination.StepDomination
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.List.TFAE
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import Mathlib.Tactic.TFAE

/-!
# Connected Domination, Cut Vertices, and Furuya's Characterization

Reusable bounds and structural characterizations for connected dominating sets
(`SimpleGraph.IsConnectedDominatingSet`) and the connected domination number $\gamma_c(G)$
(`SimpleGraph.connectedDominationNumber`, imported from `StepDomination`), covering cut-vertex
containment, the sharp bound $\gamma_c(G) \le 3\gamma(G) - 2$, the canonical pendant-clique and
pendant-star families $K_n^*$ (`SimpleGraph.pendantCliqueGraph`) and $K_{1,n}^*$
(`SimpleGraph.pendantStarGraph`) with their `Fin`-indexed realizations, and Furuya's theorem
(2018) characterizing hereditary boundedness of $\gamma$ and $\gamma_c$.

## Main declarations

- **Connected domination & bounds**: `IsConnectedDominatingSet` (`.isDominatingSet`,
  `.connected_induce`), `not_isConnectedDominatingSet_empty`, `isConnectedDominatingSet_univ_iff`,
  `connectedDominationNumber_le_card`, `coe_dominationNumber_le_connectedDominationNumber`,
  `connectedDominationNumber_anti`, `IsCutVertex.mem_of_isConnectedDominatingSet`,
  `toNat_connectedDominationNumber_le_three_mul_dominationNumber_sub_two`,
  `connectedDominationNumber_le_three_mul_dominationNumber_sub_two`,
  `connectedDominationNumber_le_three_mul_dominationNumber`.
- **Forbidden families & Furuya's theorem**: `pendantCliqueGraph` (`IsoAttachPendants`, `Fin`,
  `FinIso`), `pendantStarGraph` (`IsoAttachPendants`, `Fin`, `FinIso`), connectedness & domination
  lower bounds, `le_three_mul_dominationNumber_pathGraph`, `isIndContained_pathGraph_of_dist_eq`,
  `_of_edist_eq`, `isIndContained_pathGraph_mono`,
  `dist_le_sub_two_of_isInducedSubgraphFree_pathGraph`,
  `exists_dominationNumber_le_of_pendantStar_pendantClique_pathGraph_free`,
  `exists_connectedDominationNumber_le_of_pendantStar_pendantClique_pathGraph_free`,
  `furuya_domination_tfae`, witnesses on `K_2`/`P_3`/`P_4`/`P_6`, and necessity separations.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Connected Dominating Sets -/

section ConnectedDominatingSet

variable {V : Type*}

lemma IsConnectedDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (h : G.IsConnectedDominatingSet S) : G.IsDominatingSet S := h.2

lemma IsConnectedDominatingSet.connected_induce {G : SimpleGraph V} {S : Set V}
    (h : G.IsConnectedDominatingSet S) : (G.induce S).Connected := h.1

lemma not_isConnectedDominatingSet_empty (G : SimpleGraph V) :
    ¬ G.IsConnectedDominatingSet ∅ := fun h ↦ by obtain ⟨_, hv⟩ := h.nonempty; exact hv

lemma isConnectedDominatingSet_univ_iff (G : SimpleGraph V) :
    G.IsConnectedDominatingSet Set.univ ↔ G.Connected := by
  rw [isConnectedDominatingSet_iff, and_iff_left G.isDominatingSet_univ,
    G.induceUnivIso.connected_iff]

/-- Decidability of connected domination for a finset in a finite decidable graph. -/
local instance instDecidableIsConnectedDominatingSetCoe [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Decidable (G.IsConnectedDominatingSet (S : Set V)) :=
  decidable_of_iff' ((G.induce (S : Set V)).Connected ∧ G.IsDominatingSet (S : Set V))
    isConnectedDominatingSet_iff

/-- Positive witness: `Set.univ` is a connected dominating set of `K₂`. -/
theorem isConnectedDominatingSet_top_fin_two_univ :
    (⊤ : SimpleGraph (Fin 2)).IsConnectedDominatingSet Set.univ :=
  ((⊤ : SimpleGraph (Fin 2)).isConnectedDominatingSet_univ_iff).mpr connected_top

/-- Negative witness: `{0}` is not a connected dominating set of `pathGraph 3`. -/
theorem not_isConnectedDominatingSet_pathGraph_three_singleton :
    ¬ (pathGraph 3).IsConnectedDominatingSet ({0} : Set (Fin 3)) := fun h ↦ by
  obtain ⟨v, hv, hadj⟩ := (isDominatingSet_iff.mp h.isDominatingSet 2).resolve_left (by decide)
  exact absurd ((by simpa using hv : v = 0) ▸ hadj) (by decide)

/-- Separation witness: `{0, 2}` dominates `pathGraph 3` without being connected dominating. -/
theorem isDominatingSet_and_not_isConnectedDominatingSet_pathGraph_three_pair :
    (pathGraph 3).IsDominatingSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
      ¬ (pathGraph 3).IsConnectedDominatingSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
  ⟨by decide, fun h ↦ (by decide :
    ¬ (pathGraph 3).IsConnectedDominatingSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3))) h⟩

end ConnectedDominatingSet

/-! ### 2. Connected Domination Number, Cut Vertices, and the `3γ - 2` Bound -/

section ConnectedDominationNumber

variable {V : Type*}

lemma connectedDominationNumber_le_card [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    G.connectedDominationNumber ≤ Fintype.card V :=
  hG.connectedStepDominationNumber_le_card 1

/-- In every finite graph, `(G.dominationNumber : ℕ∞) ≤ G.connectedDominationNumber`. -/
theorem coe_dominationNumber_le_connectedDominationNumber [Fintype V] (G : SimpleGraph V) :
    (G.dominationNumber : ℕ∞) ≤ G.connectedDominationNumber := by
  by_cases hG : G.Connected
  · rw [← hG.coe_toNat_connectedDominationNumber, Nat.cast_le]
    exact hG.dominationNumber_le_toNat_connectedDominationNumber
  · rw [connectedDominationNumber_eq_top_of_not_connected hG]
    exact le_top

/-- Adding edges cannot increase `SimpleGraph.connectedDominationNumber`. -/
theorem connectedDominationNumber_anti {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.connectedDominationNumber ≤ G.connectedDominationNumber := by
  rw [connectedDominationNumber_eq, connectedDominationNumber_eq]
  exact le_iInf₂ fun D hD ↦ iInf₂_le_of_le D (hD.of_le hGH) le_rfl

/-- **Cut-vertex containment**: every cut vertex of `G` belongs to every connected dominating set
of `G` (`G.Connected` follows automatically from `hS`). -/
theorem IsCutVertex.mem_of_isConnectedDominatingSet {G : SimpleGraph V} {S : Set V} {v : V}
    (hS : G.IsConnectedDominatingSet S) (hv : G.IsCutVertex v) : v ∈ S := by
  by_contra hvS
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, -, hsep⟩ := hv
  have hwalkToS : ∀ x : V, x ≠ v → ∃ x' ∈ S, ∃ q : G.Walk x x', v ∉ q.support := fun x hxv ↦ by
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, Walk.nil, by simp [hxv.symm]⟩
    · obtain ⟨x', hx'S, hadj⟩ := (isDominatingSet_iff.mp hS.isDominatingSet x).resolve_left hxS
      refine ⟨x', hx'S, hadj.toWalk, fun hmem ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl <;> contradiction
  obtain ⟨u', hu'S, qu, hqu⟩ := hwalkToS u huv
  obtain ⟨w', hw'S, qw, hqw⟩ := hwalkToS w hwv
  obtain ⟨qmid⟩ := hS.connected_induce ⟨u', hu'S⟩ ⟨w', hw'S⟩
  let qmid' : G.Walk u' w' := (qmid.map (Embedding.induce S).toHom).copy rfl rfl
  have hqmid_supp : qmid'.support = (qmid.map (Embedding.induce S).toHom).support :=
    Walk.support_copy _ rfl rfl
  have hqmid : v ∉ qmid'.support := by
    rw [hqmid_supp, Walk.support_map, List.mem_map]
    rintro ⟨y, -, hy⟩; exact hvS (hy ▸ y.2)
  have hfull := hsep ((qu.append qmid').append qw.reverse)
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hfull
  rcases hfull with (h | h) | h <;> first | exact hqu h | exact hqmid h | exact hqw h

private lemma exists_connectedDominating_super_of_dominating [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    ∀ k : ℕ, ∀ S : Finset V, G.IsDominatingSet (S : Set V) → S.Nonempty →
      Nat.card (G.induce (S : Set V)).ConnectedComponent = k + 1 →
      ∃ T : Finset V, G.IsConnectedDominatingSet (T : Set V) ∧ T.card ≤ S.card + 2 * k := by
  classical
  cases nonempty_fintype V
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hS_dom hS_ne hcomp
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.zero_add, card_connectedComponent_eq_one_iff] at hcomp
      exact ⟨S, ⟨hcomp, hS_dom⟩, by omega⟩
    · have hnot_conn : ¬ (G.induce (S : Set V)).Connected := by
        rw [← card_connectedComponent_eq_one_iff, hcomp]; omega
      have hnot_pre : ¬ (G.induce (S : Set V)).Preconnected := fun hpre ↦
        hnot_conn { preconnected := hpre, nonempty := ⟨⟨hS_ne.choose, hS_ne.choose_spec⟩⟩ }
      simp only [Preconnected, not_forall] at hnot_pre
      obtain ⟨u₀, v₀, hnot_reach⟩ := hnot_pre
      let P : Finset (V × V) := (S ×ˢ S).filter fun p ↦
        ∃ (hp1 : p.1 ∈ S) (hp2 : p.2 ∈ S),
          ¬ (G.induce (S : Set V)).Reachable ⟨p.1, hp1⟩ ⟨p.2, hp2⟩
      obtain ⟨⟨u, v⟩, huv_P, huv_min⟩ := P.exists_min_image (fun p ↦ G.dist p.1 p.2)
        ⟨(u₀.1, v₀.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨u₀.2, v₀.2⟩, u₀.2, v₀.2, hnot_reach⟩⟩
      obtain ⟨_, huS, hvS, huv_nreach⟩ := Finset.mem_filter.mp huv_P
      have huv_ne : u ≠ v := fun h ↦ huv_nreach (by subst h; exact Reachable.rfl)
      have hd_le3 : G.dist u v ≤ 3 := by
        by_contra hgt4; have hd_ge4 : 4 ≤ G.dist u v := by omega
        obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist u v; let w : V := p.getVert 2
        have hw_u : G.dist u w ≤ 2 := (dist_le (p.take 2)).trans_eq
          (by rw [Walk.take_length, hp_len, min_eq_left (by omega)])
        have hw_v : G.dist w v ≤ G.dist u v - 2 :=
          (dist_le (p.drop 2)).trans_eq (by rw [Walk.drop_length, hp_len])
        obtain ⟨s, hsS, hws⟩ : ∃ s ∈ S, G.dist w s ≤ 1 := by
          by_cases hwS : w ∈ S
          · exact ⟨w, hwS, by simp⟩
          · obtain ⟨s, hsS, hadj⟩ := (isDominatingSet_iff.mp hS_dom w).resolve_left hwS
            exact ⟨s, hsS, (dist_eq_one_iff_adj.mpr hadj).le⟩
        have hus : G.dist u s < G.dist u v := by
          have := hG.dist_triangle (u := u) (v := w) (w := s); omega
        have hsv : G.dist s v < G.dist u v := by
          have := hG.dist_triangle (u := s) (v := w) (w := v)
          have hsw : G.dist s w = G.dist w s := dist_comm; omega
        by_cases hreach_us : (G.induce (S : Set V)).Reachable ⟨u, huS⟩ ⟨s, hsS⟩
        · have hmin := huv_min (s, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsS, hvS⟩,
            hsS, hvS, fun h ↦ huv_nreach (hreach_us.trans h)⟩)
          dsimp only at hmin; omega
        · have hmin := huv_min (u, s) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hsS⟩,
            huS, hsS, hreach_us⟩)
          dsimp only at hmin; omega
      obtain ⟨p, hp_len⟩ := hG.exists_walk_length_eq_dist u v
      let S' : Finset V := S ∪ p.support.toFinset
      have hSS' : S ⊆ S' := Finset.subset_union_left
      have hS'_ne : S'.Nonempty := hS_ne.mono hSS'
      have hcard_S' : S'.card ≤ S.card + 2 := by
        have hsub : p.support.toFinset \ S ⊆ p.support.toFinset \ {u, v} := fun x hx ↦ by
          rw [Finset.mem_sdiff] at hx ⊢
          exact ⟨hx.1, fun hmem ↦ hx.2 (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl <;> assumption)⟩
        have hpair : ({u, v} : Finset V) ⊆ p.support.toFinset := fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact List.mem_toFinset.mpr p.start_mem_support
          · exact List.mem_toFinset.mpr p.end_mem_support
        have hcs : p.support.toFinset.card ≤ 4 :=
          (List.toFinset_card_le p.support).trans (by rw [p.length_support]; omega)
        have hcd : (p.support.toFinset \ S).card ≤ 2 := by
          calc (p.support.toFinset \ S).card ≤ (p.support.toFinset \ {u, v}).card :=
                Finset.card_le_card hsub
            _ = p.support.toFinset.card - 2 := by
                rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair huv_ne]
            _ ≤ 2 := by omega
        calc S'.card = (S ∪ (p.support.toFinset \ S)).card := by
              rw [Finset.union_sdiff_self_eq_union]
          _ ≤ S.card + (p.support.toFinset \ S).card := Finset.card_union_le _ _
          _ ≤ S.card + 2 := Nat.add_le_add_left hcd _
      let ι : G.induce (S : Set V) →g G.induce (S' : Set V) := ⟨fun x ↦ ⟨x.1, hSS' x.2⟩, fun h ↦ h⟩
      let f : (G.induce (S : Set V)).ConnectedComponent →
          (G.induce (S' : Set V)).ConnectedComponent := ConnectedComponent.map ι
      have hf_surj : Function.Surjective f := fun c' ↦ by
        obtain ⟨⟨x, hxS'⟩, rfl⟩ := c'.exists_rep
        rcases Finset.mem_union.mp hxS' with hxS | hxp
        · exact ⟨(G.induce (S : Set V)).connectedComponentMk ⟨x, hxS⟩, rfl⟩
        · have hxp' : x ∈ p.support := List.mem_toFinset.mp hxp
          exact ⟨(G.induce (S : Set V)).connectedComponentMk ⟨u, huS⟩,
            ConnectedComponent.sound ⟨(p.takeUntil x hxp').induce (S' : Set V) fun y hy ↦
              Finset.mem_coe.mpr (Finset.mem_union_right _
                (List.mem_toFinset.mpr (p.support_takeUntil_subset_support hxp' hy)))⟩⟩
      let cu := (G.induce (S : Set V)).connectedComponentMk ⟨u, huS⟩
      let cv := (G.induce (S : Set V)).connectedComponentMk ⟨v, hvS⟩
      have hcu_ne_cv : cu ≠ cv := fun heq ↦ huv_nreach (ConnectedComponent.exact heq)
      have hf_eq : f cu = f cv := ConnectedComponent.sound ⟨p.induce (S' : Set V) fun y hy ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ (List.mem_toFinset.mpr hy))⟩
      let g : {c : (G.induce (S : Set V)).ConnectedComponent // c ≠ cu} →
          (G.induce (S' : Set V)).ConnectedComponent := fun c ↦ f c.1
      have hg_surj : Function.Surjective g := fun b ↦ by
        obtain ⟨a, rfl⟩ := hf_surj b; by_cases ha : a = cu
        · exact ⟨⟨cv, hcu_ne_cv.symm⟩, ha ▸ hf_eq.symm⟩
        · exact ⟨⟨a, ha⟩, rfl⟩
      have hcard_lt : Nat.card (G.induce (S' : Set V)).ConnectedComponent <
          Nat.card (G.induce (S : Set V)).ConnectedComponent := by
        refine lt_of_le_of_lt (Nat.card_le_card_of_surjective g hg_surj) ?_
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
        have hpos := @Fintype.card_pos _ _ ⟨cu⟩; simp only [Fintype.card_unique]; omega
      have hne' : Nonempty (G.induce (S' : Set V)).ConnectedComponent :=
        ⟨(G.induce (S' : Set V)).connectedComponentMk ⟨hS'_ne.choose, hS'_ne.choose_spec⟩⟩
      have hne_empty' : 1 ≤ Nat.card (G.induce (S' : Set V)).ConnectedComponent := Nat.card_pos
      let k' : ℕ := Nat.card (G.induce (S' : Set V)).ConnectedComponent - 1
      obtain ⟨T, hT_cdom, hT_card⟩ := ih k' (by dsimp [k']; omega) S'
        (hS_dom.mono (Finset.coe_subset.mpr hSS')) hS'_ne (by dsimp [k']; omega)
      exact ⟨T, hT_cdom, by omega⟩

/-- **Connected domination bound in terms of domination number** ($\mathbb{N}$ form): for every
finite connected simple graph `G`, $\gamma_c(G) \le 3\gamma(G) - 2$. -/
theorem toNat_connectedDominationNumber_le_three_mul_dominationNumber_sub_two [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.connectedDominationNumber.toNat ≤ 3 * G.dominationNumber - 2 := by
  classical
  obtain ⟨D, hD_dom, hD_card⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hD_ne : D.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.coe_empty, isDominatingSet_empty_iff] at hD_dom
    obtain ⟨v⟩ := hG.nonempty; exact isEmptyElim v
  have hneD : Nonempty (G.induce (D : Set V)).ConnectedComponent :=
    ⟨(G.induce (D : Set V)).connectedComponentMk ⟨hD_ne.choose, hD_ne.choose_spec⟩⟩
  have hcomp_pos : 1 ≤ Nat.card (G.induce (D : Set V)).ConnectedComponent := Nat.card_pos
  have hcomp_le : Nat.card (G.induce (D : Set V)).ConnectedComponent ≤ D.card := by
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective
      (G.induce (D : Set V)).connectedComponentMk Quot.mk_surjective
  let k : ℕ := Nat.card (G.induce (D : Set V)).ConnectedComponent - 1
  obtain ⟨T, hT_cdom, hT_card⟩ :=
    exists_connectedDominating_super_of_dominating hG k D hD_dom hD_ne (by dsimp [k]; omega)
  have hle := hT_cdom.toNat_connectedDominationNumber_le; omega

/-- **Connected domination bound in terms of domination number**: for every finite connected
simple graph `G`, $\gamma_c(G) \le 3\gamma(G) - 2$. -/
theorem connectedDominationNumber_le_three_mul_dominationNumber_sub_two [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.connectedDominationNumber ≤ ((3 * G.dominationNumber - 2 : ℕ) : ℕ∞) := by
  rw [← hG.coe_toNat_connectedDominationNumber, Nat.cast_le]
  exact toNat_connectedDominationNumber_le_three_mul_dominationNumber_sub_two hG

/-- Weakened multiplicative form: $\gamma_c(G) \le 3\gamma(G)$ for every finite connected graph. -/
theorem connectedDominationNumber_le_three_mul_dominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.connectedDominationNumber ≤ ((3 * G.dominationNumber : ℕ) : ℕ∞) :=
  (connectedDominationNumber_le_three_mul_dominationNumber_sub_two hG).trans
    (Nat.cast_le.mpr (Nat.sub_le _ _))

/-- Concrete evaluation: any nonempty complete graph has connected domination number `1`. -/
theorem connectedDominationNumber_top [Nonempty V] :
    (⊤ : SimpleGraph V).connectedDominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_connectedDominationNumber
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hS : (⊤ : SimpleGraph V).IsConnectedDominatingSet ({v₀} : Set V) :=
    ⟨(⊤ : SimpleGraph V).connected_induce_singleton v₀, isDominatingSet_iff.mpr fun u ↦
      (eq_or_ne u v₀).imp Set.mem_singleton_iff.mpr
        fun hne ↦ ⟨v₀, Set.mem_singleton v₀, hne⟩⟩
  simpa using hS.connectedDominationNumber_le

private lemma card_closedNeighborFinset_pathGraph_le_three (n : ℕ) (v : Fin n) :
    ((pathGraph n).closedNeighborFinset v).card ≤ 3 := by
  have hsub : ((pathGraph n).closedNeighborFinset v).image Fin.val ⊆
      ({v.1 - 1, v.1, v.1 + 1} : Finset ℕ) := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    rw [mem_closedNeighborFinset, pathGraph_adj] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hw with rfl | (h | h) <;> omega
  exact ((Finset.card_image_of_injective _ Fin.val_injective).symm.le.trans
    (Finset.card_le_card hsub)).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ Finset.card_le_two))

private lemma pathGraph_cutVertex {m : ℕ} {i : Fin m} (hi0 : 1 ≤ i.1) (hil : i.1 + 1 < m) :
    (pathGraph m).IsCutVertex i := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  have hconn : (pathGraph m).Connected :=
    (show m = (m - 1) + 1 by omega) ▸ connected_pathGraph_add_one (m - 1)
  exact ⟨⟨0, by omega⟩, ⟨m - 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega),
    Fin.ne_of_val_ne (by dsimp; omega), hconn _ _, fun p ↦ Walk.mem_support_hasse_of_ge_of_le
      (Fin m) p (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega))⟩

/-- Sharpness witness for $\gamma_c(G) \le 3\gamma(G) - 2$: `pathGraph 6` satisfies
$\gamma(P_6) = 2$ and $\gamma_c(P_6) = 4 = 3\gamma(P_6) - 2$. -/
theorem pathGraph_six_sharp_three_mul_dominationNumber_sub_two :
    (pathGraph 6).dominationNumber = 2 ∧
      (pathGraph 6).connectedDominationNumber = 4 ∧
      (pathGraph 6).connectedDominationNumber =
        ((3 * (pathGraph 6).dominationNumber - 2 : ℕ) : ℕ∞) := by
  have hconn : (pathGraph 6).Connected := connected_pathGraph_add_one 5
  have hγ_le : (pathGraph 6).dominationNumber ≤ 2 :=
    ((pathGraph 6).dominationNumber_le_of_isDominatingSet
      (S := ({1, 4} : Finset (Fin 6))) (by decide)).trans_eq (by decide)
  have hγ_ge : 2 ≤ (pathGraph 6).dominationNumber := by
    obtain ⟨D, hD, hcard⟩ := (pathGraph 6).exists_isDominatingSet_card_eq_dominationNumber
    have h6 : 6 ≤ D.card * 3 := calc
      6 = ((pathGraph 6).finsetClosedNeighborFinset D).card := by
            rw [(pathGraph 6).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ D |>.mp hD]
            decide
      _ ≤ D.card * 3 := by
          rw [(pathGraph 6).finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
          exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun v _ ↦
            card_closedNeighborFinset_pathGraph_le_three 6 v).trans_eq
            (by rw [Finset.sum_const, smul_eq_mul]))
    omega
  have hγ : (pathGraph 6).dominationNumber = 2 := le_antisymm hγ_le hγ_ge
  have hγc_le : (pathGraph 6).connectedDominationNumber ≤ 4 :=
    (connectedDominationNumber_le_three_mul_dominationNumber_sub_two hconn).trans
      (by rw [hγ]; norm_num)
  have hγc_ge : (4 : ℕ∞) ≤ (pathGraph 6).connectedDominationNumber := by
    obtain ⟨S, hS, _, henat⟩ := hconn.exists_isConnectedDominatingSet_card_eq
    have hsub : ({1, 2, 3, 4} : Finset (Fin 6)) ⊆ S := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;>
        exact (pathGraph_cutVertex (by decide) (by decide)).mem_of_isConnectedDominatingSet hS
    rw [← henat]
    exact_mod_cast (by decide : ({1, 2, 3, 4} : Finset (Fin 6)).card = 4) ▸
      Finset.card_le_card hsub
  have hγc : (pathGraph 6).connectedDominationNumber = 4 := le_antisymm hγc_le hγc_ge
  exact ⟨hγ, hγc, by rw [hγ, hγc]; norm_num⟩

end ConnectedDominationNumber

/-! ### 3. Canonical Forbidden Graphs for Furuya's Theorem -/

section PendantCliqueAndStar

private lemma card_pendant_pairs_le {V : Type*} {n : ℕ} (S : Finset V)
    (a b : Fin n → V) (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hmem : ∀ i, a i ∈ S ∨ b i ∈ S) : n ≤ S.card := by
  classical
  let g : Fin n → V := fun i ↦ if b i ∈ S then b i else a i
  have hg : Function.Injective g := fun i j hij ↦ by
    dsimp [g] at hij; split_ifs at hij
    · exact hb hij
    · exact absurd hij.symm (hab j i)
    · exact absurd hij (hab i j)
    · exact ha hij
  have hle : (Finset.univ.image g).card ≤ S.card := Finset.card_le_card fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; dsimp [g]; split_ifs with h
    · exact h
    · exact (hmem i).resolve_right h
  exact ((Finset.card_image_of_injective _ hg).trans
    (Finset.card_univ.trans (Fintype.card_fin n))).symm.le.trans hle

/-- The **pendant-clique graph** $K_n^*$ on `Fin n ⊕ Fin n`, obtained from `K_n` on `Sum.inl` by
attaching one pendant leaf `Sum.inr i` to each clique vertex `Sum.inl i`. -/
def pendantCliqueGraph (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj | .inl i, .inl j => i ≠ j | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | i <;> rcases y with j | j <;> first | exact h.symm | exact False.elim h⟩
  loopless := ⟨fun x h ↦ by rcases x with i | i <;> first | exact h rfl | exact h⟩

lemma pendantCliqueGraph_def (n : ℕ) (x y : Fin n ⊕ Fin n) :
    (pendantCliqueGraph n).Adj x y ↔ match x, y with
      | .inl i, .inl j => i ≠ j | .inl i, .inr j => i = j
      | .inr i, .inl j => i = j | .inr _, .inr _ => False := Iff.rfl

@[simp, grind =] lemma pendantCliqueGraph_adj_inl_inl (n : ℕ) (i j : Fin n) :
    (pendantCliqueGraph n).Adj (Sum.inl i) (Sum.inl j) ↔ i ≠ j := Iff.rfl

@[simp, grind =] lemma pendantCliqueGraph_adj_inl_inr (n : ℕ) (i j : Fin n) :
    (pendantCliqueGraph n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := Iff.rfl

@[simp, grind =] lemma pendantCliqueGraph_adj_inr_inl (n : ℕ) (i j : Fin n) :
    (pendantCliqueGraph n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := Iff.rfl

@[simp, grind =] lemma pendantCliqueGraph_adj_inr_inr (n : ℕ) (i j : Fin n) :
    (pendantCliqueGraph n).Adj (Sum.inr i) (Sum.inr j) ↔ False := Iff.rfl

instance instDecidableRelPendantCliqueGraph (n : ℕ) : DecidableRel (pendantCliqueGraph n).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j))
  | .inl i, .inr j => inferInstanceAs (Decidable (i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (i = j))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Canonical isomorphism identifying `pendantCliqueGraph n` with
`(⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ 1)`. -/
def pendantCliqueGraphIsoAttachPendants (n : ℕ) :
    pendantCliqueGraph n ≃g (⊤ : SimpleGraph (Fin n)).attachPendants (fun _ ↦ 1) where
  toFun := fun | .inl i => .inl i | .inr i => .inr ⟨i, 0⟩
  invFun := fun | .inl i => .inl i | .inr ⟨i, _⟩ => .inr i
  left_inv x := by rcases x with _ | _ <;> rfl
  right_inv x := by
    rcases x with _ | ⟨_, j⟩ <;> [rfl; (have hj : j = 0 := Subsingleton.elim j 0; subst hj; rfl)]
  map_rel_iff' {x y} := by rcases x with i | i <;> rcases y with j | j <;> simp [top_adj, eq_comm]

theorem connected_pendantCliqueGraph_iff (n : ℕ) :
    (pendantCliqueGraph n).Connected ↔ 1 ≤ n := by
  rw [(pendantCliqueGraphIsoAttachPendants n).connected_iff,
    connected_attachPendants_iff, connected_top_iff]
  exact ⟨fun ⟨i⟩ ↦ Nat.pos_of_ne_zero fun hn ↦ by subst hn; exact Fin.elim0 i, fun hn ↦ ⟨⟨0, hn⟩⟩⟩

theorem connected_pendantCliqueGraph {n : ℕ} (hn : 1 ≤ n) : (pendantCliqueGraph n).Connected :=
  (connected_pendantCliqueGraph_iff n).mpr hn

/-- Every dominating set of `pendantCliqueGraph n` has cardinality at least `n`. -/
theorem le_dominationNumber_pendantCliqueGraph (n : ℕ) :
    n ≤ (pendantCliqueGraph n).dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := (pendantCliqueGraph n).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]; refine card_pendant_pairs_le S Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun _ _ h ↦ by cases h) fun i ↦ ?_
  by_cases h : Sum.inr i ∈ S
  · exact Or.inr h
  · obtain ⟨v, hvS, hadj⟩ := (isDominatingSet_iff.mp hS (Sum.inr i)).resolve_left h
    rcases v with j | j
    · simp only [pendantCliqueGraph_adj_inr_inl] at hadj
      exact Or.inl (hadj ▸ Finset.mem_coe.mp hvS)
    · simp at hadj

/-- Canonical equivalence `Fin n ⊕ Fin n ≃ Fin (2 * n)` used to pack `pendantCliqueGraph n`. -/
def pendantCliqueFinEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- The pendant-clique graph $K_n^*$ packed onto `Fin (2 * n)`. -/
def pendantCliqueFin (n : ℕ) : SimpleGraph (Fin (2 * n)) :=
  (pendantCliqueGraph n).comap (pendantCliqueFinEquiv n).symm

/-- Graph isomorphism between `pendantCliqueFin n` and `pendantCliqueGraph n`. -/
def pendantCliqueFinIso (n : ℕ) : pendantCliqueFin n ≃g pendantCliqueGraph n :=
  Iso.comap (pendantCliqueFinEquiv n).symm (pendantCliqueGraph n)

theorem connected_pendantCliqueFin {n : ℕ} (hn : 1 ≤ n) : (pendantCliqueFin n).Connected :=
  (pendantCliqueFinIso n).connected_iff.mpr (connected_pendantCliqueGraph hn)

theorem le_dominationNumber_pendantCliqueFin (n : ℕ) :
    n ≤ (pendantCliqueFin n).dominationNumber :=
  (pendantCliqueFinIso n).dominationNumber_eq ▸ le_dominationNumber_pendantCliqueGraph n

/-- The **pendant-star graph** $K_{1,n}^*$ on `Unit ⊕ Fin n ⊕ Fin n`, with root `Sum.inl ()`,
stem vertices `Sum.inr (Sum.inl i)`, and pendant leaves `Sum.inr (Sum.inr i)`. -/
def pendantStarGraph (n : ℕ) : SimpleGraph (Unit ⊕ Fin n ⊕ Fin n) where
  Adj | .inl _, .inr (.inl _) => True | .inr (.inl _), .inl _ => True
      | .inr (.inl i), .inr (.inr j) => i = j | .inr (.inr i), .inr (.inl j) => i = j
      | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | (i | i) <;> rcases y with _ | (j | j) <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | (i | i) <;> exact h⟩

lemma pendantStarGraph_def (n : ℕ) (x y : Unit ⊕ Fin n ⊕ Fin n) :
    (pendantStarGraph n).Adj x y ↔ match x, y with
      | .inl _, .inr (.inl _) => True | .inr (.inl _), .inl _ => True
      | .inr (.inl i), .inr (.inr j) => i = j | .inr (.inr i), .inr (.inl j) => i = j
      | _, _ => False := Iff.rfl

@[grind =] lemma pendantStarGraph_adj_inl_inl (n : ℕ) (u v : Unit) :
    (pendantStarGraph n).Adj (Sum.inl u) (Sum.inl v) ↔ False := Iff.rfl

@[simp] lemma pendantStarGraph_adj_inl_inr_inl (n : ℕ) (u : Unit) (i : Fin n) :
    (pendantStarGraph n).Adj (Sum.inl u) (Sum.inr (Sum.inl i)) := trivial

@[simp] lemma pendantStarGraph_adj_inr_inl_inl (n : ℕ) (i : Fin n) (u : Unit) :
    (pendantStarGraph n).Adj (Sum.inr (Sum.inl i)) (Sum.inl u) := trivial

@[simp, grind =] lemma pendantStarGraph_adj_inl_inr_inr (n : ℕ) (u : Unit) (i : Fin n) :
    (pendantStarGraph n).Adj (Sum.inl u) (Sum.inr (Sum.inr i)) ↔ False := Iff.rfl

@[simp, grind =] lemma pendantStarGraph_adj_inr_inr_inl (n : ℕ) (i : Fin n) (u : Unit) :
    (pendantStarGraph n).Adj (Sum.inr (Sum.inr i)) (Sum.inl u) ↔ False := Iff.rfl

@[simp, grind =] lemma pendantStarGraph_adj_inr_inl_inr_inl (n : ℕ) (i j : Fin n) :
    (pendantStarGraph n).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) ↔ False := Iff.rfl

@[simp, grind =] lemma pendantStarGraph_adj_inr_inl_inr_inr (n : ℕ) (i j : Fin n) :
    (pendantStarGraph n).Adj (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) ↔ i = j := Iff.rfl

@[simp, grind =] lemma pendantStarGraph_adj_inr_inr_inr_inl (n : ℕ) (i j : Fin n) :
    (pendantStarGraph n).Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) ↔ i = j := Iff.rfl

@[simp, grind =] lemma pendantStarGraph_adj_inr_inr_inr_inr (n : ℕ) (i j : Fin n) :
    (pendantStarGraph n).Adj (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) ↔ False := Iff.rfl

instance instDecidableRelPendantStarGraph (n : ℕ) : DecidableRel (pendantStarGraph n).Adj
  | .inl _, .inr (.inl _) => inferInstanceAs (Decidable True)
  | .inr (.inl _), .inl _ => inferInstanceAs (Decidable True)
  | .inr (.inl i), .inr (.inr j) => inferInstanceAs (Decidable (i = j))
  | .inr (.inr i), .inr (.inl j) => inferInstanceAs (Decidable (i = j))
  | .inl _, .inl _ | .inl _, .inr (.inr _) | .inr (.inr _), .inl _
  | .inr (.inl _), .inr (.inl _) | .inr (.inr _), .inr (.inr _) =>
      inferInstanceAs (Decidable False)

/-- Canonical isomorphism identifying `pendantStarGraph n` with attaching one pendant vertex to
every leaf of `starGraph (Sum.inl () : Unit ⊕ Fin n)`. -/
def pendantStarGraphIsoAttachPendants (n : ℕ) :
    pendantStarGraph n ≃g
      (starGraph (Sum.inl () : Unit ⊕ Fin n)).attachPendants
        (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) where
  toFun x := match x with
    | .inl _ => .inl (.inl ()) | .inr (.inl i) => .inl (.inr i)
    | .inr (.inr i) => .inr ⟨.inr i, ⟨0, by simp⟩⟩
  invFun x := match x with
    | .inl (.inl _) => .inl () | .inl (.inr i) => .inr (.inl i)
    | .inr ⟨.inl _, k⟩ => Fin.elim0 k | .inr ⟨.inr i, _⟩ => .inr (.inr i)
  left_inv x := by rcases x with _ | (_ | _) <;> rfl
  right_inv x := by
    rcases x with (_ | _) | ⟨_ | _, k⟩ <;>
      [rfl; rfl; exact Fin.elim0 k;
        (dsimp at k; have hk : k = 0 := Subsingleton.elim k 0; subst hk; rfl)]
  map_rel_iff' {x y} := by
    rcases x with _ | (i | i) <;> rcases y with _ | (j | j) <;> simp [eq_comm]

theorem connected_pendantStarGraph (n : ℕ) : (pendantStarGraph n).Connected := by
  rw [(pendantStarGraphIsoAttachPendants n).connected_iff, connected_attachPendants_iff]
  exact connected_starGraph (Sum.inl ())

/-- Every dominating set of `pendantStarGraph n` has cardinality at least `n`. -/
theorem le_dominationNumber_pendantStarGraph (n : ℕ) :
    n ≤ (pendantStarGraph n).dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := (pendantStarGraph n).exists_isDominatingSet_card_eq_dominationNumber
  rw [← hcard]; refine card_pendant_pairs_le S (fun i ↦ Sum.inr (Sum.inl i))
    (fun i ↦ Sum.inr (Sum.inr i)) (fun _ _ h ↦ by simpa using h)
    (fun _ _ h ↦ by simpa using h) (fun _ _ h ↦ by cases h) fun i ↦ ?_
  by_cases h : Sum.inr (Sum.inr i) ∈ S
  · exact Or.inr h
  · obtain ⟨v, hvS, hadj⟩ := (isDominatingSet_iff.mp hS (Sum.inr (Sum.inr i))).resolve_left h
    rcases v with _ | (j | j)
    · simp at hadj
    · simp only [pendantStarGraph_adj_inr_inr_inr_inl] at hadj
      exact Or.inl (hadj ▸ Finset.mem_coe.mp hvS)
    · simp at hadj

/-- Canonical equivalence `Unit ⊕ Fin n ⊕ Fin n ≃ Fin (2 * n + 1)`. -/
def pendantStarFinEquiv (n : ℕ) : Unit ⊕ Fin n ⊕ Fin n ≃ Fin (2 * n + 1) :=
  ((Equiv.ofUnique Unit (Fin 1)).sumCongr (pendantCliqueFinEquiv n)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_comm 1 (2 * n))))

/-- The pendant-star graph $K_{1,n}^*$ packed onto `Fin (2 * n + 1)`. -/
def pendantStarFin (n : ℕ) : SimpleGraph (Fin (2 * n + 1)) :=
  (pendantStarGraph n).comap (pendantStarFinEquiv n).symm

/-- Graph isomorphism between `pendantStarFin n` and `pendantStarGraph n`. -/
def pendantStarFinIso (n : ℕ) : pendantStarFin n ≃g pendantStarGraph n :=
  Iso.comap (pendantStarFinEquiv n).symm (pendantStarGraph n)

theorem connected_pendantStarFin (n : ℕ) : (pendantStarFin n).Connected :=
  (pendantStarFinIso n).connected_iff.mpr (connected_pendantStarGraph n)

theorem le_dominationNumber_pendantStarFin (n : ℕ) : n ≤ (pendantStarFin n).dominationNumber :=
  (pendantStarFinIso n).dominationNumber_eq ▸ le_dominationNumber_pendantStarGraph n

/-- Since `pathGraph n` has maximum degree at most `2`, $n \le 3\gamma(P_n)$. -/
theorem le_three_mul_dominationNumber_pathGraph (n : ℕ) :
    n ≤ 3 * (pathGraph n).dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := (pathGraph n).exists_isDominatingSet_card_eq_dominationNumber
  calc n = ((pathGraph n).finsetClosedNeighborFinset S).card := by
        rw [(pathGraph n).isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S |>.mp hS,
          Finset.card_univ, Fintype.card_fin]
    _ = (S.biUnion (pathGraph n).closedNeighborFinset).card := by
        rw [(pathGraph n).finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
    _ ≤ ∑ v ∈ S, ((pathGraph n).closedNeighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, 3 := Finset.sum_le_sum fun v _ ↦ card_closedNeighborFinset_pathGraph_le_three n v
    _ = 3 * (pathGraph n).dominationNumber := by rw [Finset.sum_const, smul_eq_mul, mul_comm, hcard]

end PendantCliqueAndStar

/-! ### 4. Shortest-Path Induced Subgraphs and Furuya's Theorem -/

section FuruyaTheorem

variable {V : Type*}

private def pathGraphEmbeddingOfVertices (G : SimpleGraph V) {m : ℕ} (x : Fin m → V)
    (hadj : ∀ i : Fin m, (hi : i.1 + 1 < m) → G.Adj (x i) (x ⟨i.1 + 1, hi⟩))
    (hnadj : ∀ i j : Fin m, i.1 + 2 ≤ j.1 → ¬ G.Adj (x i) (x j) ∧ x i ≠ x j) :
    pathGraph m ↪g G where
  toFun := x
  inj' := fun i j hij ↦ by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · by_cases h1 : i.1 + 1 = j.1
      · exact absurd (hij ▸ (Fin.ext h1 : (⟨i.1 + 1, h1 ▸ j.2⟩ : Fin m) = j) ▸
          hadj i (h1 ▸ j.2)) (G.loopless.irrefl _)
      · exact absurd hij (hnadj i j (by omega)).2
    · exact Fin.ext heq
    · by_cases h1 : j.1 + 1 = i.1
      · exact absurd (hij ▸ (Fin.ext h1 : (⟨j.1 + 1, h1 ▸ i.2⟩ : Fin m) = i) ▸
          hadj j (h1 ▸ i.2)) (G.loopless.irrefl _)
      · exact absurd hij.symm (hnadj j i (by omega)).2
  map_rel_iff' := fun {i j} ↦ ⟨fun hadj_ij ↦ by
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · by_cases h1 : i.1 + 1 = j.1
        · exact pathGraph_adj.mpr (Or.inl h1)
        · exact absurd hadj_ij (hnadj i j (by omega)).1
      · exact absurd ((Fin.ext heq : i = j) ▸ hadj_ij) (G.loopless.irrefl _)
      · by_cases h1 : j.1 + 1 = i.1
        · exact pathGraph_adj.mpr (Or.inr h1)
        · exact absurd hadj_ij.symm (hnadj j i (by omega)).1,
    fun hpath ↦ by
      rw [pathGraph_adj] at hpath; rcases hpath with h1 | h1
      · exact (Fin.ext h1 : (⟨i.1 + 1, h1 ▸ j.2⟩ : Fin m) = j) ▸ hadj i (h1 ▸ j.2)
      · exact ((Fin.ext h1 : (⟨j.1 + 1, h1 ▸ i.2⟩ : Fin m) = i) ▸ hadj j (h1 ▸ i.2)).symm⟩

/-- If `r` and `v` are reachable at graph distance `k = G.dist r v`, then `pathGraph (k + 1)`
embeds into `G` as an induced subgraph. -/
theorem isIndContained_pathGraph_of_dist_eq {G : SimpleGraph V} {r v : V} {k : ℕ}
    (hr : G.Reachable r v) (hdist : G.dist r v = k) : pathGraph (k + 1) ⊴ G := by
  obtain ⟨p, hp_len⟩ := hr.exists_walk_length_eq_dist
  have hlen : p.length = k := hp_len.trans hdist
  refine ⟨pathGraphEmbeddingOfVertices G (fun i : Fin (k + 1) ↦ p.getVert i.1)
    (fun i hi ↦ p.adj_getVert_succ (by omega)) (fun i j hij ↦ ?_)⟩
  have htri1 := ((p.take i.1).reachable).dist_triangle_left (p.getVert j.1)
  have htri2 := ((p.drop j.1).reachable).dist_triangle_right r
  have h1 : G.dist r (p.getVert i.1) ≤ i.1 :=
    (dist_le (p.take i.1)).trans_eq (by rw [Walk.take_length, hlen, min_eq_left (by omega)])
  have h2 : G.dist (p.getVert j.1) v ≤ k - j.1 :=
    (dist_le (p.drop j.1)).trans_eq (by rw [Walk.drop_length, hlen])
  refine ⟨fun hadj ↦ ?_, fun heq ↦ ?_⟩
  · have hstep : G.dist (p.getVert i.1) (p.getVert j.1) = 1 := dist_eq_one_iff_adj.mpr hadj; omega
  · have hzero : G.dist (p.getVert i.1) (p.getVert j.1) = 0 := by rw [heq, dist_self]
    omega

/-- Extended-distance variant of `isIndContained_pathGraph_of_dist_eq`. -/
theorem isIndContained_pathGraph_of_edist_eq {G : SimpleGraph V} {r v : V} {k : ℕ}
    (hedist : G.edist r v = k) : pathGraph (k + 1) ⊴ G := by
  have hr := reachable_of_edist_ne_top (by rw [hedist]; exact ENat.natCast_ne_top k)
  exact isIndContained_pathGraph_of_dist_eq hr
    (Nat.cast_injective (R := ℕ∞) (by rw [hr.coe_dist_eq_edist, hedist]))

/-- Induced-path monotonicity: `m ≤ n` implies `pathGraph m ⊴ pathGraph n`. -/
theorem isIndContained_pathGraph_mono {m n : ℕ} (hmn : m ≤ n) : pathGraph m ⊴ pathGraph n :=
  ⟨{ toEmbedding := Fin.castLEEmb hmn, map_rel_iff' := by simp [pathGraph_adj] }⟩

/-- Any connected `pathGraph n`-free graph (`1 ≤ n`) has graph distances bounded by `n - 2`. -/
theorem dist_le_sub_two_of_isInducedSubgraphFree_pathGraph {G : SimpleGraph V}
    (hConn : G.Connected) {n : ℕ} (hn : 1 ≤ n) (hfree : G.IsInducedSubgraphFree (pathGraph n))
    (r v : V) : G.dist r v ≤ n - 2 := by
  by_contra hgt; by_cases hn1 : n = 1
  · subst hn1; exact hfree ⟨{
      toFun := fun _ ↦ r, inj' := fun a b _ ↦ Subsingleton.elim a b
      map_rel_iff' := fun {a b} ↦ by
        have ha := Subsingleton.elim a 0; have hb := Subsingleton.elim b 0; subst ha hb; simp }⟩
  · exact hfree ((isIndContained_pathGraph_mono (by omega)).trans
      (isIndContained_pathGraph_of_dist_eq (hConn r v) rfl))

private def pendantCliqueEmbeddingOfVertices {G : SimpleGraph V} {n : ℕ} (a b : Fin n → V)
    (ha : ∀ i j : Fin n, i ≠ j → G.Adj (a i) (a j)) (hb : ∀ i j : Fin n, ¬ G.Adj (b i) (b j))
    (hab : ∀ i j : Fin n, G.Adj (a i) (b j) ↔ i = j) : pendantCliqueGraph n ↪g G where
  toFun x := match x with | .inl i => a i | .inr i => b i
  inj' := fun x y hxy ↦ by
    rcases x with i | i <;> rcases y with j | j <;> dsimp only at hxy
    · by_contra hij; exact absurd (hxy ▸ ha i j fun h ↦ hij (congrArg Sum.inl h))
        (G.loopless.irrefl _)
    · exact absurd (hxy ▸ (hab i i).mpr rfl) (if hij : i = j then
        by subst hij; exact G.loopless.irrefl _ else hb j i)
    · exact absurd (if hij : i = j then by subst hij; exact hxy ▸ (hab i i).mpr rfl
        else (hxy ▸ (hab j j).mpr rfl).symm) (if hij : i = j then
        by subst hij; exact G.loopless.irrefl _ else hb j i)
    · exact congrArg Sum.inr ((hab i j).mp (hxy ▸ (hab i i).mpr rfl))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with i | i <;> rcases y with j | j
    · exact ⟨fun h heq ↦ absurd (heq ▸ h) (G.loopless.irrefl _), fun h ↦ ha i j h⟩
    · exact hab i j
    · change G.Adj (b i) (a j) ↔ i = j; rw [adj_comm, hab j i, eq_comm]
    · exact iff_of_false (hb i j) id

private def pendantStarEmbeddingOfVertices {G : SimpleGraph V} {n : ℕ} (r : V) (a b : Fin n → V)
    (hra : ∀ i : Fin n, G.Adj r (a i)) (hrb : ∀ i : Fin n, ¬ G.Adj r (b i))
    (hne_rb : ∀ i : Fin n, r ≠ b i) (ha : ∀ i j : Fin n, ¬ G.Adj (a i) (a j))
    (hb : ∀ i j : Fin n, ¬ G.Adj (b i) (b j))
    (hab : ∀ i j : Fin n, G.Adj (a i) (b j) ↔ i = j) : pendantStarGraph n ↪g G where
  toFun x := match x with | .inl () => r | .inr (.inl i) => a i | .inr (.inr i) => b i
  inj' := fun x y hxy ↦ by
    rcases x with _ | (i | i) <;> rcases y with _ | (j | j) <;> dsimp only at hxy
    · rfl
    · exact absurd (hxy ▸ hra j) (G.loopless.irrefl _)
    · exact absurd hxy (hne_rb j)
    · exact absurd (hxy ▸ hra i) (G.loopless.irrefl _)
    · exact congrArg (fun k ↦ Sum.inr (Sum.inl k)) ((hab i j).mp (hxy ▸ (hab j j).mpr rfl))
    · exact absurd (hxy ▸ (hab i i).mpr rfl) (if hij : i = j then
        by subst hij; exact G.loopless.irrefl _ else hb j i)
    · exact absurd hxy.symm (hne_rb i)
    · exact absurd (if hij : i = j then by subst hij; exact hxy ▸ (hab i i).mpr rfl
        else (hxy ▸ (hab j j).mpr rfl).symm) (if hij : i = j then
        by subst hij; exact G.loopless.irrefl _ else hb j i)
    · exact congrArg (fun k ↦ Sum.inr (Sum.inr k)) ((hab i j).mp (hxy ▸ (hab i i).mpr rfl))
  map_rel_iff' := fun {x y} ↦ by
    rcases x with _ | (i | i) <;> rcases y with _ | (j | j)
    · exact iff_of_false (G.loopless.irrefl _) id
    · exact iff_of_true (hra j) trivial
    · exact iff_of_false (hrb j) id
    · exact iff_of_true (hra i).symm trivial
    · exact iff_of_false (ha i j) id
    · exact hab i j
    · exact iff_of_false (fun h ↦ hrb i h.symm) id
    · change G.Adj (b i) (a j) ↔ i = j; rw [adj_comm, hab j i, eq_comm]
    · exact iff_of_false (hb i j) id

private lemma exists_maximal_indep_subset [Finite V] (G : SimpleGraph V) (W : Finset V) :
    ∃ J : Finset V, J ⊆ W ∧ G.IsIndepSet (J : Set V) ∧
      ∀ w ∈ W, w ∈ J ∨ ∃ y ∈ J, G.Adj y w := by
  classical
  cases nonempty_fintype V
  let ℱ := Finset.univ.filter fun I : Finset V ↦ I ⊆ W ∧ G.IsIndepSet (I : Set V)
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    ℱ.exists_max_image Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨_, hJW, hJ_ind⟩ := Finset.mem_filter.mp hJ_mem
  refine ⟨J, hJW, hJ_ind, fun w hwW ↦ ?_⟩
  by_cases hwJ : w ∈ J
  · exact Or.inl hwJ
  · right; by_contra hno; push Not at hno
    have hIns : G.IsIndepSet ((insert w J : Finset V) : Set V) := by
      rw [Finset.coe_insert, isIndepSet_iff,
        Set.pairwise_insert_of_notMem (Finset.mem_coe.not.mpr hwJ)]
      exact ⟨hJ_ind, fun y hy ↦ ⟨fun hadj ↦ hno y hy hadj.symm, fun hadj ↦ hno y hy hadj⟩⟩
    have hle := hJ_max (insert w J) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.insert_subset hwW hJW, hIns⟩)
    rw [Finset.card_insert_of_notMem hwJ] at hle; omega

private lemma exists_minimal_adj_dom [Finite V] (G : SimpleGraph V) (A B : Finset V)
    (hdom : ∀ z ∈ B, ∃ y ∈ A, G.Adj y z) :
    ∃ D : Finset V, D ⊆ A ∧ (∀ z ∈ B, ∃ y ∈ D, G.Adj y z) ∧
      ∀ y ∈ D, ∃ z ∈ B, G.Adj y z ∧ ∀ y' ∈ D, y' ≠ y → ¬ G.Adj y' z := by
  classical
  cases nonempty_fintype V
  let ℱ := Finset.univ.filter fun D : Finset V ↦ D ⊆ A ∧ ∀ z ∈ B, ∃ y ∈ D, G.Adj y z
  obtain ⟨D, hD_mem, hD_min⟩ := ℱ.exists_min_image Finset.card
    ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hdom⟩⟩
  obtain ⟨_, hDA, hD_dom⟩ := Finset.mem_filter.mp hD_mem
  refine ⟨D, hDA, hD_dom, fun y hyD ↦ ?_⟩
  by_contra hno; push Not at hno
  have her_dom : ∀ z ∈ B, ∃ y' ∈ D.erase y, G.Adj y' z := fun z hzB ↦ by
    obtain ⟨y', hy'D, hadj⟩ := hD_dom z hzB; by_cases heq : y' = y
    · subst heq; obtain ⟨y'', hy''D, hy''ne, hy''adj⟩ := hno z hzB hadj
      exact ⟨y'', Finset.mem_erase.mpr ⟨hy''ne, hy''D⟩, hy''adj⟩
    · exact ⟨y', Finset.mem_erase.mpr ⟨heq, hy'D⟩, hadj⟩
  have hle := hD_min (D.erase y) (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.erase_subset y D).trans hDA, her_dom⟩)
  rw [Finset.card_erase_of_mem hyD] at hle
  have hpos : 1 ≤ D.card := Finset.card_pos.mpr ⟨y, hyD⟩; omega

private lemma exists_fiber_card_ge_of_adj {G : SimpleGraph V} {A B : Finset V} (hA : A.Nonempty)
    (m : ℕ) (hm : 1 ≤ m) (hdom : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b) (hle : A.card * m < B.card) :
    ∃ a ∈ A, ∃ F : Finset V, F ⊆ B ∧ (∀ b ∈ F, G.Adj a b) ∧ m ≤ F.card := by
  classical
  choose f_a hf_mem hf_adj using fun b : {b // b ∈ B} ↦ hdom b.1 b.2
  let parent : V → V := fun b ↦ if hb : b ∈ B then f_a ⟨b, hb⟩ else b
  have hpar_mem : ∀ b ∈ B, parent b ∈ A := fun b hb ↦ by
    dsimp [parent]; rw [dite_eq_left hb]; exact hf_mem ⟨b, hb⟩
  have hpar_adj : ∀ b ∈ B, G.Adj (parent b) b := fun b hb ↦ by
    dsimp [parent]; rw [dite_eq_left hb]; exact hf_adj ⟨b, hb⟩
  have hex : ∃ a ∈ A, m ≤ (B.filter fun b ↦ parent b = a).card := by
    by_contra hno; push Not at hno
    have hsum_le : B.card ≤ ∑ _a ∈ A, (m - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise hpar_mem]
      exact Finset.sum_le_sum fun a ha ↦ by have := hno a ha; omega
    rw [Finset.sum_const, smul_eq_mul] at hsum_le
    have := Nat.mul_lt_mul_of_pos_left (by omega : m - 1 < m) (Finset.card_pos.mpr hA); omega
  obtain ⟨a, haA, hfib⟩ := hex
  exact ⟨a, haA, B.filter fun b ↦ parent b = a, Finset.filter_subset _ _,
    fun b hb ↦ (Finset.mem_filter.mp hb).2 ▸ hpar_adj b (Finset.mem_filter.mp hb).1, hfib⟩

private lemma exists_clique_or_indep_of_cliqueRamsey_le {G : SimpleGraph V} {n : ℕ}
    {F : Finset V} (hcard : cliqueRamsey n n ≤ F.card) :
    (∃ K : Finset V, K ⊆ F ∧ K.card = n ∧ G.IsClique (K : Set V)) ∨
      (∃ I : Finset V, I ⊆ F ∧ I.card = n ∧ G.IsIndepSet (I : Set V)) := by
  classical
  obtain ⟨F', hF'F, hF'card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin (cliqueRamsey n n) ≃ F' := (Fintype.equivFinOfCardEq (by simp [hF'card])).symm
  let H : SimpleGraph (Fin (cliqueRamsey n n)) := G.comap fun i ↦ (e i).1
  have hR := isEdgeRamsey₂_top_cliqueRamsey n n; rw [isEdgeRamsey₂_iff] at hR
  rcases hR H.toTopEdgeLabeling with h0 | h1
  · right; rw [H.toTopEdgeLabeling_labelGraph_compl] at h0; obtain ⟨f⟩ := h0
    refine ⟨Finset.univ.image (fun i ↦ (e (f i)).1), fun x hx ↦
        by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hF'F (e (f i)).2,
      (Finset.card_image_of_injective _ fun _ _ h ↦
        f.injective (e.injective (Subtype.ext h))).trans (by simp), fun x hx y hy hxy hadj ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ((f.toHom.map_adj (fun h ↦ hxy (by subst h; rfl))).2) hadj
  · left; rw [H.toTopEdgeLabeling_labelGraph] at h1; obtain ⟨f⟩ := h1
    refine ⟨Finset.univ.image (fun i ↦ (e (f i)).1), fun x hx ↦
        by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hF'F (e (f i)).2,
      (Finset.card_image_of_injective _ fun _ _ h ↦
        f.injective (e.injective (Subtype.ext h))).trans (by simp), fun x hx y hy hxy ↦ ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact f.toHom.map_adj fun h ↦ hxy (by subst h; rfl)

private lemma pendantStar_of_indep_priv {G : SimpleGraph V} {n : ℕ} {D J : Finset V}
    (s : V) {I : Finset V} (hIF : I ⊆ D) (hIcard : I.card = n) (hI_ind : G.IsIndepSet (I : Set V))
    (hs_adj : ∀ y ∈ I, G.Adj s y) (hJ_ind : G.IsIndepSet (J : Set V))
    (hJ_nA : ∀ w ∈ J, w ≠ s ∧ ¬ G.Adj s w)
    (hpriv : ∀ y ∈ D, ∃ z ∈ J, G.Adj y z ∧ ∀ y' ∈ D, y' ≠ y → ¬ G.Adj y' z) :
    pendantStarGraph n ⊴ G := by
  classical
  let eI : Fin n ≃ I := (Fintype.equivFinOfCardEq (by simp [hIcard])).symm
  choose priv hmem hadj huniq using fun y : {y // y ∈ D} ↦ hpriv y.1 y.2
  let a : Fin n → V := fun i ↦ (eI i).1; let b : Fin n → V := fun i ↦ priv ⟨a i, hIF (eI i).2⟩
  refine ⟨pendantStarEmbeddingOfVertices s a b (fun i ↦ hs_adj (a i) (eI i).2)
    (fun i ↦ (hJ_nA (b i) (hmem ⟨a i, hIF (eI i).2⟩)).2)
    (fun i ↦ (hJ_nA (b i) (hmem ⟨a i, hIF (eI i).2⟩)).1.symm)
    (fun i j hadj' ↦ hI_ind (eI i).2 (eI j).2 (G.ne_of_adj hadj') hadj')
    (fun i j hadj' ↦ hJ_ind (hmem ⟨a i, hIF (eI i).2⟩) (hmem ⟨a j, hIF (eI j).2⟩)
      (G.ne_of_adj hadj') hadj')
    (fun i j ↦ ⟨fun hadj' ↦ by
      by_contra hij; exact huniq ⟨a j, hIF (eI j).2⟩ (a i) (hIF (eI i).2)
        (fun h ↦ hij (eI.injective (Subtype.ext h))) hadj',
      fun heq ↦ heq ▸ hadj ⟨a i, hIF (eI i).2⟩⟩)⟩

private noncomputable def bfsStep [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (st : Finset V × Finset V × Finset V) : Finset V × Finset V × Finset V :=
  let W' := st.1 \ G.finsetClosedNeighborFinset st.2.2
  let J' := (exists_maximal_indep_subset G W').choose
  (W', J', by
    classical exact if h : ∀ z ∈ J', ∃ y ∈ st.2.1, G.Adj y z then
      (exists_minimal_adj_dom G st.2.1 J' h).choose else ∅)

private lemma bfsStep_fst [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (st : Finset V × Finset V × Finset V) :
    (bfsStep G st).1 = st.1 \ G.finsetClosedNeighborFinset st.2.2 := rfl

private lemma bfsStep_snd_fst [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (st : Finset V × Finset V × Finset V) :
    (bfsStep G st).2.1 = (exists_maximal_indep_subset G (bfsStep G st).1).choose := rfl

private lemma bfsStep_snd_snd [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (st : Finset V × Finset V × Finset V) (h : ∀ z ∈ (bfsStep G st).2.1, ∃ y ∈ st.2.1, G.Adj y z) :
    (bfsStep G st).2.2 = (exists_minimal_adj_dom G st.2.1 (bfsStep G st).2.1 h).choose := by
  classical dsimp only [bfsStep]; exact dite_eq_left h

private lemma bfsStep_next_dom [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (st : Finset V × Finset V × Finset V)
    (hJ_dom : ∀ w ∈ st.1, w ∈ st.2.1 ∨ ∃ y ∈ st.2.1, G.Adj y w)
    (hD_dom : ∀ z ∈ st.2.1, ∃ y ∈ st.2.2, G.Adj y z) :
    ∀ z ∈ (bfsStep G st).2.1, ∃ y ∈ st.2.1, G.Adj y z := fun z hz ↦ by
  have hzW : z ∈ (bfsStep G st).1 := (exists_maximal_indep_subset G (bfsStep G st).1).choose_spec.1
    (by simpa only [bfsStep_snd_fst] using hz)
  rw [bfsStep_fst, Finset.mem_sdiff] at hzW
  rcases hJ_dom z hzW.1 with hzJ | hnbr
  · obtain ⟨d, hd, hadj⟩ := hD_dom z hzJ
    exact absurd ((G.mem_finsetClosedNeighborFinset st.2.2 z).mpr (Or.inr ⟨d, hd, hadj⟩)) hzW.2
  · exact hnbr

private lemma bfsStep_seq_spec [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (W0 J0 D0 : Finset V) (hJ0 : J0 ⊆ W0) (hJ0_ind : G.IsIndepSet (J0 : Set V))
    (hJ0_dom : ∀ w ∈ W0, w ∈ J0 ∨ ∃ y ∈ J0, G.Adj y w) (hD0_dom : ∀ z ∈ J0, ∃ y ∈ D0, G.Adj y z)
    (hD0_priv : ∀ y ∈ D0, ∃ z ∈ J0, G.Adj y z ∧ ∀ y' ∈ D0, y' ≠ y → ¬ G.Adj y' z) :
    let Wt := fun t ↦ ((bfsStep G)^[t] (W0, J0, D0)).1
    let Jt := fun t ↦ ((bfsStep G)^[t] (W0, J0, D0)).2.1
    let Dt := fun t ↦ ((bfsStep G)^[t] (W0, J0, D0)).2.2
    (∀ t : ℕ, Wt t ⊆ W0 ∧ Jt t ⊆ Wt t ∧ G.IsIndepSet (Jt t : Set V) ∧
      (∀ w ∈ Wt t, w ∈ Jt t ∨ ∃ y ∈ Jt t, G.Adj y w) ∧ (∀ z ∈ Jt t, ∃ y ∈ Dt t, G.Adj y z) ∧
      (∀ y ∈ Dt t, ∃ z ∈ Jt t, G.Adj y z ∧ ∀ y' ∈ Dt t, y' ≠ y → ¬ G.Adj y' z)) ∧
      (∀ t : ℕ, Dt (t + 1) ⊆ Jt t) := by
  intro Wt Jt Dt
  have hinv : ∀ t : ℕ, Wt t ⊆ W0 ∧ Jt t ⊆ Wt t ∧ G.IsIndepSet (Jt t : Set V) ∧
      (∀ w ∈ Wt t, w ∈ Jt t ∨ ∃ y ∈ Jt t, G.Adj y w) ∧ (∀ z ∈ Jt t, ∃ y ∈ Dt t, G.Adj y z) ∧
      (∀ y ∈ Dt t, ∃ z ∈ Jt t, G.Adj y z ∧ ∀ y' ∈ Dt t, y' ≠ y → ¬ G.Adj y' z) := by
    intro t; induction t with
    | zero => exact ⟨Finset.Subset.rfl, hJ0, hJ0_ind, hJ0_dom, hD0_dom, hD0_priv⟩
    | succ t ih =>
      obtain ⟨hWt_sub, _, _, hJt_dom, hDt_dom, _⟩ := ih
      let st := (bfsStep G)^[t] (W0, J0, D0)
      have hJex := exists_maximal_indep_subset G (bfsStep G st).1
      have hJt1 : Jt (t + 1) = hJex.choose := by
        simp only [Jt, st, Function.iterate_succ_apply', bfsStep_snd_fst]
      have hdom := bfsStep_next_dom G st hJt_dom hDt_dom
      have hDt1 : Dt (t + 1) = (exists_minimal_adj_dom G st.2.1 (bfsStep G st).2.1 hdom).choose :=
        by simpa only [Dt, st, Function.iterate_succ_apply'] using bfsStep_snd_snd G st hdom
      have hDsp := (exists_minimal_adj_dom G st.2.1 (bfsStep G st).2.1 hdom).choose_spec
      refine ⟨(by simp only [Wt, Function.iterate_succ_apply', bfsStep_fst]; exact
          Finset.sdiff_subset.trans hWt_sub),
        hJt1 ▸ by simpa only [Wt, st, Function.iterate_succ_apply'] using hJex.choose_spec.1,
        hJt1 ▸ hJex.choose_spec.2.1,
        hJt1 ▸ by simpa only [Wt, st, Function.iterate_succ_apply'] using hJex.choose_spec.2.2,
        fun z hz ↦ hDt1 ▸ hDsp.2.1 z
          (by simpa only [Jt, st, Function.iterate_succ_apply'] using hz),
        fun y hy ↦ by
          obtain ⟨z, hz, hadj, hu⟩ := hDsp.2.2 y (hDt1 ▸ hy)
          exact ⟨z, by simpa only [Jt, st, Function.iterate_succ_apply'] using hz, hadj,
            fun y' hy' ↦ hu y' (hDt1 ▸ hy')⟩⟩
  refine ⟨hinv, fun t ↦ ?_⟩
  let st := (bfsStep G)^[t] (W0, J0, D0)
  have hdom := bfsStep_next_dom G st (hinv t).2.2.2.1 (hinv t).2.2.2.2.1
  have hDt1 : Dt (t + 1) = (exists_minimal_adj_dom G st.2.1 (bfsStep G st).2.1 hdom).choose := by
    simpa only [Dt, st, Function.iterate_succ_apply'] using bfsStep_snd_snd G st hdom
  exact hDt1 ▸ (exists_minimal_adj_dom G st.2.1 (bfsStep G st).2.1 hdom).choose_spec.1

private lemma layer_extension_of_free [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hConn : G.Connected) {n : ℕ} (hn3 : 3 ≤ n)
    (hStar : G.IsInducedSubgraphFree (pendantStarGraph n))
    (hClique : G.IsInducedSubgraphFree (pendantCliqueGraph n))
    (hPath : G.IsInducedSubgraphFree (pathGraph n))
    (r : V) (k : ℕ) (S : Finset V) (hS_ne : S.Nonempty)
    (hS_dom : Finset.univ.filter (fun v ↦ G.dist r v ≤ k) ⊆ G.finsetClosedNeighborFinset S) :
    ∃ S' : Finset V, S ⊆ S' ∧
      Finset.univ.filter (fun v ↦ G.dist r v ≤ k + 1) ⊆ G.finsetClosedNeighborFinset S' ∧
      S'.card ≤ S.card * (1 + ∑ t ∈ Finset.range (n - 3), cliqueRamsey n n * n ^ t) := by
  classical
  let L : ℕ → Finset V := fun d ↦ Finset.univ.filter (fun v ↦ G.dist r v = d)
  let W0 : Finset V := L (k + 1) \ G.finsetClosedNeighborFinset S
  have hJ0_ex := exists_maximal_indep_subset G W0
  let J0 : Finset V := hJ0_ex.choose; have hJ0_spec := hJ0_ex.choose_spec
  have hW0_dom : ∀ z ∈ W0, ∃ y ∈ L k \ S, G.Adj y z := fun z hz ↦ by
    obtain ⟨hzL, hzNS⟩ := Finset.mem_sdiff.mp hz
    have hdist_z : G.dist r z = k + 1 := (Finset.mem_filter.mp hzL).2
    obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist r z
    have hlen : p.length = k + 1 := hp.trans hdist_z
    let y : V := p.getVert k
    have hadj_yz : G.Adj y z := by
      have h := p.adj_getVert_succ (show k < p.length by omega)
      rwa [show k + 1 = p.length by omega, Walk.getVert_length] at h
    have hy_dist : G.dist r y = k := by
      have h1 : G.dist r y ≤ k := (dist_le (p.take k)).trans_eq
        (by rw [Walk.take_length, hlen, min_eq_left (by omega)])
      have h2 := hdist_z.symm.trans_le (hConn.dist_triangle.trans_eq
        (by rw [dist_eq_one_iff_adj.mpr hadj_yz]))
      omega
    exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_dist⟩,
      fun hyS ↦ hzNS ((G.mem_finsetClosedNeighborFinset S z).mpr (Or.inr ⟨y, hyS, hadj_yz⟩))⟩,
      hadj_yz⟩
  have hD0_ex := exists_minimal_adj_dom G (L k \ S) J0 fun z hz ↦ hW0_dom z (hJ0_spec.1 hz)
  let D0 : Finset V := hD0_ex.choose; have hD0_spec := hD0_ex.choose_spec
  let Wt : ℕ → Finset V := fun t ↦ ((bfsStep G)^[t] (W0, J0, D0)).1
  let Jt : ℕ → Finset V := fun t ↦ ((bfsStep G)^[t] (W0, J0, D0)).2.1
  let Dt : ℕ → Finset V := fun t ↦ ((bfsStep G)^[t] (W0, J0, D0)).2.2
  obtain ⟨hinv, hDt_succ_sub⟩ := bfsStep_seq_spec G W0 J0 D0 hJ0_spec.1 hJ0_spec.2.1 hJ0_spec.2.2
    hD0_spec.2.1 hD0_spec.2.2
  have hWt_succ : ∀ t, Wt (t + 1) = Wt t \ G.finsetClosedNeighborFinset (Dt t) := fun t ↦ by
    simp only [Wt, Dt, Function.iterate_succ_apply', bfsStep_fst]
  have hWt_anti : ∀ {a b : ℕ}, a ≤ b → Wt b ⊆ Wt a := fun {a b} hab ↦ by
    induction hab with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih => exact (hWt_succ m ▸ Finset.sdiff_subset).trans ih
  have hS_adj_Bk : ∀ {D : Finset V}, D ⊆ L k \ S → ∀ y ∈ D, ∃ s ∈ S, G.Adj s y :=
    fun hDL y hy ↦ by
      have hy_sub := Finset.mem_sdiff.mp (hDL hy)
      have hy_Bk : y ∈ Finset.univ.filter (fun v ↦ G.dist r v ≤ k) := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hy_sub.1).2; omega⟩
      rcases (G.mem_finsetClosedNeighborFinset S y).mp (hS_dom hy_Bk) with hyS | hnbr
      · exact absurd hyS hy_sub.2
      · exact hnbr
  have hD0_card : D0.card ≤ S.card * cliqueRamsey n n := by
    by_contra hlt
    have h1_cr : 1 ≤ cliqueRamsey n n :=
      (cliqueRamsey_one_left (by omega)).symm.trans_le (cliqueRamsey_mono (by omega) le_rfl)
    obtain ⟨s, hsS, F, hFD0, hs_adj, hF_ge⟩ := exists_fiber_card_ge_of_adj (B := D0) hS_ne
      (cliqueRamsey n n) h1_cr (hS_adj_Bk hD0_spec.1) (by omega)
    rcases exists_clique_or_indep_of_cliqueRamsey_le (G := G) hF_ge with
      ⟨K, hKF, hKcard, hKcl⟩ | ⟨I, hIF, hIcard, hIind⟩
    · let eK : Fin n ≃ K := (Fintype.equivFinOfCardEq (by simp [hKcard])).symm
      choose priv hmem hadj huniq using fun y : {y // y ∈ D0} ↦ hD0_spec.2.2 y.1 y.2
      let a : Fin n → V := fun i ↦ (eK i).1
      let b : Fin n → V := fun i ↦ priv ⟨a i, hFD0 (hKF (eK i).2)⟩
      exact hClique ⟨pendantCliqueEmbeddingOfVertices a b
        (fun i j hij ↦ hKcl (eK i).2 (eK j).2 fun h ↦ hij (eK.injective (Subtype.ext h)))
        (fun i j h ↦ hJ0_spec.2.1 (hmem ⟨a i, hFD0 (hKF (eK i).2)⟩)
          (hmem ⟨a j, hFD0 (hKF (eK j).2)⟩) (G.ne_of_adj h) h)
        (fun i j ↦ ⟨fun h ↦ by
          by_contra hij; exact huniq ⟨a j, hFD0 (hKF (eK j).2)⟩ (a i) (hFD0 (hKF (eK i).2))
            (fun h' ↦ hij (eK.injective (Subtype.ext h'))) h,
          fun heq ↦ heq ▸ hadj ⟨a i, hFD0 (hKF (eK i).2)⟩⟩)⟩
    · exact hStar (pendantStar_of_indep_priv s (hIF.trans hFD0) hIcard hIind
        (fun y hy ↦ hs_adj y (hIF hy)) hJ0_spec.2.1 (fun w hw ↦ by
          have hwNS := (Finset.mem_sdiff.mp (hJ0_spec.1 hw)).2
          exact ⟨fun h ↦ hwNS ((G.mem_finsetClosedNeighborFinset S w).mpr (Or.inl (h ▸ hsS))),
            fun h ↦ hwNS ((G.mem_finsetClosedNeighborFinset S w).mpr (Or.inr ⟨s, hsS, h⟩))⟩)
        hD0_spec.2.2)
  have hDt_card_step : ∀ t : ℕ, (Dt (t + 1)).card ≤ (Dt t).card * n := fun t ↦ by
    by_cases hDt1_ne : (Dt (t + 1)).Nonempty
    · have hDt_ne : (Dt t).Nonempty := by
        obtain ⟨y, hy⟩ := hDt1_ne
        obtain ⟨d, hd, _⟩ := (hinv t).2.2.2.2.1 y (hDt_succ_sub t hy); exact ⟨d, hd⟩
      by_contra hlt
      obtain ⟨d, hdDt, F, hFDt1, hd_adj, hF_ge⟩ := exists_fiber_card_ge_of_adj
        (A := Dt t) (B := Dt (t + 1)) hDt_ne n (by omega)
        (fun y hy ↦ (hinv t).2.2.2.2.1 y (hDt_succ_sub t hy)) (by omega)
      obtain ⟨I, hIF, hIcard⟩ := Finset.exists_subset_card_eq hF_ge
      have hI_ind : G.IsIndepSet (I : Set V) :=
        (hinv t).2.2.1.mono (Finset.coe_subset.mpr ((hIF.trans hFDt1).trans (hDt_succ_sub t)))
      exact hStar (pendantStar_of_indep_priv d (hIF.trans hFDt1) hIcard hI_ind
        (fun y hy ↦ hd_adj y (hIF hy)) (hinv (t + 1)).2.2.1 (fun w hw ↦ by
          have hwW : w ∈ Wt (t + 1) := (hinv (t + 1)).2.1 hw
          rw [hWt_succ t, Finset.mem_sdiff] at hwW
          exact ⟨fun h ↦ hwW.2 ((G.mem_finsetClosedNeighborFinset (Dt t) w).mpr
              (Or.inl (h ▸ hdDt))),
            fun h ↦ hwW.2 ((G.mem_finsetClosedNeighborFinset (Dt t) w).mpr
              (Or.inr ⟨d, hdDt, h⟩))⟩)
        (hinv (t + 1)).2.2.2.2.2)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hDt1_ne, Finset.card_empty]; exact Nat.zero_le _
  have hDt_card : ∀ t : ℕ, (Dt t).card ≤ S.card * cliqueRamsey n n * n ^ t := by
    intro t; induction t with
    | zero => simpa [Dt] using hD0_card
    | succ t ih =>
      exact (hDt_card_step t).trans
        ((Nat.mul_le_mul_right n ih).trans_eq (by rw [pow_succ]; ring))
  have hJt_chain : ∀ t : ℕ, ∀ y ∈ Jt t, ∃ x : Fin (t + 3) → V,
      x 0 ∈ S ∧ (∀ i : Fin (t + 3), 1 ≤ i.1 → i.1 ≤ t + 1 → x i ∈ Dt (i.1 - 1)) ∧
      x ⟨t + 2, by omega⟩ = y ∧
      (∀ i : Fin (t + 3), (hi : i.1 + 1 < t + 3) → G.Adj (x i) (x ⟨i.1 + 1, hi⟩)) := by
    intro t; induction t with
    | zero =>
      intro y hy; obtain ⟨d0, hd0, hadj_d0y⟩ := hD0_spec.2.1 y hy
      obtain ⟨s, hsS, hadj_sd0⟩ := hS_adj_Bk hD0_spec.1 d0 hd0
      let x : Fin 3 → V := fun i ↦ if i.1 = 0 then s else if i.1 = 1 then d0 else y
      refine ⟨x, hsS, fun ⟨i, _⟩ hi1 hi2 ↦ ?_, rfl, fun ⟨i, _⟩ hi ↦ ?_⟩
      · have hi_eq : i = 1 := by dsimp at hi1 hi2; omega
        subst hi_eq; exact hd0
      · dsimp only [Fin.val_mk] at hi
        interval_cases i <;> first | exact hadj_sd0 | exact hadj_d0y | omega
    | succ t ih =>
      intro y hy; obtain ⟨d, hdDt1, hadj_dy⟩ := (hinv (t + 1)).2.2.2.2.1 y hy
      obtain ⟨x', hx0, hxD, hxlast, hxadj⟩ := ih d (hDt_succ_sub t hdDt1)
      let x : Fin (t + 1 + 3) → V := fun i ↦ if h : i.1 < t + 3 then x' ⟨i.1, h⟩ else y
      refine ⟨x, by simpa [x] using hx0, fun ⟨i, _⟩ hi1 hi2 ↦ ?_, by simp [x], fun ⟨i, _⟩ hi ↦ ?_⟩
      · dsimp only [Fin.val_mk] at hi1 hi2; by_cases hilast : i = t + 2
        · subst hilast; have hdDt1' : d ∈ Dt (t + 1) := hdDt1; simpa [x, hxlast] using hdDt1'
        · have hi' : i < t + 3 := by omega
          simpa [x, hi'] using hxD ⟨i, hi'⟩ hi1 (by dsimp; omega)
      · dsimp only [Fin.val_mk] at hi; by_cases hilast : i = t + 2
        · subst hilast; simp [x, hxlast, hadj_dy]
        · have hi1 : i + 1 < t + 3 := by omega
          have hi' : i < t + 3 := by omega
          simpa [x, hi', hi1] using hxadj ⟨i, hi'⟩ hi1
  have hWt_empty : Wt (n - 3) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; refine hPath ?_
    cases hn_cases : n - 3 with
    | zero =>
      have hn_eq : n = 3 := by omega
      have hwW0 : w ∈ W0 := by rw [hn_cases] at hw; exact hw
      obtain ⟨d, hd, hadj_dw⟩ := hW0_dom w hwW0
      have hw_notNS : w ∉ G.finsetClosedNeighborFinset S := (Finset.mem_sdiff.mp hwW0).2
      obtain ⟨s, hsS, hadj_sd⟩ := hS_adj_Bk (fun _ h ↦ h) d hd
      let x : Fin 3 → V := fun i ↦ if i.1 = 0 then s else if i.1 = 1 then d else w
      rw [hn_eq]; refine ⟨pathGraphEmbeddingOfVertices G x (fun ⟨i, _⟩ hi ↦ ?_)
        (fun ⟨i, _⟩ ⟨j, _⟩ hij ↦ ?_)⟩
      · dsimp only [Fin.val_mk] at hi
        interval_cases i <;> first | exact hadj_sd | exact hadj_dw | omega
      · dsimp only [Fin.val_mk] at hij
        have : i = 0 ∧ j = 2 := by omega
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨fun h ↦ hw_notNS ((G.mem_finsetClosedNeighborFinset S w).mpr (Or.inr ⟨s, hsS, h⟩)),
          fun heq ↦ by
            change s = w at heq
            exact hw_notNS ((G.mem_finsetClosedNeighborFinset S w).mpr (Or.inl (heq ▸ hsS)))⟩
    | succ m =>
      have hm_eq : m + 4 = n := by omega
      have hwWm1 : w ∈ Wt (m + 1) := by rw [hn_cases] at hw; exact hw
      have hw_sdiff := Finset.mem_sdiff.mp (hWt_succ m ▸ hwWm1)
      obtain ⟨y, hyJm, hadj_yw⟩ : ∃ y ∈ Jt m, G.Adj y w := by
        rcases (hinv m).2.2.2.1 w hw_sdiff.1 with hyJm | hnbr
        · obtain ⟨d, hdDm, hadj_dw⟩ := (hinv m).2.2.2.2.1 w hyJm
          exact absurd ((G.mem_finsetClosedNeighborFinset (Dt m) w).mpr
            (Or.inr ⟨d, hdDm, hadj_dw⟩)) hw_sdiff.2
        · exact hnbr
      obtain ⟨x', hx0, hxD, hxlast, hxadj⟩ := hJt_chain m y hyJm
      let x : Fin (m + 4) → V := fun i ↦ if h : i.1 < m + 3 then x' ⟨i.1, h⟩ else w
      have hx_in_Wa : ∀ (a : ℕ) (j : Fin (m + 4)), a + 2 ≤ j.1 → x j ∈ Wt a :=
        fun a ⟨j, hj_lt⟩ haj ↦ by
          dsimp only [Fin.val_mk] at haj; by_cases hjlast : j = m + 3
          · subst hjlast; dsimp only [x]; split_ifs with h
            · exact absurd h (Nat.lt_irrefl _)
            · exact hWt_anti (by omega) hwWm1
          · have hj' : j < m + 3 := by omega
            rw [show x ⟨j, hj_lt⟩ = x' ⟨j, hj'⟩ by simp [x, hj']]
            by_cases hjy : j = m + 2
            · subst hjy; rw [hxlast]; exact hWt_anti (by omega) ((hinv m).2.1 hyJm)
            · have hD := hxD ⟨j, hj'⟩ (by dsimp; omega) (by dsimp; omega)
              rw [show (⟨j, hj'⟩ : Fin (m + 3)).1 - 1 = (j - 2) + 1 by dsimp; omega] at hD
              exact hWt_anti (by omega) ((hinv (j - 2)).2.1 (hDt_succ_sub (j - 2) hD))
      have hx_adj : ∀ i : Fin (m + 4), (hi : i.1 + 1 < m + 4) →
          G.Adj (x i) (x ⟨i.1 + 1, hi⟩) := fun ⟨i, hi_lt⟩ hi ↦ by
        dsimp only [Fin.val_mk] at hi; by_cases hilast : i = m + 2
        · subst hilast; simp [x, hxlast, hadj_yw]
        · have hi1 : i + 1 < m + 3 := by omega
          have hi' : i < m + 3 := by omega
          simpa [x, hi', hi1] using hxadj ⟨i, hi'⟩ hi1
      have hx_nadj : ∀ i j : Fin (m + 4), i.1 + 2 ≤ j.1 → ¬ G.Adj (x i) (x j) ∧ x i ≠ x j :=
        fun ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hij ↦ by
          dsimp only [Fin.val_mk] at hij; by_cases hi0 : i = 0
          · subst hi0; have hx0' : x ⟨0, hi_lt⟩ ∈ S := by simp [x, hx0]
            have hns := (Finset.mem_sdiff.mp ((hinv 0).1 (hx_in_Wa 0 ⟨j, hj_lt⟩ (by omega)))).2
            exact ⟨fun h ↦ hns ((G.mem_finsetClosedNeighborFinset S _).mpr (Or.inr ⟨_, hx0', h⟩)),
              fun heq ↦ hns ((G.mem_finsetClosedNeighborFinset S _).mpr (Or.inl (heq ▸ hx0')))⟩
          · have hi' : i < m + 3 := by omega
            have hxiD : x ⟨i, hi_lt⟩ ∈ Dt (i - 1) := by
              rw [show x ⟨i, hi_lt⟩ = x' ⟨i, hi'⟩ by simp [x, hi']]
              exact hxD ⟨i, hi'⟩ (by dsimp; omega) (by dsimp; omega)
            have hxjW := hx_in_Wa i ⟨j, hj_lt⟩ hij
            conv_lhs at hxjW => rw [show i = (i - 1) + 1 by omega]
            rw [hWt_succ (i - 1), Finset.mem_sdiff] at hxjW
            exact ⟨fun h ↦ hxjW.2 ((G.mem_finsetClosedNeighborFinset _ _).mpr
                (Or.inr ⟨_, hxiD, h⟩)),
              fun heq ↦ hxjW.2 ((G.mem_finsetClosedNeighborFinset _ _).mpr (Or.inl (heq ▸ hxiD)))⟩
      rw [← hm_eq]; exact (pathGraphEmbeddingOfVertices G x hx_adj hx_nadj).isIndContained
  have hW0_cover : ∀ m : ℕ, ∀ w ∈ W0,
      w ∈ Wt m ∨ ∃ t ∈ Finset.range m, w ∈ G.finsetClosedNeighborFinset (Dt t) := by
    intro m; induction m with
    | zero => exact fun w hw ↦ Or.inl hw
    | succ m ih =>
      intro w hw; rcases ih w hw with hwWm | ⟨t, ht, hwt⟩
      · by_cases hmem : w ∈ G.finsetClosedNeighborFinset (Dt m)
        · exact Or.inr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hmem⟩
        · exact Or.inl (hWt_succ m ▸ Finset.mem_sdiff.mpr ⟨hwWm, hmem⟩)
      · exact Or.inr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp ht)), hwt⟩
  let S' : Finset V := S ∪ (Finset.range (n - 3)).biUnion Dt
  have hmono : ∀ {A B : Finset V}, A ⊆ B →
      G.finsetClosedNeighborFinset A ⊆ G.finsetClosedNeighborFinset B := fun hAB v hv ↦ by
    rcases (G.mem_finsetClosedNeighborFinset _ v).mp hv with h | ⟨y, hy, h⟩
    · exact (G.mem_finsetClosedNeighborFinset _ v).mpr (Or.inl (hAB h))
    · exact (G.mem_finsetClosedNeighborFinset _ v).mpr (Or.inr ⟨y, hAB hy, h⟩)
  refine ⟨S', Finset.subset_union_left, fun v hv ↦ ?_, ?_⟩
  · have := (Finset.mem_filter.mp hv).2; by_cases hle_k : G.dist r v ≤ k
    · exact hmono Finset.subset_union_left
        (hS_dom (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_k⟩))
    · have hvL : v ∈ L (k + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      by_cases hvNS : v ∈ G.finsetClosedNeighborFinset S
      · exact hmono Finset.subset_union_left hvNS
      · rcases hW0_cover (n - 3) v (Finset.mem_sdiff.mpr ⟨hvL, hvNS⟩) with h | ⟨t, ht, h⟩
        · rw [hWt_empty] at h; exact absurd h (Finset.notMem_empty v)
        · exact hmono ((Finset.subset_biUnion_of_mem Dt ht).trans Finset.subset_union_right) h
  · calc S'.card ≤ S.card + ((Finset.range (n - 3)).biUnion Dt).card := Finset.card_union_le _ _
      _ ≤ S.card + ∑ t ∈ Finset.range (n - 3), S.card * cliqueRamsey n n * n ^ t :=
          Nat.add_le_add_left (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun t _ ↦ hDt_card t)) _
      _ = S.card * (1 + ∑ t ∈ Finset.range (n - 3), cliqueRamsey n n * n ^ t) := by
          rw [Nat.mul_add, mul_one, Finset.mul_sum, add_right_inj]
          exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- **Furuya's finite-domination theorem (2018)**: for every `n : ℕ`, there exists a constant
`C ≥ 1` depending only on `n` such that every finite connected graph `G` free of induced copies of
`pendantStarGraph n` ($K_{1,n}^*$), `pendantCliqueGraph n` ($K_n^*$), and `pathGraph n` ($P_n$)
satisfies $\gamma(G) \le C$. -/
theorem exists_dominationNumber_le_of_pendantStar_pendantClique_pathGraph_free.{u} (n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → G.IsInducedSubgraphFree (pendantStarGraph n) →
      G.IsInducedSubgraphFree (pendantCliqueGraph n) →
      G.IsInducedSubgraphFree (pathGraph n) → G.dominationNumber ≤ C := by
  by_cases hn3 : 3 ≤ n
  · let M : ℕ := 1 + ∑ t ∈ Finset.range (n - 3), cliqueRamsey n n * n ^ t
    refine ⟨M ^ (n - 2), Nat.one_le_pow _ _ (by dsimp [M]; omega),
      fun {V} _ G hConn hStar hClique hPath ↦ ?_⟩
    classical
    obtain ⟨r⟩ := hConn.nonempty
    have hlayer : ∀ k : ℕ, ∃ S : Finset V, S.Nonempty ∧
        Finset.univ.filter (fun v ↦ G.dist r v ≤ k) ⊆ G.finsetClosedNeighborFinset S ∧
        S.card ≤ M ^ k := by
      intro k; induction k with
      | zero =>
        refine ⟨{r}, Finset.singleton_nonempty r, fun v hv ↦ ?_, by simp⟩
        have hrv : r = v := (hConn.dist_eq_zero_iff).mp (by
          have := (Finset.mem_filter.mp hv).2; omega)
        subst hrv
        exact (G.mem_finsetClosedNeighborFinset {r} r).mpr (Or.inl (Finset.mem_singleton_self r))
      | succ k ih =>
        obtain ⟨S, hS_ne, hS_dom, hS_card⟩ := ih
        obtain ⟨S', hSS', hS'_dom, hS'_card⟩ :=
          layer_extension_of_free hConn hn3 hStar hClique hPath r k S hS_ne hS_dom
        exact ⟨S', hS_ne.mono hSS', hS'_dom, hS'_card.trans
          ((Nat.mul_le_mul_right M hS_card).trans_eq (pow_succ M k).symm)⟩
    obtain ⟨S, _, hS_dom, hS_card⟩ := hlayer (n - 2)
    have hdom : G.IsDominatingSet (S : Set V) := by
      rw [G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ]
      exact Finset.eq_univ_iff_forall.mpr fun v ↦ hS_dom (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        dist_le_sub_two_of_isInducedSubgraphFree_pathGraph hConn (by omega) hPath r v⟩)
    exact (G.dominationNumber_le_of_isDominatingSet hdom).trans hS_card
  · refine ⟨1, le_rfl, fun {V} _ G hConn _ _ hPath ↦ ?_⟩
    obtain ⟨r⟩ := hConn.nonempty; rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have hn_eq : n = 0 := by omega
      subst hn_eq; exact absurd IsIndContained.of_isEmpty hPath
    · exact absurd ⟨{
        toEmbedding := ⟨fun _ ↦ r, fun a b _ ↦ Subsingleton.elim a b⟩
        map_rel_iff' := fun {a b} ↦ by
          have ha := Subsingleton.elim a 0; have hb := Subsingleton.elim b 0; subst ha hb; simp
      }⟩ hPath
    · have hn_eq : n = 2 := by omega
      subst hn_eq
      have hsub : Subsingleton V := ⟨fun u v ↦ (hConn.dist_eq_zero_iff).mp (by
        have := dist_le_sub_two_of_isInducedSubgraphFree_pathGraph hConn (by omega) hPath u v
        omega)⟩
      let _ : Unique V := ⟨⟨r⟩, fun v ↦ Subsingleton.elim v r⟩
      exact G.dominationNumber_le_card.trans_eq Fintype.card_unique

/-- Connected-domination consequence of Furuya's finite-domination theorem: every finite connected
graph free of $K_{1,n}^*$, $K_n^*$, and $P_n$ satisfies $\gamma_c(G) \le 3C$. -/
theorem exists_connectedDominationNumber_le_of_pendantStar_pendantClique_pathGraph_free.{u}
    (n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
      G.Connected → G.IsInducedSubgraphFree (pendantStarGraph n) →
      G.IsInducedSubgraphFree (pendantCliqueGraph n) →
      G.IsInducedSubgraphFree (pathGraph n) → G.connectedDominationNumber ≤ ((3 * C : ℕ) : ℕ∞) := by
  obtain ⟨C, hC1, hC⟩ :=
    exists_dominationNumber_le_of_pendantStar_pendantClique_pathGraph_free.{u} n
  exact ⟨C, hC1, fun {V} _ G hConn hStar hClique hPath ↦
    (connectedDominationNumber_le_three_mul_dominationNumber hConn).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_left 3 (hC G hConn hStar hClique hPath)))⟩

/-- **Furuya's Characterization Theorem (2018)**: for any family $\mathcal{F}$ of finite simple
graphs on `Fin k`, boundedness of $\gamma_c$, boundedness of $\gamma$, and containing an induced
subgraph of $K_{1,n}^*$, $K_n^*$, and $P_n$ for some $n \ge 1$ are equivalent. -/
theorem furuya_domination_tfae (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) :
    List.TFAE
      [∃ c : ℕ, ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.Connected →
        (∀ H ∈ ℱ, G.IsInducedSubgraphFree H.2) → G.connectedDominationNumber < (c : ℕ∞),
       ∃ c : ℕ, ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.Connected →
        (∀ H ∈ ℱ, G.IsInducedSubgraphFree H.2) → G.dominationNumber < c,
       ∃ n : ℕ, 1 ≤ n ∧
        (∃ H ∈ ℱ, H.2 ⊴ pendantStarFin n) ∧ (∃ H ∈ ℱ, H.2 ⊴ pendantCliqueFin n) ∧
        (∃ H ∈ ℱ, H.2 ⊴ pathGraph n)] := by
  tfae_have 1 → 2 := fun ⟨c, hc⟩ ↦ ⟨c, fun m G hConn hFree ↦
    Nat.cast_lt.mp (lt_of_le_of_lt G.coe_dominationNumber_le_connectedDominationNumber
      (hc m G hConn hFree))⟩
  tfae_have 2 → 3 := fun ⟨c, hc⟩ ↦ ⟨3 * c + 1, by omega,
    by by_contra hno; push Not at hno
       have hlt := hc _ (pendantStarFin (3 * c + 1)) (connected_pendantStarFin _) hno
       have hge := le_dominationNumber_pendantStarFin (3 * c + 1); omega,
    by by_contra hno; push Not at hno
       have hlt := hc _ (pendantCliqueFin (3 * c + 1)) (connected_pendantCliqueFin (by omega)) hno
       have hge := le_dominationNumber_pendantCliqueFin (3 * c + 1); omega,
    by by_contra hno; push Not at hno
       have hlt := hc _ (pathGraph (3 * c + 1)) (connected_pathGraph_add_one (3 * c)) hno
       have hge := le_three_mul_dominationNumber_pathGraph (3 * c + 1); omega⟩
  tfae_have 3 → 1 := by
    rintro ⟨n, _, ⟨H₁, hH₁, hle₁⟩, ⟨H₂, hH₂, hle₂⟩, ⟨H₃, hH₃, hle₃⟩⟩
    obtain ⟨C, _, hC⟩ :=
      exists_connectedDominationNumber_le_of_pendantStar_pendantClique_pathGraph_free.{0} n
    exact ⟨3 * C + 1, fun m G hConn hFree ↦ lt_of_le_of_lt (hC G hConn
      (((pendantStarFinIso n).isInducedSubgraphFree_iff_right G).mp
        ((hFree H₁ hH₁).mono_right hle₁))
      (((pendantCliqueFinIso n).isInducedSubgraphFree_iff_right G).mp
        ((hFree H₂ hH₂).mono_right hle₂))
      ((hFree H₃ hH₃).mono_right hle₃)) (Nat.cast_lt.mpr (Nat.lt_succ_self (3 * C)))⟩
  tfae_finish

/-- Necessity witness for the pendant-star family: `pathGraph m` is `pendantStarGraph 3`-free
and `pendantCliqueGraph 3`-free for every `m`, while `m ≤ 3 * (pathGraph m).dominationNumber`. -/
theorem isInducedSubgraphFree_pendantStar_and_pendantClique_of_pathGraph (m : ℕ) :
    (pathGraph m).IsInducedSubgraphFree (pendantStarGraph 3) ∧
      (pathGraph m).IsInducedSubgraphFree (pendantCliqueGraph 3) := by
  have hdeg : ∀ v : Fin m, (pathGraph m).degree v ≤ 2 := by
    classical
    intro v
    have hsub : ((pathGraph m).neighborFinset v).image Fin.val ⊆
        ({v.1 - 1, v.1 + 1} : Finset ℕ) := fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx; rw [mem_neighborFinset, pathGraph_adj] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]; rcases hw with h | h <;> omega
    calc (pathGraph m).degree v = (((pathGraph m).neighborFinset v).image Fin.val).card := by
          rw [← card_neighborFinset_eq_degree, Finset.card_image_of_injective _ Fin.val_injective]
      _ ≤ ({v.1 - 1, v.1 + 1} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · have h3 : 3 ≤ (pendantStarGraph 3).degree (Sum.inl ()) := by
      rw [← card_neighborFinset_eq_degree]
      refine le_trans (le_of_eq (by decide : ({Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 1),
          Sum.inr (Sum.inl 2)} : Finset (Unit ⊕ Fin 3 ⊕ Fin 3)).card = 3).symm)
        (Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr (by decide))
    have hle := f.toCopy.degree_le (Sum.inl ()); dsimp at hle; have := hdeg (f (Sum.inl ())); omega
  · have h3 : 3 ≤ (pendantCliqueGraph 3).degree (Sum.inl 0) := by
      rw [← card_neighborFinset_eq_degree]
      refine le_trans (le_of_eq (by decide : ({Sum.inl 1, Sum.inl 2, Sum.inr 0} :
          Finset (Fin 3 ⊕ Fin 3)).card = 3).symm) (Finset.card_le_card fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr (by decide))
    have hle := f.toCopy.degree_le (Sum.inl 0); dsimp at hle; have := hdeg (f (Sum.inl 0)); omega

/-- Necessity witness for the pendant-clique family: `pendantStarGraph m` is
`pendantCliqueGraph 3`-free and `pathGraph 6`-free for every `m`, while
`m ≤ (pendantStarGraph m).dominationNumber`. -/
theorem isInducedSubgraphFree_pendantClique_and_pathGraph_of_pendantStar (m : ℕ) :
    (pendantStarGraph m).IsInducedSubgraphFree (pendantCliqueGraph 3) ∧
      (pendantStarGraph m).IsInducedSubgraphFree (pathGraph 6) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · have htri := And.intro (f.map_adj_iff.mpr (by decide : (pendantCliqueGraph 3).Adj (.inl 0)
        (.inl 1))) (And.intro (f.map_adj_iff.mpr (by decide : (pendantCliqueGraph 3).Adj (.inl 1)
        (.inl 2))) (f.map_adj_iff.mpr (by decide : (pendantCliqueGraph 3).Adj (.inl 0) (.inl 2))))
    rcases h0 : f (Sum.inl 0) with _ | (i0 | i0) <;> rcases h1 : f (Sum.inl 1) with _ | (i1 | i1)
      <;> rcases h2 : f (Sum.inl 2) with _ | (i2 | i2) <;> simp [h0, h1, h2] at htri
  · have hnot_leaf : ∀ (a b c : Fin 6), (pathGraph 6).Adj a b → (pathGraph 6).Adj b c → a ≠ c →
        ∀ i, f b ≠ Sum.inr (Sum.inr i) := fun a b c hab hbc hac i hfb ↦ by
      have ha := f.map_adj_iff.mpr hab; have hc := f.map_adj_iff.mpr hbc; rw [hfb] at ha hc
      rcases ha' : f a with _ | (ia | ia) <;> rw [ha'] at ha
      · simp at ha
      · rcases hc' : f c with _ | (ic | ic) <;> rw [hc'] at hc
        · simp at hc
        · simp only [pendantStarGraph_adj_inr_inl_inr_inr] at ha
          simp only [pendantStarGraph_adj_inr_inr_inr_inl] at hc
          exact hac (f.injective (ha'.trans (congrArg (fun k ↦ Sum.inr (Sum.inl k))
            (ha.trans hc) |>.trans hc'.symm)))
        · simp at hc
      · simp at ha
    have hno_stem : ∀ a b : Fin 6, (pathGraph 6).Adj a b →
        (∀ i, f a ≠ Sum.inr (Sum.inr i)) → (∀ i, f b ≠ Sum.inr (Sum.inr i)) →
        f a = Sum.inl () ∨ f b = Sum.inl () := fun a b hab ha hb ↦ by
      have hadj := f.map_adj_iff.mpr hab
      rcases hfa : f a with _ | (ia | ia)
      · exact Or.inl rfl
      · rcases hfb : f b with _ | (ib | ib) <;>
          first | exact Or.inr rfl | exact absurd hfb (hb ib) |
            exact False.elim (by rw [hfa, hfb] at hadj; simp at hadj)
      · exact absurd hfa (ha ia)
    rcases hno_stem 1 2 (by decide) (hnot_leaf 0 1 2 (by decide) (by decide) (by decide))
      (hnot_leaf 1 2 3 (by decide) (by decide) (by decide)) with h1 | h2 <;>
      rcases hno_stem 3 4 (by decide) (hnot_leaf 2 3 4 (by decide) (by decide) (by decide))
        (hnot_leaf 3 4 5 (by decide) (by decide) (by decide)) with h3 | h4
    · exact absurd (f.injective (h1.trans h3.symm)) (by decide)
    · exact absurd (f.injective (h1.trans h4.symm)) (by decide)
    · exact absurd (f.injective (h2.trans h3.symm)) (by decide)
    · exact absurd (f.injective (h2.trans h4.symm)) (by decide)

/-- Necessity witness for the path family: `pendantCliqueGraph m` is `pendantStarGraph 3`-free
and `pathGraph 5`-free for every `m`, while `m ≤ (pendantCliqueGraph m).dominationNumber`. -/
theorem isInducedSubgraphFree_pendantStar_and_pathGraph_of_pendantClique (m : ℕ) :
    (pendantCliqueGraph m).IsInducedSubgraphFree (pendantStarGraph 3) ∧
      (pendantCliqueGraph m).IsInducedSubgraphFree (pathGraph 5) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
  · have hadj : ∀ k : Fin 3,
        (pendantCliqueGraph m).Adj (f (Sum.inl ())) (f (Sum.inr (Sum.inl k))) :=
      fun k ↦ f.map_adj_iff.mpr (by simp)
    have hnadj : ∀ i j : Fin 3, i ≠ j →
        ¬ (pendantCliqueGraph m).Adj (f (Sum.inr (Sum.inl i))) (f (Sum.inr (Sum.inl j))) :=
      fun _ _ _ h ↦ by have hbad := f.map_adj_iff.mp h; simp at hbad
    rcases hr : f (Sum.inl ()) with r | r
    · let c := fun k : Fin 3 ↦ f (Sum.inr (Sum.inl k))
      have hc : ∀ k : Fin 3, (∃ i, c k = Sum.inl i) ∨ c k = Sum.inr r := fun k ↦ by
        have hk := hadj k; rw [hr] at hk; rcases hck : c k with i | i
        · exact Or.inl ⟨i, rfl⟩
        · simp only [c, hck, pendantCliqueGraph_adj_inl_inr] at hk
          exact Or.inr (congrArg Sum.inr hk.symm)
      have hpair : ∀ i j : Fin 3, i ≠ j → ¬ (∃ a b, c i = Sum.inl a ∧ c j = Sum.inl b) :=
        fun i j hij ⟨a, b, hi, hj⟩ ↦ hnadj i j hij (by
          have hne : a ≠ b := fun hab ↦ hij (by
            simpa using f.injective ((show f (Sum.inr (Sum.inl i)) = f (Sum.inr (Sum.inl j))
              from hi.trans (congrArg Sum.inl hab |>.trans hj.symm))))
          dsimp [c] at hi hj; rw [hi, hj, pendantCliqueGraph_adj_inl_inl]; exact hne)
      have hinr_eq : ∀ {i j : Fin 3}, c i = Sum.inr r → c j = Sum.inr r → i = j :=
        fun hi hj ↦ by simpa [c] using f.injective (hi.trans hj.symm)
      rcases hc 0 with ⟨a0, h0⟩ | h0 <;> rcases hc 1 with ⟨a1, h1⟩ | h1 <;>
        rcases hc 2 with ⟨a2, h2⟩ | h2
      · exact hpair 0 1 (by decide) ⟨a0, a1, h0, h1⟩
      · exact hpair 0 1 (by decide) ⟨a0, a1, h0, h1⟩
      · exact hpair 0 2 (by decide) ⟨a0, a2, h0, h2⟩
      · exact absurd (hinr_eq h1 h2) (by decide)
      · exact hpair 1 2 (by decide) ⟨a1, a2, h1, h2⟩
      · exact absurd (hinr_eq h0 h2) (by decide)
      · exact absurd (hinr_eq h0 h1) (by decide)
      · exact absurd (hinr_eq h0 h1) (by decide)
    · have h0 := hadj 0; have h1 := hadj 1; rw [hr] at h0 h1
      rcases h0v : f (Sum.inr (Sum.inl 0)) with i0 | i0 <;> rw [h0v] at h0 <;>
        try simp only [pendantCliqueGraph_adj_inr_inr] at h0
      rcases h1v : f (Sum.inr (Sum.inl 1)) with i1 | i1 <;> rw [h1v] at h1 <;>
        try simp only [pendantCliqueGraph_adj_inr_inr] at h1
      simp only [pendantCliqueGraph_adj_inr_inl] at h0 h1
      exact absurd (f.injective (h0v.trans (congrArg Sum.inl (h0.symm.trans h1)
        |>.trans h1v.symm))) (by simp)
  · have h_mid : ∀ k : Fin 5, 1 ≤ k.1 → k.1 ≤ 3 → ∃ a, f k = Sum.inl a := fun k hk1 hk3 ↦ by
      rcases hk : f k with a | a
      · exact ⟨a, rfl⟩
      · have h1 := f.map_adj_iff.mpr (pathGraph_adj.mpr
          (Or.inl (show (⟨k.1 - 1, by omega⟩ : Fin 5).1 + 1 = k.1 by dsimp; omega)))
        have h2 := f.map_adj_iff.mpr (pathGraph_adj.mpr
          (Or.inl (show k.1 + 1 = (⟨k.1 + 1, by omega⟩ : Fin 5).1 by dsimp)))
        rw [hk] at h1 h2
        rcases hm1 : f ⟨k.1 - 1, by omega⟩ with b1 | b1 <;> rw [hm1] at h1 <;>
          try simp only [pendantCliqueGraph_adj_inr_inr] at h1
        rcases hm2 : f ⟨k.1 + 1, by omega⟩ with b2 | b2 <;> rw [hm2] at h2 <;>
          try simp only [pendantCliqueGraph_adj_inr_inr] at h2
        simp only [pendantCliqueGraph_adj_inl_inr] at h1 h2
        have hval := congrArg Fin.val
          (f.injective (hm1.trans (congrArg Sum.inl (h1.trans h2) |>.trans hm2.symm)))
        dsimp only at hval; omega
    obtain ⟨a, ha⟩ := h_mid 1 (by decide) (by decide)
    obtain ⟨b, hb⟩ := h_mid 3 (by decide) (by decide)
    have h13 : (pathGraph 5).Adj 1 3 := f.map_adj_iff.mp (by
      rw [ha, hb, pendantCliqueGraph_adj_inl_inl]
      exact fun hab ↦ (by decide : (1 : Fin 5) ≠ 3)
        (f.injective (ha.trans (congrArg Sum.inl hab |>.trans hb.symm))))
    exact absurd h13 (by decide)

end FuruyaTheorem

end SimpleGraph
