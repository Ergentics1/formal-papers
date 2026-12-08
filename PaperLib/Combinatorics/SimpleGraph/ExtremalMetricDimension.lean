module

public import PaperLib.Combinatorics.SimpleGraph.TreeMetricDimension
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.StructuralDecomposition.Cograph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Extremal Metric Dimension of Finite Connected Simple Graphs

This module characterizes the extremal metric dimensions $\dim(G) \in \{1, n - 1, n - 2\}$ on
finite connected simple graphs $G = (V, E)$ of order $n = |V|$, following Khuller--Raghavachari--
Rosenfeld (1996) and Chartrand--Eroh--Johnson--Oellermann (2000), using Seinsche's (1974)
cograph theorem (`PaperLib.Combinatorics.StructuralDecomposition.Cograph`):

1. **Diameter upper bound and order-$1$ / $(n - 1)$ characterizations**:
   finite-order geodesic bound (`SimpleGraph.Connected.dist_lt_card`), diameter upper bound
   `SimpleGraph.Connected.metricDim_le_card_sub_diam` ($\dim(G) \le |V| - \mathrm{diam}(G)$),
   complete-graph metric dimension `SimpleGraph.metricDim_top`, the characterization
   `SimpleGraph.Connected.metricDim_eq_one_iff_nonempty_iso_pathGraph` ($\dim(G) = 1$ iff $G$ is
   a path), and `SimpleGraph.Connected.metricDim_eq_card_sub_one_iff` ($\dim(G) = n - 1$ iff
   $G = K_n$).
2. **Metric dimension $n - 2$ classification**:
   exact formulas for complete bipartite graphs,
   join graphs `SimpleGraph.metricDim_join_top_bot` ($K_{n_1} + \overline{K}_{n_2}$), and
   `SimpleGraph.metricDim_join_top_sum_top` ($K_{n_1} + (K_1 \cup K_{n_2})$), and the full
   Chartrand--Eroh--Johnson--Oellermann classification
   `SimpleGraph.Connected.metricDim_eq_card_sub_two_iff` for $n \ge 4$.
3. **Concrete witnesses**:
   exact evaluations and threshold-sharpness checks on `pathGraph 4`,
   `completeBipartiteGraph (Fin 2) (Fin 2)`, `completeGraph (Fin 3)`, and join families.

## Main declarations

* `SimpleGraph.Connected.dist_lt_card`, `SimpleGraph.Connected.metricDim_le_card_sub_diam`,
  `SimpleGraph.metricDim_top`, `SimpleGraph.Connected.metricDim_eq_one_iff_nonempty_iso_pathGraph`,
  `SimpleGraph.Connected.metricDim_eq_card_sub_one_iff`.
* `SimpleGraph.metricDim_join_top_bot`, `SimpleGraph.metricDim_join_top_sum_top`,
  `SimpleGraph.Connected.metricDim_eq_card_sub_two_iff`.
* `SimpleGraph.metricDim_pathGraph_four_witness`,
  `SimpleGraph.metricDim_completeBipartiteGraph_fin_two_two`,
  `SimpleGraph.metricDim_join_top_bot_fin_two_two`,
  `SimpleGraph.metricDim_join_top_sum_top_fin_one_two`,
  `SimpleGraph.metricDim_completeGraph_fin_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Diameter Bound and Extremal Dimensions `1` and `n - 1` -/

section OneAndTop

variable {V : Type*}

/-- In a connected finite simple graph, every shortest-path distance is strictly less than
`Fintype.card V`. -/
theorem Connected.dist_lt_card [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) (u v : V) :
    G.dist u v < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  have hlen_supp : p.support.length ≤ Fintype.card V := hp.support_nodup.length_le_card
  have hsup := p.length_support
  omega

/-- For any nonempty connected finite simple graph `G`, `G.metricDim ≤ Fintype.card V - G.diam`. -/
theorem Connected.metricDim_le_card_sub_diam [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.metricDim ≤ Fintype.card V - G.diam := by
  classical
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp, hlen⟩ := hconn.exists_path_of_dist u v
  have hd : p.length = G.diam := hlen.trans huv
  let T : Finset V := p.support.tail.toFinset
  let S : Finset V := Finset.univ \ T
  have hnd : p.support.Nodup := hp.support_nodup
  have hsup : p.support = u :: p.support.tail := by
    cases p with
    | nil => rfl
    | cons _ _ => rfl
  have hu_not_tail : u ∉ p.support.tail := by
    rw [hsup, List.nodup_cons] at hnd; exact hnd.1
  have htail_nd : p.support.tail.Nodup := by
    rw [hsup, List.nodup_cons] at hnd; exact hnd.2
  have hT_card : T.card = G.diam := by
    rw [List.toFinset_card_of_nodup htail_nd]
    have hl := p.length_support
    rw [hsup, List.length_cons] at hl
    omega
  have huS : u ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, by simpa [T] using hu_not_tail⟩
  have hS_card : S.card = Fintype.card V - G.diam := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hT_card]
  have hgen : G.IsMetricGenerator (S : Set V) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    by_cases hxS : x ∈ S
    · exact ⟨x, hxS, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy).ne⟩
    · by_cases hyS : y ∈ S
      · exact ⟨y, hyS, by rw [dist_self]; exact (hconn.pos_dist_of_ne hxy.symm).ne'⟩
      · have hxT : x ∈ p.support.tail := by simpa [S, T] using hxS
        have hyT : y ∈ p.support.tail := by simpa [S, T] using hyS
        have hx_sup : x ∈ p.support := hsup ▸ List.mem_cons_of_mem u hxT
        have hy_sup : y ∈ p.support := hsup ▸ List.mem_cons_of_mem u hyT
        have hlen_x : (p.takeUntil x hx_sup).length = G.dist u x :=
          length_eq_dist_of_subwalk hlen (p.isSubwalk_takeUntil hx_sup)
        have hlen_y : (p.takeUntil y hy_sup).length = G.dist u y :=
          length_eq_dist_of_subwalk hlen (p.isSubwalk_takeUntil hy_sup)
        refine ⟨u, huS, fun hdist ↦ hxy ?_⟩
        calc
          x = p.getVert (p.takeUntil x hx_sup).length := (p.getVert_length_takeUntil hx_sup).symm
          _ = p.getVert (p.takeUntil y hy_sup).length := by rw [hlen_x, hlen_y, hdist]
          _ = y := p.getVert_length_takeUntil hy_sup
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hS_card

/-- The complete graph on a nonempty finite type `V` has metric dimension `Fintype.card V - 1`. -/
private theorem metricDim_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).metricDim = Fintype.card V - 1 := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hsub =>
    have hc : Fintype.card V = 1 :=
      le_antisymm (Fintype.card_le_one_iff_subsingleton.mpr hsub) Fintype.card_pos
    rw [metricDim_of_subsingleton, hc]
  | inr hnt =>
    obtain ⟨v₀⟩ := ‹Nonempty V›
    apply le_antisymm
    · let S : Finset V := Finset.univ.erase v₀
      have hgen : (⊤ : SimpleGraph V).IsMetricGenerator (S : Set V) := by
        rw [(connected_top).isMetricGenerator_iff_dist]
        intro x y hxy
        by_cases hxv : x = v₀
        · subst hxv
          refine ⟨y, by simp [S, hxy.symm], ?_⟩
          rw [dist_self]; exact (connected_top.pos_dist_of_ne hxy.symm).ne'
        · refine ⟨x, by simp [S, hxv], ?_⟩
          rw [dist_self]; exact (connected_top.pos_dist_of_ne hxy).ne
      simpa [S, Finset.card_erase_of_mem (Finset.mem_univ v₀)] using
        metricDim_le_of_isMetricGenerator hgen
    · obtain ⟨S, hcard, hS⟩ := (⊤ : SimpleGraph V).exists_finset_card_eq_metricDim
      rw [← hcard]
      by_contra hlt
      have hsub : 2 ≤ (Finset.univ \ S).card := by
        have hle := Finset.card_sdiff_add_card_inter Finset.univ S
        simp only [Finset.univ_inter, Finset.card_univ] at hle
        omega
      obtain ⟨x, y, hx_in, hy_in, hxy⟩ :=
        Finset.one_lt_card_iff.mp (by omega : 1 < (Finset.univ \ S).card)
      have hxS : x ∉ (S : Set V) := (Finset.mem_sdiff.mp hx_in).2
      have hyS : y ∉ (S : Set V) := (Finset.mem_sdiff.mp hy_in).2
      have hadj : ∀ w : V, w ≠ x → w ≠ y →
          ((⊤ : SimpleGraph V).Adj x w ↔ (⊤ : SimpleGraph V).Adj y w) :=
        fun w hwx hwy ↦ by simp [hwx.symm, hwy.symm]
      rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS hxy hadj with h | h
      · exact hxS h
      · exact hyS h

/-- A connected finite simple graph on `n ≥ 2` vertices has metric dimension `1` if and only if
it is isomorphic to the path graph `pathGraph (Fintype.card V)`. -/
theorem Connected.metricDim_eq_one_iff_nonempty_iso_pathGraph [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hconn : G.Connected) :
    G.metricDim = 1 ↔ Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  classical
  constructor
  · intro hdim
    obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_metricDim
    rw [hdim] at hcard
    obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hcard
    let f : V → Fin (Fintype.card V) := fun v ↦ ⟨G.dist v₀ v, hconn.dist_lt_card v₀ v⟩
    have hinj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      obtain ⟨s, hs, hdiff⟩ := (hconn.isMetricGenerator_iff_dist _).mp hS hne
      obtain rfl : s = v₀ := by simpa using hs
      exact hdiff (congrArg Fin.val hxy)
    have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp⟩
    let e : V ≃ Fin (Fintype.card V) := Equiv.ofBijective f hbij
    refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
    have he_val : ∀ x : V, (e x).val = G.dist v₀ x := fun x ↦ by
      simp [e, f]
    have hstep : ∀ x y : V, G.dist v₀ x + 1 = G.dist v₀ y → G.Adj x y := by
      intro x y hxy
      obtain ⟨p, _, hlen⟩ := hconn.exists_path_of_dist v₀ y
      let k := G.dist v₀ x
      have hk_lt : k < p.length := by omega
      let x' := p.getVert k
      have hx'_dist : G.dist v₀ x' = k := by
        have hsub := p.isSubwalk_take k
        have hlen_take : (p.take k).length = k := by rw [p.take_length]; omega
        exact (length_eq_dist_of_subwalk hlen hsub).symm.trans hlen_take
      have hx'_eq : x' = x := hinj (Fin.ext hx'_dist)
      have hy_eq : p.getVert (k + 1) = y := by
        rw [show k + 1 = p.length by omega, p.getVert_length]
      have hadj := p.adj_getVert_succ hk_lt
      rwa [show p.getVert k = x from hx'_eq, hy_eq] at hadj
    rw [pathGraph_adj]
    constructor
    · intro h
      rw [he_val u, he_val v] at h
      rcases h with h | h
      · exact hstep u v h
      · exact (hstep v u h).symm
    · intro huv
      have hne : u ≠ v := huv.ne
      have hd_ne : G.dist v₀ u ≠ G.dist v₀ v := fun h ↦ hne (hinj (Fin.ext h))
      have h1 : G.dist v₀ u ≤ G.dist v₀ v + 1 := by
        simpa [dist_eq_one_iff_adj.mpr huv.symm] using
          hconn.dist_triangle (u := v₀) (v := v) (w := u)
      have h2 : G.dist v₀ v ≤ G.dist v₀ u + 1 := by
        simpa [dist_eq_one_iff_adj.mpr huv] using
          hconn.dist_triangle (u := v₀) (v := u) (w := v)
      rw [he_val u, he_val v]
      omega
  · rintro ⟨e⟩
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
    exact e.metricDim_eq.trans (metricDim_pathGraph h2)

/-- A connected finite simple graph on `n ≥ 2` vertices has metric dimension `n - 1` if and only
if it is the complete graph `⊤`. -/
theorem Connected.metricDim_eq_card_sub_one_iff [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.metricDim = Fintype.card V - 1 ↔ G = ⊤ := by
  refine ⟨fun hdim ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ metricDim_top⟩
  have hdiam0 : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hconn
  have hdiam1 : G.diam ≠ 1 := fun h1 ↦ hne (diam_eq_one.mp h1)
  have hle := hconn.metricDim_le_card_sub_diam
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff_nontrivial.mpr ‹_›
  omega

end OneAndTop

/-! ### 2. Metric Dimension `n - 2` Classification -/

section SubTwoClassification

variable {V V₁ V₂ : Type*}

private lemma connected_join [Nonempty V₁] [Nonempty V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) : (G₁.join G₂).Connected := by
  obtain ⟨a₀⟩ := ‹Nonempty V₁›
  obtain ⟨b₀⟩ := ‹Nonempty V₂›
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨Sum.inl a₀⟩⟩
  rcases x with a | b <;> rcases y with a' | b'
  · exact (Adj.reachable (join_adj_inl_inr a b₀)).trans (Adj.reachable (join_adj_inr_inl b₀ a'))
  · exact Adj.reachable (join_adj_inl_inr a b')
  · exact Adj.reachable (join_adj_inr_inl b a')
  · exact (Adj.reachable (join_adj_inr_inl b a₀)).trans (Adj.reachable (join_adj_inl_inr a₀ b'))

private def completeBipartiteGraphIsoJoinBot :
    completeBipartiteGraph V₁ V₂ ≃g (⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by rintro (a | b) (a' | b') <;> simp

private def botIsoEquiv (e : V₁ ≃ V₂) : (⊥ : SimpleGraph V₁) ≃g (⊥ : SimpleGraph V₂) where
  toEquiv := e
  map_rel_iff' := by simp

private def topIsoEquiv (e : V₁ ≃ V₂) : (⊤ : SimpleGraph V₁) ≃g (⊤ : SimpleGraph V₂) where
  toEquiv := e
  map_rel_iff' := fun {a b} ↦ by simp [e.injective.ne_iff]

private lemma join_dist_inl_inl_of_adj {G₁ : SimpleGraph V₁} (G₂ : SimpleGraph V₂)
    {a a' : V₁} (hadj : G₁.Adj a a') :
    (G₁.join G₂).dist (Sum.inl a) (Sum.inl a') = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inl.mpr hadj)

private lemma join_dist_inl_inl_of_not_adj [Nonempty V₂] {G₁ : SimpleGraph V₁}
    (G₂ : SimpleGraph V₂) {a a' : V₁} (hne : a ≠ a') (hnadj : ¬ G₁.Adj a a') :
    (G₁.join G₂).dist (Sum.inl a) (Sum.inl a') = 2 := by
  have : Nonempty V₁ := ⟨a⟩
  have hconn : (G₁.join G₂).Connected := connected_join G₁ G₂
  obtain ⟨b₀⟩ := ‹Nonempty V₂›
  have hed : (G₁.join G₂).edist (Sum.inl a) (Sum.inl a') = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by simpa using hne, by simpa using hnadj, ⟨Sum.inr b₀, ?_⟩⟩
    simp [mem_commonNeighbors]
  rw [← Nat.cast_inj (R := ℕ∞), (hconn _ _).coe_dist_eq_edist, hed]; rfl

private lemma join_dist_inr_inr_of_adj (G₁ : SimpleGraph V₁) {G₂ : SimpleGraph V₂}
    {b b' : V₂} (hadj : G₂.Adj b b') :
    (G₁.join G₂).dist (Sum.inr b) (Sum.inr b') = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inr.mpr hadj)

private lemma join_dist_inr_inr_of_not_adj [Nonempty V₁] (G₁ : SimpleGraph V₁)
    {G₂ : SimpleGraph V₂} {b b' : V₂} (hne : b ≠ b') (hnadj : ¬ G₂.Adj b b') :
    (G₁.join G₂).dist (Sum.inr b) (Sum.inr b') = 2 := by
  have : Nonempty V₂ := ⟨b⟩
  have hconn : (G₁.join G₂).Connected := connected_join G₁ G₂
  obtain ⟨a₀⟩ := ‹Nonempty V₁›
  have hed : (G₁.join G₂).edist (Sum.inr b) (Sum.inr b') = 2 := by
    rw [edist_eq_two_iff]
    refine ⟨by simpa using hne, by simpa using hnadj, ⟨Sum.inl a₀, ?_⟩⟩
    simp [mem_commonNeighbors]
  rw [← Nat.cast_inj (R := ℕ∞), (hconn _ _).coe_dist_eq_edist, hed]; rfl

private lemma join_dist_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) :
    (G₁.join G₂).dist (Sum.inl a) (Sum.inr b) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inl_inr a b)

private lemma join_dist_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (b : V₂) (a : V₁) :
    (G₁.join G₂).dist (Sum.inr b) (Sum.inl a) = 1 :=
  dist_eq_one_iff_adj.mpr (join_adj_inr_inl b a)

private lemma isMetricGenerator_join_iff [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (S : Set (V₁ ⊕ V₂)) :
    (G₁.join G₂).IsMetricGenerator S ↔
      (∀ ⦃x y : V₁⦄, x ≠ y → Sum.inl x ∉ S → Sum.inl y ∉ S →
        ∃ s : V₁, Sum.inl s ∈ S ∧ (G₁.Adj s x ↔ ¬ G₁.Adj s y)) ∧
      (∀ ⦃u v : V₂⦄, u ≠ v → Sum.inr u ∉ S → Sum.inr v ∉ S →
        ∃ t : V₂, Sum.inr t ∈ S ∧ (G₂.Adj t u ↔ ¬ G₂.Adj t v)) ∧
      (∀ ⦃x : V₁⦄ ⦃u : V₂⦄, Sum.inl x ∉ S → Sum.inr u ∉ S →
        (∃ s : V₁, Sum.inl s ∈ S ∧ ¬ G₁.Adj s x) ∨
        (∃ t : V₂, Sum.inr t ∈ S ∧ ¬ G₂.Adj t u)) := by
  have hconn := connected_join G₁ G₂
  rw [hconn.isMetricGenerator_iff_dist]
  constructor
  · intro hS
    refine ⟨fun x y hne hx hy ↦ ?_, fun u v hne hu hv ↦ ?_, fun x u hx hu ↦ ?_⟩
    · obtain ⟨w, hwS, hdiff⟩ := hS (show Sum.inl x ≠ Sum.inl y by simpa using hne)
      rcases w with s | t
      · have hsx : s ≠ x := fun h ↦ hx (h ▸ hwS)
        have hsy : s ≠ y := fun h ↦ hy (h ▸ hwS)
        refine ⟨s, hwS, ?_⟩
        by_cases h1 : G₁.Adj s x <;> by_cases h2 : G₁.Adj s y
        · rw [join_dist_inl_inl_of_adj G₂ h1, join_dist_inl_inl_of_adj G₂ h2] at hdiff
          exact absurd rfl hdiff
        · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h2 h⟩
        · rw [join_dist_inl_inl_of_not_adj G₂ hsx h1,
            join_dist_inl_inl_of_not_adj G₂ hsy h2] at hdiff
          exact absurd rfl hdiff
      · rw [join_dist_inr_inl, join_dist_inr_inl] at hdiff
        exact absurd rfl hdiff
    · obtain ⟨w, hwS, hdiff⟩ := hS (show Sum.inr u ≠ Sum.inr v by simpa using hne)
      rcases w with s | t
      · rw [join_dist_inl_inr, join_dist_inl_inr] at hdiff
        exact absurd rfl hdiff
      · have htu : t ≠ u := fun h ↦ hu (h ▸ hwS)
        have htv : t ≠ v := fun h ↦ hv (h ▸ hwS)
        refine ⟨t, hwS, ?_⟩
        by_cases h1 : G₂.Adj t u <;> by_cases h2 : G₂.Adj t v
        · rw [join_dist_inr_inr_of_adj G₁ h1, join_dist_inr_inr_of_adj G₁ h2] at hdiff
          exact absurd rfl hdiff
        · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h2 h⟩
        · rw [join_dist_inr_inr_of_not_adj G₁ htu h1,
            join_dist_inr_inr_of_not_adj G₁ htv h2] at hdiff
          exact absurd rfl hdiff
    · obtain ⟨w, hwS, hdiff⟩ := hS (show Sum.inl x ≠ Sum.inr u by simp)
      rcases w with s | t
      · have hsx : s ≠ x := fun h ↦ hx (h ▸ hwS)
        refine Or.inl ⟨s, hwS, fun h ↦ hdiff ?_⟩
        rw [join_dist_inl_inl_of_adj G₂ h, join_dist_inl_inr]
      · have htu : t ≠ u := fun h ↦ hu (h ▸ hwS)
        refine Or.inr ⟨t, hwS, fun h ↦ hdiff ?_⟩
        rw [join_dist_inr_inl, join_dist_inr_inr_of_adj G₁ h]
  · rintro ⟨h1, h2, h3⟩ a b hab
    by_cases ha : a ∈ S
    · exact ⟨a, ha, by rw [dist_self]; exact (hconn.pos_dist_of_ne hab).ne⟩
    · by_cases hb : b ∈ S
      · exact ⟨b, hb, by rw [dist_self]; exact (hconn.pos_dist_of_ne hab.symm).ne'⟩
      · rcases a with x | u <;> rcases b with y | v
        · have hne : x ≠ y := fun h ↦ hab (congrArg Sum.inl h)
          obtain ⟨s, hsS, hsdiff⟩ := h1 hne ha hb
          have hsx : s ≠ x := fun h ↦ ha (h ▸ hsS)
          have hsy : s ≠ y := fun h ↦ hb (h ▸ hsS)
          refine ⟨Sum.inl s, hsS, ?_⟩
          by_cases hax : G₁.Adj s x
          · have hay : ¬ G₁.Adj s y := hsdiff.mp hax
            rw [join_dist_inl_inl_of_adj G₂ hax, join_dist_inl_inl_of_not_adj G₂ hsy hay]
            decide
          · have hay : G₁.Adj s y := by_contra fun hn ↦ hax (hsdiff.mpr hn)
            rw [join_dist_inl_inl_of_not_adj G₂ hsx hax, join_dist_inl_inl_of_adj G₂ hay]
            decide
        · rcases h3 ha hb with ⟨s, hsS, hns⟩ | ⟨t, htS, hnt⟩
          · have hsx : s ≠ x := fun h ↦ ha (h ▸ hsS)
            refine ⟨Sum.inl s, hsS, ?_⟩
            rw [join_dist_inl_inl_of_not_adj G₂ hsx hns, join_dist_inl_inr]
            decide
          · have htv : t ≠ v := fun h ↦ hb (h ▸ htS)
            refine ⟨Sum.inr t, htS, ?_⟩
            rw [join_dist_inr_inl, join_dist_inr_inr_of_not_adj G₁ htv hnt]
            decide
        · rcases h3 hb ha with ⟨s, hsS, hns⟩ | ⟨t, htS, hnt⟩
          · have hsy : s ≠ y := fun h ↦ hb (h ▸ hsS)
            refine ⟨Sum.inl s, hsS, ?_⟩
            rw [join_dist_inl_inr, join_dist_inl_inl_of_not_adj G₂ hsy hns]
            decide
          · have htu : t ≠ u := fun h ↦ ha (h ▸ htS)
            refine ⟨Sum.inr t, htS, ?_⟩
            rw [join_dist_inr_inr_of_not_adj G₁ htu hnt, join_dist_inr_inl]
            decide
        · have hne : u ≠ v := fun h ↦ hab (congrArg Sum.inr h)
          obtain ⟨t, htS, htdiff⟩ := h2 hne ha hb
          have htu : t ≠ u := fun h ↦ ha (h ▸ htS)
          have htv : t ≠ v := fun h ↦ hb (h ▸ htS)
          refine ⟨Sum.inr t, htS, ?_⟩
          by_cases hau : G₂.Adj t u
          · have hav : ¬ G₂.Adj t v := htdiff.mp hau
            rw [join_dist_inr_inr_of_adj G₁ hau, join_dist_inr_inr_of_not_adj G₁ htv hav]
            decide
          · have hav : G₂.Adj t v := by_contra fun hn ↦ hau (htdiff.mpr hn)
            rw [join_dist_inr_inr_of_not_adj G₁ htu hau, join_dist_inr_inr_of_adj G₁ hav]
            decide

private lemma card_sdiff_le_two_of_twins [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (ht1 : ∀ ⦃x y w : V₁⦄, w ≠ x → w ≠ y → (G₁.Adj x w ↔ G₁.Adj y w))
    (ht2 : ∀ ⦃u v w : V₂⦄, w ≠ u → w ≠ v → (G₂.Adj u w ↔ G₂.Adj v w))
    {S : Finset (V₁ ⊕ V₂)} (hS : (G₁.join G₂).IsMetricGenerator (S : Set (V₁ ⊕ V₂))) :
    Fintype.card V₁ + Fintype.card V₂ - 2 ≤ S.card := by
  classical
  let A₁ : Finset V₁ := Finset.univ.filter fun a ↦ Sum.inl a ∉ S
  let A₂ : Finset V₂ := Finset.univ.filter fun b ↦ Sum.inr b ∉ S
  have hA₁ : A₁.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
    have hadj : ∀ w : V₁ ⊕ V₂, w ≠ Sum.inl x → w ≠ Sum.inl y →
        ((G₁.join G₂).Adj (.inl x) w ↔ (G₁.join G₂).Adj (.inl y) w) := by
      rintro (w₁ | w₂) hw₁ hw₂
      · exact join_adj_inl.trans ((ht1 (by simpa using hw₁) (by simpa using hw₂)).trans
          join_adj_inl.symm)
      · simp
    rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS (by simpa using hxy) hadj with
      h | h
    · exact (Finset.mem_filter.mp hx).2 h
    · exact (Finset.mem_filter.mp hy).2 h
  have hA₂ : A₂.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
    have hadj : ∀ w : V₁ ⊕ V₂, w ≠ Sum.inr x → w ≠ Sum.inr y →
        ((G₁.join G₂).Adj (.inr x) w ↔ (G₁.join G₂).Adj (.inr y) w) := by
      rintro (w₁ | w₂) hw₁ hw₂
      · simp
      · exact join_adj_inr.trans ((ht2 (by simpa using hw₁) (by simpa using hw₂)).trans
          join_adj_inr.symm)
    rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS (by simpa using hxy) hadj with
      h | h
    · exact (Finset.mem_filter.mp hx).2 h
    · exact (Finset.mem_filter.mp hy).2 h
  have hsub : (Finset.univ \ S) ⊆
      A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ A₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro x hx
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    rcases x with a | b
    · exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩)
  have hdiff : (Finset.univ \ S).card ≤ 2 :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp; omega))
  have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (V₁ ⊕ V₂)) S
  simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_sum] at hsum
  omega

private lemma metricDim_join_le_card_sub_two_of_exists [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (a₀ : V₁) (b₀ : V₂)
    (hsep : (∃ s : V₁, s ≠ a₀ ∧ ¬ G₁.Adj s a₀) ∨ (∃ t : V₂, t ≠ b₀ ∧ ¬ G₂.Adj t b₀)) :
    (G₁.join G₂).metricDim ≤ Fintype.card V₁ + Fintype.card V₂ - 2 := by
  classical
  let S : Finset (V₁ ⊕ V₂) := Finset.univ \ {Sum.inl a₀, Sum.inr b₀}
  have hcard_pair : ({Sum.inl a₀, Sum.inr b₀} : Finset (V₁ ⊕ V₂)).card = 2 :=
    Finset.card_pair (by simp)
  have hS_card : S.card = Fintype.card V₁ + Fintype.card V₂ - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_sum, hcard_pair]
  have hgen : (G₁.join G₂).IsMetricGenerator (S : Set (V₁ ⊕ V₂)) := by
    rw [isMetricGenerator_join_iff]
    refine ⟨fun x y hne hx hy ↦ ?_, fun u v hne hu hv ↦ ?_, fun x u hx hu ↦ ?_⟩
    · have hx' : x = a₀ := by simpa [S] using hx
      have hy' : y = a₀ := by simpa [S] using hy
      exact absurd (hx'.trans hy'.symm) hne
    · have hu' : u = b₀ := by simpa [S] using hu
      have hv' : v = b₀ := by simpa [S] using hv
      exact absurd (hu'.trans hv'.symm) hne
    · have hx' : x = a₀ := by simpa [S] using hx
      have hu' : u = b₀ := by simpa [S] using hu
      subst hx'; subst hu'
      rcases hsep with ⟨s, hs, hns⟩ | ⟨t, ht, hnt⟩
      · exact Or.inl ⟨s, by simp [S, hs], hns⟩
      · exact Or.inr ⟨t, by simp [S, ht], hnt⟩
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hS_card

/-- For nonempty finite types `V₁, V₂` with `3 ≤ |V₁| + |V₂|`, the complete bipartite graph
`completeBipartiteGraph V₁ V₂` has metric dimension `|V₁| + |V₂| - 2`. -/
private theorem metricDim_completeBipartiteGraph [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] [Nonempty V₂] (h3 : 3 ≤ Fintype.card V₁ + Fintype.card V₂) :
    (completeBipartiteGraph V₁ V₂).metricDim = Fintype.card V₁ + Fintype.card V₂ - 2 := by
  classical
  rw [completeBipartiteGraphIsoJoinBot.metricDim_eq]
  apply le_antisymm
  · obtain ⟨a₀⟩ := ‹Nonempty V₁›
    obtain ⟨b₀⟩ := ‹Nonempty V₂›
    refine metricDim_join_le_card_sub_two_of_exists a₀ b₀ ?_
    by_cases h1 : 2 ≤ Fintype.card V₁
    · have : Nontrivial V₁ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨s, hs⟩ := exists_ne a₀
      exact Or.inl ⟨s, hs, by simp⟩
    · have : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨t, ht⟩ := exists_ne b₀
      exact Or.inr ⟨t, ht, by simp⟩
  · obtain ⟨S, hcard, hS⟩ :=
      ((⊥ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)).exists_finset_card_eq_metricDim
    rw [← hcard]
    exact card_sdiff_le_two_of_twins (fun _ _ _ _ _ ↦ Iff.rfl) (fun _ _ _ _ _ ↦ Iff.rfl) hS

/-- For finite types `V₁, V₂` with `V₁` nonempty and `2 ≤ |V₂|`, the join `⊤_V₁ + ⊥_V₂`
($K_{n_1} + \overline{K}_{n_2}$) has metric dimension `|V₁| + |V₂| - 2`. -/
theorem metricDim_join_top_bot [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    (h2 : 2 ≤ Fintype.card V₂) :
    ((⊤ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)).metricDim =
      Fintype.card V₁ + Fintype.card V₂ - 2 := by
  classical
  have : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V₂ := ‹Nontrivial V₂›.to_nonempty
  apply le_antisymm
  · obtain ⟨a₀⟩ := ‹Nonempty V₁›
    obtain ⟨b₀⟩ := ‹Nonempty V₂›
    obtain ⟨b₁, hb₁⟩ := exists_ne b₀
    exact metricDim_join_le_card_sub_two_of_exists a₀ b₀ (Or.inr ⟨b₁, hb₁, by simp⟩)
  · obtain ⟨S, hcard, hS⟩ :=
      ((⊤ : SimpleGraph V₁).join (⊥ : SimpleGraph V₂)).exists_finset_card_eq_metricDim
    rw [← hcard]
    exact card_sdiff_le_two_of_twins
      (fun w _ _ hwx hwy ↦ by simp [hwx.symm, hwy.symm]) (fun _ _ _ _ _ ↦ Iff.rfl) hS

/-- For nonempty finite types `V₁, V₂`, the join `⊤_V₁ + (⊤_(Fin 1) ⊕g ⊤_V₂)`
($K_{n_1} + (K_1 \cup K_{n_2})$) has metric dimension `|V₁| + |V₂| - 1` (`= |V| - 2`). -/
theorem metricDim_join_top_sum_top [Fintype V₁] [Fintype V₂] [Nonempty V₁] [Nonempty V₂] :
    ((⊤ : SimpleGraph V₁).join ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph V₂))).metricDim =
      Fintype.card V₁ + Fintype.card V₂ - 1 := by
  classical
  let G₂ : SimpleGraph (Fin 1 ⊕ V₂) := (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph V₂)
  apply le_antisymm
  · obtain ⟨a₀⟩ := ‹Nonempty V₁›
    obtain ⟨c₀⟩ := ‹Nonempty V₂›
    have hle := metricDim_join_le_card_sub_two_of_exists (G₁ := ⊤) (G₂ := G₂) a₀ (Sum.inl 0)
      (Or.inr ⟨Sum.inr c₀, by simp, by simp [G₂]⟩)
    exact hle.trans_eq (by simp [Fintype.card_sum]; omega)
  · obtain ⟨S, hcard, hS⟩ := ((⊤ : SimpleGraph V₁).join G₂).exists_finset_card_eq_metricDim
    rw [← hcard]
    let A₁ : Finset V₁ := Finset.univ.filter fun a ↦ Sum.inl a ∉ S
    let A₀ : Finset (Fin 1) := Finset.univ.filter fun i ↦ Sum.inr (Sum.inl i) ∉ S
    let A₂ : Finset V₂ := Finset.univ.filter fun b ↦ Sum.inr (Sum.inr b) ∉ S
    have hA₁ : A₁.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
      have hadj : ∀ w : V₁ ⊕ (Fin 1 ⊕ V₂), w ≠ Sum.inl x → w ≠ Sum.inl y →
          (((⊤ : SimpleGraph V₁).join G₂).Adj (.inl x) w ↔
            ((⊤ : SimpleGraph V₁).join G₂).Adj (.inl y) w) := by
        rintro (w₁ | w₂) hw₁ hw₂
        · simp [show x ≠ w₁ by simpa [eq_comm] using hw₁,
            show y ≠ w₁ by simpa [eq_comm] using hw₂]
        · simp
      rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS (by simpa using hxy) hadj with
        h | h
      · exact (Finset.mem_filter.mp hx).2 h
      · exact (Finset.mem_filter.mp hy).2 h
    have hA₀ : A₀.card ≤ 1 := (Finset.card_le_univ A₀).trans (by simp)
    have hA₂ : A₂.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by_contra fun hxy ↦ by
      have hadj : ∀ w : V₁ ⊕ (Fin 1 ⊕ V₂), w ≠ Sum.inr (.inr x) → w ≠ Sum.inr (.inr y) →
          (((⊤ : SimpleGraph V₁).join G₂).Adj (.inr (.inr x)) w ↔
            ((⊤ : SimpleGraph V₁).join G₂).Adj (.inr (.inr y)) w) := by
        rintro (w₁ | (i | w₂)) hw₁ hw₂
        · simp
        · simp [G₂]
        · simp [G₂, show x ≠ w₂ by simpa [eq_comm] using hw₁,
            show y ≠ w₂ by simpa [eq_comm] using hw₂]
      rcases mem_or_mem_of_isMetricGenerator_of_forall_adj_iff hS (by simpa using hxy) hadj with
        h | h
      · exact (Finset.mem_filter.mp hx).2 h
      · exact (Finset.mem_filter.mp hy).2 h
    have hnot_all : ¬ (A₁.Nonempty ∧ A₀.Nonempty ∧ A₂.Nonempty) := by
      rintro ⟨⟨a₁, ha₁⟩, ⟨i₀, hi₀⟩, ⟨b₂, hb₂⟩⟩
      have ha₁' : Sum.inl a₁ ∉ (S : Set (V₁ ⊕ Fin 1 ⊕ V₂)) := (Finset.mem_filter.mp ha₁).2
      have hi₀' : Sum.inr (Sum.inl i₀) ∉ (S : Set (V₁ ⊕ Fin 1 ⊕ V₂)) :=
        (Finset.mem_filter.mp hi₀).2
      have hb₂' : Sum.inr (Sum.inr b₂) ∉ (S : Set (V₁ ⊕ Fin 1 ⊕ V₂)) :=
        (Finset.mem_filter.mp hb₂).2
      rw [isMetricGenerator_join_iff] at hS
      rcases hS.2.2 ha₁' hb₂' with ⟨s, hsS, hns⟩ | ⟨t, htS, hnt⟩
      · have hsne : s ≠ a₁ := fun h ↦ ha₁' (h ▸ hsS)
        exact hns (by simp [hsne])
      · rcases t with j | d
        · have hj : j = i₀ := Subsingleton.elim j i₀
          exact hi₀' (hj ▸ htS)
        · have hdne : d ≠ b₂ := fun h ↦ hb₂' (h ▸ htS)
          exact hnt (by simp [G₂, hdne])
    have hsum_le : A₁.card + A₀.card + A₂.card ≤ 2 := by
      by_contra hgt
      have hp1 : A₁.Nonempty := Finset.card_pos.mp (by omega)
      have hp0 : A₀.Nonempty := Finset.card_pos.mp (by omega)
      have hp2 : A₂.Nonempty := Finset.card_pos.mp (by omega)
      exact hnot_all ⟨hp1, hp0, hp2⟩
    let B₀ : Finset (V₁ ⊕ (Fin 1 ⊕ V₂)) :=
      (A₀.map ⟨Sum.inl, Sum.inl_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩
    let B₂ : Finset (V₁ ⊕ (Fin 1 ⊕ V₂)) :=
      (A₂.map ⟨Sum.inr, Sum.inr_injective⟩).map ⟨Sum.inr, Sum.inr_injective⟩
    have hsub : (Finset.univ \ S) ⊆ A₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ (B₀ ∪ B₂) := by
      intro x hx
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      rcases x with a | (i | b)
      · exact Finset.mem_union_left _
          (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_map.mpr
          ⟨.inl i, Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩,
            rfl⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_map.mpr
          ⟨.inr b, Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩, rfl⟩,
            rfl⟩))
    have hdiff : (Finset.univ \ S).card ≤ 2 := by
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_union_le _ _).trans ?_
      have hu := Finset.card_union_le B₀ B₂
      simp only [B₀, B₂, Finset.card_map] at hu ⊢
      omega
    have hsum := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (V₁ ⊕ (Fin 1 ⊕ V₂))) S
    simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hsum
    omega

private lemma metricDim_le_card_sub_three_of_p4 [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hdiam : G.diam = 2) {a b c d : V}
    (eab : G.Adj a b) (ebc : G.Adj b c) (ecd : G.Adj c d)
    (nac : ¬ G.Adj a c) (nad : ¬ G.Adj a d) (nbd : ¬ G.Adj b d) :
    G.metricDim ≤ Fintype.card V - 3 := by
  classical
  have hab : a ≠ b := eab.ne
  have hac : a ≠ c := fun h ↦ nad (h ▸ ecd)
  have had : a ≠ d := fun h ↦ nac (h ▸ ecd.symm)
  have hbc : b ≠ c := ebc.ne
  have hbd : b ≠ d := fun h ↦ nad (h ▸ eab)
  have hcd : c ≠ d := ecd.ne
  have : Nonempty V := ⟨a⟩
  have hediam : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hdist_le : ∀ u v : V, G.dist u v ≤ 2 := fun u v ↦ by
    have := G.dist_le_diam hediam (u := u) (v := v); omega
  have hdist_eq_two : ∀ u v : V, u ≠ v → ¬ G.Adj u v → G.dist u v = 2 := fun u v hne hn ↦ by
    have h1 : 1 ≤ G.dist u v := hconn.pos_dist_of_ne hne
    have hne1 : G.dist u v ≠ 1 := fun h ↦ hn (dist_eq_one_iff_adj.mp h)
    have h2 := hdist_le u v
    omega
  have hed_ad : G.edist a d = 2 := by
    rw [← (hconn a d).coe_dist_eq_edist, hdist_eq_two a d had nad]; rfl
  obtain ⟨x, hx⟩ := (edist_eq_two_iff.mp hed_ad).2.2
  rw [mem_commonNeighbors] at hx
  have hax : G.Adj a x := hx.1
  have hdx : G.Adj d x := hx.2
  have hxa : x ≠ a := hax.ne.symm
  have hxd : x ≠ d := hdx.ne.symm
  have hxb : x ≠ b := fun h ↦ nbd (h ▸ hdx.symm)
  have hxc : x ≠ c := fun h ↦ nac (h ▸ hax)
  have hsep : ∀ {u₁ u₂ v₁ v₂ v₃ : V}, u₁ ≠ u₂ →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      u₁ ∉ ({v₁, v₂, v₃} : Finset V) → u₂ ∉ ({v₁, v₂, v₃} : Finset V) →
      (G.dist u₁ v₁, G.dist u₂ v₁) ≠ (G.dist u₁ v₂, G.dist u₂ v₂) →
      (G.dist u₁ v₁, G.dist u₂ v₁) ≠ (G.dist u₁ v₃, G.dist u₂ v₃) →
      (G.dist u₁ v₂, G.dist u₂ v₂) ≠ (G.dist u₁ v₃, G.dist u₂ v₃) →
      G.metricDim ≤ Fintype.card V - 3 := by
    intro u₁ u₂ v₁ v₂ v₃ hu12 hv12 hv13 hv23 hu1_not hu2_not h12 h13 h23
    let S : Finset V := Finset.univ \ {v₁, v₂, v₃}
    have h3 : ({v₁, v₂, v₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hv12, hv13]), Finset.card_pair hv23]
    have hS_card : S.card = Fintype.card V - 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, h3]
    have hu1S : u₁ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu1_not⟩
    have hu2S : u₂ ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu2_not⟩
    have hgen : G.IsMetricGenerator (S : Set V) := by
      rw [hconn.isMetricGenerator_iff_dist]
      intro y₁ y₂ hy
      by_cases hy1 : y₁ ∈ S
      · exact ⟨y₁, hy1, by rw [dist_self]; exact (hconn.pos_dist_of_ne hy).ne⟩
      · by_cases hy2 : y₂ ∈ S
        · exact ⟨y₂, hy2, by rw [dist_self]; exact (hconn.pos_dist_of_ne hy.symm).ne'⟩
        · have hy1' : y₁ = v₁ ∨ y₁ = v₂ ∨ y₁ = v₃ := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_not] at hy1
            exact hy1
          have hy2' : y₂ = v₁ ∨ y₂ = v₂ ∨ y₂ = v₃ := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_not] at hy2
            exact hy2
          have hpne : (G.dist u₁ y₁, G.dist u₂ y₁) ≠ (G.dist u₁ y₂, G.dist u₂ y₂) := by
            rcases hy1' with rfl | rfl | rfl <;> rcases hy2' with rfl | rfl | rfl
            · exact (hy rfl).elim
            · exact h12
            · exact h13
            · exact h12.symm
            · exact (hy rfl).elim
            · exact h23
            · exact h13.symm
            · exact h23.symm
            · exact (hy rfl).elim
          by_cases h1 : G.dist u₁ y₁ = G.dist u₁ y₂
          · refine ⟨u₂, hu2S, fun h2 ↦ hpne (Prod.ext h1 h2)⟩
          · exact ⟨u₁, hu1S, h1⟩
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hS_card
  have hba1 : G.dist b a = 1 := dist_eq_one_iff_adj.mpr eab.symm
  have hca2 : G.dist c a = 2 := hdist_eq_two c a hac.symm fun h ↦ nac h.symm
  have hbd2 : G.dist b d = 2 := hdist_eq_two b d hbd nbd
  have hcd1 : G.dist c d = 1 := dist_eq_one_iff_adj.mpr ecd
  have hbc1 : G.dist b c = 1 := dist_eq_one_iff_adj.mpr ebc
  have hcb1 : G.dist c b = 1 := dist_eq_one_iff_adj.mpr ebc.symm
  have hxa1 : G.dist x a = 1 := dist_eq_one_iff_adj.mpr hax.symm
  have hxd1 : G.dist x d = 1 := dist_eq_one_iff_adj.mpr hdx.symm
  by_cases hbx : G.Adj b x <;> by_cases hcx : G.Adj c x
  · have hbx1 : G.dist b x = 1 := dist_eq_one_iff_adj.mpr hbx
    have hcx1 : G.dist c x = 1 := dist_eq_one_iff_adj.mpr hcx
    refine hsep hbc had hxa.symm hxd.symm
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hab.symm, hbd, hxb.symm⟩)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hac.symm, hcd, hxc.symm⟩)
      ?_ ?_ ?_ <;> simp [hba1, hca2, hbd2, hcd1, hbx1, hcx1]
  · have hbx1 : G.dist b x = 1 := dist_eq_one_iff_adj.mpr hbx
    have hxc2 : G.dist x c = 2 := hdist_eq_two x c hxc fun h ↦ hcx h.symm
    refine hsep hxb hac had hcd
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxa, hxc, hxd⟩)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab.symm, hbc, hbd⟩)
      ?_ ?_ ?_ <;> simp [hba1, hxa1, hbc1, hxc2, hbd2, hxd1]
  · have hxb2 : G.dist x b = 2 := hdist_eq_two x b hxb fun h ↦ hbx h.symm
    have hcx1 : G.dist c x = 1 := dist_eq_one_iff_adj.mpr hcx
    refine hsep hxc hab had hbd
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hxa, hxb, hxd⟩)
      (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hac.symm, hbc.symm, hcd⟩)
      ?_ ?_ ?_ <;> simp [hca2, hxa1, hcb1, hxb2, hcd1, hxd1]
  · have hbx2 : G.dist b x = 2 := hdist_eq_two b x hxb.symm hbx
    have hcx2 : G.dist c x = 2 := hdist_eq_two c x hxc.symm hcx
    refine hsep hbc had hxa.symm hxd.symm
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hab.symm, hbd, hxb.symm⟩)
      (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hac.symm, hcd, hxc.symm⟩)
      ?_ ?_ ?_ <;> simp [hba1, hca2, hbd2, hcd1, hbx2, hcx2]

private lemma join_metricDim_le_card_sub_three_of_no_universal [Fintype V₁] [Fintype V₂]
    [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h1nu : ∀ a : V₁, ¬ G₁.IsUniversal a) (h2nu : ∀ b : V₂, ¬ G₂.IsUniversal b)
    (hne_bot : G₁ ≠ ⊥) :
    (G₁.join G₂).metricDim ≤ Fintype.card V₁ + Fintype.card V₂ - 3 := by
  classical
  have hex_edge : ∃ p y : V₁, G₁.Adj p y := by
    by_contra hnot; push Not at hnot; exact hne_bot (eq_bot_iff_forall_not_adj.mpr hnot)
  obtain ⟨p, y, hpy⟩ := hex_edge
  have hp_nu := h1nu p
  rw [IsUniversal] at hp_nu; push Not at hp_nu
  obtain ⟨q, hpq, hnpq⟩ := hp_nu
  have hqy : q ≠ y := fun h ↦ hnpq (h ▸ hpy)
  obtain ⟨b₀⟩ := ‹Nonempty V₂›
  have hb_nu := h2nu b₀
  rw [IsUniversal] at hb_nu; push Not at hb_nu
  obtain ⟨t, hbt, hnbt⟩ := hb_nu
  have : Nonempty V₁ := ⟨p⟩
  have hbuild : ∀ {u₁ u₂ s : V₁}, u₁ ≠ u₂ → s ≠ u₁ → s ≠ u₂ →
      (G₁.Adj s u₁ ↔ ¬ G₁.Adj s u₂) →
      (G₁.join G₂).metricDim ≤ Fintype.card V₁ + Fintype.card V₂ - 3 := by
    intro u₁ u₂ s hu12 hsu1 hsu2 hsdiff
    let S : Finset (V₁ ⊕ V₂) := Finset.univ \ {Sum.inl u₁, Sum.inl u₂, Sum.inr b₀}
    have h3 : ({Sum.inl u₁, Sum.inl u₂, Sum.inr b₀} : Finset (V₁ ⊕ V₂)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu12]), Finset.card_pair (by simp)]
    have hS_card : S.card = Fintype.card V₁ + Fintype.card V₂ - 3 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_sum, h3]
    have hsS : Sum.inl s ∈ S := by simp [S, hsu1, hsu2]
    have htS : Sum.inr t ∈ S := by simp [S, hbt.symm]
    have hgen : (G₁.join G₂).IsMetricGenerator (S : Set (V₁ ⊕ V₂)) := by
      rw [isMetricGenerator_join_iff]
      refine ⟨?_, ?_, ?_⟩
      · intro a₁ a₂ ha12 ha1 ha2
        have ha1' : a₁ = u₁ ∨ a₁ = u₂ := by
          simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
            not_not] at ha1
          exact ha1
        have ha2' : a₂ = u₁ ∨ a₂ = u₂ := by
          simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
            not_not] at ha2
          exact ha2
        refine ⟨s, hsS, ?_⟩
        rcases ha1' with rfl | rfl <;> rcases ha2' with rfl | rfl
        · exact (ha12 rfl).elim
        · exact hsdiff
        · tauto
        · exact (ha12 rfl).elim
      · intro v₁ v₂ hv12 hv1 hv2
        have hv1' : v₁ = b₀ := by simpa [S] using hv1
        have hv2' : v₂ = b₀ := by simpa [S] using hv2
        exact absurd (hv1'.trans hv2'.symm) hv12
      · intro a₁ v₁ _ hv1
        have hv1' : v₁ = b₀ := by simpa [S] using hv1
        subst hv1'
        exact Or.inr ⟨t, htS, fun h ↦ hnbt h.symm⟩
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hS_card
  by_cases hyq : G₁.Adj y q
  · exact hbuild hpy.ne hpq.symm hqy ⟨fun h ↦ absurd h.symm hnpq, fun h ↦ absurd hyq.symm h⟩
  · exact hbuild hpq hpy.ne.symm hqy.symm ⟨fun _ ↦ hyq, fun _ ↦ hpy.symm⟩

private lemma join_top_metricDim_le_card_sub_three_of_omitted_pair [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] {H : SimpleGraph V₂} {x y t₁ t₂ t₃ : V₂} (hxy : x ≠ y)
    (ht1x : t₁ ≠ x) (ht1y : t₁ ≠ y) (ht2x : t₂ ≠ x) (ht2y : t₂ ≠ y)
    (ht3x : t₃ ≠ x) (ht3y : t₃ ≠ y)
    (hn1 : ¬ H.Adj t₁ x) (hn2 : ¬ H.Adj t₂ y) (hsep : H.Adj t₃ x ↔ ¬ H.Adj t₃ y) :
    ((⊤ : SimpleGraph V₁).join H).metricDim ≤ Fintype.card V₁ + Fintype.card V₂ - 3 := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V₁›
  have : Nonempty V₂ := ⟨x⟩
  let S : Finset (V₁ ⊕ V₂) := Finset.univ \ {Sum.inl u₀, Sum.inr x, Sum.inr y}
  have h3 : ({Sum.inl u₀, Sum.inr x, Sum.inr y} : Finset (V₁ ⊕ V₂)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp [hxy])]
  have hS_card : S.card = Fintype.card V₁ + Fintype.card V₂ - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_sum, h3]
  have ht1S : Sum.inr t₁ ∈ S := by simp [S, ht1x, ht1y]
  have ht2S : Sum.inr t₂ ∈ S := by simp [S, ht2x, ht2y]
  have ht3S : Sum.inr t₃ ∈ S := by simp [S, ht3x, ht3y]
  have hgen : ((⊤ : SimpleGraph V₁).join H).IsMetricGenerator (S : Set (V₁ ⊕ V₂)) := by
    rw [isMetricGenerator_join_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a₁ a₂ ha12 ha1 ha2
      have ha1' : a₁ = u₀ := by simpa [S] using ha1
      have ha2' : a₂ = u₀ := by simpa [S] using ha2
      exact absurd (ha1'.trans ha2'.symm) ha12
    · intro v₁ v₂ hv12 hv1 hv2
      have hv1' : v₁ = x ∨ v₁ = y := by
        simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or,
          not_not] at hv1
        exact hv1
      have hv2' : v₂ = x ∨ v₂ = y := by
        simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or,
          not_not] at hv2
        exact hv2
      refine ⟨t₃, ht3S, ?_⟩
      rcases hv1' with rfl | rfl <;> rcases hv2' with rfl | rfl
      · exact (hv12 rfl).elim
      · exact hsep
      · tauto
      · exact (hv12 rfl).elim
    · intro a₁ v₁ _ hv1
      have hv1' : v₁ = x ∨ v₁ = y := by
        simp only [S, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, Sum.inr.injEq, false_or,
          not_not] at hv1
        exact hv1
      rcases hv1' with rfl | rfl
      · exact Or.inr ⟨t₁, ht1S, hn1⟩
      · exact Or.inr ⟨t₂, ht2S, hn2⟩
  exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hS_card

/-- **Chartrand--Eroh--Johnson--Oellermann Theorem (2000)**: a connected finite simple graph on
`n ≥ 4` vertices has metric dimension `n - 2` if and only if it is isomorphic to
$K_{n_1, n_2}$ ($n_1, n_2 \ge 1$), $K_{n_1} + \overline{K}_{n_2}$ ($n_1 \ge 1, n_2 \ge 2$), or
$K_{n_1} + (K_1 \cup K_{n_2})$ ($n_1, n_2 \ge 1$). -/
theorem Connected.metricDim_eq_card_sub_two_iff [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 4 ≤ Fintype.card V) :
    G.metricDim = Fintype.card V - 2 ↔
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ + n₂ = Fintype.card V ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin n₁) (Fin n₂))) ∨
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 2 ≤ n₂ ∧ n₁ + n₂ = Fintype.card V ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin n₁)).join (⊥ : SimpleGraph (Fin n₂)))) ∨
      (∃ n₁ n₂ : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ n₁ + n₂ + 1 = Fintype.card V ∧
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin n₁)).join
          ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin n₂))))) := by
  classical
  constructor
  · intro hdim
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdiam_le : G.diam ≤ 2 := by
      have hle := hconn.metricDim_le_card_sub_diam
      omega
    have hne_top : G ≠ ⊤ := fun htop ↦ by
      rw [htop, metricDim_top] at hdim
      omega
    have hdiam0 : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hconn
    have hdiam1 : G.diam ≠ 1 := fun h1 ↦ hne_top (diam_eq_one.mp h1)
    have hdiam2 : G.diam = 2 := by omega
    have hcog : G.IsCograph := by
      rw [isCograph_iff_forall_four]
      intro a b c d ⟨eab, ebc, ecd, nac, nad, nbd⟩
      have hle := metricDim_le_card_sub_three_of_p4 hconn hdiam2 eab ebc ecd nac nad nbd
      omega
    have hc_not : ¬ (Gᶜ).Connected :=
      hcog.not_connected_or_not_connected_compl.resolve_left (not_not.mpr hconn)
    by_cases huniv : ∃ u : V, G.IsUniversal u
    · let U : Set V := {u : V | G.IsUniversal u}
      let Uc : Set V := Uᶜ
      let H : SimpleGraph Uc := G.induce Uc
      have hU_non : U.Nonempty := huniv
      have hfull : ∀ ⦃a b : V⦄, a ∈ U → b ∉ U → G.Adj a b :=
        fun _ _ ha hb ↦ ha fun h ↦ hb (h ▸ ha)
      have hiso0 : G ≃g (G.induce U).join H := (G.induceComplJoinIso U hfull).symm
      have hind_top : G.induce U = ⊤ := by
        ext ⟨a, ha⟩ ⟨b, hb⟩
        simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq]
        exact ⟨fun hadj ↦ hadj.ne, fun hne ↦ ha hne⟩
      have hR_nu : ∀ r : Uc, ¬ H.IsUniversal r := fun ⟨r, hr⟩ hru ↦ by
        apply hr
        intro w hne
        by_cases hw : w ∈ U
        · exact (hw hne.symm).symm
        · exact hru (show (⟨r, hr⟩ : Uc) ≠ ⟨w, hw⟩ from fun h ↦ hne (congrArg Subtype.val h))
      have hR_non : Uc.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty] at hem
        apply hne_top
        rw [eq_top_iff_forall_isUniversal]
        intro v
        have hv : v ∉ Uc := fun h ↦ by simp [hem] at h
        simpa [Uc, U] using hv
      obtain ⟨r₀, hr₀⟩ := hR_non
      have hR2 : 2 ≤ Fintype.card Uc := by
        have hnu := hR_nu ⟨r₀, hr₀⟩
        rw [IsUniversal] at hnu; push Not at hnu
        obtain ⟨r₁, hr1_ne, _⟩ := hnu
        exact Fintype.one_lt_card_iff.mpr ⟨⟨r₀, hr₀⟩, r₁, hr1_ne⟩
      have hU1 : 1 ≤ Fintype.card U := Fintype.card_pos_iff.mpr hU_non.to_subtype
      have hsum_UR : Fintype.card U + Fintype.card Uc = Fintype.card V := by
        simpa [Fintype.card_sum] using Fintype.card_congr hiso0.toEquiv |>.symm
      have hjoin_dim : ((⊤ : SimpleGraph U).join H).metricDim = Fintype.card V - 2 := by
        rw [← hind_top, ← hiso0.metricDim_eq, hdim]
      by_cases hH_bot : H = ⊥
      · refine Or.inr (Or.inl ⟨Fintype.card U, Fintype.card Uc, hU1, hR2, hsum_UR, ⟨?_⟩⟩)
        refine hiso0.trans ?_
        rw [hind_top, hH_bot]
        exact Iso.joinCongr (topIsoEquiv (Fintype.equivFin U)) (botIsoEquiv (Fintype.equivFin Uc))
      · by_cases hP3 : ∃ x y z : Uc, x ≠ z ∧ H.Adj x y ∧ H.Adj y z ∧ ¬ H.Adj x z
        · exfalso
          obtain ⟨x, y, z, hxz, hxy, hyz, hnxz⟩ := hP3
          have hy_nu := hR_nu y
          rw [IsUniversal] at hy_nu; push Not at hy_nu
          obtain ⟨w, hwy, hnwy⟩ := hy_nu
          have hwx : w ≠ x := fun h ↦ hnwy (h ▸ hxy.symm)
          have hwz : w ≠ z := fun h ↦ hnwy (h ▸ hyz)
          have : Nonempty U := hU_non.to_subtype
          have hle : ((⊤ : SimpleGraph U).join H).metricDim ≤
              Fintype.card U + Fintype.card Uc - 3 := by
            by_cases hwx_adj : H.Adj w x
            · by_cases hwz_adj : H.Adj w z
              · exact join_top_metricDim_le_card_sub_three_of_omitted_pair hxy.ne hxz.symm
                  hyz.ne.symm hwx hwy.symm hwx hwy.symm (fun h ↦ hnxz h.symm)
                  (fun h ↦ hnwy h.symm) ⟨fun _ h ↦ hnwy h.symm, fun _ ↦ hwx_adj⟩
              · exact join_top_metricDim_le_card_sub_three_of_omitted_pair hyz.ne.symm hwz hwy.symm
                  hwz hwy.symm hxz hxy.ne hwz_adj (fun h ↦ hnwy h.symm)
                  ⟨fun h ↦ False.elim (hnxz h), fun h ↦ False.elim (h hxy)⟩
            · exact join_top_metricDim_le_card_sub_three_of_omitted_pair hxy.ne hwx hwy.symm
                hwx hwy.symm hxz.symm hyz.ne.symm hwx_adj (fun h ↦ hnwy h.symm)
                ⟨fun h ↦ False.elim (hnxz h.symm), fun h ↦ False.elim (h hyz.symm)⟩
          omega
        · push Not at hP3
          have hex_edge : ∃ a₁ a₂ : Uc, H.Adj a₁ a₂ := by
            by_contra hn; push Not at hn; exact hH_bot (eq_bot_iff_forall_not_adj.mpr hn)
          obtain ⟨a₁, a₂, ha12⟩ := hex_edge
          let C₁ : Set Uc := {r : Uc | r = a₁ ∨ H.Adj a₁ r}
          let Cc : Set Uc := C₁ᶜ
          have ha1C : a₁ ∈ C₁ := Or.inl rfl
          have ha2C : a₂ ∈ C₁ := Or.inr ha12
          have ha1_nu := hR_nu a₁
          rw [IsUniversal] at ha1_nu; push Not at ha1_nu
          obtain ⟨b₀, hab0, hnab0⟩ := ha1_nu
          have hb0C : b₀ ∉ C₁ := by
            rintro (rfl | h)
            · exact hab0 rfl
            · exact hnab0 h
          have hC_card : 2 ≤ Fintype.card C₁ :=
            Fintype.one_lt_card_iff.mpr ⟨⟨a₁, ha1C⟩, ⟨a₂, ha2C⟩, by simp [ha12.ne]⟩
          have hCc_card : 1 ≤ Fintype.card Cc := Fintype.card_pos_iff.mpr ⟨⟨b₀, hb0C⟩⟩
          by_cases hCc2 : 2 ≤ Fintype.card Cc
          · exfalso
            obtain ⟨⟨b, hb⟩, ⟨c, hc⟩, hbc_ne⟩ := Fintype.one_lt_card_iff.mp hCc2
            have hbc : b ≠ c := fun h ↦ hbc_ne (Subtype.ext h)
            have hba1 : b ≠ a₁ := fun h ↦ hb (h ▸ ha1C)
            have hca1 : c ≠ a₁ := fun h ↦ hc (h ▸ ha1C)
            have hnba1 : ¬ H.Adj a₁ b := fun h ↦ hb (Or.inr h)
            have hnca1 : ¬ H.Adj a₁ c := fun h ↦ hc (Or.inr h)
            have hba2 : b ≠ a₂ := fun h ↦ hb (h ▸ ha2C)
            have hnba2 : ¬ H.Adj a₂ b := fun h ↦ hnba1 (hP3 a₁ a₂ b hba1.symm ha12 h)
            have : Nonempty U := hU_non.to_subtype
            have hle := join_top_metricDim_le_card_sub_three_of_omitted_pair (V₁ := U) hba1.symm
              hca1 hbc.symm ha12.ne.symm hba2.symm ha12.ne.symm hba2.symm (fun h ↦ hnca1 h.symm)
              hnba2 ⟨fun _ ↦ hnba2, fun _ ↦ ha12.symm⟩
            omega
          · have hCc1 : Fintype.card Cc = 1 := by omega
            have hsub_cc : Subsingleton Cc := Fintype.card_le_one_iff_subsingleton.mp hCc1.le
            have huniv_c : ∀ r : Uc, r ∉ C₁ → r = b₀ := fun r hr ↦
              congrArg Subtype.val (@Subsingleton.elim Cc hsub_cc ⟨r, hr⟩ ⟨b₀, hb0C⟩)
            have hclique : ∀ ⦃x y : Uc⦄, x ∈ C₁ → y ∈ C₁ → x ≠ y → H.Adj x y := by
              intro x y hx hy hne
              rcases hx with rfl | hx
              · rcases hy with rfl | hy
                · exact (hne rfl).elim
                · exact hy
              · rcases hy with rfl | hy
                · exact hx.symm
                · exact hP3 x a₁ y hne hx.symm hy
            have hno_cross : ∀ ⦃x : Uc⦄, x ∈ C₁ → ¬ H.Adj x b₀ := by
              intro x hx hadj
              rcases hx with rfl | hx
              · exact hnab0 hadj
              · exact hnab0 (hP3 a₁ x b₀ hab0 hx hadj)
            let eC : C₁ ≃ Fin (Fintype.card C₁) := Fintype.equivFin C₁
            let hisoH : H ≃g
                (⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin (Fintype.card C₁))) :=
              { toFun := fun r ↦ if h : r ∈ C₁ then Sum.inr (eC ⟨r, h⟩) else Sum.inl 0
                invFun := Sum.elim (fun _ ↦ b₀) (fun i ↦ (eC.symm i).1)
                left_inv := fun r ↦ by
                  by_cases h : r ∈ C₁
                  · simp [h]
                  · simp [h, (huniv_c r h).symm]
                right_inv := by
                  rintro (i | j)
                  · simp [hb0C, Subsingleton.elim (0 : Fin 1) i]
                  · simp [(eC.symm j).2]
                map_rel_iff' := fun {r₁ r₂} ↦ by
                  by_cases h1 : r₁ ∈ C₁ <;> by_cases h2 : r₂ ∈ C₁
                  · simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, sum_adj_inr, top_adj, ne_eq]
                    constructor
                    · intro hne
                      exact hclique h1 h2 fun h ↦ hne (congrArg eC (Subtype.ext h))
                    · intro hadj h
                      exact hadj.ne (congrArg Subtype.val (eC.injective h))
                  · simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, sum_adj, false_iff]
                    rw [huniv_c r₂ h2]
                    exact hno_cross h1
                  · simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, sum_adj, false_iff]
                    rw [huniv_c r₁ h1]
                    exact fun h ↦ hno_cross h2 h.symm
                  · simp only [Equiv.coe_fn_mk, h1, h2, ↓reduceDIte, sum_adj_inl, top_adj, ne_eq,
                      not_true_eq_false, false_iff]
                    rw [huniv_c r₁ h1, huniv_c r₂ h2]
                    exact H.loopless.irrefl b₀ }
            have hsum_total : Fintype.card U + Fintype.card C₁ + 1 = Fintype.card V := by
              have hcH : Fintype.card Uc = 1 + Fintype.card C₁ := by
                simpa [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr hisoH.toEquiv
              omega
            refine Or.inr (Or.inr ⟨Fintype.card U, Fintype.card C₁, hU1, by omega, hsum_total,
              ⟨?_⟩⟩)
            refine hiso0.trans ?_
            rw [hind_top]
            exact Iso.joinCongr (topIsoEquiv (Fintype.equivFin U)) hisoH
    · push Not at huniv
      obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
      let A : Set V := {w : V | (Gᶜ).Reachable v₀ w}
      let Ac : Set V := Aᶜ
      have hA_non : A.Nonempty := ⟨v₀, Reachable.refl _⟩
      have hAc_non : Ac.Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty] at hem
        apply hc_not
        refine ⟨fun u w ↦ ?_⟩
        have hu : u ∈ A := by_contra fun h ↦ by
          have : u ∈ Ac := h
          simp [hem] at this
        have hw : w ∈ A := by_contra fun h ↦ by
          have : w ∈ Ac := h
          simp [hem] at this
        exact hu.symm.trans hw
      have hfull : ∀ a ∈ A, ∀ b ∉ A, G.Adj a b := fun a ha b hb ↦ by
        have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
        by_contra hn
        exact hb (ha.trans (Adj.reachable ⟨hab, hn⟩))
      have hiso0 : G ≃g (G.induce A).join (G.induce Ac) :=
        (G.induceComplJoinIso A fun a b ha hb ↦ hfull a ha b hb).symm
      have hA_nu : ∀ a : A, ¬ (G.induce A).IsUniversal a := fun ⟨a, ha⟩ h ↦ by
        apply huniv a
        intro w hw
        by_cases hwa : w ∈ A
        · exact h (show (⟨a, ha⟩ : A) ≠ ⟨w, hwa⟩ from fun h' ↦ hw (congrArg Subtype.val h'))
        · exact hfull a ha w hwa
      have hAc_nu : ∀ b : Ac, ¬ (G.induce Ac).IsUniversal b := fun ⟨b, hb⟩ h ↦ by
        apply huniv b
        intro w hw
        by_cases hwa : w ∈ A
        · exact (hfull w hwa b hb).symm
        · exact h (show (⟨b, hb⟩ : Ac) ≠ ⟨w, hwa⟩ from fun h' ↦ hw (congrArg Subtype.val h'))
      have hjoin_dim : ((G.induce A).join (G.induce Ac)).metricDim = Fintype.card V - 2 :=
        hiso0.metricDim_eq.symm.trans hdim
      have hsum_A : Fintype.card A + Fintype.card Ac = Fintype.card V := by
        simpa [Fintype.card_sum] using Fintype.card_congr hiso0.toEquiv |>.symm
      have : Nonempty A := hA_non.to_subtype
      have : Nonempty Ac := hAc_non.to_subtype
      have hA_bot : G.induce A = ⊥ := by
        by_contra hne
        have hle := join_metricDim_le_card_sub_three_of_no_universal hA_nu hAc_nu hne
        omega
      have hAc_bot : G.induce Ac = ⊥ := by
        by_contra hne
        have hle := join_metricDim_le_card_sub_three_of_no_universal hAc_nu hA_nu hne
        rw [Iso.joinComm.metricDim_eq] at hjoin_dim
        omega
      have hA1 : 1 ≤ Fintype.card A := Fintype.card_pos
      have hAc1 : 1 ≤ Fintype.card Ac := Fintype.card_pos
      refine Or.inl ⟨Fintype.card A, Fintype.card Ac, hA1, hAc1, hsum_A, ⟨?_⟩⟩
      refine hiso0.trans ?_
      rw [hA_bot, hAc_bot]
      refine (Iso.joinCongr (botIsoEquiv (Fintype.equivFin A))
        (botIsoEquiv (Fintype.equivFin Ac))).trans ?_
      exact completeBipartiteGraphIsoJoinBot.symm
  · rintro (⟨n₁, n₂, h1, h2, hsum, ⟨e⟩⟩ | ⟨n₁, n₂, h1, h2, hsum, ⟨e⟩⟩ |
        ⟨n₁, n₂, h1, h2, hsum, ⟨e⟩⟩)
    · have : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp (by omega)
      have : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp (by omega)
      rw [e.metricDim_eq, metricDim_completeBipartiteGraph (by simp; omega)]
      simp; omega
    · have : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp (by omega)
      rw [e.metricDim_eq, metricDim_join_top_bot (by simp; omega)]
      simp; omega
    · have : Nonempty (Fin n₁) := Fin.pos_iff_nonempty.mp (by omega)
      have : Nonempty (Fin n₂) := Fin.pos_iff_nonempty.mp (by omega)
      rw [e.metricDim_eq, metricDim_join_top_sum_top]
      simp; omega

end SubTwoClassification

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Concrete witness for metric dimension `1`: `pathGraph 4` has `metricDim = 1`. -/
theorem metricDim_pathGraph_four_witness : (pathGraph 4).metricDim = 1 :=
  metricDim_pathGraph (by omega)

/-- Concrete witness for the complete bipartite family: `K_{2, 2}` has `metricDim = 2`. -/
theorem metricDim_completeBipartiteGraph_fin_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).metricDim = 2 := by
  simpa using metricDim_completeBipartiteGraph (V₁ := Fin 2) (V₂ := Fin 2) (by simp)

/-- Concrete witness for `K_{n_1} + \overline{K}_{n_2}`: `K_2 + \overline{K}_2` has
`metricDim = 2`. -/
theorem metricDim_join_top_bot_fin_two_two :
    ((⊤ : SimpleGraph (Fin 2)).join (⊥ : SimpleGraph (Fin 2))).metricDim = 2 := by
  simpa using metricDim_join_top_bot (V₁ := Fin 2) (V₂ := Fin 2) (by simp)

/-- Concrete witness for `K_{n_1} + (K_1 \cup K_{n_2})`: `K_1 + (K_1 \cup K_2)` has
`metricDim = 2`. -/
theorem metricDim_join_top_sum_top_fin_one_two :
    ((⊤ : SimpleGraph (Fin 1)).join
      ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2)))).metricDim = 2 := by
  simpa using metricDim_join_top_sum_top (V₁ := Fin 1) (V₂ := Fin 2)

/-- Threshold sharpness on `3` vertices: `completeGraph (Fin 3)` has `metricDim = 2 = 3 - 1`. -/
theorem metricDim_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).metricDim = 2 := by
  simpa using metricDim_top (V := Fin 3)

end Witnesses

end SimpleGraph
