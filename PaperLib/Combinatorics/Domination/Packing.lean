module

public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Tactic.FinCases

/-!
# Closed-Neighborhood `2`-Packings, Subset Refinements, and Weak Duality

Reusable Layer-3 combinatorics for closed-neighborhood `2`-packings (`2`-independent sets), the
packing number $\rho(G)$, subset-relativized $X$-domination $\gamma(G, X)$ and $X$-packing
$\rho(G, X)$, weak Erdős–Pósa duality $\rho(G, X) \le \gamma(G, X)$, additivity across binary
disjoint sums, indexed disjoint unions, and connected components, domination by maximal independent
sets, and benchmark computations on $K_n$, $\overline{K_n}$, and $C_4$.

## Main declarations

- **Closed-neighborhood `2`-packings**: `SimpleGraph.IsTwoPacking`,
  `SimpleGraph.isTwoPacking_def`, `SimpleGraph.isTwoPacking_iff`,
  `SimpleGraph.isTwoPacking_empty`, `SimpleGraph.isTwoPacking_singleton`,
  `SimpleGraph.IsTwoPacking.subset`, `SimpleGraph.IsTwoPacking.anti`,
  `SimpleGraph.Iso.isTwoPacking_image_iff`,
  `SimpleGraph.disjoint_closedNeighborSet_iff_three_le_edist`,
  `SimpleGraph.isTwoPacking_iff_three_le_edist`, `SimpleGraph.IsTwoPacking.isIndepSet`.
- **Packing number**: `SimpleGraph.packingNumber`, `SimpleGraph.packingNumber_def`,
  `SimpleGraph.exists_isTwoPacking_card_eq_packingNumber`,
  `SimpleGraph.le_packingNumber_of_isTwoPacking`, `SimpleGraph.packingNumber_le_card`,
  `SimpleGraph.one_le_packingNumber_of_nonempty`, `SimpleGraph.packingNumber_of_isEmpty`,
  `SimpleGraph.packingNumber_eq_zero_iff`, `SimpleGraph.Iso.packingNumber_eq`,
  `SimpleGraph.packingNumber_anti`.
- **Subset $X$-domination and $X$-packing**: `SimpleGraph.IsSubsetDominatingSet`,
  `SimpleGraph.isSubsetDominatingSet_def`, `SimpleGraph.isSubsetDominatingSet_iff`,
  `SimpleGraph.isSubsetDominatingSet_univ_iff`, `SimpleGraph.isSubsetDominatingSet_empty`,
  `SimpleGraph.isSubsetDominatingSet_self`, `SimpleGraph.IsSubsetDominatingSet.mono_right`,
  `SimpleGraph.IsSubsetDominatingSet.anti_left`, `SimpleGraph.IsSubsetDominatingSet.of_le`,
  `SimpleGraph.Iso.isSubsetDominatingSet_image_iff`, `SimpleGraph.IsSubsetTwoPacking`,
  `SimpleGraph.isSubsetTwoPacking_def`, `SimpleGraph.isSubsetTwoPacking_iff`,
  `SimpleGraph.isSubsetTwoPacking_univ_iff`, `SimpleGraph.isSubsetTwoPacking_empty`,
  `SimpleGraph.isSubsetTwoPacking_iff_three_le_edist`, `SimpleGraph.IsSubsetTwoPacking.mono_left`,
  `SimpleGraph.IsSubsetTwoPacking.subset`, `SimpleGraph.IsSubsetTwoPacking.anti`,
  `SimpleGraph.Iso.isSubsetTwoPacking_image_iff`, `SimpleGraph.subsetDominationNumber`,
  `SimpleGraph.subsetDominationNumber_def`,
  `SimpleGraph.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber`,
  `SimpleGraph.subsetDominationNumber_le_of_isSubsetDominatingSet`,
  `SimpleGraph.subsetDominationNumber_univ`, `SimpleGraph.subsetDominationNumber_empty`,
  `SimpleGraph.subsetDominationNumber_anti_graph`, `SimpleGraph.subsetDominationNumber_mono_set`,
  `SimpleGraph.Iso.subsetDominationNumber_eq`, `SimpleGraph.subsetPackingNumber`,
  `SimpleGraph.subsetPackingNumber_def`,
  `SimpleGraph.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber`,
  `SimpleGraph.le_subsetPackingNumber_of_isSubsetTwoPacking`,
  `SimpleGraph.subsetPackingNumber_univ`, `SimpleGraph.subsetPackingNumber_empty`,
  `SimpleGraph.subsetPackingNumber_anti_graph`, `SimpleGraph.subsetPackingNumber_mono_set`,
  `SimpleGraph.Iso.subsetPackingNumber_eq`.
- **Weak duality, additivity, and independent dominating sets**:
  `SimpleGraph.card_le_card_of_isSubsetTwoPacking_of_isSubsetDominatingSet`,
  `SimpleGraph.subsetPackingNumber_le_subsetDominationNumber`,
  `SimpleGraph.packingNumber_le_dominationNumber`,
  `SimpleGraph.isTwoPacking_sum_iff`, `SimpleGraph.packingNumber_sum`,
  `SimpleGraph.isSubsetDominatingSet_sum_iff`, `SimpleGraph.subsetDominationNumber_sum`,
  `SimpleGraph.isSubsetTwoPacking_sum_iff`, `SimpleGraph.subsetPackingNumber_sum`,
  `SimpleGraph.isTwoPacking_sigmaGraph_iff`, `SimpleGraph.packingNumber_sigmaGraph`,
  `SimpleGraph.isSubsetDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.subsetDominationNumber_sigmaGraph`,
  `SimpleGraph.isSubsetTwoPacking_sigmaGraph_iff`, `SimpleGraph.subsetPackingNumber_sigmaGraph`,
  `SimpleGraph.subsetDominationNumber_eq_sum_connectedComponents`,
  `SimpleGraph.subsetPackingNumber_eq_sum_connectedComponents`,
  `SimpleGraph.packingNumber_eq_sum_connectedComponents`,
  `SimpleGraph.exists_isIndepSet_and_isDominatingSet`.
- **Benchmark witnesses**: `SimpleGraph.dominationNumber_top`, `SimpleGraph.packingNumber_top`,
  `SimpleGraph.dominationNumber_top_fin`, `SimpleGraph.packingNumber_top_fin`,
  `SimpleGraph.dominationNumber_bot`, `SimpleGraph.packingNumber_bot`,
  `SimpleGraph.dominationNumber_bot_fin`, `SimpleGraph.packingNumber_bot_fin`,
  `SimpleGraph.dominationNumber_cycleGraph_four`, `SimpleGraph.packingNumber_cycleGraph_four`,
  `SimpleGraph.packingNumber_lt_dominationNumber_cycleGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Closed-Neighborhood `2`-Packings -/

section TwoPacking

variable {V W : Type*}

/-- A vertex set `P` is a **closed-neighborhood `2`-packing** (or **`2`-independent set**) in `G`
if any two distinct vertices in `P` have disjoint closed neighborhoods in `G`. -/
def IsTwoPacking {V : Type*} (G : SimpleGraph V) (P : Set V) : Prop :=
  P.Pairwise fun u v ↦ Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v)

/-- Definitional expansion of `SimpleGraph.IsTwoPacking`. -/
lemma isTwoPacking_def (G : SimpleGraph V) (P : Set V) :
    G.IsTwoPacking P =
      P.Pairwise fun u v ↦ Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) := rfl

/-- Pairwise closed-neighborhood disjointness characterization of `SimpleGraph.IsTwoPacking`. -/
@[simp, grind =]
lemma isTwoPacking_iff (G : SimpleGraph V) (P : Set V) :
    G.IsTwoPacking P ↔
      P.Pairwise fun u v ↦ Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) := Iff.rfl

@[simp 1100]
lemma isTwoPacking_empty (G : SimpleGraph V) : G.IsTwoPacking ∅ := by simp

@[simp 1100]
lemma isTwoPacking_singleton (G : SimpleGraph V) (v : V) : G.IsTwoPacking {v} := by simp

/-- Every subset of a `2`-packing in `G` is again a `2`-packing in `G`. -/
lemma IsTwoPacking.subset {G : SimpleGraph V} {P Q : Set V} (hQP : Q ⊆ P)
    (hP : G.IsTwoPacking P) : G.IsTwoPacking Q := hP.mono hQP

/-- `2`-packings are antitone under spanning subgraph inclusions. -/
lemma IsTwoPacking.anti {G H : SimpleGraph V} {P : Set V} (hGH : G ≤ H)
    (hP : H.IsTwoPacking P) : G.IsTwoPacking P := by
  rw [isTwoPacking_iff] at hP ⊢
  exact hP.imp fun {u v} hdisj ↦
    hdisj.mono (closedNeighborSet_mono hGH u) (closedNeighborSet_mono hGH v)

/-- Graph isomorphisms preserve and reflect `2`-packings. -/
lemma Iso.isTwoPacking_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (P : Set V) : H.IsTwoPacking (e '' P) ↔ G.IsTwoPacking P := by
  simp only [isTwoPacking_iff]
  constructor
  · intro h u hu v hv hne
    have hd := h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ fun heq ↦ hne (e.injective heq)
    dsimp only at hd
    rwa [← e.image_closedNeighborSet u, ← e.image_closedNeighborSet v,
      Set.disjoint_image_iff e.injective] at hd
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rw [← e.image_closedNeighborSet u, ← e.image_closedNeighborSet v,
      Set.disjoint_image_iff e.injective]
    exact h hu hv fun heq ↦ hne (congrArg e heq)

/-- Two distinct vertices have disjoint closed neighborhoods in `G` iff their extended distance in
`G` is at least `3` (including `⊤` when they lie in different connected components). -/
theorem disjoint_closedNeighborSet_iff_three_le_edist {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    Disjoint (G.closedNeighborSet u) (G.closedNeighborSet v) ↔ 3 ≤ G.edist u v := by
  have h3 : (3 : ℕ∞) ≤ G.edist u v ↔ (2 : ℕ∞) < G.edist u v := by
    have h23 : (2 : ℕ∞) + 1 = 3 := by norm_num
    rw [← h23, ENat.add_one_le_iff (by simp)]
  rw [h3, two_lt_edist_iff, Set.disjoint_left]
  constructor
  · intro hdisj
    refine ⟨hne, fun hadj ↦ hdisj (G.self_mem_closedNeighborSet u) ?_, ?_⟩
    · exact (G.mem_closedNeighborSet v u).mpr (Or.inr hadj.symm)
    · ext w
      simp only [mem_commonNeighbors, Set.mem_empty_iff_false, iff_false, not_and]
      intro huw hvw
      exact hdisj ((G.mem_closedNeighborSet u w).mpr (Or.inr huw))
        ((G.mem_closedNeighborSet v w).mpr (Or.inr hvw))
  · rintro ⟨_, hnadj, hcommon⟩ w hwu hwv
    rcases (G.mem_closedNeighborSet u w).mp hwu with hwu_eq | huw
    · subst hwu_eq
      rcases (G.mem_closedNeighborSet v w).mp hwv with hwv_eq | hvw
      · exact hne hwv_eq
      · exact hnadj hvw.symm
    · rcases (G.mem_closedNeighborSet v w).mp hwv with hwv_eq | hvw
      · subst hwv_eq
        exact hnadj huw
      · have hmem : w ∈ G.commonNeighbors u v := G.mem_commonNeighbors.mpr ⟨huw, hvw⟩
        rw [hcommon] at hmem
        exact hmem

/-- A vertex set `P` is a `2`-packing in `G` iff distinct vertices of `P` lie at extended distance
at least `3`. -/
theorem isTwoPacking_iff_three_le_edist (G : SimpleGraph V) (P : Set V) :
    G.IsTwoPacking P ↔ P.Pairwise fun u v ↦ 3 ≤ G.edist u v := by
  rw [isTwoPacking_iff]
  exact ⟨fun h u hu v hv hne ↦ (disjoint_closedNeighborSet_iff_three_le_edist hne).mp (h hu hv hne),
    fun h u hu v hv hne ↦ (disjoint_closedNeighborSet_iff_three_le_edist hne).mpr (h hu hv hne)⟩

/-- Every `2`-packing in `G` is an independent set in `G`. -/
theorem IsTwoPacking.isIndepSet {G : SimpleGraph V} {P : Set V} (hP : G.IsTwoPacking P) :
    G.IsIndepSet P := by
  rw [isIndepSet_iff]
  intro u hu v hv hne hadj
  have hdisj := (isTwoPacking_iff G P).mp hP hu hv hne
  exact Set.disjoint_left.mp hdisj ((G.mem_closedNeighborSet u v).mpr (Or.inr hadj))
    (G.self_mem_closedNeighborSet v)

end TwoPacking

/-! ### 2. Packing Number -/

section PackingNumber

variable {V W : Type*}

/-- The **packing number** $\rho(G)$ of a finite graph `G`: the maximum cardinality of a
closed-neighborhood `2`-packing in `G`. -/
noncomputable def packingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧ ∃ P : Finset V, G.IsTwoPacking (P : Set V) ∧ P.card = k}

/-- Unbounded-form characterization of `SimpleGraph.packingNumber`. -/
lemma packingNumber_def [Fintype V] (G : SimpleGraph V) :
    G.packingNumber = sSup {k | ∃ P : Finset V, G.IsTwoPacking (P : Set V) ∧ P.card = k} := by
  rw [packingNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨P, hP, hc⟩ ↦ ⟨hc ▸ P.card_le_univ, P, hP, hc⟩⟩

/-- Every finite graph admits a `2`-packing finset achieving its packing number. -/
theorem exists_isTwoPacking_card_eq_packingNumber [Fintype V] (G : SimpleGraph V) :
    ∃ P : Finset V, G.IsTwoPacking (P : Set V) ∧ P.card = G.packingNumber := by
  rw [packingNumber_def]
  exact Nat.sSup_mem
    (s := {k | ∃ P : Finset V, G.IsTwoPacking (P : Set V) ∧ P.card = k})
    ⟨0, ∅, by simp, Finset.card_empty⟩
    ⟨Fintype.card V, fun _ ⟨P, _, hc⟩ ↦ hc ▸ P.card_le_univ⟩

/-- The cardinality of any `2`-packing finset is at most the packing number. -/
lemma le_packingNumber_of_isTwoPacking [Fintype V] {G : SimpleGraph V} {P : Finset V}
    (hP : G.IsTwoPacking (P : Set V)) : P.card ≤ G.packingNumber := by
  rw [packingNumber_def]
  exact le_csSup ⟨Fintype.card V, fun _ ⟨Q, _, hc⟩ ↦ hc ▸ Q.card_le_univ⟩ ⟨P, hP, rfl⟩

/-- The packing number of a finite graph is at most its vertex cardinality. -/
lemma packingNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.packingNumber ≤ Fintype.card V := by
  obtain ⟨P, _, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  exact hcard ▸ P.card_le_univ

/-- Every nonempty finite graph has packing number at least `1`. -/
lemma one_le_packingNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.packingNumber := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using G.le_packingNumber_of_isTwoPacking (P := {v}) (by simp)

@[simp]
lemma packingNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.packingNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.packingNumber_le_card.trans_eq Fintype.card_eq_zero)

@[grind =]
lemma packingNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.packingNumber = 0 ↔ IsEmpty V :=
  ⟨fun h ↦ not_nonempty_iff.mp fun _ ↦ by
    have := G.one_le_packingNumber_of_nonempty; omega, fun _ ↦ G.packingNumber_of_isEmpty⟩

/-- Graph isomorphisms preserve the packing number. -/
theorem Iso.packingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.packingNumber = H.packingNumber := by
  rw [packingNumber_def, packingNumber_def]; congr 1; ext k
  refine ⟨fun ⟨P, hP, hc⟩ ↦ ⟨P.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨Q, hQ, hc⟩ ↦ ⟨Q.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isTwoPacking_image_iff (P : Set V)).mpr hP
  · simpa [Finset.coe_map] using (e.symm.isTwoPacking_image_iff (Q : Set W)).mpr hQ

/-- Packing number is antitone under spanning subgraph inclusions. -/
theorem packingNumber_anti [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    H.packingNumber ≤ G.packingNumber := by
  obtain ⟨P, hP, hcard⟩ := H.exists_isTwoPacking_card_eq_packingNumber
  exact hcard ▸ G.le_packingNumber_of_isTwoPacking (hP.anti h)

end PackingNumber

/-! ### 3. Subset-Relativized $X$-Domination and $X$-Packing -/

section SubsetRelativized

variable {V W : Type*}

/-- A vertex set `D` is an **`X`-dominating set** in `G` if `X` is contained in the closed
neighborhood `G.setClosedNeighborSet D`. -/
def IsSubsetDominatingSet {V : Type*} (G : SimpleGraph V) (X D : Set V) : Prop :=
  X ⊆ G.setClosedNeighborSet D

/-- Definitional expansion of `SimpleGraph.IsSubsetDominatingSet`. -/
lemma isSubsetDominatingSet_def (G : SimpleGraph V) (X D : Set V) :
    G.IsSubsetDominatingSet X D = (X ⊆ G.setClosedNeighborSet D) := rfl

/-- Pointwise characterization of `SimpleGraph.IsSubsetDominatingSet`. -/
@[simp, grind =]
lemma isSubsetDominatingSet_iff (G : SimpleGraph V) (X D : Set V) :
    G.IsSubsetDominatingSet X D ↔ ∀ x ∈ X, x ∈ D ∨ ∃ d ∈ D, G.Adj d x := by
  rw [isSubsetDominatingSet_def, Set.subset_def]
  exact forall₂_congr fun x _ ↦ G.mem_setClosedNeighborSet D x

@[simp 1100]
lemma isSubsetDominatingSet_univ_iff (G : SimpleGraph V) (D : Set V) :
    G.IsSubsetDominatingSet Set.univ D ↔ G.IsDominatingSet D := by
  rw [isSubsetDominatingSet_def, Set.univ_subset_iff,
    isDominatingSet_iff_setClosedNeighborSet_eq_univ]

@[simp 1100]
lemma isSubsetDominatingSet_empty (G : SimpleGraph V) (D : Set V) :
    G.IsSubsetDominatingSet ∅ D := by simp

/-- Every vertex set `X` dominates itself. -/
lemma isSubsetDominatingSet_self (G : SimpleGraph V) (X : Set V) :
    G.IsSubsetDominatingSet X X := fun x hx ↦ (G.mem_setClosedNeighborSet X x).mpr (Or.inl hx)

/-- Enlarging the dominating set preserves `X`-domination. -/
lemma IsSubsetDominatingSet.mono_right {G : SimpleGraph V} {X D D' : Set V} (hDD' : D ⊆ D')
    (hD : G.IsSubsetDominatingSet X D) : G.IsSubsetDominatingSet X D' := by
  rw [isSubsetDominatingSet_iff] at hD ⊢
  exact fun x hx ↦ (hD x hx).elim (fun hxD ↦ Or.inl (hDD' hxD))
    fun ⟨d, hd, hadj⟩ ↦ Or.inr ⟨d, hDD' hd, hadj⟩

/-- Shrinking the target set preserves `X`-domination. -/
lemma IsSubsetDominatingSet.anti_left {G : SimpleGraph V} {X X' D : Set V} (hX'X : X' ⊆ X)
    (hD : G.IsSubsetDominatingSet X D) : G.IsSubsetDominatingSet X' D := hX'X.trans hD

/-- `X`-domination is monotone under spanning supergraphs. -/
lemma IsSubsetDominatingSet.of_le {G H : SimpleGraph V} {X D : Set V} (hGH : G ≤ H)
    (hD : G.IsSubsetDominatingSet X D) : H.IsSubsetDominatingSet X D := by
  rw [isSubsetDominatingSet_iff] at hD ⊢
  exact fun x hx ↦ (hD x hx).imp id fun ⟨d, hd, hadj⟩ ↦ ⟨d, hd, hGH hadj⟩

/-- Graph isomorphisms preserve and reflect `X`-domination. -/
lemma Iso.isSubsetDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X D : Set V) : H.IsSubsetDominatingSet (e '' X) (e '' D) ↔ G.IsSubsetDominatingSet X D := by
  simp only [isSubsetDominatingSet_iff]
  refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · rcases h (e x) ⟨x, hx, rfl⟩ with ⟨d, hd, hdx⟩ | ⟨_, ⟨d, hd, rfl⟩, hadj⟩
    · exact Or.inl (e.injective hdx ▸ hd)
    · exact Or.inr ⟨d, hd, e.map_adj_iff.mp hadj⟩
  · rcases hy with ⟨x, hx, rfl⟩
    rcases h x hx with hxD | ⟨d, hd, hadj⟩
    · exact Or.inl ⟨x, hxD, rfl⟩
    · exact Or.inr ⟨e d, ⟨d, hd, rfl⟩, e.map_adj_iff.mpr hadj⟩

/-- A vertex set `P` is an **`X`-packing** (or **`X`-relative `2`-packing**) in `G` if `P ⊆ X`
and `P` is a closed-neighborhood `2`-packing in `G`. -/
def IsSubsetTwoPacking {V : Type*} (G : SimpleGraph V) (X P : Set V) : Prop :=
  P ⊆ X ∧ G.IsTwoPacking P

/-- Definitional expansion of `SimpleGraph.IsSubsetTwoPacking`. -/
lemma isSubsetTwoPacking_def (G : SimpleGraph V) (X P : Set V) :
    G.IsSubsetTwoPacking X P = (P ⊆ X ∧ G.IsTwoPacking P) := rfl

/-- Characterization of `SimpleGraph.IsSubsetTwoPacking`. -/
@[simp, grind =]
lemma isSubsetTwoPacking_iff (G : SimpleGraph V) (X P : Set V) :
    G.IsSubsetTwoPacking X P ↔ P ⊆ X ∧ G.IsTwoPacking P := Iff.rfl

@[simp 1100]
lemma isSubsetTwoPacking_univ_iff (G : SimpleGraph V) (P : Set V) :
    G.IsSubsetTwoPacking Set.univ P ↔ G.IsTwoPacking P := by simp

@[simp 1100]
lemma isSubsetTwoPacking_empty (G : SimpleGraph V) (X : Set V) :
    G.IsSubsetTwoPacking X ∅ := by simp

/-- Extended-distance characterization of `SimpleGraph.IsSubsetTwoPacking`. -/
theorem isSubsetTwoPacking_iff_three_le_edist (G : SimpleGraph V) (X P : Set V) :
    G.IsSubsetTwoPacking X P ↔ P ⊆ X ∧ P.Pairwise fun u v ↦ 3 ≤ G.edist u v := by
  rw [isSubsetTwoPacking_iff, isTwoPacking_iff_three_le_edist]

/-- Enlarging the target set `X` preserves `X`-packings. -/
lemma IsSubsetTwoPacking.mono_left {G : SimpleGraph V} {X X' P : Set V} (hXX' : X ⊆ X')
    (hP : G.IsSubsetTwoPacking X P) : G.IsSubsetTwoPacking X' P := ⟨hP.1.trans hXX', hP.2⟩

/-- Every subset of an `X`-packing is an `X`-packing. -/
lemma IsSubsetTwoPacking.subset {G : SimpleGraph V} {X P Q : Set V} (hQP : Q ⊆ P)
    (hP : G.IsSubsetTwoPacking X P) : G.IsSubsetTwoPacking X Q := ⟨hQP.trans hP.1, hP.2.subset hQP⟩

/-- `X`-packings are antitone under spanning subgraph inclusions. -/
lemma IsSubsetTwoPacking.anti {G H : SimpleGraph V} {X P : Set V} (hGH : G ≤ H)
    (hP : H.IsSubsetTwoPacking X P) : G.IsSubsetTwoPacking X P := ⟨hP.1, hP.2.anti hGH⟩

/-- Graph isomorphisms preserve and reflect `X`-packings. -/
lemma Iso.isSubsetTwoPacking_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (X P : Set V) : H.IsSubsetTwoPacking (e '' X) (e '' P) ↔ G.IsSubsetTwoPacking X P := by
  rw [isSubsetTwoPacking_iff, isSubsetTwoPacking_iff, Set.image_subset_image_iff e.injective,
    e.isTwoPacking_image_iff]

/-- The **subset domination number** $\gamma(G, X)$ of a target set `X` in a finite graph `G`:
the minimum cardinality of a vertex subset `D` whose closed neighborhood contains `X`. -/
noncomputable def subsetDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Set V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ D : Finset V, G.IsSubsetDominatingSet X (D : Set V) ∧ D.card = k}

/-- Unbounded-form characterization of `SimpleGraph.subsetDominationNumber`. -/
lemma subsetDominationNumber_def [Fintype V] (G : SimpleGraph V) (X : Set V) :
    G.subsetDominationNumber X =
      sInf {k | ∃ D : Finset V, G.IsSubsetDominatingSet X (D : Set V) ∧ D.card = k} := by
  rw [subsetDominationNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Every finite graph and target set `X` admit an `X`-dominating finset of cardinality
`G.subsetDominationNumber X`. -/
theorem exists_isSubsetDominatingSet_card_eq_subsetDominationNumber [Fintype V]
    (G : SimpleGraph V) (X : Set V) :
    ∃ D : Finset V, G.IsSubsetDominatingSet X (D : Set V) ∧
      D.card = G.subsetDominationNumber X := by
  rw [subsetDominationNumber_def]
  refine Nat.sInf_mem
    (s := {k | ∃ D : Finset V, G.IsSubsetDominatingSet X (D : Set V) ∧ D.card = k})
    ⟨Fintype.card V, Finset.univ, ?_, Finset.card_univ⟩
  simp

/-- The subset domination number bounds the cardinality of any `X`-dominating finset from below. -/
lemma subsetDominationNumber_le_of_isSubsetDominatingSet [Fintype V] {G : SimpleGraph V}
    {X : Set V} {D : Finset V} (hD : G.IsSubsetDominatingSet X (D : Set V)) :
    G.subsetDominationNumber X ≤ D.card := by
  rw [subsetDominationNumber_def]
  exact Nat.sInf_le ⟨D, hD, rfl⟩

@[simp]
lemma subsetDominationNumber_univ [Fintype V] (G : SimpleGraph V) :
    G.subsetDominationNumber Set.univ = G.dominationNumber := by
  simp [subsetDominationNumber_def, dominationNumber_def]

@[simp]
lemma subsetDominationNumber_empty [Fintype V] (G : SimpleGraph V) :
    G.subsetDominationNumber ∅ = 0 :=
  Nat.eq_zero_of_le_zero
    (G.subsetDominationNumber_le_of_isSubsetDominatingSet (D := ∅) (by simp))

/-- Subset domination number is antitone under spanning subgraph inclusions. -/
theorem subsetDominationNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (h : G ≤ H)
    (X : Set V) : H.subsetDominationNumber X ≤ G.subsetDominationNumber X := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber X
  exact hcard ▸ H.subsetDominationNumber_le_of_isSubsetDominatingSet (hD.of_le h)

/-- Subset domination number is monotone in the target set `X`. -/
theorem subsetDominationNumber_mono_set [Fintype V] (G : SimpleGraph V) {X Y : Set V}
    (h : X ⊆ Y) : G.subsetDominationNumber X ≤ G.subsetDominationNumber Y := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber Y
  exact hcard ▸ G.subsetDominationNumber_le_of_isSubsetDominatingSet (hD.anti_left h)

/-- Graph isomorphisms preserve the subset domination number under set images. -/
theorem Iso.subsetDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (X : Set V) :
    G.subsetDominationNumber X = H.subsetDominationNumber (e '' X) := by
  rw [subsetDominationNumber_def, subsetDominationNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨E, hE, hc⟩ ↦ ⟨E.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isSubsetDominatingSet_image_iff X (D : Set V)).mpr hD
  · have hE' : G.IsSubsetDominatingSet (e.symm '' (e '' X))
        (e.symm '' (E : Set W)) :=
      (e.symm.isSubsetDominatingSet_image_iff (e '' X) (E : Set W)).mpr hE
    have hx : e.symm '' (e '' X) = X := by
      rw [Set.image_image]; ext x; simp
    simpa [Finset.coe_map, hx] using hE'

/-- The **subset packing number** $\rho(G, X)$ of a target set `X` in a finite graph `G`:
the maximum cardinality of a closed-neighborhood `2`-packing contained in `X`. -/
noncomputable def subsetPackingNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    (X : Set V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧ ∃ P : Finset V, G.IsSubsetTwoPacking X (P : Set V) ∧ P.card = k}

/-- Unbounded-form characterization of `SimpleGraph.subsetPackingNumber`. -/
lemma subsetPackingNumber_def [Fintype V] (G : SimpleGraph V) (X : Set V) :
    G.subsetPackingNumber X =
      sSup {k | ∃ P : Finset V, G.IsSubsetTwoPacking X (P : Set V) ∧ P.card = k} := by
  rw [subsetPackingNumber]
  congr 1
  ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨P, hP, hc⟩ ↦ ⟨hc ▸ P.card_le_univ, P, hP, hc⟩⟩

/-- Every finite graph and target set `X` admit an `X`-packing finset of cardinality
`G.subsetPackingNumber X`. -/
theorem exists_isSubsetTwoPacking_card_eq_subsetPackingNumber [Fintype V]
    (G : SimpleGraph V) (X : Set V) :
    ∃ P : Finset V, G.IsSubsetTwoPacking X (P : Set V) ∧ P.card = G.subsetPackingNumber X := by
  rw [subsetPackingNumber_def]
  exact Nat.sSup_mem
    (s := {k | ∃ P : Finset V, G.IsSubsetTwoPacking X (P : Set V) ∧ P.card = k})
    ⟨0, ∅, by simp, Finset.card_empty⟩
    ⟨Fintype.card V, fun _ ⟨P, _, hc⟩ ↦ hc ▸ P.card_le_univ⟩

/-- The cardinality of any `X`-packing finset is at most the subset packing number. -/
lemma le_subsetPackingNumber_of_isSubsetTwoPacking [Fintype V] {G : SimpleGraph V}
    {X : Set V} {P : Finset V} (hP : G.IsSubsetTwoPacking X (P : Set V)) :
    P.card ≤ G.subsetPackingNumber X := by
  rw [subsetPackingNumber_def]
  exact le_csSup ⟨Fintype.card V, fun _ ⟨Q, _, hc⟩ ↦ hc ▸ Q.card_le_univ⟩ ⟨P, hP, rfl⟩

@[simp]
lemma subsetPackingNumber_univ [Fintype V] (G : SimpleGraph V) :
    G.subsetPackingNumber Set.univ = G.packingNumber := by
  simp [subsetPackingNumber_def, packingNumber_def]

@[simp]
lemma subsetPackingNumber_empty [Fintype V] (G : SimpleGraph V) :
    G.subsetPackingNumber ∅ = 0 := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber ∅
  have hPe : P = ∅ := Finset.coe_eq_empty.mp (Set.subset_empty_iff.mp hP.1)
  simpa [hPe] using hcard.symm

/-- Subset packing number is antitone under spanning subgraph inclusions. -/
theorem subsetPackingNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (h : G ≤ H)
    (X : Set V) : H.subsetPackingNumber X ≤ G.subsetPackingNumber X := by
  obtain ⟨P, hP, hcard⟩ := H.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber X
  exact hcard ▸ G.le_subsetPackingNumber_of_isSubsetTwoPacking (hP.anti h)

/-- Subset packing number is monotone in the target set `X`. -/
theorem subsetPackingNumber_mono_set [Fintype V] (G : SimpleGraph V) {X Y : Set V}
    (h : X ⊆ Y) : G.subsetPackingNumber X ≤ G.subsetPackingNumber Y := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber X
  exact hcard ▸ G.le_subsetPackingNumber_of_isSubsetTwoPacking (hP.mono_left h)

/-- Graph isomorphisms preserve the subset packing number under set images. -/
theorem Iso.subsetPackingNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (X : Set V) :
    G.subsetPackingNumber X = H.subsetPackingNumber (e '' X) := by
  rw [subsetPackingNumber_def, subsetPackingNumber_def]
  congr 1
  ext k
  refine ⟨fun ⟨P, hP, hc⟩ ↦ ⟨P.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨Q, hQ, hc⟩ ↦ ⟨Q.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isSubsetTwoPacking_image_iff X (P : Set V)).mpr hP
  · have hQ' : G.IsSubsetTwoPacking (e.symm '' (e '' X)) (e.symm '' (Q : Set W)) :=
      (e.symm.isSubsetTwoPacking_image_iff (e '' X) (Q : Set W)).mpr hQ
    have hx : e.symm '' (e '' X) = X := by
      rw [Set.image_image]; ext x; simp
    simpa [Finset.coe_map, hx] using hQ'

end SubsetRelativized

/-! ### 4. Weak Erdős–Pósa Duality, Disjoint Sums, and Connected Components -/

section DualityAndAdditivity

variable {V W : Type*}

/-- **Weak Erdős–Pósa duality (set level)**: every `X`-packing has cardinality at most every
`X`-dominating set. -/
theorem card_le_card_of_isSubsetTwoPacking_of_isSubsetDominatingSet
    {G : SimpleGraph V} {X : Set V} {P D : Finset V}
    (hP : G.IsSubsetTwoPacking X (P : Set V))
    (hD : G.IsSubsetDominatingSet X (D : Set V)) : P.card ≤ D.card := by
  classical
  have hwit : ∀ p ∈ P, ∃ d ∈ D, d ∈ G.closedNeighborSet p := by
    intro p hp
    have hpX : p ∈ X := hP.1 (Finset.mem_coe.mpr hp)
    rcases (G.isSubsetDominatingSet_iff X (D : Set V)).mp hD p hpX with hpD | ⟨d, hdD, hadj⟩
    · exact ⟨p, hpD, G.self_mem_closedNeighborSet p⟩
    · exact ⟨d, hdD, (G.mem_closedNeighborSet p d).mpr (Or.inr hadj.symm)⟩
  let f : V → V := fun p ↦ if hp : p ∈ P then (hwit p hp).choose else p
  refine Finset.card_le_card_of_injOn f (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · have hp' : p ∈ P := Finset.mem_coe.mp hp
    simpa [f, hp'] using (hwit p hp').choose_spec.1
  · have hp₁' : p₁ ∈ P := Finset.mem_coe.mp hp₁
    have hp₂' : p₂ ∈ P := Finset.mem_coe.mp hp₂
    have h₁ : f p₁ ∈ G.closedNeighborSet p₁ := by
      simpa [f, hp₁'] using (hwit p₁ hp₁').choose_spec.2
    have h₂ : f p₁ ∈ G.closedNeighborSet p₂ := by
      have h₂' : f p₂ ∈ G.closedNeighborSet p₂ := by
        simpa [f, hp₂'] using (hwit p₂ hp₂').choose_spec.2
      rwa [← heq] at h₂'
    by_contra hne
    have hdisj := (G.isTwoPacking_iff (P : Set V)).mp hP.2 hp₁ hp₂ hne
    exact Set.disjoint_left.mp hdisj h₁ h₂

/-- **Weak Erdős–Pósa duality (subset invariants)**: $\rho(G, X) \le \gamma(G, X)$. -/
theorem subsetPackingNumber_le_subsetDominationNumber [Fintype V] (G : SimpleGraph V)
    (X : Set V) : G.subsetPackingNumber X ≤ G.subsetDominationNumber X := by
  obtain ⟨P, hP, hcP⟩ := G.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber X
  obtain ⟨D, hD, hcD⟩ := G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber X
  rw [← hcP, ← hcD]
  exact card_le_card_of_isSubsetTwoPacking_of_isSubsetDominatingSet hP hD

/-- **Weak Erdős–Pósa duality (global invariants)**: $\rho(G) \le \gamma(G)$. -/
theorem packingNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.packingNumber ≤ G.dominationNumber := by
  simpa using G.subsetPackingNumber_le_subsetDominationNumber Set.univ

private lemma closedNeighborSet_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (u : V) :
    (G ⊕g H).closedNeighborSet (.inl u) = Sum.inl '' G.closedNeighborSet u := by
  ext (a | b)
  · simp [mem_closedNeighborSet]
  · simp [mem_closedNeighborSet]

private lemma closedNeighborSet_sum_inr (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    (G ⊕g H).closedNeighborSet (.inr w) = Sum.inr '' H.closedNeighborSet w := by
  ext (a | b)
  · simp [mem_closedNeighborSet]
  · simp [mem_closedNeighborSet]

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by
  ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by
  ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by
  ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by
  ext; simp

/-- A vertex set `P` is a `2`-packing in `G ⊕g H` iff its left and right preimages are `2`-packings
in `G` and `H`. -/
theorem isTwoPacking_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (P : Set (V ⊕ W)) :
    (G ⊕g H).IsTwoPacking P ↔
      G.IsTwoPacking (Sum.inl ⁻¹' P) ∧ H.IsTwoPacking (Sum.inr ⁻¹' P) := by
  rw [isTwoPacking_iff, isTwoPacking_iff, isTwoPacking_iff]
  refine ⟨fun h ↦ ⟨fun u₁ hu₁ u₂ hu₂ hne ↦ ?_, fun w₁ hw₁ w₂ hw₂ hne ↦ ?_⟩, ?_⟩
  · have hd := h hu₁ hu₂ (fun heq ↦ hne (Sum.inl.inj heq))
    dsimp only at hd ⊢
    rw [closedNeighborSet_sum_inl, closedNeighborSet_sum_inl,
      Set.disjoint_image_iff Sum.inl_injective] at hd
    exact hd
  · have hd := h hw₁ hw₂ (fun heq ↦ hne (Sum.inr.inj heq))
    dsimp only at hd ⊢
    rw [closedNeighborSet_sum_inr, closedNeighborSet_sum_inr,
      Set.disjoint_image_iff Sum.inr_injective] at hd
    exact hd
  · rintro ⟨hG, hH⟩ (u₁ | w₁) hx₁ (u₂ | w₂) hx₂ hne
    · rw [closedNeighborSet_sum_inl, closedNeighborSet_sum_inl,
        Set.disjoint_image_iff Sum.inl_injective]
      exact hG hx₁ hx₂ (fun heq ↦ hne (congrArg Sum.inl heq))
    · rw [closedNeighborSet_sum_inl, closedNeighborSet_sum_inr, Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
      exact Sum.inl_ne_inr h.symm
    · rw [closedNeighborSet_sum_inr, closedNeighborSet_sum_inl, Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
      exact Sum.inr_ne_inl h.symm
    · rw [closedNeighborSet_sum_inr, closedNeighborSet_sum_inr,
        Set.disjoint_image_iff Sum.inr_injective]
      exact hH hx₁ hx₂ (fun heq ↦ hne (congrArg Sum.inr heq))

/-- A vertex set `D` `X`-dominates `G ⊕g H` iff its left and right preimages dominate the left
and right preimages of `X` in `G` and `H`. -/
theorem isSubsetDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (X D : Set (V ⊕ W)) :
    (G ⊕g H).IsSubsetDominatingSet X D ↔
      G.IsSubsetDominatingSet (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' D) ∧
        H.IsSubsetDominatingSet (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' D) := by
  simp only [isSubsetDominatingSet_iff]
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun w hw ↦ ?_⟩, ?_⟩
  · rcases h (.inl u) hu with hD | ⟨d, hd, hadj⟩
    · exact Or.inl hD
    · rcases d with d | d
      · exact Or.inr ⟨d, hd, sum_adj_inl.mp hadj⟩
      · simp at hadj
  · rcases h (.inr w) hw with hD | ⟨d, hd, hadj⟩
    · exact Or.inl hD
    · rcases d with d | d
      · simp at hadj
      · exact Or.inr ⟨d, hd, sum_adj_inr.mp hadj⟩
  · rintro ⟨hG, hH⟩ (u | w) hx
    · rcases hG u hx with huD | ⟨d, hd, hadj⟩
      · exact Or.inl huD
      · exact Or.inr ⟨.inl d, hd, sum_adj_inl.mpr hadj⟩
    · rcases hH w hx with hwD | ⟨d, hd, hadj⟩
      · exact Or.inl hwD
      · exact Or.inr ⟨.inr d, hd, sum_adj_inr.mpr hadj⟩

/-- A vertex set `P` is an `X`-packing in `G ⊕g H` iff its left and right preimages are
relativized `2`-packings in `G` and `H`. -/
theorem isSubsetTwoPacking_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (X P : Set (V ⊕ W)) :
    (G ⊕g H).IsSubsetTwoPacking X P ↔
      G.IsSubsetTwoPacking (Sum.inl ⁻¹' X) (Sum.inl ⁻¹' P) ∧
        H.IsSubsetTwoPacking (Sum.inr ⁻¹' X) (Sum.inr ⁻¹' P) := by
  rw [isSubsetTwoPacking_iff, isSubsetTwoPacking_iff, isSubsetTwoPacking_iff,
    isTwoPacking_sum_iff]
  have hsub : P ⊆ X ↔ (Sum.inl ⁻¹' P ⊆ Sum.inl ⁻¹' X ∧ Sum.inr ⁻¹' P ⊆ Sum.inr ⁻¹' X) := by
    refine ⟨fun h ↦ ⟨fun _ hx ↦ h hx, fun _ hx ↦ h hx⟩, fun ⟨h1, h2⟩ x hx ↦ ?_⟩
    rcases x with u | w
    · exact h1 hx
    · exact h2 hx
  rw [hsub]
  tauto

/-- The subset domination number is additive over binary disjoint sums:
$\gamma(G \oplus H, X) = \gamma(G, \mathrm{inl}^{-1}(X)) + \gamma(H, \mathrm{inr}^{-1}(X))$. -/
theorem subsetDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (X : Set (V ⊕ W)) :
    (G ⊕g H).subsetDominationNumber X =
      G.subsetDominationNumber (Sum.inl ⁻¹' X) + H.subsetDominationNumber (Sum.inr ⁻¹' X) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D₁, hD₁, hc₁⟩ :=
      G.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (Sum.inl ⁻¹' X)
    obtain ⟨D₂, hD₂, hc₂⟩ :=
      H.exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (Sum.inr ⁻¹' X)
    have hsum : (G ⊕g H).IsSubsetDominatingSet X
        ((D₁.disjSum D₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isSubsetDominatingSet_sum_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]
      exact ⟨hD₁, hD₂⟩
    exact ((G ⊕g H).subsetDominationNumber_le_of_isSubsetDominatingSet hsum).trans_eq
      (by rw [Finset.card_disjSum, hc₁, hc₂])
  · obtain ⟨D, hD, hcard⟩ := (G ⊕g H).exists_isSubsetDominatingSet_card_eq_subsetDominationNumber X
    have hLR := (G.isSubsetDominatingSet_sum_iff H X (D : Set (V ⊕ W))).mp hD
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := D)]
    exact Nat.add_le_add (G.subsetDominationNumber_le_of_isSubsetDominatingSet hLR.1)
      (H.subsetDominationNumber_le_of_isSubsetDominatingSet hLR.2)

/-- The subset packing number is additive over binary disjoint sums:
$\rho(G \oplus H, X) = \rho(G, \mathrm{inl}^{-1}(X)) + \rho(H, \mathrm{inr}^{-1}(X))$. -/
theorem subsetPackingNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (X : Set (V ⊕ W)) :
    (G ⊕g H).subsetPackingNumber X =
      G.subsetPackingNumber (Sum.inl ⁻¹' X) + H.subsetPackingNumber (Sum.inr ⁻¹' X) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hcard⟩ := (G ⊕g H).exists_isSubsetTwoPacking_card_eq_subsetPackingNumber X
    have hLR := (G.isSubsetTwoPacking_sum_iff H X (P : Set (V ⊕ W))).mp hP
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := P)]
    exact Nat.add_le_add (G.le_subsetPackingNumber_of_isSubsetTwoPacking hLR.1)
      (H.le_subsetPackingNumber_of_isSubsetTwoPacking hLR.2)
  · obtain ⟨P₁, hP₁, hc₁⟩ :=
      G.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber (Sum.inl ⁻¹' X)
    obtain ⟨P₂, hP₂, hc₂⟩ :=
      H.exists_isSubsetTwoPacking_card_eq_subsetPackingNumber (Sum.inr ⁻¹' X)
    have hsum : (G ⊕g H).IsSubsetTwoPacking X
        ((P₁.disjSum P₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isSubsetTwoPacking_sum_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]
      exact ⟨hP₁, hP₂⟩
    exact (le_subsetPackingNumber_of_isSubsetTwoPacking hsum).trans_eq'
      (by rw [Finset.card_disjSum, hc₁, hc₂])

/-- The packing number is additive over binary disjoint sums:
$\rho(G \oplus H) = \rho(G) + \rho(H)$. -/
theorem packingNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).packingNumber = G.packingNumber + H.packingNumber := by
  simpa using G.subsetPackingNumber_sum H Set.univ

private lemma closedNeighborSet_sigmaGraph {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (i : ι) (u : W i) :
    (sigmaGraph G).closedNeighborSet ⟨i, u⟩ = Sigma.mk i '' (G i).closedNeighborSet u := by
  ext ⟨j, v⟩
  simp only [mem_closedNeighborSet, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro (h | hadj)
    · cases h
      exact ⟨u, Or.inl rfl, rfl⟩
    · obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
      exact ⟨v, Or.inr hadj', rfl⟩
  · rintro ⟨w, hw, heq⟩
    cases heq
    rcases hw with rfl | hadj
    · exact Or.inl rfl
    · exact Or.inr ((sigmaGraph_adj_mk_mk G u w).mpr hadj)

private lemma preimage_sigmaMk_coe_finset {ι : Type*} {W : ι → Type*}
    (S : Finset (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (S : Set (Σ i, W i)) =
      ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i)) := by
  ext; simp

private lemma preimage_sigmaMk_coe_sigma {ι : Type*} [Fintype ι] {W : ι → Type*}
    (f : ∀ i, Finset (W i)) (i : ι) :
    Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) =
      (f i : Set (W i)) := by
  ext; simp

/-- A vertex set `P` is a `2`-packing in `sigmaGraph G` iff for every `i`, `Sigma.mk i ⁻¹' P`
is a `2`-packing in `G i`. -/
theorem isTwoPacking_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (P : Set (Σ i, W i)) :
    (sigmaGraph G).IsTwoPacking P ↔ ∀ i, (G i).IsTwoPacking (Sigma.mk i ⁻¹' P) := by
  rw [isTwoPacking_iff]
  refine ⟨fun h i ↦ (isTwoPacking_iff (G i) _).mpr fun u₁ hu₁ u₂ hu₂ hne ↦ ?_,
    fun h ⟨i, u₁⟩ hx₁ ⟨j, u₂⟩ hx₂ hne ↦ ?_⟩
  · have hd := h hu₁ hu₂ (fun heq ↦ hne (sigma_mk_injective heq))
    dsimp only at hd ⊢
    rw [closedNeighborSet_sigmaGraph, closedNeighborSet_sigmaGraph,
      Set.disjoint_image_iff sigma_mk_injective] at hd
    exact hd
  · dsimp only
    rw [closedNeighborSet_sigmaGraph, closedNeighborSet_sigmaGraph]
    by_cases hij : i = j
    · subst hij
      rw [Set.disjoint_image_iff sigma_mk_injective]
      exact (isTwoPacking_iff (G i) _).mp (h i) hx₁ hx₂ (fun heq ↦ hne (congrArg _ heq))
    · rw [Set.disjoint_left]
      rintro _ ⟨a, _, rfl⟩ ⟨b, _, heq⟩
      exact hij (congrArg Sigma.fst heq).symm

/-- A vertex set `D` `X`-dominates `sigmaGraph G` iff for every `i`, `Sigma.mk i ⁻¹' D`
`(Sigma.mk i ⁻¹' X)`-dominates `G i`. -/
theorem isSubsetDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (X D : Set (Σ i, W i)) :
    (sigmaGraph G).IsSubsetDominatingSet X D ↔
      ∀ i, (G i).IsSubsetDominatingSet (Sigma.mk i ⁻¹' X) (Sigma.mk i ⁻¹' D) := by
  simp only [isSubsetDominatingSet_iff]
  refine ⟨fun h i u hu ↦ ?_, fun h ⟨i, u⟩ hx ↦ ?_⟩
  · rcases h ⟨i, u⟩ hu with hD | ⟨⟨j, v⟩, hv, hadj⟩
    · exact Or.inl hD
    · obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G v u).mp hadj
      exact Or.inr ⟨v, hv, hadj'⟩
  · rcases h i u hx with huD | ⟨v, hv, hadj⟩
    · exact Or.inl huD
    · exact Or.inr ⟨⟨i, v⟩, hv, (sigmaGraph_adj_mk_mk G v u).mpr hadj⟩

/-- A vertex set `P` is an `X`-packing in `sigmaGraph G` iff for every `i`, `Sigma.mk i ⁻¹' P`
is a `(Sigma.mk i ⁻¹' X)`-packing in `G i`. -/
theorem isSubsetTwoPacking_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (X P : Set (Σ i, W i)) :
    (sigmaGraph G).IsSubsetTwoPacking X P ↔
      ∀ i, (G i).IsSubsetTwoPacking (Sigma.mk i ⁻¹' X) (Sigma.mk i ⁻¹' P) := by
  simp only [isSubsetTwoPacking_iff, isTwoPacking_sigmaGraph_iff]
  exact ⟨fun ⟨hsub, hpack⟩ i ↦ ⟨fun _ hx ↦ hsub hx, hpack i⟩,
    fun h ↦ ⟨fun ⟨i, u⟩ hx ↦ (h i).1 hx, fun i ↦ (h i).2⟩⟩

/-- The subset domination number is additive over finite indexed disjoint unions. -/
theorem subsetDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (X : Set (Σ i, W i)) :
    (sigmaGraph G).subsetDominationNumber X =
      ∑ i : ι, (G i).subsetDominationNumber (Sigma.mk i ⁻¹' X) := by
  classical
  refine le_antisymm ?_ ?_
  · choose f hf hcard using fun i ↦
      (G i).exists_isSubsetDominatingSet_card_eq_subsetDominationNumber (Sigma.mk i ⁻¹' X)
    have hdom : (sigmaGraph G).IsSubsetDominatingSet X
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isSubsetDominatingSet_sigmaGraph_iff G X _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact ((sigmaGraph G).subsetDominationNumber_le_of_isSubsetDominatingSet hdom).trans_eq <| by
      simp [Finset.card_sigma, hcard]
  · obtain ⟨D, hD, hcard⟩ :=
      (sigmaGraph G).exists_isSubsetDominatingSet_card_eq_subsetDominationNumber X
    have hfib := (isSubsetDominatingSet_sigmaGraph_iff G X (D : Set (Σ i, W i))).mp hD
    have hsum : (Finset.univ.sigma fun i ↦
        D.preimage (Sigma.mk i) sigma_mk_injective.injOn) = D := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, (G i).subsetDominationNumber (Sigma.mk i ⁻¹' X)
          ≤ ∑ i : ι, (D.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ by
          have hi := hfib i
          rw [preimage_sigmaMk_coe_finset] at hi
          exact (G i).subsetDominationNumber_le_of_isSubsetDominatingSet hi
      _ = (Finset.univ.sigma fun i ↦
            D.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := (Finset.card_sigma _ _).symm
      _ = D.card := by rw [hsum]
      _ = (sigmaGraph G).subsetDominationNumber X := hcard

/-- The subset packing number is additive over finite indexed disjoint unions. -/
theorem subsetPackingNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (X : Set (Σ i, W i)) :
    (sigmaGraph G).subsetPackingNumber X =
      ∑ i : ι, (G i).subsetPackingNumber (Sigma.mk i ⁻¹' X) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨P, hP, hcard⟩ := (sigmaGraph G).exists_isSubsetTwoPacking_card_eq_subsetPackingNumber X
    have hfib := (isSubsetTwoPacking_sigmaGraph_iff G X (P : Set (Σ i, W i))).mp hP
    have hsum : (Finset.univ.sigma fun i ↦
        P.preimage (Sigma.mk i) sigma_mk_injective.injOn) = P := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      (sigmaGraph G).subsetPackingNumber X = P.card := hcard.symm
      _ = (Finset.univ.sigma fun i ↦
            P.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := by rw [hsum]
      _ = ∑ i : ι, (P.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := Finset.card_sigma _ _
      _ ≤ ∑ i : ι, (G i).subsetPackingNumber (Sigma.mk i ⁻¹' X) := Finset.sum_le_sum fun i _ ↦ by
            have hi := hfib i
            rw [preimage_sigmaMk_coe_finset] at hi
            exact (G i).le_subsetPackingNumber_of_isSubsetTwoPacking hi
  · choose f hf hcard using fun i ↦
      (G i).exists_isSubsetTwoPacking_card_eq_subsetPackingNumber (Sigma.mk i ⁻¹' X)
    have hpack : (sigmaGraph G).IsSubsetTwoPacking X
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isSubsetTwoPacking_sigmaGraph_iff G X _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact ((sigmaGraph G).le_subsetPackingNumber_of_isSubsetTwoPacking hpack).trans_eq' <| by
      simp [Finset.card_sigma, hcard]

/-- The packing number is additive over finite indexed disjoint unions:
$\rho(\bigsqcup_i G_i) = \sum_i \rho(G_i)$. -/
theorem packingNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    (sigmaGraph G).packingNumber = ∑ i : ι, (G i).packingNumber := by
  simpa using subsetPackingNumber_sigmaGraph G Set.univ

private lemma preimage_connectedComponentSigmaIso (G : SimpleGraph V) (X : Set V)
    (c : G.ConnectedComponent) :
    Sigma.mk c ⁻¹' (G.connectedComponentSigmaIso '' X) = Subtype.val ⁻¹' X := by
  ext x
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨v, hv, heq⟩
    have hsymm := congrArg G.connectedComponentSigmaIso.symm heq
    rw [G.connectedComponentSigmaIso.symm_apply_apply,
      connectedComponentSigmaIso_symm_apply] at hsymm
    exact hsymm ▸ hv
  · intro hx
    refine ⟨x.1, hx, ?_⟩
    apply G.connectedComponentSigmaIso.symm.injective
    simp

/-- The subset domination number of a finite graph equals the sum of the subset domination numbers
across its connected components. -/
theorem subsetDominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    (X : Set V) [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.subsetDominationNumber X =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).subsetDominationNumber (Subtype.val ⁻¹' X) := by
  rw [G.connectedComponentSigmaIso.subsetDominationNumber_eq X, subsetDominationNumber_sigmaGraph]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [preimage_connectedComponentSigmaIso]
    rfl

/-- The subset packing number of a finite graph equals the sum of the subset packing numbers
across its connected components. -/
theorem subsetPackingNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    (X : Set V) [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.subsetPackingNumber X =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).subsetPackingNumber (Subtype.val ⁻¹' X) := by
  rw [G.connectedComponentSigmaIso.subsetPackingNumber_eq X, subsetPackingNumber_sigmaGraph]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [preimage_connectedComponentSigmaIso]
    rfl

/-- The packing number of a finite graph equals the sum of the packing numbers of its connected
components. -/
theorem packingNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.packingNumber = ∑ c : G.ConnectedComponent, (G.induce c.supp).packingNumber := by
  rw [G.connectedComponentSigmaIso.packingNumber_eq, packingNumber_sigmaGraph]
  rfl

/-- Every finite graph admits a maximal independent finset, which is automatically a dominating
set. -/
theorem exists_isIndepSet_and_isDominatingSet [Finite V] (G : SimpleGraph V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ G.IsDominatingSet (I : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨I, hI_mem, hI_max⟩ :=
    Finset.exists_max_image G.indepFinsets Finset.card ⟨∅, G.empty_mem_indepFinsets⟩
  have hI_indep : G.IsIndepSet (I : Set V) := (G.mem_indepFinsets I).mp hI_mem
  refine ⟨I, hI_indep, isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hIns : G.IsIndepSet ((insert u I : Finset V) : Set V) := by
    rw [Finset.coe_insert, isIndepSet_iff,
      Set.pairwise_insert_of_notMem (Finset.mem_coe.not.mpr hu)]
    exact ⟨hI_indep, fun v hv ↦ ⟨hno v hv, fun hadj ↦ hno v hv hadj.symm⟩⟩
  have hle := hI_max (insert u I) ((G.mem_indepFinsets _).mpr hIns)
  rw [Finset.card_insert_of_notMem hu] at hle
  omega

end DualityAndAdditivity

/-! ### 5. Nontrivial Positive and Negative Benchmark Witnesses -/

section Witnesses

/-- Complete graphs on nonempty finite vertex types have domination number `1`. -/
theorem dominationNumber_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).dominationNumber = 1 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine (⊤ : SimpleGraph V).dominationNumber_le_of_isDominatingSet (S := {v₀})
    (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_)
  exact ⟨v₀, Finset.mem_singleton_self v₀, by simpa using (show u ≠ v₀ from by simpa using hu)⟩

/-- Complete graphs on nonempty finite vertex types have packing number `1`. -/
theorem packingNumber_top {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).packingNumber = 1 :=
  le_antisymm ((⊤ : SimpleGraph V).packingNumber_le_dominationNumber.trans_eq dominationNumber_top)
    (⊤ : SimpleGraph V).one_le_packingNumber_of_nonempty

/-- Benchmark witness: for every `n ≥ 1`, $\gamma(K_n) = 1$. -/
theorem dominationNumber_top_fin (n : ℕ) [NeZero n] :
    (⊤ : SimpleGraph (Fin n)).dominationNumber = 1 :=
  dominationNumber_top

/-- Benchmark witness: for every `n ≥ 1`, $\rho(K_n) = 1$. -/
theorem packingNumber_top_fin (n : ℕ) [NeZero n] :
    (⊤ : SimpleGraph (Fin n)).packingNumber = 1 :=
  packingNumber_top

/-- Edgeless graphs on finite vertex types have domination number equal to `Fintype.card V`. -/
theorem dominationNumber_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
  obtain ⟨D, hD, hcard⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
  have huniv : D = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    rcases isDominatingSet_iff.mp hD u with hu | ⟨v, _, hadj⟩
    · exact hu
    · exact False.elim ((bot_adj u v).mp hadj)
  rw [← hcard, huniv, Finset.card_univ]

/-- Edgeless graphs on finite vertex types have packing number equal to `Fintype.card V`. -/
theorem packingNumber_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).packingNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).packingNumber_le_card ?_
  have hpack : (⊥ : SimpleGraph V).IsTwoPacking (Finset.univ : Finset V) := by
    rw [isTwoPacking_iff]
    intro u _ v _ hne
    simpa [Set.disjoint_singleton] using hne
  simpa using (⊥ : SimpleGraph V).le_packingNumber_of_isTwoPacking hpack

/-- Benchmark witness: for every `n`, $\gamma(\overline{K_n}) = n$. -/
theorem dominationNumber_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).dominationNumber = n := by
  simpa using dominationNumber_bot (V := Fin n)

/-- Benchmark witness: for every `n`, $\rho(\overline{K_n}) = n$. -/
theorem packingNumber_bot_fin (n : ℕ) :
    (⊥ : SimpleGraph (Fin n)).packingNumber = n := by
  simpa using packingNumber_bot (V := Fin n)

/-- The `4`-cycle has domination number `2`. -/
theorem dominationNumber_cycleGraph_four : (cycleGraph 4).dominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (cycleGraph 4).IsDominatingSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [isDominatingSet_iff]
      intro u
      fin_cases u
      · exact Or.inl (by simp)
      · exact Or.inr ⟨0, by simp, by decide⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨0, by simp, by decide⟩
    exact ((cycleGraph 4).dominationNumber_le_of_isDominatingSet hdom).trans_eq (by decide)
  · obtain ⟨D, hD, hcard⟩ := (cycleGraph 4).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    by_contra hlt
    have hle : D.card ≤ 1 := by omega
    rcases D.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · simp at hD
    · have hDv : D = {v} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨⟨v, hv⟩, fun x hx ↦ Finset.card_le_one.mp hle x hx v hv⟩
      subst hDv
      have hn : v + 2 ∉ (({v} : Finset (Fin 4)) : Set (Fin 4)) := by
        fin_cases v <;> decide
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hD (v + 2)).resolve_left hn
      have hwv : w = v := by simpa using hw
      rw [hwv] at hadj
      revert hadj
      fin_cases v <;> decide

/-- The `4`-cycle has packing number `1`. -/
theorem packingNumber_cycleGraph_four : (cycleGraph 4).packingNumber = 1 := by
  refine le_antisymm ?_ (cycleGraph 4).one_le_packingNumber_of_nonempty
  obtain ⟨P, hP, hcard⟩ := (cycleGraph 4).exists_isTwoPacking_card_eq_packingNumber
  rw [← hcard, Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  have hdisj := (isTwoPacking_iff _ _).mp hP hu hv hne
  have hinter : ∃ w : Fin 4,
      w ∈ (cycleGraph 4).closedNeighborSet u ∧ w ∈ (cycleGraph 4).closedNeighborSet v := by
    simp only [mem_closedNeighborSet]
    fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
  obtain ⟨w, hwu, hwv⟩ := hinter
  exact Set.disjoint_left.mp hdisj hwu hwv

/-- Strict-inequality benchmark witness for weak duality:
$\rho(C_4) = 1 < 2 = \gamma(C_4)$. -/
theorem packingNumber_lt_dominationNumber_cycleGraph_four :
    (cycleGraph 4).packingNumber < (cycleGraph 4).dominationNumber := by
  rw [packingNumber_cycleGraph_four, dominationNumber_cycleGraph_four]
  decide

end Witnesses

end SimpleGraph
