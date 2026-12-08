module

public import PaperLib.Combinatorics.Domination.Independent

/-!
# External Private Neighborhoods, Independent Domination Extensions, and Degree Counts

Reusable graph-theoretic foundations extending `PaperLib.Combinatorics.Domination.Independent`
on canonical Mathlib `SimpleGraph` carriers:

- **Independent dominating extensions**: `SimpleGraph.exists_isIndepDominatingSet_finset_superset`,
  `SimpleGraph.exists_isIndepDominatingSet_superset`.
- **Induced-subgraph decomposition and neighborhood deletion**:
  `SimpleGraph.indepDominationNumber_eq_induce_add_induce_compl`,
  `SimpleGraph.indepDominationNumber_le_add_induce_compl_setClosedNeighborSet`.
- **External private neighborhoods**: `SimpleGraph.externalPrivateNeighborSet`,
  `SimpleGraph.externalPrivateNeighborSet_def`, `SimpleGraph.mem_externalPrivateNeighborSet`,
  `SimpleGraph.mem_externalPrivateNeighborSet_iff`,
  `SimpleGraph.externalPrivateNeighborSet_subset_neighborSet`,
  `SimpleGraph.externalPrivateNeighborSet_subset_compl`,
  `SimpleGraph.externalPrivateNeighborSet_eq_empty_of_notMem`,
  `SimpleGraph.Iso.image_externalPrivateNeighborSet`,
  `SimpleGraph.externalPrivateNeighborFinset`,
  `SimpleGraph.coe_externalPrivateNeighborFinset`,
  `SimpleGraph.mem_externalPrivateNeighborFinset`,
  `SimpleGraph.externalPrivateNeighborFinset_subset_neighborFinset`.
- **Degree-class vertex counts**: `SimpleGraph.degreeEqFinset`, `SimpleGraph.mem_degreeEqFinset`,
  `SimpleGraph.countDegree`, `SimpleGraph.countDegree_def`, `SimpleGraph.Iso.countDegree_eq`,
  `SimpleGraph.sum_countDegree_eq_card`, `SimpleGraph.countDegree_eq_card_of_isRegularOfDegree`,
  `SimpleGraph.countDegree_eq_zero_of_isRegularOfDegree_of_ne`.
-/

public section

namespace SimpleGraph

/-! ### 1. Independent Dominating Supersets and Induced-Subgraph Decomposition -/

section IndepDominationExt

variable {V : Type*}

/-- Every independent finset of a finite graph extends to an independent dominating finset. -/
theorem exists_isIndepDominatingSet_finset_superset [Finite V] (G : SimpleGraph V)
    {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∃ S : Finset V, I ⊆ S ∧ G.IsIndepDominatingSet (S : Set V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have key : ∀ n (J : Finset V), Fintype.card V - J.card = n → G.IsIndepSet (J : Set V) →
      ∃ S : Finset V, J ⊆ S ∧ G.IsIndepDominatingSet (S : Set V) := by
    intro n
    induction n with
    | zero =>
      intro J hn hJ
      have hcard : J.card = Fintype.card V := by have := J.card_le_univ; omega
      have hJuniv : J = Finset.univ := Finset.eq_univ_of_card J hcard
      exact ⟨J, Finset.Subset.rfl, hJ, isDominatingSet_iff.mpr fun u ↦ Or.inl (by simp [hJuniv])⟩
    | succ n ih =>
      intro J hn hJ
      by_cases hdom : G.IsDominatingSet (J : Set V)
      · exact ⟨J, Finset.Subset.rfl, hJ, hdom⟩
      · simp only [isDominatingSet_iff, not_forall, not_or, not_exists, not_and] at hdom
        obtain ⟨u, huJ, hno⟩ := hdom
        have hJu : G.IsIndepSet ((insert u J : Finset V) : Set V) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact (hxy rfl).elim
          · exact hno y hy
          · exact fun h ↦ hno x hx h.symm
          · exact hJ hx hy hxy
        have hcard : Fintype.card V - (insert u J).card = n := by
          rw [Finset.card_insert_of_notMem huJ]
          have := J.card_le_univ
          omega
        obtain ⟨S, hsub, hS⟩ := ih (insert u J) hcard hJu
        exact ⟨S, (Finset.subset_insert u J).trans hsub, hS⟩
  exact key (Fintype.card V - I.card) I rfl hI

/-- Every independent set of a finite graph extends to an independent dominating set. -/
theorem exists_isIndepDominatingSet_superset [Finite V] (G : SimpleGraph V) {I : Set V}
    (hI : G.IsIndepSet I) : ∃ S : Set V, I ⊆ S ∧ G.IsIndepDominatingSet S := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let If : Finset V := I.toFinset
  have hIf : G.IsIndepSet (If : Set V) := by simpa [If] using hI
  obtain ⟨S, hsub, hS⟩ := G.exists_isIndepDominatingSet_finset_superset hIf
  exact ⟨(S : Set V), fun x hx ↦ hsub (Set.mem_toFinset.mpr hx), hS⟩

/-- If a vertex set `A` has no edges to its complement `Aᶜ`, then
$i(G) = i(G[A]) + i(G[A^c])$. -/
theorem indepDominationNumber_eq_induce_add_induce_compl [Finite V] (G : SimpleGraph V)
    (A : Set V) (hcut : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v) :
    G.indepDominationNumber =
      (G.induce A).indepDominationNumber + (G.induce Aᶜ).indepDominationNumber := by
  classical
  let e : V ≃ A ⊕ ↑Aᶜ :=
    { toFun := fun x ↦ if h : x ∈ A then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by by_cases h : x ∈ A <;> simp [h]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · have hx' : x ∉ A := hx
          simp [hx'] }
  have hiso : G ≃g (G.induce A ⊕g G.induce Aᶜ) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
        · simp [e, hu, hv]
        · have : ¬ G.Adj u v := hcut u hu v hv
          simp [e, hu, hv, this]
        · have : ¬ G.Adj u v := fun h ↦ hcut v hv u hu h.symm
          simp [e, hu, hv, this]
        · simp [e, hu, hv] }
  rw [hiso.indepDominationNumber_eq, indepDominationNumber_sum]

/-- Deleting the closed neighborhood of an independent set `S` satisfies
$i(G) \le |S| + i(G - N[S])$. -/
theorem indepDominationNumber_le_add_induce_compl_setClosedNeighborSet [Finite V]
    (G : SimpleGraph V) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.indepDominationNumber ≤
      S.card + (G.induce (G.setClosedNeighborSet (S : Set V))ᶜ).indepDominationNumber := by
  classical
  let U : Set V := G.setClosedNeighborSet (S : Set V)
  obtain ⟨S', hS', hcard'⟩ :=
    (G.induce Uᶜ).exists_isIndepDominatingSet_card_eq_indepDominationNumber
  let T : Finset V := S ∪ S'.map (Function.Embedding.subtype _)
  have hdisj : Disjoint S (S'.map (Function.Embedding.subtype _)) := by
    rw [Finset.disjoint_left]
    intro v hv hmem
    rcases Finset.mem_map.mp hmem with ⟨x, _, rfl⟩
    exact x.2 ((G.mem_setClosedNeighborSet (S : Set V) x.1).mpr (Or.inl hv))
  have hTind : G.IsIndepSet (T : Set V) := by
    intro u hu v hv huv hadj
    simp only [T, Finset.coe_union, Finset.coe_map, Function.Embedding.coe_subtype,
      Set.mem_union, Finset.mem_coe, Set.mem_image] at hu hv
    rcases hu with hu | ⟨u', hu', rfl⟩ <;> rcases hv with hv | ⟨v', hv', rfl⟩
    · exact hS hu hv huv hadj
    · exact v'.2 ((G.mem_setClosedNeighborSet (S : Set V) v'.1).mpr (Or.inr ⟨u, hu, hadj⟩))
    · exact u'.2 ((G.mem_setClosedNeighborSet (S : Set V) u'.1).mpr (Or.inr ⟨v, hv, hadj.symm⟩))
    · exact hS'.isIndepSet hu' hv' (fun h ↦ huv (congrArg Subtype.val h)) hadj
  have hTdom : G.IsDominatingSet (T : Set V) := by
    refine isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ ?_
    simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coe_subtype, not_or, not_exists, not_and] at hw
    by_cases hwU : w ∈ U
    · rcases (G.mem_setClosedNeighborSet (S : Set V) w).mp hwU with hwS | ⟨v, hvS, hadj⟩
      · exact (hw.1 hwS).elim
      · exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hvS), hadj.symm⟩
    · let w' : ↑Uᶜ := ⟨w, hwU⟩
      have hw' : w' ∉ S' := fun h ↦ hw.2 w' h rfl
      obtain ⟨v', hv', hadj⟩ := (isDominatingSet_iff.mp hS'.isDominatingSet w').resolve_left hw'
      exact ⟨v'.1, Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨v', hv', rfl⟩)), hadj⟩
  have hle := G.indepDominationNumber_le_of_isIndepDominatingSet ⟨hTind, hTdom⟩
  have hTcard : T.card = S.card + S'.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map]
  have hle' : G.indepDominationNumber ≤ S.card + S'.card := hTcard ▸ hle
  simpa [U, hcard'] using hle'

end IndepDominationExt

/-! ### 2. External Private Neighborhoods -/

section ExternalPrivateNeighborhood

variable {V W : Type*}

/-- The **$X$-external private neighborhood** of `v` in `G`:
$\mathrm{epn}(v, X) = \{u \in V \setminus X \mid N_G[u] \cap X = \{v\}\}$. -/
def externalPrivateNeighborSet (G : SimpleGraph V) (v : V) (X : Set V) : Set V :=
  {u : V | u ∉ X ∧ G.closedNeighborSet u ∩ X = {v}}

lemma externalPrivateNeighborSet_def (G : SimpleGraph V) (v : V) (X : Set V) :
    G.externalPrivateNeighborSet v X =
      {u : V | u ∉ X ∧ G.closedNeighborSet u ∩ X = {v}} := by rfl

@[simp, grind =]
lemma mem_externalPrivateNeighborSet (G : SimpleGraph V) (v : V) (X : Set V) (u : V) :
    u ∈ G.externalPrivateNeighborSet v X ↔ u ∉ X ∧ G.closedNeighborSet u ∩ X = {v} := by rfl

/-- Characterization of `externalPrivateNeighborSet` in terms of adjacency to `X`. -/
theorem mem_externalPrivateNeighborSet_iff (G : SimpleGraph V) (v : V) (X : Set V) (u : V) :
    u ∈ G.externalPrivateNeighborSet v X ↔
      u ∉ X ∧ v ∈ X ∧ G.Adj u v ∧ ∀ w ∈ X, G.Adj u w → w = v := by
  rw [mem_externalPrivateNeighborSet]
  constructor
  · rintro ⟨huX, hinter⟩
    have hvmem : v ∈ G.closedNeighborSet u ∩ X := hinter ▸ Set.mem_singleton v
    refine ⟨huX, hvmem.2, ?_, fun w hwX hadj ↦ ?_⟩
    · rcases (G.mem_closedNeighborSet u v).mp hvmem.1 with rfl | hadj
      · exact (huX hvmem.2).elim
      · exact hadj
    · have hwmem : w ∈ G.closedNeighborSet u ∩ X :=
        ⟨(G.mem_closedNeighborSet u w).mpr (.inr hadj), hwX⟩
      exact Set.mem_singleton_iff.mp (hinter ▸ hwmem)
  · rintro ⟨huX, hvX, huv, huniq⟩
    refine ⟨huX, Set.Subset.antisymm ?_ ?_⟩
    · rintro w ⟨hwN, hwX⟩
      rcases (G.mem_closedNeighborSet u w).mp hwN with rfl | hadj
      · exact (huX hwX).elim
      · exact Set.mem_singleton_iff.mp (by rw [Set.mem_singleton_iff]; exact huniq w hwX hadj)
    · rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact ⟨(G.mem_closedNeighborSet u v).mpr (.inr huv), hvX⟩

lemma externalPrivateNeighborSet_subset_neighborSet (G : SimpleGraph V) (v : V) (X : Set V) :
    G.externalPrivateNeighborSet v X ⊆ G.neighborSet v := fun _ hu ↦
  ((G.mem_externalPrivateNeighborSet_iff v X _).mp hu).2.2.1.symm

lemma externalPrivateNeighborSet_subset_compl (G : SimpleGraph V) (v : V) (X : Set V) :
    G.externalPrivateNeighborSet v X ⊆ Xᶜ := fun _ hu ↦
  ((G.mem_externalPrivateNeighborSet_iff v X _).mp hu).1

lemma externalPrivateNeighborSet_eq_empty_of_notMem (G : SimpleGraph V) {v : V} {X : Set V}
    (hv : v ∉ X) : G.externalPrivateNeighborSet v X = ∅ := by
  ext u
  rw [mem_externalPrivateNeighborSet_iff]
  simp [hv]

lemma Iso.image_externalPrivateNeighborSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (v : V) (X : Set V) :
    e '' G.externalPrivateNeighborSet v X = H.externalPrivateNeighborSet (e v) (e '' X) := by
  ext y
  obtain ⟨u, rfl⟩ := e.surjective y
  simp only [Set.mem_image, e.apply_eq_iff_eq, exists_eq_right]
  rw [G.mem_externalPrivateNeighborSet_iff, H.mem_externalPrivateNeighborSet_iff]
  constructor
  · rintro ⟨huX, hvX, huv, huniq⟩
    refine ⟨fun ⟨u', hu', h⟩ ↦ huX (e.injective h ▸ hu'), ⟨v, hvX, rfl⟩,
      e.map_adj_iff.mpr huv, fun w hw hadj ↦ ?_⟩
    rcases hw with ⟨w', hw', rfl⟩
    exact congrArg e (huniq w' hw' (e.map_adj_iff.mp hadj))
  · rintro ⟨huX, hvX, huv, huniq⟩
    refine ⟨fun hu ↦ huX ⟨u, hu, rfl⟩, ?_, e.map_adj_iff.mp huv, fun w hw hadj ↦ ?_⟩
    · rcases hvX with ⟨v', hv', hv'v⟩
      exact e.injective hv'v ▸ hv'
    · exact e.injective (huniq (e w) ⟨w, hw, rfl⟩ (e.map_adj_iff.mpr hadj))

/-- The $X$-external private neighborhood finset of `v` in a finite graph `G`. -/
noncomputable def externalPrivateNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V)
    (X : Finset V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ u ∈ G.externalPrivateNeighborSet v (X : Set V)

@[simp, norm_cast]
lemma coe_externalPrivateNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) (X : Finset V) :
    (G.externalPrivateNeighborFinset v X : Set V) = G.externalPrivateNeighborSet v (X : Set V) := by
  classical ext u; simp [externalPrivateNeighborFinset]

@[simp, grind =]
lemma mem_externalPrivateNeighborFinset [Fintype V] (G : SimpleGraph V) (v : V) (X : Finset V)
    (u : V) :
    u ∈ G.externalPrivateNeighborFinset v X ↔ u ∈ G.externalPrivateNeighborSet v (X : Set V) := by
  classical simp [externalPrivateNeighborFinset]

lemma externalPrivateNeighborFinset_subset_neighborFinset [Fintype V] (G : SimpleGraph V)
    (v : V) (X : Finset V) [Fintype (G.neighborSet v)] :
    G.externalPrivateNeighborFinset v X ⊆ G.neighborFinset v := fun u hu ↦ by
  rw [mem_neighborFinset]
  exact G.externalPrivateNeighborSet_subset_neighborSet v (X : Set V)
    ((G.mem_externalPrivateNeighborFinset v X u).mp hu)

end ExternalPrivateNeighborhood

/-! ### 3. Degree-Class Vertex Counts -/

section DegreeCount

variable {V W : Type*}

/-- The finset of vertices of degree `k` in `G`. -/
noncomputable def degreeEqFinset [Fintype V] (G : SimpleGraph V) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.degree v = k

@[simp, grind =]
lemma mem_degreeEqFinset [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V)
    [Fintype (G.neighborSet v)] :
    v ∈ G.degreeEqFinset k ↔ G.degree v = k := by
  classical
  simp only [degreeEqFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  convert Iff.rfl

/-- The number $n_k(G)$ of vertices of degree `k` in a finite graph `G`. -/
noncomputable def countDegree [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.degreeEqFinset k).card

lemma countDegree_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.countDegree k = (G.degreeEqFinset k).card := by rfl

lemma Iso.countDegree_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : G.countDegree k = H.countDegree k := by
  classical
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h) ?_
  · rw [mem_degreeEqFinset] at hv ⊢
    simpa [e.degree_eq v] using hv
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [mem_degreeEqFinset] at hw ⊢
    have := e.degree_eq (e.symm w)
    rw [e.apply_symm_apply] at this
    exact this.symm.trans hw

/-- Partitioning `V` by vertex degree when every vertex has degree at most `d`. -/
theorem sum_countDegree_eq_card [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ}
    (hmax : ∀ v : V, G.degree v ≤ d) :
    ∑ k ∈ Finset.range (d + 1), G.countDegree k = Fintype.card V := by
  classical
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun v ↦ G.degree v)
    (t := Finset.range (d + 1)) fun v _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hmax v))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [countDegree_def]
  congr 1
  ext v
  simp [mem_degreeEqFinset]

theorem countDegree_eq_card_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.countDegree d = Fintype.card V := by
  have h : G.degreeEqFinset d = Finset.univ := by
    ext v; simp [mem_degreeEqFinset, hreg.degree_eq v]
  rw [countDegree_def, h, Finset.card_univ]

theorem countDegree_eq_zero_of_isRegularOfDegree_of_ne [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hne : k ≠ d) :
    G.countDegree k = 0 := by
  have h : G.degreeEqFinset k = ∅ := by
    ext v; simp [mem_degreeEqFinset, hreg.degree_eq v, Ne.symm hne]
  rw [countDegree_def, h, Finset.card_empty]

end DegreeCount

end SimpleGraph
