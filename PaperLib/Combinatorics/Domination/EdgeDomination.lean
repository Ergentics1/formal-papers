module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Hall

import Mathlib.Combinatorics.Hall.Basic

/-!
# Edge Domination, Maximal Matchings, and Bipartite Matching Criteria

Reusable theory of edge dominating sets, the edge domination number, maximal matchings and
the Yannakakis–Gavril characterization, bipartite edge-domination bounds, and Hall-based bipartite
matching criteria (the biregular matching lemma and Ehrenborg's unbiased marriage theorem) on
canonical Mathlib `SimpleGraph` carriers.

Note: inclusion-maximal matchings are formulated using Mathlib's `Maximal G.IsMatchingSet M`, which
is definitionally equal to `SimpleGraph.IsMaximalMatchingSet` in
`PaperLib.Combinatorics.SimpleGraph.DiamCritical`, avoiding duplicate declarations while keeping
lightweight imports.

## Main declarations

- **Edge dominating sets**: `SimpleGraph.IsEdgeDominatingSet`,
  `SimpleGraph.isEdgeDominatingSet_def`, `SimpleGraph.isEdgeDominatingSet_iff`,
  `SimpleGraph.isEdgeDominatingSet_edgeSet`, `SimpleGraph.isEdgeDominatingSet_empty_iff`,
  `SimpleGraph.IsEdgeDominatingSet.mono`, `SimpleGraph.Iso.isEdgeDominatingSet_image_iff`,
  `SimpleGraph.isEdgeDominatingSet_iff_isDominatingSet_lineGraph`,
  `SimpleGraph.exists_isEdgeDominatingSet_nontrivial`,
  `SimpleGraph.exists_not_isEdgeDominatingSet_nontrivial`.
- **Edge domination number**: `SimpleGraph.edgeDominationNumber`,
  `SimpleGraph.edgeDominationNumber_def`,
  `SimpleGraph.exists_isEdgeDominatingSet_card_eq_edgeDominationNumber`,
  `SimpleGraph.edgeDominationNumber_le_of_isEdgeDominatingSet`,
  `SimpleGraph.edgeDominationNumber_eq_dominationNumber_lineGraph`,
  `SimpleGraph.edgeDominationNumber_bot`, `SimpleGraph.edgeDominationNumber_eq_zero_iff`,
  `SimpleGraph.Iso.edgeDominationNumber_eq`,
  `SimpleGraph.edgeDominationNumber_completeGraph_fin_three`,
  `SimpleGraph.edgeDominationNumber_completeBipartiteGraph_fin_two`.
- **Maximal matchings and Yannakakis–Gavril**:
  `SimpleGraph.maximal_isMatchingSet_iff_forall_insert`,
  `SimpleGraph.maximal_isMatchingSet_empty_iff`,
  `SimpleGraph.isMaximalMatchingSet_iff_isMatchingSet_and_isEdgeDominatingSet`,
  `SimpleGraph.exists_isMaximalMatchingSet_card_le_of_isEdgeDominatingSet`,
  `SimpleGraph.edgeDominationNumber_eq_sInf_isMaximalMatchingSet`,
  `SimpleGraph.isMaximalMatchingSet_of_bipartite_inj`,
  `SimpleGraph.isEdgeDominatingSet_of_bipartite_inj`,
  `SimpleGraph.edgeDominationNumber_le_of_bipartite_inj`,
  `SimpleGraph.isMaximalMatchingSet_of_bipartite_bijection`,
  `SimpleGraph.edgeDominationNumber_le_of_bipartite_bijection`.
- **Bipartite matching criteria**: `SimpleGraph.exists_inj_of_biregular`,
  `SimpleGraph.exists_equiv_of_biregular`, `SimpleGraph.exists_equiv_of_regular_bipartite`.
- **Ehrenborg's unbiased marriage theorem**: `SimpleGraph.exists_equiv_of_hall_half`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Edge Dominating Sets -/

section EdgeDomination

variable {V W : Type*}

/-- A set of unordered vertex pairs `Γ : Set (Sym2 V)` is an **edge dominating set** of `G` if
every element of `Γ` is an edge of `G` and every edge of `G` shares at least one endpoint with
some edge in `Γ`. -/
def IsEdgeDominatingSet (G : SimpleGraph V) (Γ : Set (Sym2 V)) : Prop :=
  Γ ⊆ G.edgeSet ∧ ∀ e ∈ G.edgeSet, ∃ e' ∈ Γ, ∃ v : V, v ∈ e ∧ v ∈ e'

lemma isEdgeDominatingSet_def (G : SimpleGraph V) (Γ : Set (Sym2 V)) :
    G.IsEdgeDominatingSet Γ =
      (Γ ⊆ G.edgeSet ∧ ∀ e ∈ G.edgeSet, ∃ e' ∈ Γ, ∃ v : V, v ∈ e ∧ v ∈ e') := rfl

lemma isEdgeDominatingSet_iff (G : SimpleGraph V) (Γ : Set (Sym2 V)) :
    G.IsEdgeDominatingSet Γ ↔
      Γ ⊆ G.edgeSet ∧ ∀ e ∈ G.edgeSet, ∃ e' ∈ Γ, ∃ v : V, v ∈ e ∧ v ∈ e' := Iff.rfl

@[simp]
lemma isEdgeDominatingSet_edgeSet (G : SimpleGraph V) : G.IsEdgeDominatingSet G.edgeSet := by
  refine ⟨Set.Subset.rfl, fun e he ↦ ⟨e, he, ?_⟩⟩
  induction e using Sym2.ind with | _ a b => exact ⟨a, by simp, by simp⟩

@[simp]
lemma isEdgeDominatingSet_empty_iff (G : SimpleGraph V) : G.IsEdgeDominatingSet ∅ ↔ G = ⊥ := by
  refine ⟨fun h ↦ edgeSet_eq_empty.mp (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_),
    fun h ↦ h ▸ ⟨Set.empty_subset _, fun e he ↦ by simp at he⟩⟩
  obtain ⟨_, hmem, _⟩ := h.2 e he
  exact hmem

lemma IsEdgeDominatingSet.mono {G : SimpleGraph V} {Γ Δ : Set (Sym2 V)}
    (hΓ : G.IsEdgeDominatingSet Γ) (hΓΔ : Γ ⊆ Δ) (hΔ : Δ ⊆ G.edgeSet) :
    G.IsEdgeDominatingSet Δ :=
  ⟨hΔ, fun e he ↦ let ⟨e', he', hv⟩ := hΓ.2 e he; ⟨e', hΓΔ he', hv⟩⟩

private lemma isEdgeDominatingSet_image_imp {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {Γ : Set (Sym2 V)} (hΓ : G.IsEdgeDominatingSet Γ) :
    H.IsEdgeDominatingSet (Sym2.map e '' Γ) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact e.map_mem_edgeSet_iff.mpr (hΓ.1 hx), fun f hf ↦ ?_⟩
  have hf₀ : Sym2.map e.symm f ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr hf
  obtain ⟨e', he', v, hvf₀, hve'⟩ := hΓ.2 _ hf₀
  refine ⟨Sym2.map e e', ⟨e', he', rfl⟩, e v, ?_, Sym2.mem_map.mpr ⟨v, hve', rfl⟩⟩
  have hfeq : Sym2.map e (Sym2.map e.symm f) = f := by
    rw [Sym2.map_map]; simp
  exact hfeq ▸ Sym2.mem_map.mpr ⟨v, hvf₀, rfl⟩

lemma Iso.isEdgeDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (Γ : Set (Sym2 V)) : H.IsEdgeDominatingSet (Sym2.map e '' Γ) ↔ G.IsEdgeDominatingSet Γ := by
  refine ⟨fun h ↦ ?_, isEdgeDominatingSet_image_imp e⟩
  have heq : Sym2.map e.symm '' (Sym2.map e '' Γ) = Γ := by
    rw [Set.image_image]; ext x; simp [Sym2.map_map, e.symm_apply_apply]
  simpa [heq] using isEdgeDominatingSet_image_imp e.symm h

/-- A set of edges `Γ : Set G.edgeSet` is an edge dominating set of `G` if and only if it is a
vertex dominating set of the line graph `G.lineGraph`. -/
theorem isEdgeDominatingSet_iff_isDominatingSet_lineGraph (G : SimpleGraph V) (Γ : Set G.edgeSet) :
    G.IsEdgeDominatingSet (Subtype.val '' Γ) ↔ G.lineGraph.IsDominatingSet Γ := by
  rw [isEdgeDominatingSet_iff, isDominatingSet_iff]
  refine ⟨fun ⟨_, hdom⟩ u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_,
    fun hdom ↦ ⟨Subtype.coe_image_subset G.edgeSet Γ, fun e he ↦ ?_⟩⟩
  · obtain ⟨_, ⟨w, hw, rfl⟩, v, hvu, hvw⟩ := hdom u.1 u.2
    exact ⟨w, hw, lineGraph_adj_iff_exists.mpr ⟨fun h ↦ hu (h ▸ hw), v, hvu, hvw⟩⟩
  · rcases hdom ⟨e, he⟩ with hu | ⟨w, hw, hadj⟩
    · refine ⟨e, ⟨⟨e, he⟩, hu, rfl⟩, ?_⟩
      induction e using Sym2.ind with | _ a b => exact ⟨a, by simp, by simp⟩
    · obtain ⟨_, v, hve, hvw⟩ := lineGraph_adj_iff_exists.mp hadj
      exact ⟨w.1, ⟨w, hw, rfl⟩, v, hve, hvw⟩

/-- Positive witness for `SimpleGraph.IsEdgeDominatingSet`: the full edge set of `⊤` on a
nontrivial type is nonempty and edge-dominates `⊤`. -/
theorem exists_isEdgeDominatingSet_nontrivial [Nontrivial V] :
    ∃ Γ : Set (Sym2 V), Γ.Nonempty ∧ (⊤ : SimpleGraph V).IsEdgeDominatingSet Γ := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨(⊤ : SimpleGraph V).edgeSet, ⟨s(u, v), by simpa using huv⟩,
    (⊤ : SimpleGraph V).isEdgeDominatingSet_edgeSet⟩

/-- Negative witness for `SimpleGraph.IsEdgeDominatingSet`: the empty set is a subset of the edge
set of `⊤` on a nontrivial type that fails to edge-dominate `⊤`. -/
theorem exists_not_isEdgeDominatingSet_nontrivial [Nontrivial V] :
    ∃ Γ : Set (Sym2 V), Γ ⊆ (⊤ : SimpleGraph V).edgeSet ∧
      ¬ (⊤ : SimpleGraph V).IsEdgeDominatingSet Γ := by
  refine ⟨∅, Set.empty_subset _, ?_⟩
  rw [isEdgeDominatingSet_empty_iff]
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  intro h
  have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  rw [h] at hadj
  exact hadj

end EdgeDomination

/-! ### 2. Edge Domination Number -/

section EdgeDominationNumber

variable {V W : Type*}

/-- The **edge domination number** $\gamma'(G)$ of a finite graph `G`: the minimum cardinality of
an edge dominating set in `G`. Because the full edge finset always edge-dominates `G`, the infimum
is taken over a nonempty set of natural numbers. -/
noncomputable def edgeDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ Γ : Finset (Sym2 V), G.IsEdgeDominatingSet (Γ : Set (Sym2 V)) ∧ Γ.card = k}

lemma edgeDominationNumber_def (G : SimpleGraph V) :
    G.edgeDominationNumber =
      sInf {k : ℕ | ∃ Γ : Finset (Sym2 V), G.IsEdgeDominatingSet (Γ : Set (Sym2 V)) ∧ Γ.card = k} :=
  rfl

/-- Every finite graph admits an edge dominating finset achieving its edge domination number. -/
theorem exists_isEdgeDominatingSet_card_eq_edgeDominationNumber [Finite V] (G : SimpleGraph V) :
    ∃ Γ : Finset (Sym2 V),
      G.IsEdgeDominatingSet (Γ : Set (Sym2 V)) ∧ Γ.card = G.edgeDominationNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rw [edgeDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ Γ : Finset (Sym2 V), G.IsEdgeDominatingSet (Γ : Set (Sym2 V)) ∧ Γ.card = k})
    ⟨G.edgeFinset.card, G.edgeFinset, by simp [coe_edgeFinset], rfl⟩

lemma edgeDominationNumber_le_of_isEdgeDominatingSet {G : SimpleGraph V}
    {Γ : Finset (Sym2 V)} (hΓ : G.IsEdgeDominatingSet (Γ : Set (Sym2 V))) :
    G.edgeDominationNumber ≤ Γ.card := by
  rw [edgeDominationNumber_def]
  exact Nat.sInf_le ⟨Γ, hΓ, rfl⟩

/-- The edge domination number of a finite graph equals the vertex domination number of its line
graph. -/
theorem edgeDominationNumber_eq_dominationNumber_lineGraph (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeDominationNumber = G.lineGraph.dominationNumber := by
  classical
  rw [edgeDominationNumber_def, dominationNumber_def]
  congr 1; ext k
  refine ⟨fun ⟨Γ, hΓ, hcard⟩ ↦ ?_, fun ⟨S, hS, hcard⟩ ↦ ?_⟩
  · let S : Finset G.edgeSet := Γ.preimage Subtype.val Subtype.val_injective.injOn
    have hmap : S.map (Function.Embedding.subtype _) = Γ := by
      ext e
      simp only [S, Finset.mem_map, Finset.mem_preimage, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun he ↦ ⟨hΓ.1 he, he⟩⟩
    have hcoe : Subtype.val '' (S : Set G.edgeSet) = (Γ : Set (Sym2 V)) := by
      simpa [Finset.coe_map] using congrArg (fun A : Finset (Sym2 V) ↦ (A : Set (Sym2 V))) hmap
    refine ⟨S, (G.isEdgeDominatingSet_iff_isDominatingSet_lineGraph (S : Set G.edgeSet)).mp
      (hcoe.symm ▸ hΓ), ?_⟩
    simpa [← hcard, Finset.card_map] using congrArg Finset.card hmap
  · refine ⟨S.map (Function.Embedding.subtype _), ?_, by simpa using hcard⟩
    simpa [Finset.coe_map] using
      (G.isEdgeDominatingSet_iff_isDominatingSet_lineGraph (S : Set G.edgeSet)).mpr hS

@[simp]
lemma edgeDominationNumber_bot : (⊥ : SimpleGraph V).edgeDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero
    ((⊥ : SimpleGraph V).edgeDominationNumber_le_of_isEdgeDominatingSet (Γ := ∅) (by simp))

@[grind =]
lemma edgeDominationNumber_eq_zero_iff [Finite V] (G : SimpleGraph V) :
    G.edgeDominationNumber = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ edgeDominationNumber_bot⟩
  obtain ⟨Γ, hΓ, hcard⟩ := G.exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
  have hΓ0 : Γ = ∅ := Finset.card_eq_zero.mp (hcard.trans h)
  rw [hΓ0, Finset.coe_empty, isEdgeDominatingSet_empty_iff] at hΓ
  exact hΓ

lemma Iso.edgeDominationNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeDominationNumber = H.edgeDominationNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [G.edgeDominationNumber_eq_dominationNumber_lineGraph,
    H.edgeDominationNumber_eq_dominationNumber_lineGraph]
  exact e.lineGraph.dominationNumber_eq

/-- Concrete value: the complete graph $K_3$ has edge domination number `1`. -/
theorem edgeDominationNumber_completeGraph_fin_three :
    (completeGraph (Fin 3)).edgeDominationNumber = 1 := by
  have hle : (completeGraph (Fin 3)).edgeDominationNumber ≤ 1 := by
    refine (completeGraph (Fin 3)).edgeDominationNumber_le_of_isEdgeDominatingSet
      (Γ := {s((0 : Fin 3), (1 : Fin 3))}) ?_
    refine ⟨by simp, fun e he ↦ ?_⟩
    induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := by simpa [completeGraph_eq_top] using he
    refine ⟨s((0 : Fin 3), (1 : Fin 3)), by simp, ?_⟩
    fin_cases a <;> fin_cases b <;> simp_all
  have hne : (completeGraph (Fin 3)).edgeDominationNumber ≠ 0 := by
    rw [ne_eq, edgeDominationNumber_eq_zero_iff]
    intro h
    have hadj : (completeGraph (Fin 3)).Adj 0 1 := by simp [completeGraph_eq_top]
    rw [h] at hadj
    exact hadj
  omega

/-- Concrete value: the complete bipartite graph $K_{2,2}$ has edge domination number `2`. -/
theorem edgeDominationNumber_completeBipartiteGraph_fin_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).edgeDominationNumber = 2 := by
  let G := completeBipartiteGraph (Fin 2) (Fin 2)
  have hle : G.edgeDominationNumber ≤ 2 := by
    let e₀ : Sym2 (Fin 2 ⊕ Fin 2) := s(Sum.inl 0, Sum.inr 0)
    let e₁ : Sym2 (Fin 2 ⊕ Fin 2) := s(Sum.inl 1, Sum.inr 1)
    have hne : e₀ ≠ e₁ := by simp [e₀, e₁]
    have hdom : G.IsEdgeDominatingSet (({e₀, e₁} : Finset _) : Set _) := by
      refine ⟨?_, fun e he ↦ ?_⟩
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> simp [G, e₀, e₁]
      · induction e using Sym2.ind with | _ x y =>
        have hxy : G.Adj x y := he
        rcases x with i | j <;> rcases y with k | l
        · simp [G] at hxy
        · fin_cases i
          · exact ⟨e₀, by simp, Sum.inl 0, by simp, by simp [e₀]⟩
          · exact ⟨e₁, by simp, Sum.inl 1, by simp, by simp [e₁]⟩
        · fin_cases k
          · exact ⟨e₀, by simp, Sum.inl 0, by simp, by simp [e₀]⟩
          · exact ⟨e₁, by simp, Sum.inl 1, by simp, by simp [e₁]⟩
        · simp [G] at hxy
    have hcard : ({e₀, e₁} : Finset _).card = 2 := Finset.card_pair hne
    exact (G.edgeDominationNumber_le_of_isEdgeDominatingSet hdom).trans_eq hcard
  have hge : 2 ≤ G.edgeDominationNumber := by
    obtain ⟨Γ, hΓ, hcard⟩ := G.exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
    rw [← hcard]
    by_contra hlt
    have hle1 : Γ.card ≤ 1 := by omega
    rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨e, hsub⟩
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · rw [Finset.coe_empty, isEdgeDominatingSet_empty_iff] at hΓ
      have hadj : G.Adj (Sum.inl 0) (Sum.inr 0) := by simp [G]
      rw [hΓ] at hadj
      exact hadj
    · have he_mem : e ∈ G.edgeSet := hΓ.1 (by simp)
      induction e using Sym2.ind with | _ x y =>
      have hxy : G.Adj x y := he_mem
      rcases x with i | j <;> rcases y with k | l
      · simp [G] at hxy
      · have hopp : s(Sum.inl (1 - i), Sum.inr (1 - l)) ∈ G.edgeSet := by simp [G]
        obtain ⟨e', he', v, hv₁, hv₂⟩ := hΓ.2 _ hopp
        have he'eq : e' = s(Sum.inl i, Sum.inr l) := by simpa using he'
        rw [he'eq] at hv₂
        fin_cases i <;> fin_cases l <;>
          simp only [Sym2.mem_iff] at hv₁ hv₂ <;> rcases hv₁ with rfl | rfl <;> simp at hv₂
      · have hopp : s(Sum.inl (1 - k), Sum.inr (1 - j)) ∈ G.edgeSet := by simp [G]
        obtain ⟨e', he', v, hv₁, hv₂⟩ := hΓ.2 _ hopp
        have he'eq : e' = s(Sum.inr j, Sum.inl k) := by simpa using he'
        rw [he'eq] at hv₂
        fin_cases j <;> fin_cases k <;>
          simp only [Sym2.mem_iff] at hv₁ hv₂ <;> rcases hv₁ with rfl | rfl <;> simp at hv₂
      · simp [G] at hxy
  exact le_antisymm hle hge

end EdgeDominationNumber

/-! ### 3. Maximal Matchings and the Yannakakis–Gavril Characterization -/

section MaximalMatchingEdgeDomination

variable {V U W : Type*}

/-- A matching set `M` of `G` is inclusion-maximal if and only if no edge of `G` outside `M` can
be inserted into `M` while preserving the matching property. -/
theorem maximal_isMatchingSet_iff_forall_insert (G : SimpleGraph V) (M : Set (Sym2 V)) :
    Maximal G.IsMatchingSet M ↔
      G.IsMatchingSet M ∧ ∀ e ∈ G.edgeSet, G.IsMatchingSet (insert e M) → e ∈ M := by
  refine ⟨fun hM ↦ ⟨hM.prop, fun e _ hins ↦
    hM.le_of_ge hins (Set.subset_insert e M) (Set.mem_insert e M)⟩,
    fun ⟨hM, hins⟩ ↦ ⟨hM, fun M' hM' hsub e heM' ↦
      hins e (((G.isMatchingSet_iff M').mp hM').1 heM')
        (hM'.mono (Set.insert_subset heM' hsub))⟩⟩

@[simp]
lemma maximal_isMatchingSet_empty_iff (G : SimpleGraph V) :
    Maximal G.IsMatchingSet ∅ ↔ G = ⊥ := by
  rw [maximal_isMatchingSet_iff_forall_insert]
  refine ⟨fun ⟨_, hins⟩ ↦ edgeSet_eq_empty.mp (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
    hins e he (by simpa [isMatchingSet_singleton_iff] using he)),
    fun h ↦ h ▸ ⟨(⊥ : SimpleGraph V).isMatchingSet_empty, fun e he _ ↦ by simp at he⟩⟩

/-- A matching set `M` of `G` is inclusion-maximal if and only if it is both a matching set and an
edge dominating set of `G`. -/
theorem isMaximalMatchingSet_iff_isMatchingSet_and_isEdgeDominatingSet (G : SimpleGraph V)
    (M : Set (Sym2 V)) :
    Maximal G.IsMatchingSet M ↔ G.IsMatchingSet M ∧ G.IsEdgeDominatingSet M := by
  rw [maximal_isMatchingSet_iff_forall_insert, isEdgeDominatingSet_iff]
  refine ⟨fun ⟨hM, hins⟩ ↦ ⟨hM, ((G.isMatchingSet_iff M).mp hM).1, fun e he ↦ ?_⟩,
    fun ⟨hM, _, hdom⟩ ↦ ⟨hM, fun e he hM' ↦ ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hdisj : ∀ e' ∈ M, Disjoint (e : Set V) (e' : Set V) := fun e' he' ↦
      Set.disjoint_left.mpr fun v hve hve' ↦ hno e' he' v hve hve'
    have hM' : G.IsMatchingSet (insert e M) := by
      rw [isMatchingSet_iff]
      refine ⟨Set.insert_subset he ((G.isMatchingSet_iff M).mp hM).1, ?_⟩
      intro e₁ he₁ e₂ he₂ hne
      rcases Set.mem_insert_iff.mp he₁ with rfl | he₁M <;>
        rcases Set.mem_insert_iff.mp he₂ with rfl | he₂M
      · exact absurd rfl hne
      · exact hdisj e₂ he₂M
      · exact (hdisj e₁ he₁M).symm
      · exact ((G.isMatchingSet_iff M).mp hM).2 he₁M he₂M hne
    have heM : e ∈ M := hins e he hM'
    induction e using Sym2.ind with | _ a b => exact hno s(a, b) heM a (by simp) (by simp)
  · obtain ⟨e', he', v, hve, hve'⟩ := hdom e he
    by_contra he_notMem
    have hne : e ≠ e' := fun h ↦ he_notMem (h ▸ he')
    exact Set.disjoint_left.mp
      (((G.isMatchingSet_iff (insert e M)).mp hM').2
        (Set.mem_insert e M) (Set.mem_insert_of_mem e he') hne) hve hve'

private noncomputable def nonIsolatedEdges (Γ : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical exact Γ.filter fun e ↦ ∃ e' ∈ Γ, e' ≠ e ∧ ∃ v : V, v ∈ e ∧ v ∈ e'

private lemma mem_nonIsolatedEdges {Γ : Finset (Sym2 V)} {e : Sym2 V} :
    e ∈ nonIsolatedEdges Γ ↔ e ∈ Γ ∧ ∃ e' ∈ Γ, e' ≠ e ∧ ∃ v : V, v ∈ e ∧ v ∈ e' := by
  classical simp [nonIsolatedEdges]

private lemma yannakakis_gavril_step {G : SimpleGraph V} {Γ : Finset (Sym2 V)}
    (hΓ : G.IsEdgeDominatingSet (Γ : Set (Sym2 V)))
    (hnot : ¬ G.IsMatchingSet (Γ : Set (Sym2 V))) :
    ∃ Γ' : Finset (Sym2 V), G.IsEdgeDominatingSet (Γ' : Set (Sym2 V)) ∧
      Γ'.card ≤ Γ.card ∧ (nonIsolatedEdges Γ').card < (nonIsolatedEdges Γ).card := by
  classical
  have hnot_pair : ¬ (Γ : Set (Sym2 V)).Pairwise fun e₁ e₂ ↦ Disjoint (e₁ : Set V) (e₂ : Set V) :=
    fun hp ↦ hnot ((G.isMatchingSet_iff (Γ : Set (Sym2 V))).mpr ⟨hΓ.1, hp⟩)
  simp only [Set.Pairwise, Set.disjoint_left, SetLike.mem_coe, not_forall, exists_prop,
    not_not] at hnot_pair
  obtain ⟨e₁, he₁, e₂, he₂, hne, v, hve₁, hve₂⟩ := hnot_pair
  have he₂_ni : e₂ ∈ nonIsolatedEdges Γ :=
    mem_nonIsolatedEdges.mpr ⟨he₂, e₁, he₁, hne, v, hve₂, hve₁⟩
  let Γ' : Finset (Sym2 V) := Γ.erase e₂
  have hΓ'_sub : (Γ' : Set (Sym2 V)) ⊆ G.edgeSet :=
    (Finset.coe_subset.mpr (Finset.erase_subset e₂ Γ)).trans hΓ.1
  by_cases hdom' : G.IsEdgeDominatingSet (Γ' : Set (Sym2 V))
  · refine ⟨Γ', hdom', Finset.card_erase_le, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx ↦ ?_, fun heq ↦ (Finset.notMem_erase e₂ Γ)
        (mem_nonIsolatedEdges.mp (heq ▸ he₂_ni)).1⟩)⟩
    obtain ⟨hxΓ', y, hyΓ', hne', u, hux, huy⟩ := mem_nonIsolatedEdges.mp hx
    exact mem_nonIsolatedEdges.mpr
      ⟨Finset.mem_of_mem_erase hxΓ', y, Finset.mem_of_mem_erase hyΓ', hne', u, hux, huy⟩
  · have hnot_dom' : ¬ ∀ e ∈ G.edgeSet, ∃ e' ∈ (Γ' : Set (Sym2 V)), ∃ u : V, u ∈ e ∧ u ∈ e' :=
      fun h ↦ hdom' ⟨hΓ'_sub, h⟩
    push Not at hnot_dom'
    obtain ⟨e₃, he₃_edge, he₃_disj⟩ := hnot_dom'
    have he₁Γ' : e₁ ∈ Γ' := Finset.mem_erase.mpr ⟨hne, he₁⟩
    have hv_not_e₃ : v ∉ e₃ := fun hv₃ ↦ he₃_disj e₁ (Finset.mem_coe.mpr he₁Γ') v hv₃ hve₁
    obtain ⟨e', he'Γ, z, hze₃, hze'⟩ := hΓ.2 e₃ he₃_edge
    have he'_eq : e' = e₂ := by
      by_contra hne₂
      exact he₃_disj e' (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne₂, he'Γ⟩)) z hze₃ hze'
    rw [he'_eq] at hze'
    have he₂_eq : e₂ = s(v, z) := by
      induction e₂ using Sym2.ind with | _ a b =>
      rcases Sym2.mem_iff.mp hve₂ with rfl | rfl <;> rcases Sym2.mem_iff.mp hze' with rfl | rfl
      · exact absurd hze₃ hv_not_e₃
      · rfl
      · exact Sym2.eq_swap
      · exact absurd hze₃ hv_not_e₃
    have he₃_not_Γ' : e₃ ∉ Γ' := fun h ↦ he₃_disj e₃ (Finset.mem_coe.mpr h) z hze₃ hze₃
    have he₂_ne_e₃ : e₂ ≠ e₃ := fun h ↦ hv_not_e₃ (h ▸ hve₂)
    let Γ'' : Finset (Sym2 V) := insert e₃ Γ'
    have hdom'' : G.IsEdgeDominatingSet (Γ'' : Set (Sym2 V)) := by
      refine ⟨Finset.coe_insert e₃ Γ' ▸ Set.insert_subset he₃_edge hΓ'_sub, fun e he ↦ ?_⟩
      obtain ⟨f, hfΓ, u, hue, huf⟩ := hΓ.2 e he
      by_cases hfe₂ : f = e₂
      · rw [hfe₂, he₂_eq, Sym2.mem_iff] at huf
        rcases huf with rfl | rfl
        · exact ⟨e₁, Finset.mem_coe.mpr (Finset.mem_insert_of_mem he₁Γ'), u, hue, hve₁⟩
        · exact ⟨e₃, Finset.mem_coe.mpr (Finset.mem_insert_self e₃ Γ'), u, hue, hze₃⟩
      · exact ⟨f, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hfe₂, hfΓ⟩)),
          u, hue, huf⟩
    have hcard'' : Γ''.card = Γ.card := by
      rw [Finset.card_insert_of_notMem he₃_not_Γ', Finset.card_erase_add_one he₂]
    have hlt'' : (nonIsolatedEdges Γ'').card < (nonIsolatedEdges Γ).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
      · obtain ⟨hxΓ'', y, hyΓ'', hne', u, hux, huy⟩ := mem_nonIsolatedEdges.mp hx
        rcases Finset.mem_insert.mp hxΓ'' with rfl | hxΓ'
        · rcases Finset.mem_insert.mp hyΓ'' with rfl | hyΓ'
          · exact absurd rfl hne'
          · exact absurd huy (he₃_disj y (Finset.mem_coe.mpr hyΓ') u hux)
        · rcases Finset.mem_insert.mp hyΓ'' with rfl | hyΓ'
          · exact absurd hux (he₃_disj x (Finset.mem_coe.mpr hxΓ') u huy)
          · exact mem_nonIsolatedEdges.mpr
              ⟨Finset.mem_of_mem_erase hxΓ', y, Finset.mem_of_mem_erase hyΓ', hne', u, hux, huy⟩
      · have he₂_mem : e₂ ∈ Γ'' := (mem_nonIsolatedEdges.mp (heq ▸ he₂_ni)).1
        rcases Finset.mem_insert.mp he₂_mem with h | h
        · exact he₂_ne_e₃ h
        · exact (Finset.notMem_erase e₂ Γ) h
    exact ⟨Γ'', hdom'', hcard''.le, hlt''⟩

/-- **Yannakakis–Gavril theorem**: every finite edge dominating set `Γ` of a simple graph `G`
can be transformed into an inclusion-maximal matching `M` of `G` with `M.card ≤ Γ.card`. -/
theorem exists_isMaximalMatchingSet_card_le_of_isEdgeDominatingSet {G : SimpleGraph V}
    {Γ : Finset (Sym2 V)} (hΓ : G.IsEdgeDominatingSet (Γ : Set (Sym2 V))) :
    ∃ M : Finset (Sym2 V), Maximal G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card ≤ Γ.card := by
  suffices ∀ n : ℕ, ∀ Δ : Finset (Sym2 V), (nonIsolatedEdges Δ).card = n →
      G.IsEdgeDominatingSet (Δ : Set (Sym2 V)) →
      ∃ M : Finset (Sym2 V), Maximal G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card ≤ Δ.card from
    this (nonIsolatedEdges Γ).card Γ rfl hΓ
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Δ hn hΔ
    by_cases hM : G.IsMatchingSet (Δ : Set (Sym2 V))
    · exact ⟨Δ, (G.isMaximalMatchingSet_iff_isMatchingSet_and_isEdgeDominatingSet _).mpr ⟨hM, hΔ⟩,
        le_rfl⟩
    · obtain ⟨Δ', hΔ', hcard, hlt⟩ := yannakakis_gavril_step hΔ hM
      obtain ⟨M, hmax, hMcard⟩ := ih (nonIsolatedEdges Δ').card (hn ▸ hlt) Δ' rfl hΔ'
      exact ⟨M, hmax, hMcard.trans hcard⟩

/-- **Yannakakis–Gavril characterization of the edge domination number**: for every finite graph
`G`, $\gamma'(G)$ equals the minimum cardinality of an inclusion-maximal matching of `G`. -/
theorem edgeDominationNumber_eq_sInf_isMaximalMatchingSet [Finite V] (G : SimpleGraph V) :
    G.edgeDominationNumber =
      sInf {k : ℕ | ∃ M : Finset (Sym2 V),
        Maximal G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = k} := by
  let S : Set ℕ :=
    {k : ℕ | ∃ M : Finset (Sym2 V), Maximal G.IsMatchingSet (M : Set (Sym2 V)) ∧ M.card = k}
  obtain ⟨Γ, hΓ, hΓcard⟩ := G.exists_isEdgeDominatingSet_card_eq_edgeDominationNumber
  obtain ⟨M₀, hM₀, hM₀le⟩ := exists_isMaximalMatchingSet_card_le_of_isEdgeDominatingSet hΓ
  have hS_ne : S.Nonempty := ⟨M₀.card, M₀, hM₀, rfl⟩
  refine le_antisymm ?_ ((Nat.sInf_le (s := S) ⟨M₀, hM₀, rfl⟩).trans (hM₀le.trans hΓcard.le))
  refine le_csInf hS_ne ?_
  rintro k ⟨M, hM, rfl⟩
  exact G.edgeDominationNumber_le_of_isEdgeDominatingSet
    ((G.isMaximalMatchingSet_iff_isMatchingSet_and_isEdgeDominatingSet _).mp hM).2

/-- In a bipartite graph on `U ⊕ W`, an injective matching map `f : S → W` along edges of `G`
whose domain `S` and range cover at least one endpoint of every edge yields an inclusion-maximal
matching set of `G`. -/
theorem isMaximalMatchingSet_of_bipartite_inj {G : SimpleGraph (U ⊕ W)}
    (hL : ∀ u₁ u₂, ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hR : ∀ w₁ w₂, ¬ G.Adj (Sum.inr w₁) (Sum.inr w₂))
    {S : Set U} (f : S → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u : S, G.Adj (Sum.inl u.1) (Sum.inr (f u)))
    (hcov : ∀ u w, G.Adj (Sum.inl u) (Sum.inr w) → u ∈ S ∨ w ∈ Set.range f) :
    Maximal G.IsMatchingSet (Set.range fun u : S ↦ s(Sum.inl u.1, Sum.inr (f u))) := by
  let M : Set (Sym2 (U ⊕ W)) := Set.range fun u : S ↦ s(Sum.inl u.1, Sum.inr (f u))
  have hsub : M ⊆ G.edgeSet := by
    rintro _ ⟨u, rfl⟩
    exact hf_adj u
  have hmatch : G.IsMatchingSet M := by
    rw [isMatchingSet_iff]
    refine ⟨hsub, ?_⟩
    rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩ hne
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [SetLike.mem_coe, Sym2.mem_iff] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact hu_ne (Subtype.ext (Sum.inl.inj h))
    · exact Sum.inl_ne_inr h
    · exact Sum.inr_ne_inl h
    · exact hu_ne (hf_inj (Sum.inr.inj h))
  have hdom : G.IsEdgeDominatingSet M := by
    refine ⟨hsub, fun e he ↦ ?_⟩
    induction e using Sym2.ind with | _ x y =>
    have hxy : G.Adj x y := he
    rcases x with u | w <;> rcases y with u' | w'
    · exact absurd hxy (hL u u')
    · rcases hcov u w' hxy with hu | ⟨u₀, hu₀⟩
      · exact ⟨s(Sum.inl u, Sum.inr (f ⟨u, hu⟩)), ⟨⟨u, hu⟩, rfl⟩, Sum.inl u, by simp, by simp⟩
      · exact ⟨s(Sum.inl u₀.1, Sum.inr (f u₀)), ⟨u₀, rfl⟩, Sum.inr w', by simp, by simp [hu₀]⟩
    · rcases hcov u' w hxy.symm with hu' | ⟨u₀, hu₀⟩
      · exact ⟨s(Sum.inl u', Sum.inr (f ⟨u', hu'⟩)), ⟨⟨u', hu'⟩, rfl⟩, Sum.inl u', by simp, by simp⟩
      · exact ⟨s(Sum.inl u₀.1, Sum.inr (f u₀)), ⟨u₀, rfl⟩, Sum.inr w, by simp, by simp [hu₀]⟩
    · exact absurd hxy (hR w w')
  exact (G.isMaximalMatchingSet_iff_isMatchingSet_and_isEdgeDominatingSet M).mpr ⟨hmatch, hdom⟩

/-- In a bipartite graph on `U ⊕ W`, an injective matching map `f : S → W` along edges of `G`
whose domain `S` and range cover every edge yields an edge dominating set of `G`. -/
theorem isEdgeDominatingSet_of_bipartite_inj {G : SimpleGraph (U ⊕ W)}
    (hL : ∀ u₁ u₂, ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hR : ∀ w₁ w₂, ¬ G.Adj (Sum.inr w₁) (Sum.inr w₂))
    {S : Set U} (f : S → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u : S, G.Adj (Sum.inl u.1) (Sum.inr (f u)))
    (hcov : ∀ u w, G.Adj (Sum.inl u) (Sum.inr w) → u ∈ S ∨ w ∈ Set.range f) :
    G.IsEdgeDominatingSet (Set.range fun u : S ↦ s(Sum.inl u.1, Sum.inr (f u))) :=
  ((G.isMaximalMatchingSet_iff_isMatchingSet_and_isEdgeDominatingSet _).mp
    (isMaximalMatchingSet_of_bipartite_inj hL hR f hf_inj hf_adj hcov)).2

/-- Upper bound on the edge domination number of a finite bipartite graph on `U ⊕ W` from an
injective matching map covering `S` and hitting every edge via `S` or `Set.range f`. -/
theorem edgeDominationNumber_le_of_bipartite_inj {G : SimpleGraph (U ⊕ W)}
    (hL : ∀ u₁ u₂, ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hR : ∀ w₁ w₂, ¬ G.Adj (Sum.inr w₁) (Sum.inr w₂))
    (S : Finset U) (f : S → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u : S, G.Adj (Sum.inl u.1) (Sum.inr (f u)))
    (hcov : ∀ u w, G.Adj (Sum.inl u) (Sum.inr w) → u ∈ S ∨ w ∈ Set.range f) :
    G.edgeDominationNumber ≤ S.card := by
  classical
  let M : Finset (Sym2 (U ⊕ W)) := S.attach.image fun u ↦ s(Sum.inl u.1, Sum.inr (f u))
  have hMcoe : (M : Set (Sym2 (U ⊕ W))) = Set.range fun u : (S : Set U) ↦
      s(Sum.inl u.1, Sum.inr (f ⟨u.1, Finset.mem_coe.mp u.2⟩)) := by
    ext e
    simp [M]
  have hdom : G.IsEdgeDominatingSet (M : Set (Sym2 (U ⊕ W))) := by
    rw [hMcoe]
    exact isEdgeDominatingSet_of_bipartite_inj hL hR
      (fun u : (S : Set U) ↦ f ⟨u.1, Finset.mem_coe.mp u.2⟩)
      (fun a b h ↦ Subtype.ext (congrArg Subtype.val (hf_inj h)))
      (fun u ↦ hf_adj ⟨u.1, Finset.mem_coe.mp u.2⟩)
      (fun u w hadj ↦ (hcov u w hadj).imp Finset.mem_coe.mpr fun ⟨x, hx⟩ ↦
        ⟨⟨x.1, Finset.mem_coe.mpr x.2⟩, hx⟩)
  exact (G.edgeDominationNumber_le_of_isEdgeDominatingSet hdom).trans
    (Finset.card_image_le.trans (by simp))

/-- In a bipartite graph on `U ⊕ W`, if no edge joins `Sᶜ` to `Tᶜ` and `f : S ≃ T` matches every
vertex of `S` to an adjacent vertex of `T`, then the matched edges form an inclusion-maximal
matching set of `G`. -/
theorem isMaximalMatchingSet_of_bipartite_bijection {G : SimpleGraph (U ⊕ W)}
    (hL : ∀ u₁ u₂, ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hR : ∀ w₁ w₂, ¬ G.Adj (Sum.inr w₁) (Sum.inr w₂))
    {S : Set U} {T : Set W}
    (hno : ∀ u w, G.Adj (Sum.inl u) (Sum.inr w) → u ∈ S ∨ w ∈ T)
    (f : S ≃ T) (hf_adj : ∀ u : S, G.Adj (Sum.inl u.1) (Sum.inr (f u).1)) :
    Maximal G.IsMatchingSet (Set.range fun u : S ↦ s(Sum.inl u.1, Sum.inr (f u).1)) :=
  isMaximalMatchingSet_of_bipartite_inj hL hR (fun u ↦ (f u).1)
    (Subtype.val_injective.comp f.injective) hf_adj fun u w hadj ↦
      (hno u w hadj).imp id fun hw ↦ ⟨f.symm ⟨w, hw⟩, by simp⟩

/-- In a bipartite graph on `U ⊕ W`, if no edge joins `Sᶜ` to `Tᶜ` and `f : S ≃ T` matches
every vertex of `S` to an adjacent vertex of `T`, then `G.edgeDominationNumber ≤ S.card`. -/
theorem edgeDominationNumber_le_of_bipartite_bijection {G : SimpleGraph (U ⊕ W)}
    (hL : ∀ u₁ u₂, ¬ G.Adj (Sum.inl u₁) (Sum.inl u₂))
    (hR : ∀ w₁ w₂, ¬ G.Adj (Sum.inr w₁) (Sum.inr w₂))
    (S : Finset U) (T : Finset W)
    (hno : ∀ u w, G.Adj (Sum.inl u) (Sum.inr w) → u ∈ S ∨ w ∈ T)
    (f : S ≃ T) (hf_adj : ∀ u : S, G.Adj (Sum.inl u.1) (Sum.inr (f u).1)) :
    G.edgeDominationNumber ≤ S.card :=
  edgeDominationNumber_le_of_bipartite_inj hL hR S (fun u ↦ (f u).1)
    (Subtype.val_injective.comp f.injective) hf_adj fun u w hadj ↦
      (hno u w hadj).imp id fun hw ↦ ⟨f.symm ⟨w, hw⟩, by simp⟩

end MaximalMatchingEdgeDomination

/-! ### 4. Biregular Matching Lemma and Ehrenborg's Unbiased Marriage Theorem -/

section BipartiteMatchingCriteria

variable {U W : Type*}

/-- **Biregular matching lemma**: if `adj : U → W → Prop` is a biregular bipartite relation on
finite types with `|U| ≤ |W|`, left degree `dU ≥ 1`, and right degree `dW`, then there exists an
injective matching `f : U → W` satisfying `adj u (f u)` for all `u`. -/
theorem exists_inj_of_biregular [Fintype U] [Fintype W] {adj : U → W → Prop} [DecidableRel adj]
    {dU dW : ℕ} (hdU : 1 ≤ dU) (hcard : Fintype.card U ≤ Fintype.card W)
    (hregU : ∀ u : U, (Finset.univ.filter (adj u)).card = dU)
    (hregW : ∀ w : W, (Finset.univ.filter fun u ↦ adj u w).card = dW) :
    ∃ f : U → W, Function.Injective f ∧ ∀ u, adj u (f u) := by
  classical
  by_cases hU : IsEmpty U
  · exact ⟨isEmptyElim, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩
  have hU_pos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hU)
  have hdouble : Fintype.card U * dU = Fintype.card W * dW := by
    simpa [Finset.card_univ, Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.card_mul_eq_card_mul adj (s := (Finset.univ : Finset U))
        (t := (Finset.univ : Finset W)) (fun u _ ↦ hregU u) (fun w _ ↦ hregW w)
  have hd_le : dW ≤ dU := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right dW hcard).trans_eq hdouble.symm) hU_pos
  have hhall : ∀ S : Finset U, S.card ≤ (S.biUnion fun u ↦ Finset.univ.filter (adj u)).card := by
    intro S
    let NS : Finset W := S.biUnion fun u ↦ Finset.univ.filter (adj u)
    have hcount : S.card * dU ≤ NS.card * dW := by
      refine Finset.card_mul_le_card_mul adj (s := S) (t := NS) (fun u hu ↦ ?_) (fun w _ ↦ ?_)
      · have heq : NS.bipartiteAbove adj u = Finset.univ.filter (adj u) := by
          ext w
          simp only [Finset.mem_bipartiteAbove, Finset.mem_filter, Finset.mem_univ, true_and,
            and_iff_right_iff_imp]
          exact fun hadj ↦ Finset.mem_biUnion.mpr ⟨u, hu, by simp [hadj]⟩
        rw [heq, hregU u]
      · rw [← hregW w]
        exact Finset.card_le_card fun u hu ↦ by
          simp only [Finset.mem_bipartiteBelow] at hu
          simp [hu.2]
    exact Nat.le_of_mul_le_mul_right
      (hcount.trans (Nat.mul_le_mul_left NS.card hd_le)) (Nat.pos_of_ne_zero (by omega))
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun u : U ↦ Finset.univ.filter (adj u))).mp hhall
  exact ⟨f, hf_inj, fun u ↦ (Finset.mem_filter.mp (hf_mem u)).2⟩

/-- Equal-cardinality biregular matching lemma: if `|U| = |W|` and `adj` is biregular with left
degree `dU ≥ 1`, then there exists a bijection `e : U ≃ W` along `adj`. -/
theorem exists_equiv_of_biregular [Fintype U] [Fintype W] {adj : U → W → Prop} [DecidableRel adj]
    {dU dW : ℕ} (hdU : 1 ≤ dU) (hcard : Fintype.card U = Fintype.card W)
    (hregU : ∀ u : U, (Finset.univ.filter (adj u)).card = dU)
    (hregW : ∀ w : W, (Finset.univ.filter fun u ↦ adj u w).card = dW) :
    ∃ e : U ≃ W, ∀ u, adj u (e u) := by
  obtain ⟨f, hf_inj, hf_adj⟩ := exists_inj_of_biregular hdU hcard.le hregU hregW
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩),
    hf_adj⟩

/-- Regular bipartite matching theorem: every `d`-regular bipartite relation with `d ≥ 1` on finite
types admits a perfect matching `e : U ≃ W`. -/
theorem exists_equiv_of_regular_bipartite [Fintype U] [Fintype W] {adj : U → W → Prop}
    [DecidableRel adj] {d : ℕ} (hd : 1 ≤ d)
    (hregU : ∀ u : U, (Finset.univ.filter (adj u)).card = d)
    (hregW : ∀ w : W, (Finset.univ.filter fun u ↦ adj u w).card = d) :
    ∃ e : U ≃ W, ∀ u, adj u (e u) := by
  have hdouble : Fintype.card U * d = Fintype.card W * d := by
    simpa [Finset.card_univ, Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.card_mul_eq_card_mul adj (s := (Finset.univ : Finset U))
        (t := (Finset.univ : Finset W)) (fun u _ ↦ hregU u) (fun w _ ↦ hregW w)
  have hcard : Fintype.card U = Fintype.card W :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (by omega)) hdouble
  exact exists_equiv_of_biregular hd hcard hregU hregW

/-- **Ehrenborg's unbiased marriage theorem**: on finite types `U, W` of equal cardinality `n`, if
Hall's neighborhood condition holds from both sides on subsets of size at most `(n + 1) / 2`, then
there exists a bijection `e : U ≃ W` along `adj`. -/
theorem exists_equiv_of_hall_half [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {adj : U → W → Prop} [DecidableRel adj] (hcard : Fintype.card U = Fintype.card W)
    (hU : ∀ S : Finset U, S.card ≤ (Fintype.card U + 1) / 2 →
      S.card ≤ (S.biUnion fun u ↦ Finset.univ.filter (adj u)).card)
    (hW : ∀ T : Finset W, T.card ≤ (Fintype.card W + 1) / 2 →
      T.card ≤ (T.biUnion fun w ↦ Finset.univ.filter fun u ↦ adj u w).card) :
    ∃ e : U ≃ W, ∀ u, adj u (e u) := by
  have hhall : ∀ S : Finset U, S.card ≤ (S.biUnion fun u ↦ Finset.univ.filter (adj u)).card := by
    intro S
    let NS : Finset W := S.biUnion fun u ↦ Finset.univ.filter (adj u)
    change S.card ≤ NS.card
    by_cases hS : S.card ≤ (Fintype.card U + 1) / 2
    · exact hU S hS
    · let T : Finset W := NSᶜ
      have hdisj : ∀ T' : Finset W, T' ⊆ T →
          Disjoint S (T'.biUnion fun w ↦ Finset.univ.filter fun u ↦ adj u w) := by
        intro T' hT'
        refine Finset.disjoint_left.mpr fun u huS huN ↦ ?_
        obtain ⟨w, hwT', hwu⟩ := Finset.mem_biUnion.mp huN
        have hw_not_NS : w ∉ NS := (Finset.mem_compl.mp (hT' hwT'))
        exact hw_not_NS (Finset.mem_biUnion.mpr ⟨u, huS, by simp [(Finset.mem_filter.mp hwu).2]⟩)
      have hsum_le : ∀ T' : Finset W, T' ⊆ T →
          S.card + (T'.biUnion fun w ↦ Finset.univ.filter fun u ↦ adj u w).card ≤
            Fintype.card U := fun T' hT' ↦ by
        rw [← Finset.card_union_of_disjoint (hdisj T' hT')]
        exact Finset.card_le_univ _
      have hT_le : T.card ≤ (Fintype.card W + 1) / 2 := by
        by_contra hT_gt
        obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq (s := T)
          (n := (Fintype.card W + 1) / 2) (by omega)
        have hNT' : (Fintype.card W + 1) / 2 ≤
            (T'.biUnion fun w ↦ Finset.univ.filter fun u ↦ adj u w).card := by
          simpa [hT'card] using hW T' hT'card.le
        have hle := hsum_le T' hT'sub
        omega
      have hNT := hW T hT_le
      have hle := hsum_le T (Finset.Subset.refl T)
      have hTcard : T.card + NS.card = Fintype.card W := by simp [T]
      omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun u : U ↦ Finset.univ.filter (adj u))).mp hhall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩),
    fun u ↦ (Finset.mem_filter.mp (hf_mem u)).2⟩

end BipartiteMatchingCriteria

end SimpleGraph
