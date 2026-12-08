module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# `(1, t)`-Domination and `k`-Limited Domination

Reusable foundations on canonical Mathlib `SimpleGraph` carriers for `(1, t)`-domination
(including its bridge to `SimpleGraph.totalDominationNumber` at `t = 1`) and `k`-limited
domination, together with degree-regularity bridges, the Azarija--Henning--Klavžar /
Goddard--Henning bipartite prism theorem, and exact evaluations on complete graphs and path graphs.

## Main declarations

- **`(1, t)`-domination & total domination bridge**: `SimpleGraph.IsOneTDominatingSet`,
  `SimpleGraph.isOneTDominatingSet_iff`, `SimpleGraph.isOneTDominatingSet_coe_iff`,
  `SimpleGraph.Iso.isOneTDominatingSet_image_iff`, `SimpleGraph.decidableIsOneTDominatingSetCoe`,
  `SimpleGraph.isOneTDominatingSet_one_iff`,
  `SimpleGraph.isOneTDominatingSet_one_iff_isTotalDominatingSet`,
  `SimpleGraph.not_isOneTDominatingSet_one_singleton`,
  `SimpleGraph.exists_isOneTDominatingSet_one_nontrivial`,
  `SimpleGraph.exists_not_isOneTDominatingSet_one_nonempty`, `SimpleGraph.oneTDominationNumber`,
  `SimpleGraph.exists_isOneTDominatingSet_card_eq_oneTDominationNumber`,
  `SimpleGraph.oneTDominationNumber_le_of_isOneTDominatingSet`,
  `SimpleGraph.oneTDominationNumber_le_card`,
  `SimpleGraph.dominationNumber_le_oneTDominationNumber`, `SimpleGraph.Iso.oneTDominationNumber_eq`,
  `SimpleGraph.oneTDominationNumber_one_eq_sInf`,
  `SimpleGraph.oneTDominationNumber_one_eq_totalDominationNumber`,
  `SimpleGraph.exists_isOneTDominatingSet_one_card_eq`.
- **`k`-limited domination**: `SimpleGraph.IsKLimitedDominatingSet`,
  `SimpleGraph.isKLimitedDominatingSet_iff`, `SimpleGraph.isKLimitedDominatingSet_coe_iff`,
  `SimpleGraph.isKLimitedDominatingSet_univ`, `SimpleGraph.isKLimitedDominatingSet_zero_iff`,
  `SimpleGraph.IsKLimitedDominatingSet.mono`, `SimpleGraph.Iso.isKLimitedDominatingSet_image_iff`,
  `SimpleGraph.decidableIsKLimitedDominatingSetCoe`, `SimpleGraph.kLimitedDominationNumber`,
  `SimpleGraph.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber`,
  `SimpleGraph.kLimitedDominationNumber_le_of_isKLimitedDominatingSet`,
  `SimpleGraph.kLimitedDominationNumber_le_card`, `SimpleGraph.Iso.kLimitedDominationNumber_eq`,
  `SimpleGraph.kLimitedDominationNumber_zero`, `SimpleGraph.kLimitedDominationNumber_antitone`,
  `SimpleGraph.dominationNumber_le_kLimitedDominationNumber`,
  `SimpleGraph.kLimitedDominationNumber_eq_dominationNumber_of_maxDegree_le`,
  `SimpleGraph.card_le_mul_kLimitedDominationNumber`,
  `SimpleGraph.ceil_div_le_kLimitedDominationNumber`,
  `SimpleGraph.kLimitedDominationNumber_le_card_sub_of_le_maxDegree`.
- **Regular graphs and prisms**:
  `SimpleGraph.IsRegularOfDegree.isKLimitedDominatingSet_iff_isOneTDominatingSet`,
  `SimpleGraph.IsRegularOfDegree.kLimitedDominationNumber_eq_oneTDominationNumber`,
  `SimpleGraph.IsRegularOfDegree.kLimitedDominationNumber_pred_eq_oneTDominationNumber_one`,
  `SimpleGraph.IsRegularOfDegree.kLimitedDominationNumber_pred_eq_totalDominationNumber`,
  `SimpleGraph.oneTDominationNumber_one_boxProd_top_fin_two_le`,
  `SimpleGraph.totalDominationNumber_boxProd_top_fin_two_le`,
  `SimpleGraph.IsBipartite.oneTDominationNumber_one_boxProd_top_fin_two`,
  `SimpleGraph.IsBipartite.totalDominationNumber_boxProd_top_fin_two`.
- **Exact family evaluations and witnesses**: `SimpleGraph.kLimitedDominationNumber_top`,
  `SimpleGraph.kLimitedDominationNumber_pathGraph_one`,
  `SimpleGraph.isKLimitedDominatingSet_pathGraph_three_pair`,
  `SimpleGraph.not_isKLimitedDominatingSet_pathGraph_three_singleton`.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. `(1, t)`-Domination -/

section OneTDomination

variable {V W : Type*}

/-- A vertex set `D` is a **`(1, t)`-dominating set** of `G` if `D` dominates `G` and every vertex
in `D` has at least `t` neighbors inside `D`. -/
@[expose] def IsOneTDominatingSet (G : SimpleGraph V) (t : ℕ) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∀ u ∈ D, (t : ℕ∞) ≤ (G.neighborSet u ∩ D).encard

lemma isOneTDominatingSet_def (G : SimpleGraph V) (t : ℕ) (D : Set V) :
    G.IsOneTDominatingSet t D =
      (G.IsDominatingSet D ∧ ∀ u ∈ D, (t : ℕ∞) ≤ (G.neighborSet u ∩ D).encard) := rfl

@[simp, grind =] lemma isOneTDominatingSet_iff (G : SimpleGraph V) (t : ℕ) (D : Set V) :
    G.IsOneTDominatingSet t D ↔
      G.IsDominatingSet D ∧ ∀ u ∈ D, (t : ℕ∞) ≤ (G.neighborSet u ∩ D).encard := Iff.rfl

lemma IsOneTDominatingSet.isDominatingSet {G : SimpleGraph V} {t : ℕ} {D : Set V}
    (h : G.IsOneTDominatingSet t D) : G.IsDominatingSet D := h.1

lemma isOneTDominatingSet_zero_iff (G : SimpleGraph V) (D : Set V) :
    G.IsOneTDominatingSet 0 D ↔ G.IsDominatingSet D := by simp

lemma IsOneTDominatingSet.anti_left {G : SimpleGraph V} {t₁ t₂ : ℕ} {D : Set V}
    (h : G.IsOneTDominatingSet t₂ D) (ht : t₁ ≤ t₂) : G.IsOneTDominatingSet t₁ D :=
  ⟨h.1, fun u hu ↦ (Nat.cast_le.mpr ht).trans (h.2 u hu)⟩

lemma IsOneTDominatingSet.of_le {G H : SimpleGraph V} {t : ℕ} {D : Set V}
    (h : G.IsOneTDominatingSet t D) (hGH : G ≤ H) : H.IsOneTDominatingSet t D :=
  ⟨h.1.of_le hGH, fun u hu ↦ (h.2 u hu).trans <|
    Set.encard_le_encard (Set.inter_subset_inter_left D (neighborSet_mono hGH u))⟩

/-- Finset characterization of `(1, t)`-domination on a finite decidable graph. -/
theorem isOneTDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (D : Finset V) :
    G.IsOneTDominatingSet t (D : Set V) ↔
      G.IsDominatingSet (D : Set V) ∧ ∀ u ∈ D, t ≤ (G.neighborFinset u ∩ D).card := by
  rw [isOneTDominatingSet_iff]
  refine and_congr_right' (forall₂_congr fun u _ ↦ ?_)
  have heq : G.neighborSet u ∩ (D : Set V) = ((G.neighborFinset u ∩ D : Finset V) : Set V) := by
    ext w; simp
  rw [heq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

/-- Decidability of `(1, t)`-domination for a finset in a finite decidable graph. -/
instance decidableIsOneTDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (D : Finset V) :
    Decidable (G.IsOneTDominatingSet t (D : Set V)) :=
  decidable_of_iff' _ (G.isOneTDominatingSet_coe_iff t D)

private lemma image_neighborSet_inter {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) (D : Set V) :
    H.neighborSet (e u) ∩ (e '' D) = e '' (G.neighborSet u ∩ D) := by
  ext w
  refine ⟨fun ⟨hadj, v, hv, hvw⟩ ↦ ?_, fun ⟨v, ⟨hadj, hv⟩, hvw⟩ ↦ ?_⟩
  · subst hvw; exact ⟨v, ⟨e.map_adj_iff.mp hadj, hv⟩, rfl⟩
  · subst hvw; exact ⟨e.map_adj_iff.mpr hadj, v, hv, rfl⟩

lemma Iso.isOneTDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (t : ℕ) (D : Set V) : H.IsOneTDominatingSet t (e '' D) ↔ G.IsOneTDominatingSet t D := by
  rw [isOneTDominatingSet_iff, isOneTDominatingSet_iff, e.isDominatingSet_image_iff]
  refine and_congr_right' ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
  · have hmem : e u ∈ e '' D := ⟨u, hu, rfl⟩
    simpa [image_neighborSet_inter e u D, e.injective.encard_image] using h (e u) hmem
  · rcases hw with ⟨u, hu, rfl⟩
    simpa [image_neighborSet_inter e u D, e.injective.encard_image] using h u hu

/-- `(1, 1)`-domination holds if and only if every vertex of `G` (both inside and outside `D`) has
at least one neighbor in `D`. -/
theorem isOneTDominatingSet_one_iff (G : SimpleGraph V) (D : Set V) :
    G.IsOneTDominatingSet 1 D ↔ ∀ u : V, ∃ v ∈ D, G.Adj u v := by
  rw [isOneTDominatingSet_iff, isDominatingSet_iff]
  refine ⟨fun ⟨hdom, hin⟩ u ↦ ?_, fun h ↦ ⟨fun u ↦ Or.inr (h u), fun u _ ↦ ?_⟩⟩
  · rcases hdom u with hu | h
    · obtain ⟨v, hadj, hv⟩ := Set.one_le_encard_iff_nonempty.mp (by simpa using hin u hu)
      exact ⟨v, hv, hadj⟩
    · exact h
  · obtain ⟨v, hv, hadj⟩ := h u
    exact Set.one_le_encard_iff_nonempty.mpr ⟨v, hadj, hv⟩

/-- `(1, 1)`-domination coincides with total domination `SimpleGraph.IsTotalDominatingSet`. -/
theorem isOneTDominatingSet_one_iff_isTotalDominatingSet (G : SimpleGraph V) (D : Set V) :
    G.IsOneTDominatingSet 1 D ↔ IsTotalDominatingSet G D := by
  rw [isOneTDominatingSet_one_iff, isTotalDominatingSet_iff]

/-- No singleton set can be a `(1, 1)`-dominating set of a loopless graph. -/
theorem not_isOneTDominatingSet_one_singleton (G : SimpleGraph V) (u : V) :
    ¬ G.IsOneTDominatingSet 1 {u} := by
  rw [isOneTDominatingSet_one_iff]
  exact fun h ↦ let ⟨v, hv, hadj⟩ := h u; G.loopless.irrefl v (hv ▸ hadj)

/-- Positive witness for `SimpleGraph.IsOneTDominatingSet`: every pair of distinct vertices forms a
`(1, 1)`-dominating set of `⊤` on a nontrivial type. -/
theorem exists_isOneTDominatingSet_one_nontrivial [Nontrivial V] :
    ∃ D : Set V, D.Nontrivial ∧ (⊤ : SimpleGraph V).IsOneTDominatingSet 1 D := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  refine ⟨{x, y}, ⟨x, by simp, y, by simp, hxy⟩,
    ((⊤ : SimpleGraph V).isOneTDominatingSet_one_iff {x, y}).mpr fun u ↦ ?_⟩
  by_cases hux : u = x
  · exact ⟨y, by simp, by simp [hux, hxy]⟩
  · exact ⟨x, by simp, by simp [hux]⟩

/-- Negative witness for `(1, 1)`-domination: every nonempty graph admits a nonempty subset that is
not a `(1, 1)`-dominating set. -/
theorem exists_not_isOneTDominatingSet_one_nonempty [Nonempty V] (G : SimpleGraph V) :
    ∃ D : Set V, D.Nonempty ∧ ¬ G.IsOneTDominatingSet 1 D :=
  let ⟨u⟩ := ‹Nonempty V›
  ⟨{u}, Set.singleton_nonempty u, G.not_isOneTDominatingSet_one_singleton u⟩

/-- The **`(1, t)`-domination number** $\gamma_{1, t}(G)$ of a finite graph `G`: the minimum
cardinality of a `(1, t)`-dominating finset when one exists (for instance whenever
`∀ v, t ≤ G.degree v`). -/
noncomputable def oneTDominationNumber [Fintype V] (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {m | m ≤ Fintype.card V ∧ ∃ D : Finset V, G.IsOneTDominatingSet t (D : Set V) ∧ D.card = m}

lemma oneTDominationNumber_def [Fintype V] (G : SimpleGraph V) (t : ℕ) :
    G.oneTDominationNumber t =
      sInf {m | ∃ D : Finset V, G.IsOneTDominatingSet t (D : Set V) ∧ D.card = m} := by
  rw [oneTDominationNumber]; congr 1; ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

@[simp] lemma oneTDominationNumber_zero [Fintype V] (G : SimpleGraph V) :
    G.oneTDominationNumber 0 = G.dominationNumber := by
  rw [oneTDominationNumber_def, dominationNumber_def]; simp

lemma oneTDominationNumber_le_of_isOneTDominatingSet [Fintype V] {G : SimpleGraph V} {t : ℕ}
    {D : Finset V} (hD : G.IsOneTDominatingSet t (D : Set V)) :
    G.oneTDominationNumber t ≤ D.card := by
  rw [oneTDominationNumber_def]; exact Nat.sInf_le ⟨D, hD, rfl⟩

lemma isOneTDominatingSet_univ_of_forall_le_degree {G : SimpleGraph V}
    [G.LocallyFinite] {t : ℕ} (hdeg : ∀ v : V, t ≤ G.degree v) :
    G.IsOneTDominatingSet t Set.univ := by
  refine ⟨G.isDominatingSet_univ, fun u _ ↦ ?_⟩
  rw [Set.inter_univ, ← coe_neighborFinset, Set.encard_coe_eq_coe_finsetCard,
    card_neighborFinset_eq_degree, Nat.cast_le]
  exact hdeg u

/-- Every finite graph with minimum degree at least `t` admits a `(1, t)`-dominating finset
achieving `G.oneTDominationNumber t`. -/
theorem exists_isOneTDominatingSet_card_eq_oneTDominationNumber [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] {t : ℕ} (hdeg : ∀ v : V, t ≤ G.degree v) :
    ∃ D : Finset V, G.IsOneTDominatingSet t (D : Set V) ∧ D.card = G.oneTDominationNumber t := by
  rw [oneTDominationNumber_def]
  exact Nat.sInf_mem (s := {m | ∃ D : Finset V, G.IsOneTDominatingSet t (D : Set V) ∧ D.card = m})
    ⟨Fintype.card V, Finset.univ,
      by simpa using isOneTDominatingSet_univ_of_forall_le_degree hdeg, Finset.card_univ⟩

/-- In a finite graph with minimum degree at least `t`, the `(1, t)`-domination number is at most
`|V|`. -/
theorem oneTDominationNumber_le_card [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] {t : ℕ}
    (hdeg : ∀ v : V, t ≤ G.degree v) : G.oneTDominationNumber t ≤ Fintype.card V :=
  (G.oneTDominationNumber_le_of_isOneTDominatingSet (D := Finset.univ)
    (by simpa using isOneTDominatingSet_univ_of_forall_le_degree hdeg)).trans_eq Finset.card_univ

/-- In a finite graph with minimum degree at least `t`, `γ(G) ≤ γ_{1, t}(G)`. -/
theorem dominationNumber_le_oneTDominationNumber [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {t : ℕ} (hdeg : ∀ v : V, t ≤ G.degree v) :
    G.dominationNumber ≤ G.oneTDominationNumber t := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isOneTDominatingSet_card_eq_oneTDominationNumber hdeg
  exact (G.dominationNumber_le_of_isDominatingSet hD.1).trans_eq hcard

lemma Iso.oneTDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℕ) : G.oneTDominationNumber t = H.oneTDominationNumber t := by
  rw [oneTDominationNumber_def, oneTDominationNumber_def]; congr 1; ext m
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isOneTDominatingSet_image_iff t (D : Set V)).mpr hD
  · simpa [Finset.coe_map] using (e.symm.isOneTDominatingSet_image_iff t (T : Set W)).mpr hT

/-- Characterization of `G.oneTDominationNumber 1` as the infimum of cardinalities of finsets in
which every vertex of `G` has a neighbor. -/
theorem oneTDominationNumber_one_eq_sInf [Fintype V] (G : SimpleGraph V) :
    G.oneTDominationNumber 1 =
      sInf {m | ∃ D : Finset V, (∀ u : V, ∃ v ∈ D, G.Adj u v) ∧ D.card = m} := by
  rw [oneTDominationNumber_def]; congr 1; ext m
  simp only [Set.mem_ofPred_eq, isOneTDominatingSet_one_iff, Finset.mem_coe]

/-- For any finite graph `G`, `G.oneTDominationNumber 1` coincides with the canonical total
domination number `G.totalDominationNumber`. -/
theorem oneTDominationNumber_one_eq_totalDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.oneTDominationNumber 1 = totalDominationNumber G := by
  rw [oneTDominationNumber_def, totalDominationNumber_def]
  congr 1; ext m
  simp only [Set.mem_ofPred_eq, isOneTDominatingSet_one_iff_isTotalDominatingSet]

private lemma isOneTDominatingSet_one_univ_iff (G : SimpleGraph V) :
    G.IsOneTDominatingSet 1 Set.univ ↔ ∀ u : V, ¬ G.IsIsolated u := by
  rw [isOneTDominatingSet_one_iff]
  simp [IsIsolated]

/-- Every finite graph without isolated vertices admits a `(1, 1)`-dominating finset achieving
`G.oneTDominationNumber 1`. -/
theorem exists_isOneTDominatingSet_one_card_eq [Fintype V] (G : SimpleGraph V)
    (hiso : ∀ v : V, ¬ G.IsIsolated v) :
    ∃ D : Finset V, G.IsOneTDominatingSet 1 (D : Set V) ∧ D.card = G.oneTDominationNumber 1 := by
  rw [oneTDominationNumber_def]
  have huniv : G.IsOneTDominatingSet 1 ((Finset.univ : Finset V) : Set V) := by
    rwa [Finset.coe_univ, isOneTDominatingSet_one_univ_iff]
  exact Nat.sInf_mem (s := {m | ∃ D : Finset V, G.IsOneTDominatingSet 1 (D : Set V) ∧ D.card = m})
    ⟨Fintype.card V, Finset.univ, huniv, Finset.card_univ⟩

end OneTDomination

/-! ### 2. `k`-Limited Domination -/

section KLimitedDomination

variable {V W : Type*}

/-- A vertex set `D` is a **`k`-limited dominating set** of `G` if `D` dominates `G` and every
vertex in `D` has at most `k` neighbors outside `D`. -/
@[expose] def IsKLimitedDominatingSet (G : SimpleGraph V) (k : ℕ) (D : Set V) : Prop :=
  G.IsDominatingSet D ∧ ∀ u ∈ D, (G.neighborSet u \ D).encard ≤ k

lemma isKLimitedDominatingSet_def (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsKLimitedDominatingSet k D =
      (G.IsDominatingSet D ∧ ∀ u ∈ D, (G.neighborSet u \ D).encard ≤ k) := rfl

@[simp, grind =] lemma isKLimitedDominatingSet_iff (G : SimpleGraph V) (k : ℕ) (D : Set V) :
    G.IsKLimitedDominatingSet k D ↔
      G.IsDominatingSet D ∧ ∀ u ∈ D, (G.neighborSet u \ D).encard ≤ k := Iff.rfl

lemma IsKLimitedDominatingSet.isDominatingSet {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (h : G.IsKLimitedDominatingSet k D) : G.IsDominatingSet D := h.1

/-- Finset characterization of `k`-limited domination on a finite decidable graph. -/
theorem isKLimitedDominatingSet_coe_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (D : Finset V) :
    G.IsKLimitedDominatingSet k (D : Set V) ↔
      G.IsDominatingSet (D : Set V) ∧ ∀ u ∈ D, (G.neighborFinset u \ D).card ≤ k := by
  rw [isKLimitedDominatingSet_iff]
  refine and_congr_right' (forall₂_congr fun u _ ↦ ?_)
  have heq : G.neighborSet u \ (D : Set V) = ((G.neighborFinset u \ D : Finset V) : Set V) := by
    ext w; simp
  rw [heq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]

lemma isKLimitedDominatingSet_univ (G : SimpleGraph V) (k : ℕ) :
    G.IsKLimitedDominatingSet k Set.univ := by simp [isKLimitedDominatingSet_iff]

lemma isKLimitedDominatingSet_empty_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsKLimitedDominatingSet k ∅ ↔ IsEmpty V := by simp [isKLimitedDominatingSet_iff]

/-- The only `0`-limited dominating set of any graph is `Set.univ`. -/
theorem isKLimitedDominatingSet_zero_iff (G : SimpleGraph V) (D : Set V) :
    G.IsKLimitedDominatingSet 0 D ↔ D = Set.univ := by
  refine ⟨fun ⟨hdom, hlim⟩ ↦ Set.eq_univ_iff_forall.mpr fun w ↦ ?_, fun h ↦ h ▸ by simp⟩
  by_contra hw
  obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff.mp hdom w).resolve_left hw
  have hmem : w ∈ G.neighborSet u \ D := ⟨hadj.symm, hw⟩
  have h0 : G.neighborSet u \ D = ∅ :=
    Set.encard_eq_zero.mp (nonpos_iff_eq_zero.mp (by simpa using hlim u hu))
  exact Set.notMem_empty w (h0 ▸ hmem)

/-- Monotonicity of `SimpleGraph.IsKLimitedDominatingSet` in the bound parameter `k`. -/
lemma IsKLimitedDominatingSet.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} {D : Set V}
    (h : G.IsKLimitedDominatingSet k₁ D) (hk : k₁ ≤ k₂) :
    G.IsKLimitedDominatingSet k₂ D :=
  ⟨h.1, fun u hu ↦ (h.2 u hu).trans (Nat.cast_le.mpr hk)⟩

private lemma image_neighborSet_diff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (u : V) (D : Set V) :
    H.neighborSet (e u) \ (e '' D) = e '' (G.neighborSet u \ D) := by
  ext w
  refine ⟨fun ⟨hadj, hnot⟩ ↦ ?_, fun ⟨v, ⟨hadj, hv⟩, hvw⟩ ↦ ?_⟩
  · refine ⟨e.symm w, ⟨?_, fun hmem ↦ hnot ⟨e.symm w, hmem, e.apply_symm_apply w⟩⟩,
      e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa using hadj)
  · subst hvw
    exact ⟨e.map_adj_iff.mpr hadj, fun ⟨z, hz, hzv⟩ ↦ hv (e.injective hzv ▸ hz)⟩

lemma Iso.isKLimitedDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (D : Set V) : H.IsKLimitedDominatingSet k (e '' D) ↔ G.IsKLimitedDominatingSet k D := by
  rw [isKLimitedDominatingSet_iff, isKLimitedDominatingSet_iff, e.isDominatingSet_image_iff]
  refine and_congr_right' ⟨fun h u hu ↦ ?_, fun h w hw ↦ ?_⟩
  · have hmem : e u ∈ e '' D := ⟨u, hu, rfl⟩
    simpa [image_neighborSet_diff e u D, e.injective.encard_image] using h (e u) hmem
  · rcases hw with ⟨u, hu, rfl⟩
    simpa [image_neighborSet_diff e u D, e.injective.encard_image] using h u hu

/-- Decidability of `k`-limited domination for a finset in a finite decidable graph. -/
instance decidableIsKLimitedDominatingSetCoe [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (D : Finset V) :
    Decidable (G.IsKLimitedDominatingSet k (D : Set V)) :=
  decidable_of_iff' _ (G.isKLimitedDominatingSet_coe_iff k D)

/-- Positive witness for `SimpleGraph.IsKLimitedDominatingSet` on `pathGraph 3`: the endpoint pair
`{0, 2}` is a proper `1`-limited dominating set. -/
theorem isKLimitedDominatingSet_pathGraph_three_pair :
    (pathGraph 3).IsKLimitedDominatingSet 1 ({0, 2} : Set (Fin 3)) := by
  have hcoe : ({0, 2} : Set (Fin 3)) = (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [hcoe]; decide

/-- Negative witness for `SimpleGraph.IsKLimitedDominatingSet` on `pathGraph 3`: the central
singleton `{1}` dominates `pathGraph 3` yet fails the `1`-limited constraint since it has `2`
neighbors outside `{1}`. -/
theorem not_isKLimitedDominatingSet_pathGraph_three_singleton :
    (pathGraph 3).IsDominatingSet ({1} : Set (Fin 3)) ∧
      ¬ (pathGraph 3).IsKLimitedDominatingSet 1 ({1} : Set (Fin 3)) := by
  have hcoe : ({1} : Set (Fin 3)) = (({1} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [hcoe]; decide

/-- The **`k`-limited domination number** $\gamma_k^{\mathrm{L}}(G)$ of a finite graph `G`: the
minimum cardinality of a `k`-limited dominating finset of `G`. -/
noncomputable def kLimitedDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {m | m ≤ Fintype.card V ∧
    ∃ D : Finset V, G.IsKLimitedDominatingSet k (D : Set V) ∧ D.card = m}

lemma kLimitedDominationNumber_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kLimitedDominationNumber k =
      sInf {m | ∃ D : Finset V, G.IsKLimitedDominatingSet k (D : Set V) ∧ D.card = m} := by
  rw [kLimitedDominationNumber]; congr 1; ext m
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨D, hD, hc⟩ ↦ ⟨hc ▸ D.card_le_univ, D, hD, hc⟩⟩

/-- Every finite graph admits a `k`-limited dominating finset achieving
`G.kLimitedDominationNumber k`. -/
theorem exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber [Fintype V]
    (G : SimpleGraph V) (k : ℕ) :
    ∃ D : Finset V,
      G.IsKLimitedDominatingSet k (D : Set V) ∧ D.card = G.kLimitedDominationNumber k := by
  rw [kLimitedDominationNumber_def]
  exact Nat.sInf_mem
    (s := {m | ∃ D : Finset V, G.IsKLimitedDominatingSet k (D : Set V) ∧ D.card = m})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma kLimitedDominationNumber_le_of_isKLimitedDominatingSet [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {D : Finset V} (hD : G.IsKLimitedDominatingSet k (D : Set V)) :
    G.kLimitedDominationNumber k ≤ D.card := by
  rw [kLimitedDominationNumber_def]; exact Nat.sInf_le ⟨D, hD, rfl⟩

lemma kLimitedDominationNumber_le_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.kLimitedDominationNumber k ≤ Fintype.card V :=
  (G.kLimitedDominationNumber_le_of_isKLimitedDominatingSet (D := Finset.univ)
    (by simp)).trans_eq Finset.card_univ

@[simp] lemma kLimitedDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V)
    (k : ℕ) : G.kLimitedDominationNumber k = 0 :=
  Nat.eq_zero_of_le_zero ((G.kLimitedDominationNumber_le_card k).trans_eq Fintype.card_eq_zero)

lemma Iso.kLimitedDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.kLimitedDominationNumber k = H.kLimitedDominationNumber k := by
  rw [kLimitedDominationNumber_def, kLimitedDominationNumber_def]; congr 1; ext m
  refine ⟨fun ⟨D, hD, hc⟩ ↦ ⟨D.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isKLimitedDominatingSet_image_iff k (D : Set V)).mpr hD
  · simpa [Finset.coe_map] using (e.symm.isKLimitedDominatingSet_image_iff k (T : Set W)).mpr hT

/-- For `k = 0`, the `0`-limited domination number of any finite graph equals its order `|V|`. -/
@[simp] theorem kLimitedDominationNumber_zero [Fintype V] (G : SimpleGraph V) :
    G.kLimitedDominationNumber 0 = Fintype.card V := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber 0
  rw [isKLimitedDominatingSet_zero_iff, ← Finset.coe_univ, Finset.coe_inj] at hD
  rw [← hcard, hD, Finset.card_univ]

/-- The `k`-limited domination number is antitone in `k`. -/
theorem kLimitedDominationNumber_antitone [Fintype V] (G : SimpleGraph V) :
    Antitone G.kLimitedDominationNumber := by
  intro k₁ k₂ hk
  obtain ⟨D, hD, hcard⟩ := G.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k₁
  exact (G.kLimitedDominationNumber_le_of_isKLimitedDominatingSet (hD.mono hk)).trans_eq hcard

/-- Every `k`-limited domination number is bounded below by the classical domination number. -/
theorem dominationNumber_le_kLimitedDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.dominationNumber ≤ G.kLimitedDominationNumber k := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
  exact (G.dominationNumber_le_of_isDominatingSet hD.1).trans_eq hcard

lemma one_le_kLimitedDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) : 1 ≤ G.kLimitedDominationNumber k :=
  G.one_le_dominationNumber_of_nonempty.trans (G.dominationNumber_le_kLimitedDominationNumber k)

/-- Whenever `G.maxDegree ≤ k`, `k`-limited domination coincides with classical domination. -/
theorem kLimitedDominationNumber_eq_dominationNumber_of_maxDegree_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : G.maxDegree ≤ k) :
    G.kLimitedDominationNumber k = G.dominationNumber := by
  classical
  refine le_antisymm ?_ (G.dominationNumber_le_kLimitedDominationNumber k)
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  refine (G.kLimitedDominationNumber_le_of_isKLimitedDominatingSet ?_).trans_eq hcard
  rw [isKLimitedDominatingSet_coe_iff]
  refine ⟨hS, fun u _ ↦ ?_⟩
  exact ((Finset.card_le_card Finset.sdiff_subset).trans_eq
    (G.card_neighborFinset_eq_degree u)).trans ((G.degree_le_maxDegree u).trans hk)

/-- Counting lower bound on `SimpleGraph.kLimitedDominationNumber`: each vertex in a `k`-limited
dominating set covers itself and at most `k` vertices outside the set, so
`|V| ≤ (k + 1) * γ_k^L(G)`. -/
theorem card_le_mul_kLimitedDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Fintype.card V ≤ (k + 1) * G.kLimitedDominationNumber k := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
  rw [isKLimitedDominatingSet_coe_iff] at hD
  have hcov : (Finset.univ : Finset V) ⊆ D.biUnion fun u ↦ insert u (G.neighborFinset u \ D) := by
    intro w _
    by_cases hw : w ∈ D
    · exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_insert_self w _⟩
    · obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff.mp hD.1 w).resolve_left (by simpa using hw)
      exact Finset.mem_biUnion.mpr
        ⟨u, Finset.mem_coe.mp hu,
          Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨by simp [hadj.symm], hw⟩)⟩
  calc
    Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ (D.biUnion fun u ↦ insert u (G.neighborFinset u \ D)).card := Finset.card_le_card hcov
    _ ≤ ∑ u ∈ D, (insert u (G.neighborFinset u \ D)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ D, (k + 1) := Finset.sum_le_sum fun u hu ↦ by
        have hle := hD.2 u hu
        have hins := Finset.card_insert_le u (G.neighborFinset u \ D)
        omega
    _ = (k + 1) * G.kLimitedDominationNumber k := by
        rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]

/-- Ceiling form of the counting lower bound: `⌈|V| / (k + 1)⌉₊ ≤ γ_k^L(G)`. -/
theorem ceil_div_le_kLimitedDominationNumber [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    ⌈(Fintype.card V : ℝ) / (k + 1)⌉₊ ≤ G.kLimitedDominationNumber k := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity)]
  have hmul : (Fintype.card V : ℝ) ≤ ((k : ℝ) + 1) * (G.kLimitedDominationNumber k : ℝ) := by
    exact_mod_cast G.card_le_mul_kLimitedDominationNumber k
  linarith

/-- General upper bound: in any nonempty finite graph with `k ≤ G.maxDegree`, removing `k`
neighbors of a maximum-degree vertex yields a `k`-limited dominating set of size `|V| - k`. -/
theorem kLimitedDominationNumber_le_card_sub_of_le_maxDegree [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : k ≤ G.maxDegree) :
    G.kLimitedDominationNumber k ≤ Fintype.card V - k := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hdeg : k ≤ (G.neighborFinset v).card := by
    rwa [G.card_neighborFinset_eq_degree v, ← hv]
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdeg
  let D : Finset V := Finset.univ \ T
  have hvnotT : v ∉ T := fun hvT ↦ G.notMem_neighborFinset_self v (hTsub hvT)
  have hvD : v ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotT⟩
  have hdom : G.IsDominatingSet (D : Set V) := by
    rw [isDominatingSet_iff]
    intro w
    refine or_iff_not_imp_left.mpr fun hw ↦ ?_
    have hwT : w ∈ T := by
      by_contra hnot
      exact hw (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
    exact ⟨v, hvD, ((G.mem_neighborFinset v w).mp (hTsub hwT)).symm⟩
  have hlim : G.IsKLimitedDominatingSet k (D : Set V) := by
    rw [isKLimitedDominatingSet_coe_iff]
    refine ⟨hdom, fun u _ ↦ ?_⟩
    have hsub : G.neighborFinset u \ D ⊆ T := by
      intro w hw
      obtain ⟨_, hwD⟩ := Finset.mem_sdiff.mp hw
      by_contra hnot
      exact hwD (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩)
    exact (Finset.card_le_card hsub).trans_eq hTcard
  have hDcard : D.card = Fintype.card V - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hTcard]
  exact (G.kLimitedDominationNumber_le_of_isKLimitedDominatingSet hlim).trans_eq hDcard

end KLimitedDomination

/-! ### 3. Regular-Graph Reductions and Prism `(1, 1)`-Domination -/

section RegularAndPrism

variable {V : Type*}

/-- On a `d`-regular locally finite graph with `k ≤ d`, `k`-limited dominating sets are precisely
`(1, d - k)`-dominating sets. -/
theorem IsRegularOfDegree.isKLimitedDominatingSet_iff_isOneTDominatingSet {G : SimpleGraph V}
    [G.LocallyFinite] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : k ≤ d) (D : Set V) :
    G.IsKLimitedDominatingSet k D ↔ G.IsOneTDominatingSet (d - k) D := by
  rw [isKLimitedDominatingSet_iff, isOneTDominatingSet_iff]
  refine and_congr_right' (forall₂_congr fun u _ ↦ ?_)
  have hfinN : (G.neighborSet u).Finite := Set.toFinite (G.neighborSet u)
  have hfinI : (G.neighborSet u ∩ D).Finite := hfinN.subset Set.inter_subset_left
  have hfinS : (G.neighborSet u \ D).Finite := hfinN.subset Set.sdiff_subset
  have hdisj : Disjoint (G.neighborSet u ∩ D) (G.neighborSet u \ D) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hsum : (G.neighborSet u ∩ D).ncard + (G.neighborSet u \ D).ncard = d := by
    rw [← Set.ncard_union_eq hdisj hfinI hfinS, Set.inter_union_sdiff,
      ← coe_neighborFinset, Set.ncard_coe_finset, card_neighborFinset_eq_degree, hreg u]
  rw [← hfinS.cast_ncard_eq, ← hfinI.cast_ncard_eq, Nat.cast_le, Nat.cast_le]
  omega

/-- On a finite `d`-regular graph with `k ≤ d`, `γ_k^L(G) = γ_{1, d - k}(G)`. -/
theorem IsRegularOfDegree.kLimitedDominationNumber_eq_oneTDominationNumber [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d k : ℕ} (hreg : G.IsRegularOfDegree d) (hk : k ≤ d) :
    G.kLimitedDominationNumber k = G.oneTDominationNumber (d - k) := by
  rw [kLimitedDominationNumber_def, oneTDominationNumber_def]
  congr 1; ext m
  simp_rw [hreg.isKLimitedDominatingSet_iff_isOneTDominatingSet hk]

/-- On a finite `d`-regular graph with `1 ≤ d`, `γ_{d - 1}^L(G) = γ_{1, 1}(G)`. -/
theorem IsRegularOfDegree.kLimitedDominationNumber_pred_eq_oneTDominationNumber_one [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.kLimitedDominationNumber (d - 1) = G.oneTDominationNumber 1 := by
  rw [hreg.kLimitedDominationNumber_eq_oneTDominationNumber (by omega), Nat.sub_sub_self hd]

/-- On a finite `d`-regular graph with `1 ≤ d`, `γ_{d - 1}^L(G) = γ_t(G)`. -/
theorem IsRegularOfDegree.kLimitedDominationNumber_pred_eq_totalDominationNumber [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.kLimitedDominationNumber (d - 1) = totalDominationNumber G :=
  (hreg.kLimitedDominationNumber_pred_eq_oneTDominationNumber_one hd).trans
    G.oneTDominationNumber_one_eq_totalDominationNumber

private lemma fin_two_ne_add_one (j : Fin 2) : j ≠ j + 1 := by
  fin_cases j <;> decide

private lemma not_isIsolated_boxProd_top_fin_two (G : SimpleGraph V) (p : V × Fin 2) :
    ¬ (G □ (⊤ : SimpleGraph (Fin 2))).IsIsolated p := by
  intro hiso
  have hne := fin_two_ne_add_one p.2
  exact hiso (p.1, p.2 + 1) (boxProd_adj_right.mpr (by simp [hne]))

/-- For every finite graph `G`, the prism `G □ K₂` satisfies `γ_{1, 1}(G □ K₂) ≤ 2 * γ(G)` by
lifting an optimal dominating set of `G` across both `K₂`-fibers. -/
theorem oneTDominationNumber_one_boxProd_top_fin_two_le [Fintype V] (G : SimpleGraph V) :
    (G □ (⊤ : SimpleGraph (Fin 2))).oneTDominationNumber 1 ≤ 2 * G.dominationNumber := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  rw [isDominatingSet_iff] at hS
  let D : Finset (V × Fin 2) := S ×ˢ Finset.univ
  have htot : (G □ (⊤ : SimpleGraph (Fin 2))).IsOneTDominatingSet 1 (D : Set (V × Fin 2)) := by
    rw [isOneTDominatingSet_one_iff]
    rintro ⟨u, j⟩
    rcases hS u with hu | ⟨v, hv, hadj⟩
    · have hne := fin_two_ne_add_one j
      exact ⟨(u, j + 1), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hu, Finset.mem_univ _⟩,
        boxProd_adj_right.mpr (by simp [hne])⟩
    · exact ⟨(v, j), Finset.mem_product.mpr ⟨Finset.mem_coe.mp hv, Finset.mem_univ _⟩,
        boxProd_adj_left.mpr hadj⟩
  have hDcard : D.card = 2 * G.dominationNumber := by
    rw [Finset.card_product, hcard, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact ((G □ (⊤ : SimpleGraph (Fin 2))).oneTDominationNumber_le_of_isOneTDominatingSet
    htot).trans_eq hDcard

/-- For every finite graph `G`, the prism `G □ K₂` satisfies `γ_t(G □ K₂) ≤ 2 * γ(G)`. -/
theorem totalDominationNumber_boxProd_top_fin_two_le [Fintype V] (G : SimpleGraph V) :
    totalDominationNumber (G □ (⊤ : SimpleGraph (Fin 2))) ≤ 2 * G.dominationNumber :=
  (G □ (⊤ : SimpleGraph (Fin 2))).oneTDominationNumber_one_eq_totalDominationNumber.symm.trans_le
    (oneTDominationNumber_one_boxProd_top_fin_two_le G)

/-- **Azarija--Henning--Klavžar / Goddard--Henning Prism Theorem**: for every finite bipartite
graph `G`, the `(1, 1)`-domination number of the prism `G □ K₂` equals `2 * γ(G)`. -/
theorem IsBipartite.oneTDominationNumber_one_boxProd_top_fin_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    (G □ (⊤ : SimpleGraph (Fin 2))).oneTDominationNumber 1 = 2 * G.dominationNumber := by
  classical
  refine le_antisymm (oneTDominationNumber_one_boxProd_top_fin_two_le G) ?_
  obtain ⟨c⟩ := hG
  obtain ⟨D, hD, hcard⟩ :=
    (G □ (⊤ : SimpleGraph (Fin 2))).exists_isOneTDominatingSet_one_card_eq
      (not_isIsolated_boxProd_top_fin_two G)
  rw [isOneTDominatingSet_one_iff] at hD
  let D₀ : Finset (V × Fin 2) := D.filter fun p ↦ c p.1 = p.2
  let D₁ : Finset (V × Fin 2) := D.filter fun p ↦ c p.1 ≠ p.2
  have hdisj : Disjoint D₀ D₁ := Finset.disjoint_left.mpr fun _ hp₀ hp₁ ↦
    (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₀).2
  have hunion : D₀ ∪ D₁ = D := by
    ext p; by_cases hc : c p.1 = p.2 <;> simp [D₀, D₁, hc]
  have hpart : D₀.card + D₁.card = D.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hinj₀ : Set.InjOn Prod.fst (D₀ : Set (V × Fin 2)) := by
    rintro ⟨v₁, j₁⟩ h₁ ⟨v₂, j₂⟩ h₂ (rfl : v₁ = v₂)
    have hc₁ : c v₁ = j₁ := (Finset.mem_filter.mp h₁).2
    have hc₂ : c v₁ = j₂ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext rfl (hc₁.symm.trans hc₂)
  have hinj₁ : Set.InjOn Prod.fst (D₁ : Set (V × Fin 2)) := by
    rintro ⟨v₁, j₁⟩ h₁ ⟨v₂, j₂⟩ h₂ (rfl : v₁ = v₂)
    have hc₁ : c v₁ ≠ j₁ := (Finset.mem_filter.mp h₁).2
    have hc₂ : c v₁ ≠ j₂ := (Finset.mem_filter.mp h₂).2
    exact Prod.ext rfl (by generalize c v₁ = x at hc₁ hc₂; fin_cases x <;> fin_cases j₁ <;>
      fin_cases j₂ <;> simp_all)
  have hdom₀ : G.IsDominatingSet ((D₀.image Prod.fst : Finset V) : Set V) := by
    rw [isDominatingSet_iff]
    intro u
    obtain ⟨⟨v, j⟩, hvD, hadj⟩ := hD (u, c u + 1)
    rcases boxProd_adj.mp hadj with ⟨huv, hj⟩ | ⟨hj, huv⟩
    · dsimp only at huv hj
      have hne : c u ≠ c v := c.valid huv
      have hcv : c v = j := by
        rw [← hj]
        generalize c u = x at hne ⊢
        fin_cases x <;> generalize c v = y at hne ⊢ <;> fin_cases y <;> simp_all
      have hvD₀ : (v, j) ∈ D₀ := Finset.mem_filter.mpr ⟨hvD, hcv⟩
      exact Or.inr ⟨v, Finset.mem_image.mpr ⟨(v, j), hvD₀, rfl⟩, huv⟩
    · dsimp only at hj huv
      subst huv
      have hne : c u + 1 ≠ j := hj.ne
      have hcu : c u = j := by
        generalize c u = x at hne ⊢
        fin_cases x <;> fin_cases j <;> simp_all
      have huD₀ : (u, j) ∈ D₀ := Finset.mem_filter.mpr ⟨hvD, hcu⟩
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, j), huD₀, rfl⟩))
  have hdom₁ : G.IsDominatingSet ((D₁.image Prod.fst : Finset V) : Set V) := by
    rw [isDominatingSet_iff]
    intro u
    obtain ⟨⟨v, j⟩, hvD, hadj⟩ := hD (u, c u)
    rcases boxProd_adj.mp hadj with ⟨huv, hj⟩ | ⟨hj, huv⟩
    · dsimp only at huv hj
      subst hj
      have hcv : c v ≠ c u := (c.valid huv).symm
      have hvD₁ : (v, c u) ∈ D₁ := Finset.mem_filter.mpr ⟨hvD, hcv⟩
      exact Or.inr ⟨v, Finset.mem_image.mpr ⟨(v, c u), hvD₁, rfl⟩, huv⟩
    · dsimp only at hj huv
      subst huv
      have huD₁ : (u, j) ∈ D₁ := Finset.mem_filter.mpr ⟨hvD, hj.ne⟩
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, j), huD₁, rfl⟩))
  have hle₀ : G.dominationNumber ≤ D₀.card :=
    (G.dominationNumber_le_of_isDominatingSet hdom₀).trans_eq (Finset.card_image_of_injOn hinj₀)
  have hle₁ : G.dominationNumber ≤ D₁.card :=
    (G.dominationNumber_le_of_isDominatingSet hdom₁).trans_eq (Finset.card_image_of_injOn hinj₁)
  omega

/-- **Azarija--Henning--Klavžar / Goddard--Henning Prism Theorem**: for every finite bipartite
graph `G`, the total domination number of the prism `G □ K₂` equals `2 * γ(G)`. -/
theorem IsBipartite.totalDominationNumber_boxProd_top_fin_two [Fintype V] {G : SimpleGraph V}
    (hG : G.IsBipartite) :
    totalDominationNumber (G □ (⊤ : SimpleGraph (Fin 2))) = 2 * G.dominationNumber :=
  (G □ (⊤ : SimpleGraph (Fin 2))).oneTDominationNumber_one_eq_totalDominationNumber.symm.trans
    hG.oneTDominationNumber_one_boxProd_top_fin_two

end RegularAndPrism

/-! ### 4. Exact Family Evaluations -/

section ExactFamilies

variable {V : Type*}

/-- On the complete graph `⊤` on `V` with `k < |V|`, `γ_k^L(K_{|V|}) = |V| - k`. -/
theorem kLimitedDominationNumber_top [Fintype V] {k : ℕ} (hk : k < Fintype.card V) :
    (⊤ : SimpleGraph V).kLimitedDominationNumber k = Fintype.card V - k := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk)
  refine le_antisymm ?_ ?_
  · refine kLimitedDominationNumber_le_card_sub_of_le_maxDegree (⊤ : SimpleGraph V) ?_
    rw [maxDegree_top]
    omega
  · obtain ⟨D, hD, hcard⟩ :=
      (⊤ : SimpleGraph V).exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
    rw [isKLimitedDominatingSet_coe_iff] at hD
    have hDne : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have hemp := hD.1
      rw [Finset.coe_empty, isDominatingSet_empty_iff] at hemp
      exact not_isEmpty_of_nonempty V hemp
    obtain ⟨u, hu⟩ := hDne
    have hcompl : Dᶜ ⊆ (⊤ : SimpleGraph V).neighborFinset u \ D := by
      intro w hw
      have hwD : w ∉ D := Finset.mem_compl.mp hw
      have hne : u ≠ w := fun h ↦ hwD (h ▸ hu)
      exact Finset.mem_sdiff.mpr ⟨by simp [hne.symm], hwD⟩
    have hle : Dᶜ.card ≤ k := (Finset.card_le_card hcompl).trans (hD.2 u hu)
    rw [Finset.card_compl] at hle
    omega

/-- Exact `1`-limited domination number of the `n`-vertex path graph:
`γ_1^L(P_n) = ⌈n / 2⌉₊` for every `n : ℕ`. -/
theorem kLimitedDominationNumber_pathGraph_one (n : ℕ) :
    (pathGraph n).kLimitedDominationNumber 1 = ⌈(n : ℝ) / 2⌉₊ := by
  have hceil : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · have h1 : ((2 * q : ℕ) : ℝ) / 2 = (q : ℝ) := by push_cast; ring
      rw [h1, Nat.ceil_natCast]
      omega
    · have h2 : (q : ℝ) < ((2 * q + 1 : ℕ) : ℝ) / 2 := by push_cast; linarith
      have h3 : ((2 * q + 1 : ℕ) : ℝ) / 2 ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hc : ⌈((2 * q + 1 : ℕ) : ℝ) / 2⌉₊ = q + 1 :=
        (Nat.ceil_eq_iff (by omega)).mpr ⟨by simpa using h2, h3⟩
      rw [hc]
      omega
  refine le_antisymm ?_ ?_
  · let D : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      i.1 % 4 = 1 ∨ i.1 % 4 = 2 ∨ (i.1 = n - 1 ∧ (n - 1) % 4 = 0)
    have hlim : (pathGraph n).IsKLimitedDominatingSet 1 (D : Set (Fin n)) := by
      rw [isKLimitedDominatingSet_coe_iff, isDominatingSet_iff]
      refine ⟨fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_,
        fun u hu ↦ Finset.card_le_one.mpr fun a ha b hb ↦ ?_⟩
      · have hnot : ¬ (u.1 % 4 = 1 ∨ u.1 % 4 = 2 ∨ (u.1 = n - 1 ∧ (n - 1) % 4 = 0)) := by
          simpa [D] using hu
        have hlt := u.2
        by_cases hmod : u.1 % 4 = 0
        · have hne : u.1 ≠ n - 1 := fun heq ↦ hnot (Or.inr (Or.inr ⟨heq, heq ▸ hmod⟩))
          refine ⟨⟨u.1 + 1, by omega⟩, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (by dsimp; omega)⟩),
            pathGraph_adj.mpr (Or.inl rfl)⟩
        · have hm3 : u.1 % 4 = 3 := by omega
          refine ⟨⟨u.1 - 1, by omega⟩, Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl (by dsimp; omega))⟩),
            pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
      · obtain ⟨haN, haD⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hbN, hbD⟩ := Finset.mem_sdiff.mp hb
        have _huP : u.1 % 4 = 1 ∨ u.1 % 4 = 2 ∨ (u.1 = n - 1 ∧ (n - 1) % 4 = 0) :=
          (Finset.mem_filter.mp hu).2
        have haP : ¬ (a.1 % 4 = 1 ∨ a.1 % 4 = 2 ∨ (a.1 = n - 1 ∧ (n - 1) % 4 = 0)) := by
          simpa [D] using haD
        have hbP : ¬ (b.1 % 4 = 1 ∨ b.1 % 4 = 2 ∨ (b.1 = n - 1 ∧ (n - 1) % 4 = 0)) := by
          simpa [D] using hbD
        have haAdj := pathGraph_adj.mp ((mem_neighborFinset _ _ _).mp haN)
        have hbAdj := pathGraph_adj.mp ((mem_neighborFinset _ _ _).mp hbN)
        have := u.2; have := a.2; have := b.2
        exact Fin.ext (by omega)
    have hcardD : D.card ≤ (n + 1) / 2 := by
      let f : Fin n → Fin ((n + 1) / 2) := fun i ↦ ⟨i.1 / 2, by have := i.2; omega⟩
      have hinj : Set.InjOn f (D : Set (Fin n)) := by
        intro i hi j hj hij
        have hval : i.1 / 2 = j.1 / 2 := congrArg Fin.val hij
        have hiP := (Finset.mem_filter.mp hi).2
        have hjP := (Finset.mem_filter.mp hj).2
        have := i.2; have := j.2
        exact Fin.ext (by omega)
      calc
        D.card = (D.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (Fin ((n + 1) / 2)) := Finset.card_le_univ _
        _ = (n + 1) / 2 := Fintype.card_fin _
    rw [hceil]
    exact ((pathGraph n).kLimitedDominationNumber_le_of_isKLimitedDominatingSet hlim).trans hcardD
  · have hlb := (pathGraph n).ceil_div_le_kLimitedDominationNumber 1
    rw [Fintype.card_fin] at hlb
    norm_num at hlb
    exact Nat.ceil_le.mpr hlb

end ExactFamilies

end SimpleGraph
