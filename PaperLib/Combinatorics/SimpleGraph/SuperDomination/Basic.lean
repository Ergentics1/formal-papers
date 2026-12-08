module

public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# Super Domination, Open Irredundance, Upper Domination, and Enclaveless Sets

Reusable foundations for external private neighbors, open irredundant sets, minimal dominating
sets, super dominating sets, and enclaveless sets on canonical Mathlib `SimpleGraph` carriers,
together with the graph invariants $oi(G)$, $OI(G)$, $\Gamma(G)$, $\gamma_{sp}(G)$,
$\Gamma_{sp}(G)$, $\Psi(G)$, and $\psi(G)$, proved under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.HasExternalPrivateNeighbor`, `PaperLib.SimpleGraph.IsOpenIrredundantSet`,
  `PaperLib.SimpleGraph.IsMaximalOpenIrredundantSet`, `PaperLib.SimpleGraph.openIrredundanceNumber`,
  `PaperLib.SimpleGraph.upperOpenIrredundanceNumber`: external private neighbors, open irredundant
  sets, and the invariants $oi(G)$ and $OI(G)$.
- `PaperLib.SimpleGraph.IsMinimalDominatingSet`, `PaperLib.SimpleGraph.upperDominationNumber`:
  minimal dominating sets and $\Gamma(G)$.
- `PaperLib.SimpleGraph.IsSuperDominatingSet`, `PaperLib.SimpleGraph.IsMinimalSuperDominatingSet`,
  `PaperLib.SimpleGraph.superDominationNumber`, `PaperLib.SimpleGraph.upperSuperDominationNumber`:
  super dominating sets and the invariants $\gamma_{sp}(G)$ and $\Gamma_{sp}(G)$.
- `PaperLib.SimpleGraph.IsEnclave`, `PaperLib.SimpleGraph.IsEnclavelessSet`,
  `PaperLib.SimpleGraph.IsMaximalEnclavelessSet`, `PaperLib.SimpleGraph.enclavelessNumber`,
  `PaperLib.SimpleGraph.lowerEnclavelessNumber`: enclaveless sets and $\Psi(G)$, $\psi(G)$.

## Main results

- `PaperLib.SimpleGraph.hasExternalPrivateNeighbor_iff_exists_inter_eq_singleton`,
  `PaperLib.SimpleGraph.isMaximalOpenIrredundantSet_iff_not_insert`,
  `PaperLib.SimpleGraph.upperOpenIrredundanceNumber_eq_sSup_isMaximalOpenIrredundanceSet`,
  `PaperLib.SimpleGraph.openIrredundanceNumber_le_upperOpenIrredundanceNumber`,
  `PaperLib.SimpleGraph.isMinimalDominatingSet_iff_not_sdiff`,
  `PaperLib.SimpleGraph.dominationNumber_le_upperDominationNumber`.
- `PaperLib.SimpleGraph.isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl`,
  `PaperLib.SimpleGraph.IsSuperDominatingSet.isDominatingSet`,
  `PaperLib.SimpleGraph.isMinimalSuperDominatingSet_iff_not_sdiff`,
  `PaperLib.SimpleGraph.dominationNumber_le_superDominationNumber`,
  `PaperLib.SimpleGraph.card_le_two_mul_superDominationNumber`,
  `PaperLib.SimpleGraph.superDominationNumber_sum`,
  `PaperLib.SimpleGraph.upperSuperDominationNumber_sum`,
  `PaperLib.SimpleGraph.superDominationNumber_sigmaGraph`,
  `PaperLib.SimpleGraph.upperSuperDominationNumber_sigmaGraph`.
- `PaperLib.SimpleGraph.isEnclavelessSet_iff_isDominatingSet_compl`,
  `PaperLib.SimpleGraph.isMaximalEnclavelessSet_iff_isMinimalDominatingSet_compl`,
  `PaperLib.SimpleGraph.enclavelessNumber_add_dominationNumber`,
  `PaperLib.SimpleGraph.lowerEnclavelessNumber_add_upperDominationNumber`,
  `PaperLib.SimpleGraph.IsVertexCover.isDominatingSet`,
  `PaperLib.SimpleGraph.IsVertexCover.isMinimalDominatingSet_compl`,
  `PaperLib.SimpleGraph.IsOpenIrredundantSet.isEnclavelessSet`,
  `PaperLib.SimpleGraph.upperOpenIrredundanceNumber_le_enclavelessNumber`,
  `PaperLib.SimpleGraph.top_fin_two_invariants`,
  `PaperLib.SimpleGraph.pathThree_strict_separations`.

## References

- B. Bollobás and E. J. Cockayne, *Graph-theoretic parameters concerning domination, independence,
  and irredundance*, J. Graph Theory **3** (1979), no. 3, 241–249, DOI `10.1002/jgt.3190030306`.
- P. J. Slater, *Enclaveless sets and MK-systems*, J. Res. Nat. Bur. Standards **82** (1977),
  no. 3, 197–202, DOI `10.6028/jres.082.019`.
- M. Lemańska, V. Swaminathan, Y. B. Venkatakrishnan, R. Zuazua, *Super dominating sets in graphs*,
  Proc. Nat. Acad. Sci. India Sect. A **85** (2015), 353–357, DOI `10.1007/s40010-015-0208-2`.
- M. Dettlaff, M. Lemańska, J. A. Rodríguez-Velázquez, R. Zuazua, *On the super domination number
  of lexicographic product graphs*, Discrete Appl. Math. **263** (2019), 118–129,
  DOI `10.1016/j.dam.2018.03.082`.
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

section Helpers

private lemma exists_maximal_superset {V : Type*} [Finite V] {P : Set V → Prop} {S : Set V}
    (hS : P S) : ∃ T : Set V, S ⊆ T ∧ P T ∧ ∀ U : Set V, P U → T ⊆ U → U = T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ℱ := Finset.univ.filter fun T : Finset V ↦ S ⊆ (T : Set V) ∧ P (T : Set V)
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨S.toFinset, by simp [ℱ, hS]⟩
  have hMp := (Finset.mem_filter.mp hM).2
  refine ⟨M, hMp.1, hMp.2, fun U hU hMU ↦ ?_⟩
  have hUm : U.toFinset ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMp.1.trans (by simpa using hMU), by simpa using hU⟩
  have hsub : M ⊆ U.toFinset := by simpa using hMU
  have heq : M = U.toFinset := Finset.eq_of_subset_of_card_le hsub (hmax U.toFinset hUm)
  simpa [Set.coe_toFinset] using congrArg ((↑) : Finset V → Set V) heq.symm

private lemma exists_minimal_subset {V : Type*} [Finite V] {P : Set V → Prop} {S : Set V}
    (hS : P S) : ∃ T : Set V, T ⊆ S ∧ P T ∧ ∀ U : Set V, P U → U ⊆ T → U = T := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let ℱ := Finset.univ.filter fun T : Finset V ↦ (T : Set V) ⊆ S ∧ P (T : Set V)
  obtain ⟨M, hM, hmin⟩ := Finset.exists_min_image ℱ Finset.card ⟨S.toFinset, by simp [ℱ, hS]⟩
  have hMp := (Finset.mem_filter.mp hM).2
  refine ⟨M, hMp.1, hMp.2, fun U hU hUM ↦ ?_⟩
  have hUm : U.toFinset ∈ ℱ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun x hx ↦ hMp.1 (hUM (by simpa using hx)), by simpa using hU⟩
  have hsub : U.toFinset ⊆ M := by simpa using hUM
  have heq : U.toFinset = M := Finset.eq_of_subset_of_card_le hsub (hmin U.toFinset hUm)
  simpa [Set.coe_toFinset] using congrArg ((↑) : Finset V → Set V) heq

private lemma maximal_iff_not_insert {V : Type*} {P : Set V → Prop}
    (hanti : ∀ {A B : Set V}, P B → A ⊆ B → P A) (S : Set V) :
    (P S ∧ ∀ T : Set V, P T → S ⊆ T → T = S) ↔ P S ∧ ∀ x ∉ S, ¬ P (insert x S) := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨hS, fun x hx hP ↦ hx ?_⟩, fun ⟨hS, hnot⟩ ↦ ⟨hS, fun T hT hST ↦ ?_⟩⟩
  · have heq := hmax (insert x S) hP (Set.subset_insert x S)
    rw [← heq]
    exact Set.mem_insert x S
  · by_contra hne
    obtain ⟨x, hxT, hxS⟩ := (Set.ssubset_iff_exists.mp (lt_of_le_of_ne hST (Ne.symm hne))).2
    exact hnot x hxS (hanti hT (Set.insert_subset hxT hST))

private lemma minimal_iff_not_sdiff {V : Type*} {P : Set V → Prop}
    (hmono : ∀ {A B : Set V}, P A → A ⊆ B → P B) (S : Set V) :
    (P S ∧ ∀ T : Set V, P T → T ⊆ S → T = S) ↔ P S ∧ ∀ u ∈ S, ¬ P (S \ {u}) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, fun u hu hP ↦ ?_⟩, fun ⟨hS, hnot⟩ ↦ ⟨hS, fun T hT hTS ↦ ?_⟩⟩
  · rw [← hmin (S \ {u}) hP Set.sdiff_subset] at hu; exact hu.2 rfl
  · by_contra hne
    obtain ⟨u, huS, huT⟩ := (Set.ssubset_iff_exists.mp (lt_of_le_of_ne hTS hne)).2
    exact hnot u huS (hmono hT (Set.subset_sdiff_singleton hTS huT))

private lemma image_symm_image {V W : Type*} (e : V ≃ W) (T : Set W) :
    e '' (e.symm '' T) = T := by rw [Set.image_image]; simp

private lemma iso_maximal_image_iff {V W : Type*} {P : Set V → Prop} {Q : Set W → Prop}
    (e : V ≃ W) (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) (S : Set V) :
    (Q (e '' S) ∧ ∀ T : Set W, Q T → e '' S ⊆ T → T = e '' S) ↔
      (P S ∧ ∀ T : Set V, P T → S ⊆ T → T = S) := by
  refine ⟨fun ⟨hS, hmax⟩ ↦ ⟨(hPQ S).mp hS, fun T hT hST ↦ ?_⟩, fun ⟨hS, hmax⟩ ↦ ?_⟩
  · exact Set.image_injective.mpr e.injective (hmax (e '' T) ((hPQ T).mpr hT) (Set.image_mono hST))
  · refine ⟨(hPQ S).mpr hS, fun T hT hST ↦ ?_⟩
    have hpre : P (e.symm '' T) := (hPQ _).mp (by rwa [image_symm_image])
    have hsub : S ⊆ e.symm '' T := fun x hx ↦ ⟨e x, hST ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    simpa [image_symm_image] using congrArg (Set.image e) (hmax (e.symm '' T) hpre hsub)

private lemma iso_minimal_image_iff {V W : Type*} {P : Set V → Prop} {Q : Set W → Prop}
    (e : V ≃ W) (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) (S : Set V) :
    (Q (e '' S) ∧ ∀ T : Set W, Q T → T ⊆ e '' S → T = e '' S) ↔
      (P S ∧ ∀ T : Set V, P T → T ⊆ S → T = S) := by
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨(hPQ S).mp hS, fun T hT hTS ↦ ?_⟩, fun ⟨hS, hmin⟩ ↦ ?_⟩
  · exact Set.image_injective.mpr e.injective (hmin (e '' T) ((hPQ T).mpr hT) (Set.image_mono hTS))
  · refine ⟨(hPQ S).mpr hS, fun T hT hTS ↦ ?_⟩
    have hpre : P (e.symm '' T) := (hPQ _).mp (by rwa [image_symm_image])
    have hsub : e.symm '' T ⊆ S := by
      rintro x ⟨y, hy, rfl⟩; obtain ⟨z, hz, hyz⟩ := hTS hy; simpa [← hyz] using hz
    simpa [image_symm_image] using congrArg (Set.image e) (hmin (e.symm '' T) hpre hsub)

private lemma exists_finset_card_eq_sInf {V : Type*} {P : Set V → Prop}
    (h0 : ∃ S : Finset V, P (S : Set V)) :
    ∃ S : Finset V, P (S : Set V) ∧
      S.card = sInf {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} :=
  Nat.sInf_mem (s := {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k})
    (let ⟨S, hS⟩ := h0; ⟨S.card, S, hS, rfl⟩)

private lemma bddAbove_card_set {V : Type*} [Finite V] (P : Set V → Prop) :
    BddAbove {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} :=
  let _ := Fintype.ofFinite V
  ⟨Fintype.card V, fun _ ⟨S, _, hc⟩ ↦ hc ▸ S.card_le_univ⟩

private lemma exists_finset_card_eq_sSup {V : Type*} [Finite V] {P : Set V → Prop}
    (h0 : ∃ S : Finset V, P (S : Set V)) :
    ∃ S : Finset V, P (S : Set V) ∧
      S.card = sSup {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} :=
  Nat.sSup_mem (s := {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k})
    (let ⟨S, hS⟩ := h0; ⟨S.card, S, hS, rfl⟩) (bddAbove_card_set P)

private lemma card_le_sSup_card {V : Type*} [Finite V] {P : Set V → Prop} {S : Finset V}
    (hS : P (S : Set V)) : S.card ≤ sSup {k | ∃ T : Finset V, P (T : Set V) ∧ T.card = k} :=
  le_csSup (bddAbove_card_set P) ⟨S, hS, rfl⟩

private lemma sSup_eq_sSup_maximal {V : Type*} [Finite V] {P : Set V → Prop} (h0 : P ∅) :
    sSup {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} =
      sSup {k | ∃ S : Finset V,
        (P (S : Set V) ∧ ∀ T : Set V, P T → (S : Set V) ⊆ T → T = S) ∧ S.card = k} := by
  classical
  let _ := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_finset_card_eq_sSup (V := V) (P := P) ⟨∅, by simpa using h0⟩
    obtain ⟨T, hST, hT, hmax⟩ := exists_maximal_superset hS
    have hle : S.card ≤ T.toFinset.card := Finset.card_le_card (by simpa using hST)
    have hmem : P (T.toFinset : Set V) ∧
        ∀ U : Set V, P U → (T.toFinset : Set V) ⊆ U → U = (T.toFinset : Set V) :=
      ⟨by simpa using hT, by simpa using hmax⟩
    exact hcard ▸ hle.trans
      (card_le_sSup_card (P := fun U ↦ P U ∧ ∀ W : Set V, P W → U ⊆ W → W = U) hmem)
  · obtain ⟨T, _, hT, hmax⟩ := exists_maximal_superset h0
    have hne : {k | ∃ S : Finset V,
        (P (S : Set V) ∧ ∀ U : Set V, P U → (S : Set V) ⊆ U → U = S) ∧ S.card = k}.Nonempty :=
      ⟨T.toFinset.card, T.toFinset, ⟨by simpa using hT, by simpa using hmax⟩, rfl⟩
    exact csSup_le hne fun _ ⟨U, hU, hc⟩ ↦ hc ▸ card_le_sSup_card hU.1

private lemma card_set_congr {V W : Type*} {P : Set V → Prop}
    {Q : Set W → Prop} (e : V ≃ W) (hPQ : ∀ S : Set V, Q (e '' S) ↔ P S) :
    {k | ∃ S : Finset V, P (S : Set V) ∧ S.card = k} =
      {k | ∃ T : Finset W, Q (T : Set W) ∧ T.card = k} := by
  ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (hPQ (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (hPQ (e.symm '' (T : Set W))).mp (by simpa [image_symm_image])

end Helpers

/-! ### 1. External Private Neighbors and Open Irredundance -/

section OpenIrredundance

variable {V W : Type*}

/-- A vertex `u` has an **external private neighbor** with respect to `S` in `G` if there is
a neighbor of `u` lying outside the closed neighborhood of `S \ {u}`. -/
def HasExternalPrivateNeighbor (G : SimpleGraph V) (S : Set V) (u : V) : Prop :=
  (G.neighborSet u \ G.setClosedNeighborSet (S \ {u})).Nonempty

lemma hasExternalPrivateNeighbor_def (G : SimpleGraph V) (S : Set V) (u : V) :
    HasExternalPrivateNeighbor G S u ↔
      (G.neighborSet u \ G.setClosedNeighborSet (S \ {u})).Nonempty := Iff.rfl

/-- Characterization of having an external private neighbor: there exists `v ∉ S` adjacent to `u`
whose only neighbor in `S` is `u`. -/
@[grind =]
lemma hasExternalPrivateNeighbor_iff (G : SimpleGraph V) (S : Set V) (u : V) :
    HasExternalPrivateNeighbor G S u ↔
      ∃ v ∉ S, G.Adj u v ∧ ∀ w ∈ S, G.Adj v w → w = u := by
  rw [hasExternalPrivateNeighbor_def]
  refine ⟨fun ⟨v, hvN, hvC⟩ ↦ ?_, fun ⟨v, hvS, huv, huniq⟩ ↦ ?_⟩
  · rw [mem_neighborSet] at hvN; rw [mem_setClosedNeighborSet, not_or] at hvC
    refine ⟨v, fun hvS ↦ hvC.1 ⟨hvS, (G.ne_of_adj hvN).symm⟩, hvN, fun w hwS hvw ↦ ?_⟩
    by_contra hwu; exact hvC.2 ⟨w, ⟨hwS, hwu⟩, hvw.symm⟩
  · refine ⟨v, huv, ?_⟩
    rw [mem_setClosedNeighborSet, not_or]
    exact ⟨fun h ↦ hvS h.1, fun ⟨w, ⟨hwS, hwu⟩, hwv⟩ ↦ hwu (huniq w hwS hwv.symm)⟩

/-- When `u ∈ S`, `u` has an external private neighbor wrt `S` iff some `v ∉ S` adjacent to `u`
satisfies $N(v) \cap S = \{u\}$. -/
lemma hasExternalPrivateNeighbor_iff_exists_inter_eq_singleton {G : SimpleGraph V} {S : Set V}
    {u : V} (hu : u ∈ S) :
    HasExternalPrivateNeighbor G S u ↔ ∃ v ∉ S, G.Adj u v ∧ G.neighborSet v ∩ S = {u} := by
  rw [hasExternalPrivateNeighbor_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun huv ↦ ⟨?_, ?_⟩
  · intro huniq; ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff]
    exact ⟨fun ⟨hvw, hwS⟩ ↦ huniq w hwS hvw, fun h ↦ h ▸ ⟨huv.symm, hu⟩⟩
  · intro hinter w hwS hvw
    have hw : w ∈ G.neighborSet v ∩ S := ⟨hvw, hwS⟩; rwa [hinter, Set.mem_singleton_iff] at hw

lemma HasExternalPrivateNeighbor.mono {G : SimpleGraph V} {S T : Set V} {u : V}
    (h : HasExternalPrivateNeighbor G S u) (hTS : T ⊆ S) :
    HasExternalPrivateNeighbor G T u := by
  rw [hasExternalPrivateNeighbor_iff] at h ⊢; obtain ⟨v, hvS, huv, huniq⟩ := h
  exact ⟨v, fun hvT ↦ hvS (hTS hvT), huv, fun w hwT hvw ↦ huniq w (hTS hwT) hvw⟩

lemma Iso.hasExternalPrivateNeighbor_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) (u : V) :
    HasExternalPrivateNeighbor H (e '' S) (e u) ↔ HasExternalPrivateNeighbor G S u := by
  simp only [hasExternalPrivateNeighbor_iff]
  refine ⟨fun ⟨y, hy, huy, huniq⟩ ↦ ?_, fun ⟨v, hv, huv, huniq⟩ ↦ ?_⟩
  · refine ⟨e.symm y, fun hm ↦ hy ⟨e.symm y, hm, e.apply_symm_apply y⟩,
      e.map_adj_iff.mp (by simpa using huy), fun w hw hvw ↦ ?_⟩
    exact e.injective (huniq (e w) ⟨w, hw, rfl⟩ (by simpa using e.map_adj_iff.mpr hvw))
  · refine ⟨e v, fun ⟨w, hw, hwe⟩ ↦ hv (e.injective hwe ▸ hw), e.map_adj_iff.mpr huv, ?_⟩
    rintro _ ⟨w, hw, rfl⟩ hvw; exact congrArg e (huniq w hw (e.map_adj_iff.mp hvw))

/-- A vertex set `S` is **open irredundant** in `G` if every vertex in `S` has an external
private neighbor with respect to `S`. -/
def IsOpenIrredundantSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, HasExternalPrivateNeighbor G S u

lemma isOpenIrredundantSet_def (G : SimpleGraph V) (S : Set V) :
    IsOpenIrredundantSet G S ↔ ∀ u ∈ S, HasExternalPrivateNeighbor G S u := Iff.rfl

@[grind =]
lemma isOpenIrredundantSet_iff (G : SimpleGraph V) (S : Set V) :
    IsOpenIrredundantSet G S ↔
      ∀ u ∈ S, ∃ v ∉ S, G.Adj u v ∧ ∀ w ∈ S, G.Adj v w → w = u := by
  simp only [isOpenIrredundantSet_def, hasExternalPrivateNeighbor_iff]

lemma IsOpenIrredundantSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsOpenIrredundantSet G S) (hTS : T ⊆ S) : IsOpenIrredundantSet G T :=
  fun u hu ↦ (hS u (hTS hu)).mono hTS

lemma isOpenIrredundantSet_empty (G : SimpleGraph V) : IsOpenIrredundantSet G ∅ :=
  fun _ ↦ False.elim

lemma Iso.isOpenIrredundantSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : IsOpenIrredundantSet H (e '' S) ↔ IsOpenIrredundantSet G S := by
  simp only [isOpenIrredundantSet_def]
  refine ⟨fun h u hu ↦ ((Iso.hasExternalPrivateNeighbor_image_iff e) S u).mp (h (e u) ⟨u, hu, rfl⟩),
    fun h _ hmem ↦ ?_⟩
  rcases hmem with ⟨u, hu, rfl⟩
  exact ((Iso.hasExternalPrivateNeighbor_image_iff e) S u).mpr (h u hu)

/-- Decidability of open irredundance for a finset in a finite decidable graph. -/
instance decidableIsOpenIrredundantSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsOpenIrredundantSet G (S : Set V)) :=
  decidable_of_iff' (∀ u ∈ S, ∃ v : V, v ∉ S ∧ G.Adj u v ∧ ∀ w ∈ S, G.Adj v w → w = u)
    (by simpa only [Finset.mem_coe] using isOpenIrredundantSet_iff G (S : Set V))

/-- A vertex set `S` is a **maximal open irredundant set** in `G` if `S` is open irredundant
and no proper superset of `S` is open irredundant. -/
@[expose]
def IsMaximalOpenIrredundantSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsOpenIrredundantSet G S ∧ ∀ T : Set V, IsOpenIrredundantSet G T → S ⊆ T → T = S

lemma isMaximalOpenIrredundantSet_def (G : SimpleGraph V) (S : Set V) :
    IsMaximalOpenIrredundantSet G S ↔
      IsOpenIrredundantSet G S ∧ ∀ T : Set V, IsOpenIrredundantSet G T → S ⊆ T → T = S := Iff.rfl

lemma isMaximalOpenIrredundantSet_iff_not_insert (G : SimpleGraph V) (S : Set V) :
    IsMaximalOpenIrredundantSet G S ↔
      IsOpenIrredundantSet G S ∧ ∀ x ∉ S, ¬ IsOpenIrredundantSet G (insert x S) :=
  maximal_iff_not_insert (fun hB hAB ↦ hB.mono hAB) S

/-- Every open irredundant set in a finite graph extends to a maximal open irredundant set. -/
theorem IsOpenIrredundantSet.exists_isMaximalOpenIrredundantSet_superset [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsOpenIrredundantSet G S) :
    ∃ T : Set V, S ⊆ T ∧ IsMaximalOpenIrredundantSet G T := exists_maximal_superset hS

/-- Every finite graph admits a maximal open irredundant set. -/
theorem exists_isMaximalOpenIrredundantSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsMaximalOpenIrredundantSet G S :=
  let ⟨T, _, hT⟩ := (isOpenIrredundantSet_empty G).exists_isMaximalOpenIrredundantSet_superset
  ⟨T, hT⟩

lemma Iso.isMaximalOpenIrredundantSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsMaximalOpenIrredundantSet H (e '' S) ↔ IsMaximalOpenIrredundantSet G S :=
  iso_maximal_image_iff e.toEquiv (Iso.isOpenIrredundantSet_image_iff e) S

/-- Decidability of maximal open irredundance for a finset in a finite decidable graph. -/
instance decidableIsMaximalOpenIrredundantSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsMaximalOpenIrredundantSet G (S : Set V)) :=
  decidable_of_iff'
    (IsOpenIrredundantSet G (S : Set V) ∧
      ∀ x : V, x ∉ S → ¬ IsOpenIrredundantSet G ((insert x S : Finset V) : Set V))
    (by
      rw [isMaximalOpenIrredundantSet_iff_not_insert]
      simp only [Finset.mem_coe, Finset.coe_insert])

/-- The **open irredundance number** $oi(G)$ of a finite graph `G`: the minimum cardinality of a
maximal open irredundant set in `G`. -/
noncomputable def openIrredundanceNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsMaximalOpenIrredundantSet G (S : Set V) ∧ S.card = k}

lemma openIrredundanceNumber_def [Fintype V] (G : SimpleGraph V) :
    openIrredundanceNumber G =
      sInf {k | ∃ S : Finset V, IsMaximalOpenIrredundantSet G (S : Set V) ∧ S.card = k} := by
  rw [openIrredundanceNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a maximal open irredundant finset achieving `oi(G)`. -/
theorem exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsMaximalOpenIrredundantSet G (S : Set V) ∧ S.card = openIrredundanceNumber G := by
  classical
  obtain ⟨S, hS⟩ := exists_isMaximalOpenIrredundantSet G
  rw [openIrredundanceNumber_def]
  exact exists_finset_card_eq_sInf ⟨S.toFinset, by simpa using hS⟩

lemma openIrredundanceNumber_le_of_isMaximalOpenIrredundantSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsMaximalOpenIrredundantSet G (S : Set V)) :
    openIrredundanceNumber G ≤ S.card := by
  rw [openIrredundanceNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma openIrredundanceNumber_le_card [Fintype V] (G : SimpleGraph V) :
    openIrredundanceNumber G ≤ Fintype.card V :=
  let ⟨S, _, hcard⟩ := exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber G
  hcard ▸ S.card_le_univ

lemma Iso.openIrredundanceNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : openIrredundanceNumber G = openIrredundanceNumber H := by
  simp only [openIrredundanceNumber_def]
  exact congrArg sInf (card_set_congr e.toEquiv (Iso.isMaximalOpenIrredundantSet_image_iff e))

/-- The **upper open irredundance number** $OI(G)$ of a finite graph `G`: the maximum cardinality
of an open irredundant set in `G`. -/
noncomputable def upperOpenIrredundanceNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsOpenIrredundantSet G (S : Set V) ∧ S.card = k}

lemma upperOpenIrredundanceNumber_def [Fintype V] (G : SimpleGraph V) :
    upperOpenIrredundanceNumber G =
      sSup {k | ∃ S : Finset V, IsOpenIrredundantSet G (S : Set V) ∧ S.card = k} := by
  rw [upperOpenIrredundanceNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits an open irredundant finset achieving `OI(G)`. -/
theorem exists_isOpenIrredundantSet_card_eq_upperOpenIrredundanceNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsOpenIrredundantSet G (S : Set V) ∧ S.card = upperOpenIrredundanceNumber G := by
  rw [upperOpenIrredundanceNumber_def]
  exact exists_finset_card_eq_sSup ⟨∅, by simpa using isOpenIrredundantSet_empty G⟩

lemma card_le_upperOpenIrredundanceNumber [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsOpenIrredundantSet G (S : Set V)) : S.card ≤ upperOpenIrredundanceNumber G := by
  rw [upperOpenIrredundanceNumber_def]; exact card_le_sSup_card hS

/-- `OI(G)` equals the supremum of cardinalities of maximal open irredundant sets. -/
theorem upperOpenIrredundanceNumber_eq_sSup_isMaximalOpenIrredundanceSet [Fintype V]
    (G : SimpleGraph V) :
    upperOpenIrredundanceNumber G =
      sSup {k | ∃ S : Finset V, IsMaximalOpenIrredundantSet G (S : Set V) ∧ S.card = k} := by
  rw [upperOpenIrredundanceNumber_def]
  exact sSup_eq_sSup_maximal (isOpenIrredundantSet_empty G)

/-- Every finite graph admits a maximal open irredundant finset achieving `OI(G)`. -/
theorem exists_isMaximalOpenIrredundantSet_card_eq_upperOpenIrredundanceNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsMaximalOpenIrredundantSet G (S : Set V) ∧ S.card = upperOpenIrredundanceNumber G := by
  classical
  obtain ⟨S, hS⟩ := exists_isMaximalOpenIrredundantSet G
  rw [upperOpenIrredundanceNumber_eq_sSup_isMaximalOpenIrredundanceSet G]
  exact exists_finset_card_eq_sSup ⟨S.toFinset, by simpa using hS⟩

theorem openIrredundanceNumber_le_upperOpenIrredundanceNumber [Fintype V] (G : SimpleGraph V) :
    openIrredundanceNumber G ≤ upperOpenIrredundanceNumber G :=
  let ⟨_, hS, hcard⟩ := exists_isMaximalOpenIrredundantSet_card_eq_upperOpenIrredundanceNumber G
  hcard ▸ openIrredundanceNumber_le_of_isMaximalOpenIrredundantSet hS

lemma upperOpenIrredundanceNumber_le_card [Fintype V] (G : SimpleGraph V) :
    upperOpenIrredundanceNumber G ≤ Fintype.card V :=
  let ⟨S, _, hcard⟩ := exists_isOpenIrredundantSet_card_eq_upperOpenIrredundanceNumber G
  hcard ▸ S.card_le_univ

lemma Iso.upperOpenIrredundanceNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    upperOpenIrredundanceNumber G = upperOpenIrredundanceNumber H := by
  simp only [upperOpenIrredundanceNumber_def]
  exact congrArg sSup (card_set_congr e.toEquiv (Iso.isOpenIrredundantSet_image_iff e))

end OpenIrredundance

/-! ### 2. Minimal Dominating Sets and Upper Domination Number -/

section UpperDomination

variable {V W : Type*}

/-- A vertex set `S` is a **minimal dominating set** of `G` if `S` dominates `G` and no proper
subset of `S` dominates `G`. -/
@[expose]
def IsMinimalDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsDominatingSet S ∧ ∀ T : Set V, G.IsDominatingSet T → T ⊆ S → T = S

lemma isMinimalDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsMinimalDominatingSet G S ↔
      G.IsDominatingSet S ∧ ∀ T : Set V, G.IsDominatingSet T → T ⊆ S → T = S := Iff.rfl

lemma isMinimalDominatingSet_iff_not_sdiff (G : SimpleGraph V) (S : Set V) :
    IsMinimalDominatingSet G S ↔ G.IsDominatingSet S ∧ ∀ u ∈ S, ¬ G.IsDominatingSet (S \ {u}) :=
  minimal_iff_not_sdiff (fun hA hAB ↦ hA.mono hAB) S

/-- Every dominating set in a finite graph contains a minimal dominating set. -/
theorem IsDominatingSet.exists_isMinimalDominatingSet_subset [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsDominatingSet S) :
    ∃ T : Set V, T ⊆ S ∧ IsMinimalDominatingSet G T := exists_minimal_subset hS

/-- Every finite graph admits a minimal dominating set. -/
theorem exists_isMinimalDominatingSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsMinimalDominatingSet G S :=
  let ⟨T, _, hT⟩ := IsDominatingSet.exists_isMinimalDominatingSet_subset G.isDominatingSet_univ
  ⟨T, hT⟩

lemma Iso.isMinimalDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : IsMinimalDominatingSet H (e '' S) ↔ IsMinimalDominatingSet G S :=
  iso_minimal_image_iff e.toEquiv e.isDominatingSet_image_iff S

/-- Decidability of minimal domination for a finset in a finite decidable graph. -/
instance decidableIsMinimalDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsMinimalDominatingSet G (S : Set V)) :=
  decidable_of_iff'
    (G.IsDominatingSet (S : Set V) ∧ ∀ u ∈ S, ¬ G.IsDominatingSet ((S.erase u : Finset V) : Set V))
    (by rw [isMinimalDominatingSet_iff_not_sdiff]; simp only [Finset.mem_coe, Finset.coe_erase])

/-- The **upper domination number** $\Gamma(G)$ of a finite graph `G`: the maximum cardinality
of a minimal dominating set in `G`. -/
noncomputable def upperDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsMinimalDominatingSet G (S : Set V) ∧ S.card = k}

lemma upperDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    upperDominationNumber G =
      sSup {k | ∃ S : Finset V, IsMinimalDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [upperDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a minimal dominating finset achieving `Γ(G)`. -/
theorem exists_isMinimalDominatingSet_card_eq_upperDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsMinimalDominatingSet G (S : Set V) ∧ S.card = upperDominationNumber G := by
  classical
  obtain ⟨S, hS⟩ := exists_isMinimalDominatingSet G
  rw [upperDominationNumber_def]
  exact exists_finset_card_eq_sSup ⟨S.toFinset, by simpa using hS⟩

lemma card_le_upperDominationNumber [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsMinimalDominatingSet G (S : Set V)) : S.card ≤ upperDominationNumber G := by
  rw [upperDominationNumber_def]; exact card_le_sSup_card hS

theorem dominationNumber_le_upperDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ upperDominationNumber G :=
  let ⟨_, hS, hcard⟩ := exists_isMinimalDominatingSet_card_eq_upperDominationNumber G
  hcard ▸ G.dominationNumber_le_of_isDominatingSet hS.1

lemma upperDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    upperDominationNumber G ≤ Fintype.card V :=
  let ⟨S, _, hcard⟩ := exists_isMinimalDominatingSet_card_eq_upperDominationNumber G
  hcard ▸ S.card_le_univ

lemma Iso.upperDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : upperDominationNumber G = upperDominationNumber H := by
  simp only [upperDominationNumber_def]
  exact congrArg sSup (card_set_congr e.toEquiv (Iso.isMinimalDominatingSet_image_iff e))

end UpperDomination

/-! ### 3. Super Dominating Sets and Super Domination Numbers -/

section SuperDomination

variable {V W : Type*}

/-- A vertex set `S` is a **super dominating set** of `G` if every vertex `v ∉ S` has a neighbor
`u ∈ S` whose only neighbor outside `S` is `v`, i.e. $N(u) \cap S^c = \{v\}$. -/
def IsSuperDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v ∉ S, ∃ u ∈ S, G.neighborSet u ∩ Sᶜ = {v}

lemma isSuperDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsSuperDominatingSet G S ↔ ∀ v ∉ S, ∃ u ∈ S, G.neighborSet u ∩ Sᶜ = {v} := Iff.rfl

/-- Characterization of super domination via unique external neighbors in `Sᶜ`. -/
theorem isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl (G : SimpleGraph V)
    (S : Set V) :
    IsSuperDominatingSet G S ↔
      ∀ v ∉ S, ∃ u ∈ S, G.Adj u v ∧ ∀ w ∉ S, G.Adj u w → w = v := by
  refine forall₂_congr fun v hv ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hinter
    refine ⟨(hinter ▸ Set.mem_singleton v).1, fun w hw hxw ↦ ?_⟩
    have : w ∈ G.neighborSet u ∩ Sᶜ := ⟨hxw, hw⟩; rwa [hinter, Set.mem_singleton_iff] at this
  · rintro ⟨huv, huniq⟩; ext w
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨huw, hw⟩ ↦ huniq w hw huw, fun h ↦ h ▸ ⟨huv, hv⟩⟩

lemma IsSuperDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsSuperDominatingSet G S) : G.IsDominatingSet S := by
  rw [isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl] at hS
  rw [isDominatingSet_iff]; intro v; refine or_iff_not_imp_left.mpr fun hv ↦ ?_
  obtain ⟨u, hu, huv, _⟩ := hS v hv; exact ⟨u, hu, huv.symm⟩

lemma IsSuperDominatingSet.mono {G : SimpleGraph V} {S T : Set V} (hS : IsSuperDominatingSet G S)
    (hST : S ⊆ T) : IsSuperDominatingSet G T := by
  rw [isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl] at hS ⊢
  intro v hvT; obtain ⟨u, huS, huv, huniq⟩ := hS v fun hvS ↦ hvT (hST hvS)
  exact ⟨u, hST huS, huv, fun w hwT huw ↦ huniq w (fun hwS ↦ hwT (hST hwS)) huw⟩

@[simp]
lemma isSuperDominatingSet_univ (G : SimpleGraph V) : IsSuperDominatingSet G Set.univ :=
  fun _ hv ↦ absurd (Set.mem_univ _) hv

@[simp]
lemma isSuperDominatingSet_empty_iff (G : SimpleGraph V) :
    IsSuperDominatingSet G ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦ let ⟨_, hu, _⟩ := h v (Set.notMem_empty v); hu⟩, fun _ v ↦ isEmptyElim v⟩

lemma Iso.isSuperDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : IsSuperDominatingSet H (e '' S) ↔ IsSuperDominatingSet G S := by
  simp only [isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl]
  refine ⟨fun h v hv ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, huv, huniq⟩ := h (e v) fun ⟨w, hw, hwe⟩ ↦ hv (e.injective hwe ▸ hw)
    refine ⟨u, hu, e.map_adj_iff.mp huv, fun w hw huw ↦ e.injective (huniq (e w) ?_ ?_)⟩
    · exact fun ⟨z, hz, hze⟩ ↦ hw (e.injective hze ▸ hz)
    · exact e.map_adj_iff.mpr huw
  · obtain ⟨u, hu, huv, huniq⟩ := h (e.symm y) fun hm ↦ hy ⟨e.symm y, hm, e.apply_symm_apply y⟩
    refine ⟨e u, ⟨u, hu, rfl⟩, by simpa using e.map_adj_iff.mpr huv, fun z hz huz ↦ ?_⟩
    have hz' : e.symm z ∉ S := fun hmem ↦ hz ⟨e.symm z, hmem, e.apply_symm_apply z⟩
    simpa using congrArg e (huniq (e.symm z) hz' (e.map_adj_iff.mp (by simpa using huz)))

/-- Decidability of super domination for a finset in a finite decidable graph. -/
instance decidableIsSuperDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsSuperDominatingSet G (S : Set V)) :=
  decidable_of_iff'
    (∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj u v ∧ ∀ w : V, w ∉ S → G.Adj u w → w = v)
    (by simpa only [Finset.mem_coe] using
      isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl G (S : Set V))

/-- A vertex set `S` is a **minimal super dominating set** of `G` if `S` is super dominating
and no proper subset of `S` is super dominating. -/
@[expose]
def IsMinimalSuperDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsSuperDominatingSet G S ∧ ∀ T : Set V, IsSuperDominatingSet G T → T ⊆ S → T = S

lemma isMinimalSuperDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsMinimalSuperDominatingSet G S ↔
      IsSuperDominatingSet G S ∧ ∀ T : Set V, IsSuperDominatingSet G T → T ⊆ S → T = S := Iff.rfl

lemma isMinimalSuperDominatingSet_iff_not_sdiff (G : SimpleGraph V) (S : Set V) :
    IsMinimalSuperDominatingSet G S ↔
      IsSuperDominatingSet G S ∧ ∀ u ∈ S, ¬ IsSuperDominatingSet G (S \ {u}) :=
  minimal_iff_not_sdiff (fun hA hAB ↦ hA.mono hAB) S

/-- Every super dominating set in a finite graph contains a minimal super dominating set. -/
theorem IsSuperDominatingSet.exists_isMinimalSuperDominatingSet_subset [Finite V]
    {G : SimpleGraph V} {S : Set V} (hS : IsSuperDominatingSet G S) :
    ∃ T : Set V, T ⊆ S ∧ IsMinimalSuperDominatingSet G T := exists_minimal_subset hS

/-- Every finite graph admits a minimal super dominating set. -/
theorem exists_isMinimalSuperDominatingSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsMinimalSuperDominatingSet G S :=
  let ⟨T, _, hT⟩ := (isSuperDominatingSet_univ G).exists_isMinimalSuperDominatingSet_subset; ⟨T, hT⟩

lemma Iso.isMinimalSuperDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    IsMinimalSuperDominatingSet H (e '' S) ↔ IsMinimalSuperDominatingSet G S :=
  iso_minimal_image_iff e.toEquiv (Iso.isSuperDominatingSet_image_iff e) S

/-- Decidability of minimal super domination for a finset in a finite decidable graph. -/
instance decidableIsMinimalSuperDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    Decidable (IsMinimalSuperDominatingSet G (S : Set V)) :=
  decidable_of_iff'
    (IsSuperDominatingSet G (S : Set V) ∧
      ∀ u ∈ S, ¬ IsSuperDominatingSet G ((S.erase u : Finset V) : Set V))
    (by
      rw [isMinimalSuperDominatingSet_iff_not_sdiff]
      simp only [Finset.mem_coe, Finset.coe_erase])

/-- The **super domination number** $\gamma_{sp}(G)$ of a finite graph `G`: the minimum
cardinality of a super dominating set in `G`. -/
noncomputable def superDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsSuperDominatingSet G (S : Set V) ∧ S.card = k}

lemma superDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    superDominationNumber G =
      sInf {k | ∃ S : Finset V, IsSuperDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [superDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a super dominating finset achieving $\gamma_{sp}(G)$. -/
theorem exists_isSuperDominatingSet_card_eq_superDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, IsSuperDominatingSet G (S : Set V) ∧ S.card = superDominationNumber G := by
  rw [superDominationNumber_def]
  exact exists_finset_card_eq_sInf ⟨Finset.univ, by simp⟩

lemma superDominationNumber_le_of_isSuperDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsSuperDominatingSet G (S : Set V)) :
    superDominationNumber G ≤ S.card := by
  rw [superDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

theorem dominationNumber_le_superDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ superDominationNumber G :=
  let ⟨_, hS, hcard⟩ := exists_isSuperDominatingSet_card_eq_superDominationNumber G
  hcard ▸ G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet

/-- Every finite graph satisfies $|V| \le 2\gamma_{sp}(G)$, since each external vertex has a
distinct private witness inside a super dominating set. -/
theorem card_le_two_mul_superDominationNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ 2 * superDominationNumber G := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isSuperDominatingSet_card_eq_superDominationNumber G
  let wit : ∀ v ∈ Sᶜ, ∃ u ∈ S, G.neighborSet u ∩ (S : Set V)ᶜ = {v} :=
    fun v hv ↦ hS v (by simpa using hv)
  let f : {v : V // v ∈ Sᶜ} → {u : V // u ∈ S} :=
    fun v ↦ ⟨(wit v.1 v.2).choose, (wit v.1 v.2).choose_spec.1⟩
  have hf : Function.Injective f := fun v₁ v₂ heq ↦ by
    have h1 := (wit v₁.1 v₁.2).choose_spec.2
    have h2 := (wit v₂.1 v₂.2).choose_spec.2
    have hu : (wit v₁.1 v₁.2).choose = (wit v₂.1 v₂.2).choose := congrArg Subtype.val heq
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp (by rw [← h1, hu, h2]))
  have hcompl : Sᶜ.card ≤ S.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hsum : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  omega

lemma superDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    superDominationNumber G ≤ Fintype.card V :=
  (superDominationNumber_le_of_isSuperDominatingSet (S := Finset.univ) (by simp)).trans_eq
    Finset.card_univ

@[simp]
lemma superDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    superDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((superDominationNumber_le_card G).trans_eq Fintype.card_eq_zero)

@[simp]
lemma superDominationNumber_bot [Fintype V] :
    superDominationNumber (⊥ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (superDominationNumber_le_card (⊥ : SimpleGraph V)) ?_
  obtain ⟨S, hS, hcard⟩ :=
    exists_isSuperDominatingSet_card_eq_superDominationNumber (⊥ : SimpleGraph V)
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun v ↦ by
    by_contra hv
    obtain ⟨_, _, hadj, _⟩ :=
      (isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl (⊥ : SimpleGraph V)
        (S : Set V)).mp hS v (by simpa using hv)
    exact hadj
  rw [← hcard, huniv, Finset.card_univ]

lemma Iso.superDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : superDominationNumber G = superDominationNumber H := by
  simp only [superDominationNumber_def]
  exact congrArg sInf (card_set_congr e.toEquiv (Iso.isSuperDominatingSet_image_iff e))

/-- The **upper super domination number** $\Gamma_{sp}(G)$ of a finite graph `G`: the maximum
cardinality of a minimal super dominating set in `G`. -/
noncomputable def upperSuperDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsMinimalSuperDominatingSet G (S : Set V) ∧ S.card = k}

lemma upperSuperDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    upperSuperDominationNumber G =
      sSup {k | ∃ S : Finset V, IsMinimalSuperDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [upperSuperDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a minimal super dominating finset achieving $\Gamma_{sp}(G)$. -/
theorem exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsMinimalSuperDominatingSet G (S : Set V) ∧ S.card = upperSuperDominationNumber G := by
  classical
  obtain ⟨S, hS⟩ := exists_isMinimalSuperDominatingSet G
  rw [upperSuperDominationNumber_def]
  exact exists_finset_card_eq_sSup ⟨S.toFinset, by simpa using hS⟩

lemma card_le_upperSuperDominationNumber [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsMinimalSuperDominatingSet G (S : Set V)) : S.card ≤ upperSuperDominationNumber G := by
  rw [upperSuperDominationNumber_def]; exact card_le_sSup_card hS

theorem superDominationNumber_le_upperSuperDominationNumber [Fintype V] (G : SimpleGraph V) :
    superDominationNumber G ≤ upperSuperDominationNumber G :=
  let ⟨_, hS, hcard⟩ := exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber G
  hcard ▸ superDominationNumber_le_of_isSuperDominatingSet hS.1

lemma upperSuperDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    upperSuperDominationNumber G ≤ Fintype.card V :=
  let ⟨S, _, hcard⟩ := exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber G
  hcard ▸ S.card_le_univ

@[simp]
lemma upperSuperDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    upperSuperDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((upperSuperDominationNumber_le_card G).trans_eq Fintype.card_eq_zero)

@[simp]
lemma upperSuperDominationNumber_bot [Fintype V] :
    upperSuperDominationNumber (⊥ : SimpleGraph V) = Fintype.card V := by
  refine le_antisymm (upperSuperDominationNumber_le_card (⊥ : SimpleGraph V)) ?_
  have hmin : IsMinimalSuperDominatingSet (⊥ : SimpleGraph V) (Finset.univ : Finset V) := by
    refine ⟨by simp, fun T hT _ ↦ ?_⟩
    rw [Finset.coe_univ]
    refine Set.eq_univ_iff_forall.mpr fun v ↦ by_contra fun hv ↦ ?_
    obtain ⟨_, _, hadj, _⟩ :=
      (isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl (⊥ : SimpleGraph V) T).mp hT v hv
    exact hadj
  simpa using card_le_upperSuperDominationNumber hmin

lemma Iso.upperSuperDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    upperSuperDominationNumber G = upperSuperDominationNumber H := by
  simp only [upperSuperDominationNumber_def]
  exact congrArg sSup (card_set_congr e.toEquiv (Iso.isMinimalSuperDominatingSet_image_iff e))

/-! #### Super Domination on Disjoint Sums and `sigmaGraph` -/

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

/-- A vertex set `S` is super dominating in `G ⊕g H` iff its left and right preimages are super
dominating in `G` and `H`. -/
@[simp]
theorem isSuperDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    IsSuperDominatingSet (G ⊕g H) S ↔
      IsSuperDominatingSet G (Sum.inl ⁻¹' S) ∧ IsSuperDominatingSet H (Sum.inr ⁻¹' S) := by
  simp only [isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl]
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨hG, hH⟩ x hx ↦ ?_⟩
  · obtain ⟨y, hy, hadj, huniq⟩ := h (.inl v) hv
    rcases y with u | u
    · exact ⟨u, hy, sum_adj_inl.mp hadj,
        fun w hw huw ↦ Sum.inl.inj (huniq (.inl w) hw (sum_adj_inl.mpr huw))⟩
    · simp at hadj
  · obtain ⟨y, hy, hadj, huniq⟩ := h (.inr v) hv
    rcases y with u | u
    · simp at hadj
    · exact ⟨u, hy, sum_adj_inr.mp hadj,
        fun w hw huw ↦ Sum.inr.inj (huniq (.inr w) hw (sum_adj_inr.mpr huw))⟩
  · rcases x with v | v
    · obtain ⟨u, hu, huv, huniq⟩ := hG v hx
      refine ⟨.inl u, hu, sum_adj_inl.mpr huv, fun y hy huy ↦ ?_⟩
      rcases y with w | w
      · exact congrArg Sum.inl (huniq w hy (sum_adj_inl.mp huy))
      · simp at huy
    · obtain ⟨u, hu, huv, huniq⟩ := hH v hx
      refine ⟨.inr u, hu, sum_adj_inr.mpr huv, fun y hy huy ↦ ?_⟩
      rcases y with w | w
      · simp at huy
      · exact congrArg Sum.inr (huniq w hy (sum_adj_inr.mp huy))

/-- A vertex set `S` is minimal super dominating in `G ⊕g H` iff its left and right preimages
are minimal super dominating in `G` and `H`. -/
theorem isMinimalSuperDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    IsMinimalSuperDominatingSet (G ⊕g H) S ↔
      IsMinimalSuperDominatingSet G (Sum.inl ⁻¹' S) ∧
        IsMinimalSuperDominatingSet H (Sum.inr ⁻¹' S) := by
  simp only [isMinimalSuperDominatingSet_iff_not_sdiff, isSuperDominatingSet_sum_iff]
  refine ⟨fun ⟨⟨hG, hH⟩, hmin⟩ ↦ ⟨⟨hG, fun u hu hsub ↦ ?_⟩, ⟨hH, fun w hw hsub ↦ ?_⟩⟩,
    fun ⟨⟨hG, hGmin⟩, ⟨hH, hHmin⟩⟩ ↦ ⟨⟨hG, hH⟩, fun x hx hsub ↦ ?_⟩⟩
  · refine hmin (.inl u) hu ⟨?_, ?_⟩
    · simpa [Set.preimage_sdiff, show Sum.inl ⁻¹' {Sum.inl u} = {u} by ext; simp] using hsub
    · simpa [Set.preimage_sdiff, show Sum.inr ⁻¹' {Sum.inl u} = ∅ by ext; simp] using hH
  · refine hmin (.inr w) hw ⟨?_, ?_⟩
    · simpa [Set.preimage_sdiff, show Sum.inl ⁻¹' {Sum.inr w} = ∅ by ext; simp] using hG
    · simpa [Set.preimage_sdiff, show Sum.inr ⁻¹' {Sum.inr w} = {w} by ext; simp] using hsub
  · rcases x with u | w
    · refine hGmin u hx ?_
      simpa [Set.preimage_sdiff, show Sum.inl ⁻¹' {Sum.inl u} = {u} by ext; simp] using hsub.1
    · refine hHmin w hx ?_
      simpa [Set.preimage_sdiff, show Sum.inr ⁻¹' {Sum.inr w} = {w} by ext; simp] using hsub.2

/-- The super domination number is additive over binary disjoint sums:
$\gamma_{sp}(G \oplus H) = \gamma_{sp}(G) + \gamma_{sp}(H)$. -/
theorem superDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    superDominationNumber (G ⊕g H) = superDominationNumber G + superDominationNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := exists_isSuperDominatingSet_card_eq_superDominationNumber G
    obtain ⟨S₂, hS₂, hcard₂⟩ := exists_isSuperDominatingSet_card_eq_superDominationNumber H
    have hsup : IsSuperDominatingSet (G ⊕g H) ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
      (isSuperDominatingSet_sum_iff G H _).mpr <| by
        rw [preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]; exact ⟨hS₁, hS₂⟩
    exact (superDominationNumber_le_of_isSuperDominatingSet hsup).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ := exists_isSuperDominatingSet_card_eq_superDominationNumber (G ⊕g H)
    have hLR := (isSuperDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (superDominationNumber_le_of_isSuperDominatingSet hLR.1)
      (superDominationNumber_le_of_isSuperDominatingSet hLR.2)

/-- The upper super domination number is additive over binary disjoint sums:
$\Gamma_{sp}(G \oplus H) = \Gamma_{sp}(G) + \Gamma_{sp}(H)$. -/
theorem upperSuperDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    upperSuperDominationNumber (G ⊕g H) =
      upperSuperDominationNumber G + upperSuperDominationNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber (G ⊕g H)
    have hLR := (isMinimalSuperDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (card_le_upperSuperDominationNumber hLR.1)
      (card_le_upperSuperDominationNumber hLR.2)
  · obtain ⟨S₁, hS₁, hcard₁⟩ :=
      exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber G
    obtain ⟨S₂, hS₂, hcard₂⟩ :=
      exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber H
    have hmin : IsMinimalSuperDominatingSet (G ⊕g H)
        ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
      (isMinimalSuperDominatingSet_sum_iff G H _).mpr <| by
        rw [preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]; exact ⟨hS₁, hS₂⟩
    exact (by rw [← hcard₁, ← hcard₂, ← Finset.card_disjSum] :
      upperSuperDominationNumber G + upperSuperDominationNumber H = (S₁.disjSum S₂).card) ▸
      card_le_upperSuperDominationNumber hmin

/-- A vertex set `S` is super dominating in `sigmaGraph G` iff for every index `i`,
`Sigma.mk i ⁻¹' S` is super dominating in `G i`. -/
theorem isSuperDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    IsSuperDominatingSet (sigmaGraph G) S ↔
      ∀ i, IsSuperDominatingSet (G i) (Sigma.mk i ⁻¹' S) := by
  simp only [isSuperDominatingSet_iff_hasExternalPrivateNeighbor_compl]
  refine ⟨fun h i v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨⟨j, u⟩, hu, hadj, huniq⟩ := h ⟨i, v⟩ hv
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
    exact ⟨u, hu, hadj', fun w hw huw ↦ sigma_mk_injective (huniq ⟨j, w⟩ hw
      ((sigmaGraph_adj_mk_mk G u w).mpr huw))⟩
  · rcases x with ⟨i, v⟩
    obtain ⟨u, hu, huv, huniq⟩ := h i v hx
    refine ⟨⟨i, u⟩, hu, ⟨rfl, huv⟩, fun y hy huy ↦ ?_⟩
    rcases y with ⟨j, w⟩
    obtain ⟨rfl, huy'⟩ := (sigmaGraph_adj_mk G u w).mp huy
    exact congrArg (Sigma.mk i) (huniq w hy huy')

/-- A vertex set `S` is minimal super dominating in `sigmaGraph G` iff for every index `i`,
`Sigma.mk i ⁻¹' S` is minimal super dominating in `G i`. -/
theorem isMinimalSuperDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    IsMinimalSuperDominatingSet (sigmaGraph G) S ↔
      ∀ i, IsMinimalSuperDominatingSet (G i) (Sigma.mk i ⁻¹' S) := by
  simp only [isMinimalSuperDominatingSet_iff_not_sdiff, isSuperDominatingSet_sigmaGraph_iff]
  refine ⟨fun ⟨hS, hmin⟩ i ↦ ⟨hS i, fun u hu hsub ↦ ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, ?_⟩⟩
  · refine hmin ⟨i, u⟩ hu fun j ↦ ?_
    by_cases hji : j = i
    · subst hji
      simpa [Set.preimage_sdiff, show Sigma.mk j ⁻¹' {⟨j, u⟩} = {u} by ext; simp] using hsub
    · rw [show Sigma.mk j ⁻¹' (S \ {⟨i, u⟩}) = Sigma.mk j ⁻¹' S by ext w; simp [hji]]
      exact hS j
  · rintro ⟨i, u⟩ hu hsub
    refine (h i).2 u hu ?_
    simpa [Set.preimage_sdiff, show Sigma.mk i ⁻¹' {⟨i, u⟩} = {u} by ext; simp] using hsub i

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

private lemma finset_sigma_preimage_eq {ι : Type*} [Fintype ι] {W : ι → Type*}
    (S : Finset (Σ i, W i)) :
    (Finset.univ.sigma fun i ↦ S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S :=
  Finset.coe_injective <| by rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp

/-- The super domination number is additive over finite indexed disjoint unions:
$\gamma_{sp}(\bigsqcup_i G_i) = \sum_i \gamma_{sp}(G_i)$. -/
theorem superDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    superDominationNumber (sigmaGraph G) = ∑ i : ι, superDominationNumber (G i) := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using fun i ↦ exists_isSuperDominatingSet_card_eq_superDominationNumber (G i)
    have hsup : IsSuperDominatingSet (sigmaGraph G)
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isSuperDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]; exact hf i
    exact (superDominationNumber_le_of_isSuperDominatingSet hsup).trans_eq <| by
      simp [Finset.card_sigma, hcard]
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isSuperDominatingSet_card_eq_superDominationNumber (sigmaGraph G)
    have hfib := (isSuperDominatingSet_sigmaGraph_iff G (S : Set (Σ i, W i))).mp hS
    have hle : ∀ i, superDominationNumber (G i) ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i; rw [preimage_sigmaMk_coe_finset] at hi
      exact superDominationNumber_le_of_isSuperDominatingSet hi
    calc
      ∑ i : ι, superDominationNumber (G i)
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = S.card := by rw [← Finset.card_sigma, finset_sigma_preimage_eq]
      _ = superDominationNumber (sigmaGraph G) := hcard

/-- The upper super domination number is additive over finite indexed disjoint unions:
$\Gamma_{sp}(\bigsqcup_i G_i) = \sum_i \Gamma_{sp}(G_i)$. -/
theorem upperSuperDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) :
    upperSuperDominationNumber (sigmaGraph G) = ∑ i : ι, upperSuperDominationNumber (G i) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber (sigmaGraph G)
    have hfib := (isMinimalSuperDominatingSet_sigmaGraph_iff G (S : Set (Σ i, W i))).mp hS
    have hle : ∀ i, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card ≤
        upperSuperDominationNumber (G i) := fun i ↦ by
      have hi := hfib i; rw [preimage_sigmaMk_coe_finset] at hi
      exact card_le_upperSuperDominationNumber hi
    calc
      upperSuperDominationNumber (sigmaGraph G)
          = S.card := hcard.symm
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        congrArg Finset.card (finset_sigma_preimage_eq S).symm
      _ = ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.card_sigma _ _
      _ ≤ ∑ i : ι, upperSuperDominationNumber (G i) := Finset.sum_le_sum fun i _ ↦ hle i
  · classical
    choose f hf hcard using
      fun i ↦ exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber (G i)
    have hmin : IsMinimalSuperDominatingSet (sigmaGraph G)
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isMinimalSuperDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]; exact hf i
    simpa [Finset.card_sigma, hcard] using card_le_upperSuperDominationNumber hmin

end SuperDomination

/-! ### 4. Enclaveless Sets and Enclaveless Numbers -/

section Enclaveless

variable {V W : Type*}

/-- A vertex `v` is an **enclave** of `S` in `G` if $v \in S$ and $N[v] \subseteq S$. -/
def IsEnclave (G : SimpleGraph V) (S : Set V) (v : V) : Prop :=
  v ∈ S ∧ G.closedNeighborSet v ⊆ S

lemma isEnclave_def (G : SimpleGraph V) (S : Set V) (v : V) :
    IsEnclave G S v ↔ v ∈ S ∧ G.closedNeighborSet v ⊆ S := Iff.rfl

@[simp, grind =]
lemma isEnclave_iff (G : SimpleGraph V) (S : Set V) (v : V) :
    IsEnclave G S v ↔ v ∈ S ∧ G.closedNeighborSet v ⊆ S := Iff.rfl

lemma Iso.isEnclave_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (v : V) : IsEnclave H (e '' S) (e v) ↔ IsEnclave G S v := by
  simp only [isEnclave_iff, e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ ?_
  rw [← e.image_closedNeighborSet v, Set.image_subset_image_iff e.injective]

/-- A vertex set `S` is **enclaveless** in `G` if it contains no enclaves. -/
def IsEnclavelessSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v, ¬ IsEnclave G S v

lemma isEnclavelessSet_def (G : SimpleGraph V) (S : Set V) :
    IsEnclavelessSet G S ↔ ∀ v, ¬ IsEnclave G S v := Iff.rfl

/-- `S` is enclaveless in `G` iff every vertex `v ∈ S` has at least one neighbor outside `S`. -/
@[grind =]
lemma isEnclavelessSet_iff (G : SimpleGraph V) (S : Set V) :
    IsEnclavelessSet G S ↔ ∀ v ∈ S, ∃ w ∉ S, G.Adj v w := by
  simp only [isEnclavelessSet_def, isEnclave_iff, not_and, Set.not_subset]
  refine forall₂_congr fun v hv ↦ ⟨fun ⟨w, hwN, hwS⟩ ↦ ⟨w, hwS, ?_⟩, fun ⟨w, hwS, hvw⟩ ↦ ?_⟩
  · rcases (G.mem_closedNeighborSet v w).mp hwN with rfl | hvw
    · exact absurd hv hwS
    · exact hvw
  · exact ⟨w, (G.mem_closedNeighborSet v w).mpr (Or.inr hvw), hwS⟩

/-- A vertex set `S` is enclaveless iff its complement `Sᶜ` is a dominating set. -/
theorem isEnclavelessSet_iff_isDominatingSet_compl (G : SimpleGraph V) (S : Set V) :
    IsEnclavelessSet G S ↔ G.IsDominatingSet Sᶜ := by
  rw [isEnclavelessSet_iff, isDominatingSet_iff]
  simp only [or_iff_not_imp_left, Set.mem_compl_iff, not_not]

lemma IsEnclavelessSet.mono {G : SimpleGraph V} {S T : Set V} (hS : IsEnclavelessSet G S)
    (hTS : T ⊆ S) : IsEnclavelessSet G T :=
  (isEnclavelessSet_iff_isDominatingSet_compl G T).mpr
    (((isEnclavelessSet_iff_isDominatingSet_compl G S).mp hS).mono (Set.compl_subset_compl.mpr hTS))

lemma isEnclavelessSet_empty (G : SimpleGraph V) : IsEnclavelessSet G ∅ := fun _ h ↦ h.1.elim

lemma Iso.isEnclavelessSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : IsEnclavelessSet H (e '' S) ↔ IsEnclavelessSet G S := by
  rw [isEnclavelessSet_iff_isDominatingSet_compl, isEnclavelessSet_iff_isDominatingSet_compl,
    ← Set.image_compl_eq e.bijective, e.isDominatingSet_image_iff]

/-- Decidability of enclavelessness for a finset in a finite decidable graph. -/
instance decidableIsEnclavelessSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsEnclavelessSet G (S : Set V)) :=
  decidable_of_iff' (∀ v ∈ S, ∃ w : V, w ∉ S ∧ G.Adj v w)
    (by simpa only [Finset.mem_coe] using isEnclavelessSet_iff G (S : Set V))

/-- A vertex set `S` is a **maximal enclaveless set** in `G` if `S` is enclaveless and no
proper superset of `S` is enclaveless. -/
@[expose]
def IsMaximalEnclavelessSet (G : SimpleGraph V) (S : Set V) : Prop :=
  IsEnclavelessSet G S ∧ ∀ T : Set V, IsEnclavelessSet G T → S ⊆ T → T = S

lemma isMaximalEnclavelessSet_def (G : SimpleGraph V) (S : Set V) :
    IsMaximalEnclavelessSet G S ↔
      IsEnclavelessSet G S ∧ ∀ T : Set V, IsEnclavelessSet G T → S ⊆ T → T = S := Iff.rfl

lemma isMaximalEnclavelessSet_iff_not_insert (G : SimpleGraph V) (S : Set V) :
    IsMaximalEnclavelessSet G S ↔
      IsEnclavelessSet G S ∧ ∀ x ∉ S, ¬ IsEnclavelessSet G (insert x S) :=
  maximal_iff_not_insert (fun hB hAB ↦ hB.mono hAB) S

/-- A vertex set `S` is maximal enclaveless iff `Sᶜ` is a minimal dominating set. -/
theorem isMaximalEnclavelessSet_iff_isMinimalDominatingSet_compl (G : SimpleGraph V) (S : Set V) :
    IsMaximalEnclavelessSet G S ↔ IsMinimalDominatingSet G Sᶜ := by
  rw [isMaximalEnclavelessSet_def, isMinimalDominatingSet_def,
    isEnclavelessSet_iff_isDominatingSet_compl]
  refine and_congr_right fun _ ↦ ⟨fun h T hT hTS ↦ ?_, fun h T hT hST ↦ ?_⟩
  · have hTc : IsEnclavelessSet G Tᶜ :=
      (isEnclavelessSet_iff_isDominatingSet_compl G Tᶜ).mpr (by simpa using hT)
    simp [← h Tᶜ hTc (Set.subset_compl_comm.mp hTS)]
  · exact compl_inj_iff.mp (h Tᶜ ((isEnclavelessSet_iff_isDominatingSet_compl G T).mp hT)
      (Set.compl_subset_compl.mpr hST))

/-- Every enclaveless set in a finite graph extends to a maximal enclaveless set. -/
theorem IsEnclavelessSet.exists_isMaximalEnclavelessSet_superset [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : IsEnclavelessSet G S) :
    ∃ T : Set V, S ⊆ T ∧ IsMaximalEnclavelessSet G T := exists_maximal_superset hS

/-- Every finite graph admits a maximal enclaveless set. -/
theorem exists_isMaximalEnclavelessSet [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, IsMaximalEnclavelessSet G S :=
  let ⟨T, _, hT⟩ := (isEnclavelessSet_empty G).exists_isMaximalEnclavelessSet_superset; ⟨T, hT⟩

lemma Iso.isMaximalEnclavelessSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : IsMaximalEnclavelessSet H (e '' S) ↔ IsMaximalEnclavelessSet G S :=
  iso_maximal_image_iff e.toEquiv (Iso.isEnclavelessSet_image_iff e) S

/-- Decidability of maximal enclavelessness for a finset in a finite decidable graph. -/
instance decidableIsMaximalEnclavelessSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsMaximalEnclavelessSet G (S : Set V)) :=
  decidable_of_iff'
    (IsEnclavelessSet G (S : Set V) ∧
      ∀ x : V, x ∉ S → ¬ IsEnclavelessSet G ((insert x S : Finset V) : Set V))
    (by
      rw [isMaximalEnclavelessSet_iff_not_insert]
      simp only [Finset.mem_coe, Finset.coe_insert])

/-- The **enclaveless number** $\Psi(G)$ of a finite graph `G`: the maximum cardinality of an
enclaveless set in `G`. -/
noncomputable def enclavelessNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sSup {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsEnclavelessSet G (S : Set V) ∧ S.card = k}

lemma enclavelessNumber_def [Fintype V] (G : SimpleGraph V) :
    enclavelessNumber G =
      sSup {k | ∃ S : Finset V, IsEnclavelessSet G (S : Set V) ∧ S.card = k} := by
  rw [enclavelessNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits an enclaveless finset achieving $\Psi(G)$. -/
theorem exists_isEnclavelessSet_card_eq_enclavelessNumber [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, IsEnclavelessSet G (S : Set V) ∧ S.card = enclavelessNumber G := by
  rw [enclavelessNumber_def]
  exact exists_finset_card_eq_sSup ⟨∅, by simpa using isEnclavelessSet_empty G⟩

lemma card_le_enclavelessNumber [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsEnclavelessSet G (S : Set V)) : S.card ≤ enclavelessNumber G := by
  rw [enclavelessNumber_def]; exact card_le_sSup_card hS

/-- $\Psi(G)$ equals the supremum of cardinalities of maximal enclaveless sets. -/
theorem enclavelessNumber_eq_sSup_isMaximalEnclavelessSet [Fintype V] (G : SimpleGraph V) :
    enclavelessNumber G =
      sSup {k | ∃ S : Finset V, IsMaximalEnclavelessSet G (S : Set V) ∧ S.card = k} := by
  rw [enclavelessNumber_def]
  exact sSup_eq_sSup_maximal (isEnclavelessSet_empty G)

/-- Every finite graph admits a maximal enclaveless finset achieving $\Psi(G)$. -/
theorem exists_isMaximalEnclavelessSet_card_eq_enclavelessNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, IsMaximalEnclavelessSet G (S : Set V) ∧ S.card = enclavelessNumber G := by
  classical
  obtain ⟨S, hS⟩ := exists_isMaximalEnclavelessSet G
  rw [enclavelessNumber_eq_sSup_isMaximalEnclavelessSet G]
  exact exists_finset_card_eq_sSup ⟨S.toFinset, by simpa using hS⟩

lemma enclavelessNumber_le_card [Fintype V] (G : SimpleGraph V) :
    enclavelessNumber G ≤ Fintype.card V :=
  let ⟨S, _, hcard⟩ := exists_isEnclavelessSet_card_eq_enclavelessNumber G
  hcard ▸ S.card_le_univ

/-- Gallai-type identity for enclaveless and domination numbers:
$\Psi(G) + \gamma(G) = |V|$. -/
theorem enclavelessNumber_add_dominationNumber [Fintype V] (G : SimpleGraph V) :
    enclavelessNumber G + G.dominationNumber = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_isEnclavelessSet_card_eq_enclavelessNumber G
    have hdom : G.IsDominatingSet (Sᶜ : Finset V) := by
      simpa only [Finset.coe_compl] using (isEnclavelessSet_iff_isDominatingSet_compl G S).mp hS
    have hle := G.dominationNumber_le_of_isDominatingSet hdom
    have hsum := Finset.card_add_card_compl S
    omega
  · obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    have henc : IsEnclavelessSet G (Dᶜ : Finset V) :=
      (isEnclavelessSet_iff_isDominatingSet_compl G _).mpr (by simpa)
    have hle := card_le_enclavelessNumber henc
    have hsum := Finset.card_add_card_compl D
    omega

@[simp]
lemma enclavelessNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    enclavelessNumber G = 0 :=
  Nat.eq_zero_of_le_zero ((enclavelessNumber_le_card G).trans_eq Fintype.card_eq_zero)

@[simp]
lemma enclavelessNumber_bot [Fintype V] : enclavelessNumber (⊥ : SimpleGraph V) = 0 := by
  obtain ⟨S, hS, hcard⟩ := exists_isEnclavelessSet_card_eq_enclavelessNumber (⊥ : SimpleGraph V)
  have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
    obtain ⟨_, _, hadj⟩ := (isEnclavelessSet_iff (⊥ : SimpleGraph V) S).mp hS v hv; exact hadj
  rw [← hcard, hempty, Finset.card_empty]

lemma Iso.enclavelessNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : enclavelessNumber G = enclavelessNumber H := by
  simp only [enclavelessNumber_def]
  exact congrArg sSup (card_set_congr e.toEquiv (Iso.isEnclavelessSet_image_iff e))

/-- The **lower enclaveless number** $\psi(G)$ of a finite graph `G`: the minimum cardinality
of a maximal enclaveless set in `G`. -/
noncomputable def lowerEnclavelessNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, IsMaximalEnclavelessSet G (S : Set V) ∧ S.card = k}

lemma lowerEnclavelessNumber_def [Fintype V] (G : SimpleGraph V) :
    lowerEnclavelessNumber G =
      sInf {k | ∃ S : Finset V, IsMaximalEnclavelessSet G (S : Set V) ∧ S.card = k} := by
  rw [lowerEnclavelessNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a maximal enclaveless finset achieving $\psi(G)$. -/
theorem exists_isMaximalEnclavelessSet_card_eq_lowerEnclavelessNumber [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V,
      IsMaximalEnclavelessSet G (S : Set V) ∧ S.card = lowerEnclavelessNumber G := by
  classical
  obtain ⟨S, hS⟩ := exists_isMaximalEnclavelessSet G
  rw [lowerEnclavelessNumber_def]
  exact exists_finset_card_eq_sInf ⟨S.toFinset, by simpa using hS⟩

lemma lowerEnclavelessNumber_le_of_isMaximalEnclavelessSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsMaximalEnclavelessSet G (S : Set V)) :
    lowerEnclavelessNumber G ≤ S.card := by
  rw [lowerEnclavelessNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

theorem lowerEnclavelessNumber_le_enclavelessNumber [Fintype V] (G : SimpleGraph V) :
    lowerEnclavelessNumber G ≤ enclavelessNumber G :=
  let ⟨_, hS, hcard⟩ := exists_isMaximalEnclavelessSet_card_eq_enclavelessNumber G
  hcard ▸ lowerEnclavelessNumber_le_of_isMaximalEnclavelessSet hS

/-- Gallai-type identity for lower enclaveless and upper domination numbers:
$\psi(G) + \Gamma(G) = |V|$. -/
theorem lowerEnclavelessNumber_add_upperDominationNumber [Fintype V] (G : SimpleGraph V) :
    lowerEnclavelessNumber G + upperDominationNumber G = Fintype.card V := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hcard⟩ := exists_isMinimalDominatingSet_card_eq_upperDominationNumber G
    have hmax : IsMaximalEnclavelessSet G (Dᶜ : Finset V) :=
      (isMaximalEnclavelessSet_iff_isMinimalDominatingSet_compl G _).mpr (by simpa)
    have hle := lowerEnclavelessNumber_le_of_isMaximalEnclavelessSet hmax
    have hsum := Finset.card_add_card_compl D
    omega
  · obtain ⟨S, hS, hcard⟩ := exists_isMaximalEnclavelessSet_card_eq_lowerEnclavelessNumber G
    have hmin : IsMinimalDominatingSet G (Sᶜ : Finset V) := by
      simpa only [Finset.coe_compl] using
        (isMaximalEnclavelessSet_iff_isMinimalDominatingSet_compl G S).mp hS
    have hle := card_le_upperDominationNumber hmin
    have hsum := Finset.card_add_card_compl S
    omega

@[simp]
lemma lowerEnclavelessNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    lowerEnclavelessNumber G = 0 :=
  Nat.eq_zero_of_le_zero
    ((lowerEnclavelessNumber_le_enclavelessNumber G).trans (enclavelessNumber_of_isEmpty G).le)

@[simp]
lemma lowerEnclavelessNumber_bot [Fintype V] :
    lowerEnclavelessNumber (⊥ : SimpleGraph V) = 0 :=
  Nat.eq_zero_of_le_zero
    ((lowerEnclavelessNumber_le_enclavelessNumber (⊥ : SimpleGraph V)).trans_eq
      (enclavelessNumber_bot (V := V)))

lemma Iso.lowerEnclavelessNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : lowerEnclavelessNumber G = lowerEnclavelessNumber H := by
  simp only [lowerEnclavelessNumber_def]
  exact congrArg sInf (card_set_congr e.toEquiv (Iso.isMaximalEnclavelessSet_image_iff e))

end Enclaveless

/-! ### 5. Bridges with Vertex Covers and Open Irredundance -/

section Bridges

variable {V : Type*}

/-- In a graph without isolated vertices, every vertex cover is a dominating set. -/
theorem IsVertexCover.isDominatingSet {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C)
    (hnoiso : ∀ v, (G.neighborSet v).Nonempty) : G.IsDominatingSet C := by
  rw [isDominatingSet_iff]; intro v; refine or_iff_not_imp_left.mpr fun hv ↦ ?_
  obtain ⟨w, hvw⟩ := hnoiso v
  exact ⟨w, (hC hvw).resolve_left hv, hvw⟩

/-- An independent dominating set (expressed via `IsVertexCover Sᶜ`) is minimal dominating. -/
theorem IsVertexCover.isMinimalDominatingSet_compl {G : SimpleGraph V} {S : Set V}
    (hC : G.IsVertexCover Sᶜ) (hdom : G.IsDominatingSet S) : IsMinimalDominatingSet G S := by
  rw [isMinimalDominatingSet_iff_not_sdiff]
  refine ⟨hdom, fun u hu hsub ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := (isDominatingSet_iff.mp hsub u).resolve_left (fun h ↦ h.2 rfl)
  exact (isIndepSet_compl_iff_isVertexCover.mpr hC) (by simpa using hv.1) (by simpa using hu)
    (G.ne_of_adj huv).symm huv.symm

/-- Every open irredundant set is enclaveless. -/
theorem IsOpenIrredundantSet.isEnclavelessSet {G : SimpleGraph V} {S : Set V}
    (hS : IsOpenIrredundantSet G S) : IsEnclavelessSet G S := by
  rw [isEnclavelessSet_iff]; intro v hv
  obtain ⟨w, hwS, hvw, _⟩ := (isOpenIrredundantSet_iff G S).mp hS v hv; exact ⟨w, hwS, hvw⟩

/-- The upper open irredundance number is bounded above by the enclaveless number:
$OI(G) \le \Psi(G)$. -/
theorem upperOpenIrredundanceNumber_le_enclavelessNumber [Fintype V] (G : SimpleGraph V) :
    upperOpenIrredundanceNumber G ≤ enclavelessNumber G :=
  let ⟨_, hS, hcard⟩ := exists_isOpenIrredundantSet_card_eq_upperOpenIrredundanceNumber G
  hcard ▸ card_le_enclavelessNumber hS.isEnclavelessSet

end Bridges

/-! ### 6. Nontrivial Witnesses -/

section Witnesses

/-- Positive and negative witnesses on $K_2$ for open irredundance, minimal domination, super
domination, and enclaveless sets. -/
private theorem top_fin_two_witnesses :
    IsMaximalOpenIrredundantSet (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) ∧
      ¬ IsOpenIrredundantSet (⊤ : SimpleGraph (Fin 2)) (Set.univ : Set (Fin 2)) ∧
      IsMinimalDominatingSet (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) ∧
      ¬ IsMinimalDominatingSet (⊤ : SimpleGraph (Fin 2)) (Set.univ : Set (Fin 2)) ∧
      IsMinimalSuperDominatingSet (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) ∧
      ¬ IsSuperDominatingSet (⊤ : SimpleGraph (Fin 2)) (∅ : Set (Fin 2)) ∧
      IsMaximalEnclavelessSet (⊤ : SimpleGraph (Fin 2)) ({0} : Set (Fin 2)) ∧
      ¬ IsEnclavelessSet (⊤ : SimpleGraph (Fin 2)) (Set.univ : Set (Fin 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isMaximalOpenIrredundantSet_iff_not_insert]
    refine ⟨by simp [isOpenIrredundantSet_iff], fun x hx h ↦ ?_⟩
    have hx1 : x = 1 := by fin_cases x <;> simp_all
    subst hx1
    obtain ⟨v, hv, _, _⟩ := (isOpenIrredundantSet_iff (⊤ : SimpleGraph (Fin 2)) _).mp h 0 (by simp)
    fin_cases v <;> simp at hv
  · intro h
    obtain ⟨v, hv, _, _⟩ := (isOpenIrredundantSet_iff (⊤ : SimpleGraph (Fin 2)) _).mp h 0 (by simp)
    exact hv (Set.mem_univ v)
  · rw [isMinimalDominatingSet_iff_not_sdiff]
    refine ⟨isDominatingSet_iff.mpr fun u ↦
        or_iff_not_imp_left.mpr fun hu ↦ ⟨0, rfl, by simpa using hu⟩, fun u hu h ↦ ?_⟩
    rcases hu with rfl; have := (isDominatingSet_iff.mp h 0).resolve_left (by simp); simp at this
  · intro h
    refine (isMinimalDominatingSet_iff_not_sdiff _ _).mp h |>.2 0 (Set.mem_univ 0)
      (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_)
    have hu0 : u = 0 := by simpa using hu
    subst hu0; exact ⟨1, ⟨Set.mem_univ _, by decide⟩, by decide⟩
  · rw [isMinimalSuperDominatingSet_iff_not_sdiff]
    refine ⟨fun v hv ↦ ⟨0, rfl, ?_⟩, fun u hu h ↦ ?_⟩
    · have hv1 : v = 1 := by fin_cases v <;> simp_all
      subst hv1; ext w; fin_cases w <;> simp
    · rcases hu with rfl
      simp only [Set.sdiff_self, isSuperDominatingSet_empty_iff] at h
      exact isEmptyElim (0 : Fin 2)
  · simp [not_isEmpty_of_nonempty]
  · rw [isMaximalEnclavelessSet_iff_not_insert]
    refine ⟨by simp [isEnclavelessSet_iff], fun x hx h ↦ ?_⟩
    have hx1 : x = 1 := by fin_cases x <;> simp_all
    subst hx1
    obtain ⟨w, hw, _⟩ := (isEnclavelessSet_iff (⊤ : SimpleGraph (Fin 2)) _).mp h 0 (by simp)
    fin_cases w <;> simp at hw
  · intro h
    obtain ⟨w, hw, _⟩ := (isEnclavelessSet_iff (⊤ : SimpleGraph (Fin 2)) _).mp h 0 (by simp)
    exact hw (Set.mem_univ w)

/-- Nontrivial witness for $K_2$ invariants: `oi = OI = Γ = γ_sp = Γ_sp = Ψ = ψ = 1`. -/
theorem top_fin_two_invariants :
    openIrredundanceNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      upperOpenIrredundanceNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      upperDominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      superDominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      upperSuperDominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      enclavelessNumber (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      lowerEnclavelessNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
  have hS := top_fin_two_witnesses
  have h1 : (⊤ : SimpleGraph (Fin 2)).dominationNumber = 1 := dominationNumber_top_fin_two
  have hOI : upperOpenIrredundanceNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    refine le_antisymm ?_ ?_
    · have := upperOpenIrredundanceNumber_le_enclavelessNumber (⊤ : SimpleGraph (Fin 2))
      have hsum := enclavelessNumber_add_dominationNumber (⊤ : SimpleGraph (Fin 2))
      simp only [Fintype.card_fin] at hsum; omega
    · have h0 : IsOpenIrredundantSet (⊤ : SimpleGraph (Fin 2)) (({0} : Finset (Fin 2)) : Set _) :=
        by simpa only [Finset.coe_singleton] using hS.1.1
      simpa using card_le_upperOpenIrredundanceNumber h0
  have hoi : openIrredundanceNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    have h0 : IsMaximalOpenIrredundantSet (⊤ : SimpleGraph (Fin 2))
        (({0} : Finset (Fin 2)) : Set _) := by simpa using hS.1
    have hle :=
      openIrredundanceNumber_le_of_isMaximalOpenIrredundantSet h0
    refine le_antisymm (hle.trans_eq (Finset.card_singleton 0)) ?_
    obtain ⟨S, hmax, hcard⟩ :=
      exists_isMaximalOpenIrredundantSet_card_eq_openIrredundanceNumber (⊤ : SimpleGraph (Fin 2))
    by_contra hlt; have hcard0 : S.card = 0 := by omega
    rw [Finset.card_eq_zero.mp hcard0, Finset.coe_empty] at hmax
    exact Set.singleton_ne_empty 0 (hmax.2 {0} hS.1.1 (Set.empty_subset _))
  have hΨ : enclavelessNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    have hsum := enclavelessNumber_add_dominationNumber (⊤ : SimpleGraph (Fin 2))
    simp only [Fintype.card_fin] at hsum; omega
  have hΓ : upperDominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    refine le_antisymm ?_ (h1 ▸ dominationNumber_le_upperDominationNumber (⊤ : SimpleGraph (Fin 2)))
    obtain ⟨S, hmin, hcard⟩ :=
      exists_isMinimalDominatingSet_card_eq_upperDominationNumber (⊤ : SimpleGraph (Fin 2))
    by_contra hgt; have := S.card_le_univ; simp only [Fintype.card_fin] at this
    have huniv : (S : Set (Fin 2)) = Set.univ := by
      rw [← Finset.coe_univ, Finset.coe_inj]
      exact Finset.eq_univ_of_card S (by simp only [Fintype.card_fin]; omega)
    exact hS.2.2.2.1 (huniv ▸ hmin)
  have hψ : lowerEnclavelessNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    have hsum := lowerEnclavelessNumber_add_upperDominationNumber (⊤ : SimpleGraph (Fin 2))
    simp only [Fintype.card_fin] at hsum; omega
  have hsp : superDominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    have h0 : IsSuperDominatingSet (⊤ : SimpleGraph (Fin 2)) (({0} : Finset (Fin 2)) : Set _) :=
      by simpa using hS.2.2.2.2.1.1
    refine le_antisymm ((superDominationNumber_le_of_isSuperDominatingSet
      h0).trans_eq (Finset.card_singleton 0)) ?_
    have := card_le_two_mul_superDominationNumber (⊤ : SimpleGraph (Fin 2))
    simp only [Fintype.card_fin] at this; omega
  have hΓsp : upperSuperDominationNumber (⊤ : SimpleGraph (Fin 2)) = 1 := by
    refine le_antisymm ?_
      (hsp ▸ superDominationNumber_le_upperSuperDominationNumber (⊤ : SimpleGraph (Fin 2)))
    obtain ⟨S, hmin, hcard⟩ :=
      exists_isMinimalSuperDominatingSet_card_eq_upperSuperDominationNumber
        (⊤ : SimpleGraph (Fin 2))
    by_contra hgt; have := S.card_le_univ; simp only [Fintype.card_fin] at this
    have huniv : (S : Set (Fin 2)) = Set.univ := by
      rw [← Finset.coe_univ, Finset.coe_inj]
      exact Finset.eq_univ_of_card S (by simp only [Fintype.card_fin]; omega)
    refine (isMinimalSuperDominatingSet_iff_not_sdiff _ _).mp (huniv ▸ hmin) |>.2 0
      (Set.mem_univ _) ?_
    rw [show Set.univ \ ({0} : Set (Fin 2)) = {1} by ext x; fin_cases x <;> simp]
    intro v hv; have hv0 : v = 0 := by fin_cases v <;> simp_all
    subst hv0; exact ⟨1, rfl, by ext w; fin_cases w <;> simp⟩
  exact ⟨hoi, hOI, hΓ, hsp, hΓsp, hΨ, hψ⟩

/-- Strict separation witness on $P_3$: $\gamma(P_3) = 1 < 2 = \gamma_{sp}(P_3)$ and
$\gamma(P_3) = 1 < 2 = \Gamma(P_3)$, as well as $\psi(P_3) = 1 < 2 = \Psi(P_3)$. -/
theorem pathThree_strict_separations :
    let P3 : SimpleGraph (Fin 3) :=
      { Adj := fun i j ↦
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        symm := ⟨by rintro i j (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
        loopless := ⟨by rintro i (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp at h⟩ }
    P3.dominationNumber = 1 ∧
      upperDominationNumber P3 = 2 ∧
      superDominationNumber P3 = 2 ∧
      lowerEnclavelessNumber P3 = 1 ∧
      enclavelessNumber P3 = 2 := by
  intro P3
  have hdom : P3.dominationNumber = 1 := by
    refine le_antisymm ?_ P3.one_le_dominationNumber_of_nonempty
    refine P3.dominationNumber_le_of_isDominatingSet (S := {1})
      (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
        ⟨1, Finset.mem_singleton_self 1, by fin_cases u <;> simp_all [P3]⟩)
  have hΨ : enclavelessNumber P3 = 2 := by
    have := enclavelessNumber_add_dominationNumber P3
    simp only [Fintype.card_fin] at this; omega
  have h02 : IsMinimalDominatingSet P3 (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [isMinimalDominatingSet_iff_not_sdiff]
    refine ⟨isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_,
      fun u hu hsub ↦ ?_⟩
    · have hu1 : u = 1 := by fin_cases u <;> simp_all
      subst hu1; exact ⟨0, by simp, by simp [P3]⟩
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl
      · obtain ⟨v, hv, hadj⟩ := (isDominatingSet_iff.mp hsub 0).resolve_left (by simp)
        fin_cases v <;> simp_all [P3]
      · obtain ⟨v, hv, hadj⟩ := (isDominatingSet_iff.mp hsub 2).resolve_left (by simp)
        fin_cases v <;> simp_all [P3]
  have hΓ : upperDominationNumber P3 = 2 := by
    refine le_antisymm ?_ (by simpa using card_le_upperDominationNumber h02)
    obtain ⟨S, hmin, hcard⟩ := exists_isMinimalDominatingSet_card_eq_upperDominationNumber P3
    by_contra hgt; have := S.card_le_univ; simp only [Fintype.card_fin] at this
    have huniv : (S : Set (Fin 3)) = Set.univ := by
      rw [← Finset.coe_univ, Finset.coe_inj]
      exact Finset.eq_univ_of_card S (by simp only [Fintype.card_fin]; omega)
    refine (isMinimalDominatingSet_iff_not_sdiff _ _).mp (huniv ▸ hmin) |>.2 0
      (Set.mem_univ _) (isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
        ⟨1, ⟨Set.mem_univ _, by decide⟩, ?_⟩)
    have hu0 : u = 0 := by by_contra hne; exact hu ⟨Set.mem_univ _, hne⟩
    subst hu0; simp [P3]
  have hψ : lowerEnclavelessNumber P3 = 1 := by
    have := lowerEnclavelessNumber_add_upperDominationNumber P3
    simp only [Fintype.card_fin] at this; omega
  have hsp : superDominationNumber P3 = 2 := by
    refine le_antisymm ?_ (by
      have h2 := card_le_two_mul_superDominationNumber P3
      simp only [Fintype.card_fin] at h2; omega)
    refine (superDominationNumber_le_of_isSuperDominatingSet (S := {0, 2}) ?_).trans_eq
      (by decide)
    intro v hv; have hv1 : v = 1 := by fin_cases v <;> simp_all
    subst hv1; exact ⟨0, by simp, by ext w; fin_cases w <;> simp [P3]⟩
  exact ⟨hdom, hΓ, hsp, hψ, hΨ⟩

/-- Nontrivial witness for `superDominationNumber_sum` and `upperSuperDominationNumber_sum` on
$K_2 \oplus K_2$. -/
private theorem sum_top_fin_two_superDomination_witness :
    superDominationNumber ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) = 2 ∧
      upperSuperDominationNumber ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))) = 2 := by
  rw [superDominationNumber_sum, upperSuperDominationNumber_sum,
    top_fin_two_invariants.2.2.2.1, top_fin_two_invariants.2.2.2.2.1]
  exact ⟨rfl, rfl⟩

end Witnesses

end PaperLib.SimpleGraph
