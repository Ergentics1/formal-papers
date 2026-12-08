module

public import PaperLib.Combinatorics.Domination.Basic

import Mathlib.Combinatorics.Hall.Finite

/-!
# Secure Sets and Secure Domination in Simple Graphs

Foundational theory of vertex-subset security and secure domination (Brigham–Dutton–Hedetniemi)
on canonical Mathlib `SimpleGraph` carriers: attacks, defenses, secure sets, the Hall-type
subset characterization for finite graphs, secure dominating sets, the security number $s(G)$,
the secure domination number $\gamma_s(G)$, the lower bound $|V(G)| \le 2\gamma_s(G)$, exact
evaluations for complete graphs, and concrete witnesses.

## Main declarations

- **Attacks, defenses, and secure sets**: `SimpleGraph.IsAttackOn`, `SimpleGraph.isAttackOn_def`,
  `SimpleGraph.isAttackOn_iff`, `SimpleGraph.IsDefenseOf`, `SimpleGraph.isDefenseOf_def`,
  `SimpleGraph.isDefenseOf_iff`, `SimpleGraph.IsSecureSet`, `SimpleGraph.isSecureSet_def`,
  `SimpleGraph.isSecureSet_iff`, `SimpleGraph.IsSecureSet.nonempty`,
  `SimpleGraph.not_isSecureSet_empty`, `SimpleGraph.isSecureSet_univ`,
  `SimpleGraph.isSecureSet_bot_singleton`, `SimpleGraph.IsSecureSet.of_le`,
  `SimpleGraph.Iso.isSecureSet_image_iff`.
- **Brigham–Dutton–Hedetniemi characterization**:
  `SimpleGraph.isSecureSet_iff_forall_nonempty_subset`,
  `SimpleGraph.isSecureSet_coe_iff_finsetClosedNeighborFinset`,
  `SimpleGraph.decidableIsSecureSetCoe`.
- **Secure dominating sets and invariants**: `SimpleGraph.IsSecureDominatingSet`,
  `SimpleGraph.isSecureDominatingSet_def`, `SimpleGraph.isSecureDominatingSet_iff`,
  `SimpleGraph.isSecureDominatingSet_univ`, `SimpleGraph.not_isSecureDominatingSet_empty`,
  `SimpleGraph.Iso.isSecureDominatingSet_image_iff`,
  `SimpleGraph.decidableIsSecureDominatingSetCoe`, `SimpleGraph.securityNumber`,
  `SimpleGraph.securityNumber_def`, `SimpleGraph.securityNumber_eq_sInf`,
  `SimpleGraph.exists_isSecureSet_card_eq_securityNumber`,
  `SimpleGraph.securityNumber_le_of_isSecureSet`, `SimpleGraph.securityNumber_le_card`,
  `SimpleGraph.one_le_securityNumber_of_nonempty`, `SimpleGraph.securityNumber_of_isEmpty`,
  `SimpleGraph.Iso.securityNumber_eq`, `SimpleGraph.secureDominationNumber`,
  `SimpleGraph.secureDominationNumber_def`, `SimpleGraph.secureDominationNumber_eq_sInf`,
  `SimpleGraph.exists_isSecureDominatingSet_card_eq_secureDominationNumber`,
  `SimpleGraph.secureDominationNumber_le_of_isSecureDominatingSet`,
  `SimpleGraph.secureDominationNumber_le_card`,
  `SimpleGraph.securityNumber_le_secureDominationNumber`,
  `SimpleGraph.dominationNumber_le_secureDominationNumber`,
  `SimpleGraph.one_le_secureDominationNumber_of_nonempty`,
  `SimpleGraph.secureDominationNumber_of_isEmpty`, `SimpleGraph.Iso.secureDominationNumber_eq`.
- **Bounds and complete graphs**:
  `SimpleGraph.card_le_two_mul_card_of_isSecureDominatingSet`,
  `SimpleGraph.card_le_two_mul_secureDominationNumber`,
  `SimpleGraph.ceil_half_card_le_secureDominationNumber`, `SimpleGraph.isSecureSet_top_iff`,
  `SimpleGraph.securityNumber_top`, `SimpleGraph.secureDominationNumber_top`.
- **Concrete witnesses**: `SimpleGraph.isSecureSet_bot_fin_three_singleton`,
  `SimpleGraph.not_isSecureSet_top_fin_three_singleton`,
  `SimpleGraph.isSecureDominatingSet_top_fin_three_pair`,
  `SimpleGraph.securityNumber_top_fin_three`, `SimpleGraph.secureDominationNumber_top_fin_three`,
  `SimpleGraph.isSecureDominatingSet_pathGraph_four_middle`,
  `SimpleGraph.not_isSecureSet_pathGraph_four_even`,
  `SimpleGraph.secureDominationNumber_pathGraph_four`.
-/

public section

namespace SimpleGraph

/-! ### 1. Attacks, Defenses, and Secure Sets -/

section SecureSets

open Function

variable {V W : Type*}

/-- An **attack** on a vertex set `S` in `G` is a family `A : S → Set V` of pairwise disjoint
subsets satisfying `A s ⊆ G.closedNeighborSet s.1 \ S` for every `s : S`. -/
def IsAttackOn (G : SimpleGraph V) (S : Set V) (A : S → Set V) : Prop :=
  Pairwise (Disjoint on A) ∧ ∀ s : S, A s ⊆ G.closedNeighborSet s.1 \ S

lemma isAttackOn_def (G : SimpleGraph V) (S : Set V) (A : S → Set V) :
    G.IsAttackOn S A =
      (Pairwise (Disjoint on A) ∧ ∀ s : S, A s ⊆ G.closedNeighborSet s.1 \ S) := by
  unfold IsAttackOn; rfl

lemma isAttackOn_iff (G : SimpleGraph V) (S : Set V) (A : S → Set V) :
    G.IsAttackOn S A ↔
      Pairwise (Disjoint on A) ∧ ∀ s : S, A s ⊆ G.closedNeighborSet s.1 \ S := by
  unfold IsAttackOn; rfl

/-- A **defense** of a vertex set `S` in `G` is a family `B : S → Set V` of pairwise disjoint
subsets satisfying `B s ⊆ G.closedNeighborSet s.1 ∩ S` for every `s : S`. -/
def IsDefenseOf (G : SimpleGraph V) (S : Set V) (B : S → Set V) : Prop :=
  Pairwise (Disjoint on B) ∧ ∀ s : S, B s ⊆ G.closedNeighborSet s.1 ∩ S

lemma isDefenseOf_def (G : SimpleGraph V) (S : Set V) (B : S → Set V) :
    G.IsDefenseOf S B =
      (Pairwise (Disjoint on B) ∧ ∀ s : S, B s ⊆ G.closedNeighborSet s.1 ∩ S) := by
  unfold IsDefenseOf; rfl

lemma isDefenseOf_iff (G : SimpleGraph V) (S : Set V) (B : S → Set V) :
    G.IsDefenseOf S B ↔
      Pairwise (Disjoint on B) ∧ ∀ s : S, B s ⊆ G.closedNeighborSet s.1 ∩ S := by
  unfold IsDefenseOf; rfl

/-- A vertex set `S` is **secure** in `G` if `S` is nonempty and every attack `A` on `S` admits
a defense `B` of `S` with `(A s).encard ≤ (B s).encard` for every `s : S`. -/
def IsSecureSet (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ A : S → Set V, G.IsAttackOn S A →
    ∃ B : S → Set V, G.IsDefenseOf S B ∧ ∀ s : S, (A s).encard ≤ (B s).encard

lemma isSecureSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsSecureSet S = (S.Nonempty ∧ ∀ A : S → Set V, G.IsAttackOn S A →
      ∃ B : S → Set V, G.IsDefenseOf S B ∧ ∀ s : S, (A s).encard ≤ (B s).encard) := by
  unfold IsSecureSet; rfl

lemma isSecureSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsSecureSet S ↔ S.Nonempty ∧ ∀ A : S → Set V, G.IsAttackOn S A →
      ∃ B : S → Set V, G.IsDefenseOf S B ∧ ∀ s : S, (A s).encard ≤ (B s).encard := by
  unfold IsSecureSet; rfl

lemma IsSecureSet.nonempty {G : SimpleGraph V} {S : Set V} (hS : G.IsSecureSet S) : S.Nonempty :=
  hS.1

@[simp]
lemma not_isSecureSet_empty (G : SimpleGraph V) : ¬ G.IsSecureSet ∅ :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- On any nonempty vertex type, `Set.univ` is a secure set. -/
lemma isSecureSet_univ [Nonempty V] (G : SimpleGraph V) : G.IsSecureSet Set.univ := by
  refine ⟨Set.univ_nonempty, fun A hA ↦ ⟨fun _ ↦ ∅, ?_, fun s ↦ ?_⟩⟩
  · exact ⟨fun _ _ _ ↦ disjoint_bot_left, fun s ↦ Set.empty_subset _⟩
  · have hsub : A s ⊆ ∅ := by simpa using hA.2 s
    rw [Set.subset_empty_iff.mp hsub]

/-- Every singleton is secure in the edgeless graph. -/
lemma isSecureSet_bot_singleton (v : V) : (⊥ : SimpleGraph V).IsSecureSet {v} := by
  refine ⟨Set.singleton_nonempty v, fun A hA ↦ ⟨fun _ ↦ ∅, ?_, fun s ↦ ?_⟩⟩
  · exact ⟨fun _ _ _ ↦ disjoint_bot_left, fun s ↦ Set.empty_subset _⟩
  · have hsub : A s ⊆ ∅ := by
      have hs : s.1 = v := s.2
      simpa [hs] using hA.2 s
    rw [Set.subset_empty_iff.mp hsub]

/-- Supergraph preservation of security when no new edges leave `S`. -/
lemma IsSecureSet.of_le {G H : SimpleGraph V} {S : Set V} (hS : G.IsSecureSet S) (hGH : G ≤ H)
    (hcut : ∀ s ∈ S, ∀ u ∉ S, H.Adj s u → G.Adj s u) : H.IsSecureSet S := by
  refine ⟨hS.1, fun A hA ↦ ?_⟩
  have hAG : G.IsAttackOn S A := by
    refine ⟨hA.1, fun s u hu ↦ ?_⟩
    obtain ⟨huN, huS⟩ := hA.2 s hu
    rw [mem_closedNeighborSet] at huN
    rcases huN with rfl | hadj
    · exact absurd s.2 huS
    · exact ⟨Or.inr (hcut s.1 s.2 u huS hadj), huS⟩
  obtain ⟨B, hB, hcard⟩ := hS.2 A hAG
  refine ⟨B, ⟨hB.1, fun s u hu ↦ ?_⟩, hcard⟩
  obtain ⟨huN, huS⟩ := hB.2 s hu
  exact ⟨closedNeighborSet_mono hGH s.1 huN, huS⟩

private lemma isAttackOn_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (A : (e '' S) → Set W) :
    H.IsAttackOn (e '' S) A ↔
      G.IsAttackOn S (fun s ↦ e.symm '' A ⟨e s.1, s.1, s.2, rfl⟩) := by
  let f : S → (e '' S) := fun s ↦ ⟨e s.1, s.1, s.2, rfl⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun s₁ s₂ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨w, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  refine ⟨fun ⟨hdisj, hsub⟩ ↦ ⟨fun s₁ s₂ hne ↦ ?_, fun s u hu ↦ ?_⟩,
      fun ⟨hdisj, hsub⟩ ↦ ⟨fun t₁ t₂ hne ↦ ?_, fun t w hw ↦ ?_⟩⟩
  · dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨w, hw₁, rfl⟩ := hu₁
    obtain ⟨w', hw₂, hw'⟩ := hu₂
    have hweq : w' = w := e.symm.injective hw'
    subst hweq
    have hne' : f s₁ ≠ f s₂ := fun h ↦ hne (hf_bij.injective h)
    exact Set.disjoint_left.mp (hdisj hne') hw₁ hw₂
  · obtain ⟨w, hwA, rfl⟩ := hu
    obtain ⟨hwN, hwS⟩ := hsub (f s) hwA
    refine ⟨?_, fun heS ↦ hwS ⟨e.symm w, heS, e.apply_symm_apply w⟩⟩
    rw [← e.image_closedNeighborSet s.1] at hwN
    obtain ⟨v, hvN, hvw⟩ := hwN
    simpa [e.symm_apply_eq.mpr hvw.symm] using hvN
  · obtain ⟨s₁, rfl⟩ := hf_bij.surjective t₁
    obtain ⟨s₂, rfl⟩ := hf_bij.surjective t₂
    have hne' : s₁ ≠ s₂ := fun h ↦ hne (congrArg f h)
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have h₁ : e.symm w ∈ e.symm '' A (f s₁) := ⟨w, hw₁, rfl⟩
    have h₂ : e.symm w ∈ e.symm '' A (f s₂) := ⟨w, hw₂, rfl⟩
    exact Set.disjoint_left.mp (hdisj hne') h₁ h₂
  · obtain ⟨s, rfl⟩ := hf_bij.surjective t
    have hmem : e.symm w ∈ e.symm '' A (f s) := ⟨w, hw, rfl⟩
    obtain ⟨hwN, hwS⟩ := hsub s hmem
    refine ⟨?_, ?_⟩
    · rw [← e.image_closedNeighborSet s.1]
      exact ⟨e.symm w, hwN, e.apply_symm_apply w⟩
    · rintro ⟨v, hvS, hvw⟩
      exact hwS ((e.symm_apply_eq.mpr hvw.symm) ▸ hvS)

private lemma isDefenseOf_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) (B : (e '' S) → Set W) :
    H.IsDefenseOf (e '' S) B ↔
      G.IsDefenseOf S (fun s ↦ e.symm '' B ⟨e s.1, s.1, s.2, rfl⟩) := by
  let f : S → (e '' S) := fun s ↦ ⟨e s.1, s.1, s.2, rfl⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun s₁ s₂ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨w, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  refine ⟨fun ⟨hdisj, hsub⟩ ↦ ⟨fun s₁ s₂ hne ↦ ?_, fun s u hu ↦ ?_⟩,
      fun ⟨hdisj, hsub⟩ ↦ ⟨fun t₁ t₂ hne ↦ ?_, fun t w hw ↦ ?_⟩⟩
  · dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    obtain ⟨w, hw₁, rfl⟩ := hu₁
    obtain ⟨w', hw₂, hw'⟩ := hu₂
    have hweq : w' = w := e.symm.injective hw'
    subst hweq
    have hne' : f s₁ ≠ f s₂ := fun h ↦ hne (hf_bij.injective h)
    exact Set.disjoint_left.mp (hdisj hne') hw₁ hw₂
  · obtain ⟨w, hwB, rfl⟩ := hu
    obtain ⟨hwN, v, hvS, hvw⟩ := hsub (f s) hwB
    refine ⟨?_, ?_⟩
    · rw [← e.image_closedNeighborSet s.1] at hwN
      obtain ⟨x, hxN, hxw⟩ := hwN
      simpa [e.symm_apply_eq.mpr hxw.symm] using hxN
    · exact e.injective (hvw.trans (e.apply_symm_apply w).symm) ▸ hvS
  · obtain ⟨s₁, rfl⟩ := hf_bij.surjective t₁
    obtain ⟨s₂, rfl⟩ := hf_bij.surjective t₂
    have hne' : s₁ ≠ s₂ := fun h ↦ hne (congrArg f h)
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    exact Set.disjoint_left.mp (hdisj hne') ⟨w, hw₁, rfl⟩ ⟨w, hw₂, rfl⟩
  · obtain ⟨s, rfl⟩ := hf_bij.surjective t
    obtain ⟨hwN, hwS⟩ := hsub s ⟨w, hw, rfl⟩
    refine ⟨?_, ⟨e.symm w, hwS, e.apply_symm_apply w⟩⟩
    rw [← e.image_closedNeighborSet s.1]
    exact ⟨e.symm w, hwN, e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve and reflect secure sets. -/
lemma Iso.isSecureSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsSecureSet (e '' S) ↔ G.IsSecureSet S := by
  let f : S → (e '' S) := fun s ↦ ⟨e s.1, s.1, s.2, rfl⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨w, v, hv, rfl⟩; exact ⟨⟨v, hv⟩, rfl⟩
  refine ⟨fun ⟨hne, hsec⟩ ↦ ⟨?_, fun A hA ↦ ?_⟩, fun ⟨hne, hsec⟩ ↦ ⟨hne.image e, fun A hA ↦ ?_⟩⟩
  · obtain ⟨w, v, hv, rfl⟩ := hne; exact ⟨v, hv⟩
  · let A' : (e '' S) → Set W := fun t ↦
      e '' A ⟨e.symm t.1, by obtain ⟨v, hv, hvt⟩ := t.2; exact (e.symm_apply_eq.mpr hvt.symm) ▸ hv⟩
    have hA'G : (fun s : S ↦ e.symm '' A' (f s)) = A := by
      ext s u; simp [A', f]
    have hA' : H.IsAttackOn (e '' S) A' := (isAttackOn_image_iff e S A').mpr (hA'G.symm ▸ hA)
    obtain ⟨B', hB', hcard⟩ := hsec A' hA'
    refine ⟨fun s ↦ e.symm '' B' (f s), (isDefenseOf_image_iff e S B').mp hB', fun s ↦ ?_⟩
    have hc := hcard (f s)
    rw [e.symm.injective.encard_image, ← e.injective.encard_image (s := A s)]
    simpa [A', f] using hc
  · obtain ⟨B, hB, hcard⟩ := hsec _ ((isAttackOn_image_iff e S A).mp hA)
    let B' : (e '' S) → Set W := fun t ↦
      e '' B ⟨e.symm t.1, by obtain ⟨v, hv, hvt⟩ := t.2; exact (e.symm_apply_eq.mpr hvt.symm) ▸ hv⟩
    have hB'G : (fun s : S ↦ e.symm '' B' (f s)) = B := by
      ext s u; simp [B', f]
    refine ⟨B', (isDefenseOf_image_iff e S B').mpr (hB'G.symm ▸ hB), fun t ↦ ?_⟩
    obtain ⟨s, rfl⟩ := hf_surj t
    have hc := hcard s
    rw [e.symm.injective.encard_image] at hc
    simpa [B', f, e.injective.encard_image] using hc

private lemma isSecureSet_imp_forall_nonempty_subset [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsSecureSet S) :
    ∀ X : Set V, X.Nonempty → X ⊆ S →
      (G.setClosedNeighborSet X \ S).encard ≤ (G.setClosedNeighborSet X ∩ S).encard := by
  classical
  let _ := Fintype.ofFinite V
  intro X _ hXS
  let U : Set V := G.setClosedNeighborSet X \ S
  have hex : ∀ u : U, ∃ v ∈ X, G.Adj v u.1 := by
    intro u
    obtain ⟨huN, huS⟩ := u.2
    rw [mem_setClosedNeighborSet] at huN
    rcases huN with huX | h
    · exact absurd (hXS huX) huS
    · exact h
  let pick : U → S := fun u ↦ ⟨(hex u).choose, hXS (hex u).choose_spec.1⟩
  let A : S → Set V := fun s ↦ {u : V | ∃ hu : u ∈ U, pick ⟨u, hu⟩ = s}
  have hA : G.IsAttackOn S A := by
    refine ⟨fun s₁ s₂ hne ↦ ?_, fun s u hu ↦ ?_⟩
    · dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro u ⟨hu₁, rfl⟩ ⟨hu₂, h⟩
      exact hne h
    · obtain ⟨huU, rfl⟩ := hu
      exact ⟨Or.inr (hex ⟨u, huU⟩).choose_spec.2, huU.2⟩
  obtain ⟨B, hB, hcard⟩ := hS.2 A hA
  let Xfin : Finset S := Finset.univ.filter fun s : S ↦ s.1 ∈ X
  have hU_eq : U.toFinset = Xfin.biUnion fun s ↦ (A s).toFinset := by
    ext u
    simp only [Xfin, Set.mem_toFinset, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, A, Set.mem_ofPred_eq]
    refine ⟨fun hu ↦ ⟨pick ⟨u, hu⟩, (hex ⟨u, hu⟩).choose_spec.1, hu, rfl⟩, ?_⟩
    rintro ⟨_, _, hu, _⟩; exact hu
  have hAdisj : (Xfin : Set S).PairwiseDisjoint fun s ↦ (A s).toFinset := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Set.mem_toFinset] at hu₁ hu₂
    exact Set.disjoint_left.mp (hA.1 hne) hu₁ hu₂
  have hBdisj : (Xfin : Set S).PairwiseDisjoint fun s ↦ (B s).toFinset := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rw [Set.mem_toFinset] at hu₁ hu₂
    exact Set.disjoint_left.mp (hB.1 hne) hu₁ hu₂
  have hBsub : Xfin.biUnion (fun s ↦ (B s).toFinset) ⊆ (G.setClosedNeighborSet X ∩ S).toFinset := by
    intro v hv
    simp only [Xfin, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_toFinset] at hv ⊢
    obtain ⟨s, hsX, hvB⟩ := hv
    obtain ⟨hvN, hvS⟩ := hB.2 s hvB
    refine ⟨?_, hvS⟩
    rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
    exact ⟨s.1, hsX, hvN⟩
  have hcardFin : U.toFinset.card ≤ (G.setClosedNeighborSet X ∩ S).toFinset.card := by
    calc U.toFinset.card
        = (Xfin.biUnion fun s ↦ (A s).toFinset).card := by rw [hU_eq]
      _ = ∑ s ∈ Xfin, (A s).toFinset.card := Finset.card_biUnion hAdisj
      _ ≤ ∑ s ∈ Xfin, (B s).toFinset.card := Finset.sum_le_sum fun s _ ↦ by
          have hs := hcard s
          rw [Set.encard_eq_coe_toFinset_card, Set.encard_eq_coe_toFinset_card, Nat.cast_le] at hs
          exact hs
      _ = (Xfin.biUnion fun s ↦ (B s).toFinset).card := (Finset.card_biUnion hBdisj).symm
      _ ≤ (G.setClosedNeighborSet X ∩ S).toFinset.card := Finset.card_le_card hBsub
  rw [Set.encard_eq_coe_toFinset_card, Set.encard_eq_coe_toFinset_card, Nat.cast_le]
  exact hcardFin

private lemma isSecureSet_of_forall_nonempty_subset [Finite V] {G : SimpleGraph V} {S : Set V}
    (hSne : S.Nonempty)
    (hcond : ∀ X : Set V, X.Nonempty → X ⊆ S →
      (G.setClosedNeighborSet X \ S).encard ≤ (G.setClosedNeighborSet X ∩ S).encard) :
    G.IsSecureSet S := by
  classical
  let _ := Fintype.ofFinite V
  refine ⟨hSne, fun A hA ↦ ?_⟩
  let ι := Σ s : S, (A s).toFinset
  let t : ι → Finset V := fun p ↦ (G.closedNeighborSet p.1.1 ∩ S).toFinset
  have hHall : ∀ W : Finset ι, W.card ≤ (W.biUnion t).card := by
    intro W
    rcases W.eq_empty_or_nonempty with rfl | hWne
    · simp
    let XS : Finset S := W.image Sigma.fst
    let X : Set V := Subtype.val '' (XS : Set S)
    have hXne : X.Nonempty := by
      obtain ⟨p, hp⟩ := hWne
      exact ⟨p.1.1, p.1, Finset.mem_image_of_mem Sigma.fst hp, rfl⟩
    have hXS : X ⊆ S := by
      rintro _ ⟨s, _, rfl⟩; exact s.2
    let g : ι → V := fun p ↦ p.2.1
    have hg_inj : Function.Injective g := by
      rintro ⟨s₁, u₁, hu₁⟩ ⟨s₂, u₂, hu₂⟩ h
      have hu : u₁ = u₂ := h
      subst hu
      have hs : s₁ = s₂ := by
        by_contra hne
        rw [Set.mem_toFinset] at hu₁ hu₂
        exact Set.disjoint_left.mp (hA.1 hne) hu₁ hu₂
      subst hs; rfl
    have hWsub : W.image g ⊆ (G.setClosedNeighborSet X \ S).toFinset := by
      intro u hu
      rw [Finset.mem_image] at hu
      obtain ⟨p, hpW, hpu⟩ := hu
      rcases p with ⟨s, v, hv⟩
      have hvu : v = u := hpu
      subst hvu
      rw [Set.mem_toFinset] at hv ⊢
      obtain ⟨hvN, hvS⟩ := hA.2 s hv
      refine ⟨?_, hvS⟩
      rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
      exact ⟨s.1, ⟨s, Finset.mem_image_of_mem Sigma.fst hpW, rfl⟩, hvN⟩
    have hUsub : (G.setClosedNeighborSet X ∩ S).toFinset ⊆ W.biUnion t := by
      intro y hy
      rw [Set.mem_toFinset] at hy
      obtain ⟨hyN, hyS⟩ := hy
      rw [setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂] at hyN
      obtain ⟨x, ⟨s, hsXS, rfl⟩, hyx⟩ := hyN
      rw [Finset.mem_coe, Finset.mem_image] at hsXS
      obtain ⟨p, hpW, hps⟩ := hsXS
      rw [Finset.mem_biUnion]
      refine ⟨p, hpW, ?_⟩
      rw [Set.mem_toFinset]
      exact ⟨hps ▸ hyx, hyS⟩
    have hXcard := hcond X hXne hXS
    rw [Set.encard_eq_coe_toFinset_card, Set.encard_eq_coe_toFinset_card, Nat.cast_le] at hXcard
    calc W.card = (W.image g).card := (Finset.card_image_of_injective W hg_inj).symm
      _ ≤ (G.setClosedNeighborSet X \ S).toFinset.card := Finset.card_le_card hWsub
      _ ≤ (G.setClosedNeighborSet X ∩ S).toFinset.card := hXcard
      _ ≤ (W.biUnion t).card := Finset.card_le_card hUsub
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  let B : S → Set V := fun s ↦ Set.range fun u : (A s).toFinset ↦ f ⟨s, u⟩
  refine ⟨B, ⟨fun s₁ s₂ hne ↦ ?_, fun s v hv ↦ ?_⟩, fun s ↦ ?_⟩
  · dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro v ⟨u₁, rfl⟩ ⟨u₂, h⟩
    have hpeq := hf_inj h.symm
    exact hne (congrArg Sigma.fst hpeq)
  · obtain ⟨u, rfl⟩ := hv
    have hmem := hf_mem ⟨s, u⟩
    simpa [t] using hmem
  · have hfs_inj : Function.Injective fun u : (A s).toFinset ↦ f ⟨s, u⟩ := by
      intro u₁ u₂ h
      have hpeq := hf_inj h
      exact (Sigma.ext_iff.mp hpeq).2 |> eq_of_heq
    have hBcard : (B s).encard = ENat.card (A s).toFinset := by
      rw [Set.encard, ENat.card_congr (Equiv.ofInjective _ hfs_inj).symm]
    rw [hBcard, ENat.card_eq_coe_fintype_card, Fintype.card_coe, Set.encard_eq_coe_toFinset_card]

/-- **Brigham–Dutton–Hedetniemi characterization**: on a finite graph, a nonempty set `S` is
secure if and only if every nonempty subset `X ⊆ S` satisfies
`|N[X] \ S| ≤ |N[X] ∩ S|`. -/
theorem isSecureSet_iff_forall_nonempty_subset [Finite V] (G : SimpleGraph V) (S : Set V) :
    G.IsSecureSet S ↔ S.Nonempty ∧ ∀ X : Set V, X.Nonempty → X ⊆ S →
      (G.setClosedNeighborSet X \ S).encard ≤ (G.setClosedNeighborSet X ∩ S).encard :=
  ⟨fun h ↦ ⟨h.1, isSecureSet_imp_forall_nonempty_subset h⟩,
    fun ⟨hne, h⟩ ↦ isSecureSet_of_forall_nonempty_subset hne h⟩

/-- Finite `Finset` specialization of the Brigham–Dutton–Hedetniemi characterization. -/
theorem isSecureSet_coe_iff_finsetClosedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    G.IsSecureSet (S : Set V) ↔ S.Nonempty ∧ ∀ X : Finset V, X.Nonempty → X ⊆ S →
      (G.finsetClosedNeighborFinset X \ S).card ≤ (G.finsetClosedNeighborFinset X ∩ S).card := by
  rw [G.isSecureSet_iff_forall_nonempty_subset (S : Set V), Finset.coe_nonempty]
  refine and_congr_right' ⟨fun h X hXne hXS ↦ ?_, fun h X hXne hXS ↦ ?_⟩
  · have hc := h (X : Set V) hXne (Finset.coe_subset.mpr hXS)
    rw [← G.coe_finsetClosedNeighborFinset X, ← Finset.coe_sdiff, ← Finset.coe_inter,
      Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hc
    exact hc
  · let Xfin : Finset V := (Set.toFinite X).toFinset
    have hXcoe : (Xfin : Set V) = X := (Set.toFinite X).coe_toFinset
    have hXfin_ne : Xfin.Nonempty := by rwa [← Finset.coe_nonempty, hXcoe]
    have hXfin_sub : Xfin ⊆ S := by rwa [← Finset.coe_subset, hXcoe]
    have hc := h Xfin hXfin_ne hXfin_sub
    rw [← hXcoe, ← G.coe_finsetClosedNeighborFinset Xfin, ← Finset.coe_sdiff, ← Finset.coe_inter,
      Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    exact hc

private lemma finsetClosedNeighborFinset_eq_computable [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    G.finsetClosedNeighborFinset X = X.biUnion fun v ↦ insert v (G.neighborFinset v) := by
  rw [G.finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset]
  refine Finset.biUnion_congr rfl fun v _ ↦ ?_
  ext w; simp [mem_closedNeighborFinset, mem_neighborFinset]

/-- Decidability of being a secure set for a finset in a finite decidable graph. -/
instance decidableIsSecureSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsSecureSet (S : Set V)) :=
  decidable_of_iff
    (S.Nonempty ∧ ∀ X ∈ S.powerset, X.Nonempty →
      ((X.biUnion fun v ↦ insert v (G.neighborFinset v)) \ S).card ≤
        ((X.biUnion fun v ↦ insert v (G.neighborFinset v)) ∩ S).card)
    (by
      rw [G.isSecureSet_coe_iff_finsetClosedNeighborFinset S]
      refine and_congr_right' ?_
      refine forall_congr' fun X ↦ ?_
      rw [Finset.mem_powerset, G.finsetClosedNeighborFinset_eq_computable X]
      exact ⟨fun h hne hsub ↦ h hsub hne, fun h hsub hne ↦ h hne hsub⟩)

end SecureSets

/-! ### 2. Secure Dominating Sets, Security Number, and Secure Domination Number -/

section SecureDomination

variable {V W : Type*}

/-- A vertex set `S` is a **secure dominating set** of `G` if `S` is both secure and
dominating in `G`. -/
def IsSecureDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  G.IsSecureSet S ∧ G.IsDominatingSet S

lemma isSecureDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsSecureDominatingSet S = (G.IsSecureSet S ∧ G.IsDominatingSet S) := by
  unfold IsSecureDominatingSet; rfl

@[simp]
lemma isSecureDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsSecureDominatingSet S ↔ G.IsSecureSet S ∧ G.IsDominatingSet S := by
  unfold IsSecureDominatingSet; rfl

/-- On any nonempty vertex type, `Set.univ` is a secure dominating set. -/
lemma isSecureDominatingSet_univ [Nonempty V] (G : SimpleGraph V) :
    G.IsSecureDominatingSet Set.univ :=
  ⟨G.isSecureSet_univ, G.isDominatingSet_univ⟩

lemma not_isSecureDominatingSet_empty (G : SimpleGraph V) : ¬ G.IsSecureDominatingSet ∅ :=
  fun h ↦ G.not_isSecureSet_empty h.1

/-- Graph isomorphisms preserve and reflect secure dominating sets. -/
lemma Iso.isSecureDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsSecureDominatingSet (e '' S) ↔ G.IsSecureDominatingSet S := by
  simp [e.isSecureSet_image_iff, e.isDominatingSet_image_iff]

/-- Decidability of being a secure dominating set for a finset in a finite decidable graph. -/
instance decidableIsSecureDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsSecureDominatingSet (S : Set V)) :=
  decidable_of_iff (G.IsSecureSet (S : Set V) ∧ G.IsDominatingSet (S : Set V))
    (G.isSecureDominatingSet_iff (S : Set V)).symm

/-- The **security number** $s(G)$ of a finite graph `G`: the minimum cardinality of a secure
set in `G` (taking value `0` on empty vertex types). -/
noncomputable def securityNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsSecureSet (S : Set V) ∧ S.card = k}

lemma securityNumber_def [Fintype V] (G : SimpleGraph V) :
    G.securityNumber =
      sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsSecureSet (S : Set V) ∧ S.card = k} := by
  unfold securityNumber; rfl

lemma securityNumber_eq_sInf [Fintype V] (G : SimpleGraph V) :
    G.securityNumber = sInf {k | ∃ S : Finset V, G.IsSecureSet (S : Set V) ∧ S.card = k} := by
  rw [securityNumber_def]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every nonempty finite graph admits a secure finset achieving its security number. -/
theorem exists_isSecureSet_card_eq_securityNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsSecureSet (S : Set V) ∧ S.card = G.securityNumber := by
  rw [securityNumber_eq_sInf]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, G.IsSecureSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simpa using G.isSecureSet_univ, Finset.card_univ⟩

lemma securityNumber_le_of_isSecureSet [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsSecureSet (S : Set V)) : G.securityNumber ≤ S.card := by
  rw [securityNumber_eq_sInf]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma securityNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.securityNumber ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  · exact (G.securityNumber_le_of_isSecureSet (S := Finset.univ)
      (by simpa using G.isSecureSet_univ)).trans_eq Finset.card_univ
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [securityNumber_eq_sInf]
    have hempty : {k | ∃ S : Finset V, G.IsSecureSet (S : Set V) ∧ S.card = k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hS _
      rw [Finset.eq_empty_of_isEmpty S, Finset.coe_empty] at hS
      exact G.not_isSecureSet_empty hS
    simp [hempty]

lemma one_le_securityNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.securityNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isSecureSet_card_eq_securityNumber
  rw [← hcard]
  exact Nat.pos_of_ne_zero fun hc ↦ by
    rw [Finset.card_eq_zero.mp hc, Finset.coe_empty] at hS
    exact G.not_isSecureSet_empty hS

@[simp]
lemma securityNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.securityNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.securityNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- Graph isomorphisms preserve the security number. -/
lemma Iso.securityNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.securityNumber = H.securityNumber := by
  classical
  rw [securityNumber_eq_sInf, securityNumber_eq_sInf]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isSecureSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isSecureSet_image_iff (T : Set W)).mpr hT

/-- The **secure domination number** $\gamma_s(G)$ of a finite graph `G`: the minimum
cardinality of a secure dominating set in `G` (taking value `0` on empty vertex types). -/
noncomputable def secureDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, G.IsSecureDominatingSet (S : Set V) ∧ S.card = k}

lemma secureDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.secureDominationNumber =
      sInf {k | k ≤ Fintype.card V ∧
        ∃ S : Finset V, G.IsSecureDominatingSet (S : Set V) ∧ S.card = k} := by
  unfold secureDominationNumber; rfl

lemma secureDominationNumber_eq_sInf [Fintype V] (G : SimpleGraph V) :
    G.secureDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsSecureDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [secureDominationNumber_def]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every nonempty finite graph admits a secure dominating finset achieving its secure
domination number. -/
theorem exists_isSecureDominatingSet_card_eq_secureDominationNumber [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsSecureDominatingSet (S : Set V) ∧ S.card = G.secureDominationNumber := by
  rw [secureDominationNumber_eq_sInf]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsSecureDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simpa using G.isSecureDominatingSet_univ, Finset.card_univ⟩

lemma secureDominationNumber_le_of_isSecureDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsSecureDominatingSet (S : Set V)) :
    G.secureDominationNumber ≤ S.card := by
  rw [secureDominationNumber_eq_sInf]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma secureDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.secureDominationNumber ≤ Fintype.card V := by
  by_cases hV : Nonempty V
  · exact (G.secureDominationNumber_le_of_isSecureDominatingSet (S := Finset.univ)
      (by simpa using G.isSecureDominatingSet_univ)).trans_eq Finset.card_univ
  · have : IsEmpty V := not_nonempty_iff.mp hV
    rw [secureDominationNumber_eq_sInf]
    have hempty : {k | ∃ S : Finset V, G.IsSecureDominatingSet (S : Set V) ∧ S.card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro S hS _
      rw [Finset.eq_empty_of_isEmpty S, Finset.coe_empty] at hS
      exact G.not_isSecureDominatingSet_empty hS
    rw [hempty]; simp

@[simp]
lemma secureDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.secureDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero (G.secureDominationNumber_le_card.trans_eq Fintype.card_eq_zero)

/-- For every finite graph, `s(G) ≤ γ_s(G)`. -/
theorem securityNumber_le_secureDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.securityNumber ≤ G.secureDominationNumber := by
  by_cases hV : Nonempty V
  · obtain ⟨S, hS, hcard⟩ := G.exists_isSecureDominatingSet_card_eq_secureDominationNumber
    exact hcard ▸ G.securityNumber_le_of_isSecureSet hS.1
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

/-- For every finite graph, `γ(G) ≤ γ_s(G)`. -/
theorem dominationNumber_le_secureDominationNumber [Fintype V] (G : SimpleGraph V) :
    G.dominationNumber ≤ G.secureDominationNumber := by
  by_cases hV : Nonempty V
  · obtain ⟨S, hS, hcard⟩ := G.exists_isSecureDominatingSet_card_eq_secureDominationNumber
    exact hcard ▸ G.dominationNumber_le_of_isDominatingSet hS.2
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp

lemma one_le_secureDominationNumber_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.secureDominationNumber :=
  G.one_le_dominationNumber_of_nonempty.trans G.dominationNumber_le_secureDominationNumber

/-- Graph isomorphisms preserve the secure domination number. -/
lemma Iso.secureDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.secureDominationNumber = H.secureDominationNumber := by
  classical
  rw [secureDominationNumber_eq_sInf, secureDominationNumber_eq_sInf]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isSecureDominatingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isSecureDominatingSet_image_iff (T : Set W)).mpr hT

end SecureDomination

/-! ### 3. Key Bounds and Complete Graphs -/

section BoundsAndComplete

variable {V : Type*}

/-- Every finite secure dominating set `S` satisfies `|V| ≤ 2 * |S|`. -/
theorem card_le_two_mul_card_of_isSecureDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsSecureDominatingSet (S : Set V)) :
    Fintype.card V ≤ 2 * S.card := by
  classical
  obtain ⟨hSne, hbdh⟩ := (G.isSecureSet_coe_iff_finsetClosedNeighborFinset S).mp hS.1
  have hS_univ : G.finsetClosedNeighborFinset S = Finset.univ :=
    (G.isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ S).mp hS.2
  have hle := hbdh S hSne Finset.Subset.rfl
  rw [hS_univ, Finset.univ_inter, Finset.card_sdiff] at hle
  rw [Finset.inter_univ, Finset.card_univ] at hle
  omega

/-- For every finite graph, `|V(G)| ≤ 2 * γ_s(G)`. -/
theorem card_le_two_mul_secureDominationNumber [Fintype V] (G : SimpleGraph V) :
    Fintype.card V ≤ 2 * G.secureDominationNumber := by
  by_cases hV : Nonempty V
  · obtain ⟨S, hS, hcard⟩ := G.exists_isSecureDominatingSet_card_eq_secureDominationNumber
    exact hcard ▸ card_le_two_mul_card_of_isSecureDominatingSet hS
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [Fintype.card_eq_zero]

/-- For every finite graph, `⌈|V(G)| / 2⌉ ≤ γ_s(G)`. -/
theorem ceil_half_card_le_secureDominationNumber [Fintype V] (G : SimpleGraph V) :
    (Fintype.card V + 1) / 2 ≤ G.secureDominationNumber := by
  have h := G.card_le_two_mul_secureDominationNumber
  omega

/-- In a complete graph, a finset `S` is secure if and only if `S` is nonempty and
`|V| ≤ 2 * |S|`. -/
theorem isSecureSet_top_iff [Fintype V] {S : Finset V} :
    (⊤ : SimpleGraph V).IsSecureSet (S : Set V) ↔ Fintype.card V ≤ 2 * S.card ∧ S.Nonempty := by
  classical
  rw [(⊤ : SimpleGraph V).isSecureSet_coe_iff_finsetClosedNeighborFinset S]
  have hN : ∀ X : Finset V, X.Nonempty → (⊤ : SimpleGraph V).finsetClosedNeighborFinset X =
      Finset.univ := by
    intro X ⟨v, hv⟩
    rw [← Finset.coe_inj, coe_finsetClosedNeighborFinset, Finset.coe_univ,
      setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.eq_univ_iff_forall]
    intro u
    rw [Set.mem_iUnion₂]
    exact ⟨v, hv, by simp⟩
  refine ⟨fun ⟨hSne, hcond⟩ ↦ ⟨?_, hSne⟩, fun ⟨hcard, hSne⟩ ↦ ⟨hSne, fun X hXne _ ↦ ?_⟩⟩
  · have hle := hcond S hSne Finset.Subset.rfl
    rw [hN S hSne, Finset.univ_inter, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hle
    omega
  · rw [hN X hXne, Finset.univ_inter, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega

/-- The security number of a nonempty finite complete graph `K_n` is `⌈n / 2⌉`. -/
theorem securityNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).securityNumber = (Fintype.card V + 1) / 2 := by
  refine le_antisymm ?_ ?_
  · have hpos : 0 < Fintype.card V := Fintype.card_pos
    have hle : (Fintype.card V + 1) / 2 ≤ (Finset.univ : Finset V).card := by
      rw [Finset.card_univ]; omega
    obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hSsec : (⊤ : SimpleGraph V).IsSecureSet (S : Set V) :=
      isSecureSet_top_iff.mpr ⟨by omega, hSne⟩
    exact hScard ▸ (⊤ : SimpleGraph V).securityNumber_le_of_isSecureSet hSsec
  · obtain ⟨S, hS, hcard⟩ := (⊤ : SimpleGraph V).exists_isSecureSet_card_eq_securityNumber
    have h := isSecureSet_top_iff.mp hS
    omega

/-- The secure domination number of a nonempty finite complete graph `K_n` is `⌈n / 2⌉`. -/
theorem secureDominationNumber_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).secureDominationNumber = (Fintype.card V + 1) / 2 := by
  refine le_antisymm ?_ (⊤ : SimpleGraph V).ceil_half_card_le_secureDominationNumber
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  have hle : (Fintype.card V + 1) / 2 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq hle
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSsec : (⊤ : SimpleGraph V).IsSecureSet (S : Set V) :=
    isSecureSet_top_iff.mpr ⟨by omega, hSne⟩
  have hSdom : (⊤ : SimpleGraph V).IsDominatingSet (S : Set V) :=
    isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦
      let ⟨v, hv⟩ := hSne
      ⟨v, hv, fun huv ↦ hu (huv ▸ hv)⟩
  exact hScard ▸
    (⊤ : SimpleGraph V).secureDominationNumber_le_of_isSecureDominatingSet ⟨hSsec, hSdom⟩

end BoundsAndComplete

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- `{0}` is secure in the edgeless graph on `Fin 3`. -/
theorem isSecureSet_bot_fin_three_singleton :
    (⊥ : SimpleGraph (Fin 3)).IsSecureSet ({0} : Set (Fin 3)) :=
  isSecureSet_bot_singleton 0

/-- Negative witness: `{0}` is not secure in `K_3` (even though `⊥ ≤ ⊤` and `{0}` dominates). -/
theorem not_isSecureSet_top_fin_three_singleton :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSecureSet ({0} : Set (Fin 3)) := by
  have hcoe : ({0} : Set (Fin 3)) = (({0} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [hcoe, isSecureSet_top_iff]
  simp

/-- Positive witness: `{0, 1}` is a secure dominating set of `K_3`. -/
theorem isSecureDominatingSet_top_fin_three_pair :
    (⊤ : SimpleGraph (Fin 3)).IsSecureDominatingSet ({0, 1} : Set (Fin 3)) := by
  have hcoe : ({0, 1} : Set (Fin 3)) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by simp
  refine ⟨?_, ?_⟩
  · rw [hcoe, isSecureSet_top_iff]
    simp
  · refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
    exact ⟨0, by simp, fun h ↦ hu (by simp [h])⟩

theorem securityNumber_top_fin_three : (⊤ : SimpleGraph (Fin 3)).securityNumber = 2 := by
  simpa using (securityNumber_top (V := Fin 3))

theorem secureDominationNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).secureDominationNumber = 2 := by
  simpa using (secureDominationNumber_top (V := Fin 3))

/-- Positive witness: `{1, 2}` is a secure dominating set of `P_4`. -/
theorem isSecureDominatingSet_pathGraph_four_middle :
    (pathGraph 4).IsSecureDominatingSet ({1, 2} : Set (Fin 4)) := by
  have hcoe : ({1, 2} : Set (Fin 4)) = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
  rw [hcoe]
  refine ⟨?_, ?_⟩
  · rw [(pathGraph 4).isSecureSet_coe_iff_finsetClosedNeighborFinset {1, 2}]
    refine ⟨by simp, fun X hXne hXS ↦ ?_⟩
    have hsub : X = {1} ∨ X = {2} ∨ X = {1, 2} := by
      have hmem : ∀ x ∈ X, x = (1 : Fin 4) ∨ x = 2 := fun x hx ↦ by simpa using hXS hx
      by_cases h1 : (1 : Fin 4) ∈ X <;> by_cases h2 : (2 : Fin 4) ∈ X
      · right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨hmem x, fun h ↦ h.elim (· ▸ h1) (· ▸ h2)⟩
      · left; ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ (hmem x hx).elim id fun h ↦ absurd (h ▸ hx) h2, (· ▸ h1)⟩
      · right; left; ext x; simp only [Finset.mem_singleton]
        exact ⟨fun hx ↦ (hmem x hx).elim (fun h ↦ absurd (h ▸ hx) h1) id, (· ▸ h2)⟩
      · obtain ⟨x, hx⟩ := hXne
        rcases hmem x hx with rfl | rfl <;> contradiction
    rcases hsub with rfl | rfl | rfl
    · have hN : (pathGraph 4).finsetClosedNeighborFinset {1} = {0, 1, 2} := by
        ext u; simp only [mem_finsetClosedNeighborFinset, Finset.mem_singleton, exists_eq_left,
          pathGraph_adj, Finset.mem_insert]
        fin_cases u <;> decide
      rw [hN]; decide
    · have hN : (pathGraph 4).finsetClosedNeighborFinset {2} = {1, 2, 3} := by
        ext u; simp only [mem_finsetClosedNeighborFinset, Finset.mem_singleton, exists_eq_left,
          pathGraph_adj, Finset.mem_insert]
        fin_cases u <;> decide
      rw [hN]; decide
    · have hN : (pathGraph 4).finsetClosedNeighborFinset {1, 2} = {0, 1, 2, 3} := by
        ext u; simp only [mem_finsetClosedNeighborFinset, Finset.mem_insert, Finset.mem_singleton,
          exists_eq_or_imp, exists_eq_left, pathGraph_adj]
        fin_cases u <;> decide
      rw [hN]; decide
  · rw [isDominatingSet_iff]
    intro u
    fin_cases u
    · exact Or.inr ⟨1, by simp, by simp [pathGraph_adj]⟩
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inr ⟨2, by simp, by simp [pathGraph_adj]⟩

/-- Negative witness: `{0, 2}` dominates `P_4` yet is not secure. -/
theorem not_isSecureSet_pathGraph_four_even :
    ¬ (pathGraph 4).IsSecureSet ({0, 2} : Set (Fin 4)) := by
  have hcoe : ({0, 2} : Set (Fin 4)) = (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
  rw [hcoe, (pathGraph 4).isSecureSet_coe_iff_finsetClosedNeighborFinset {0, 2}]
  rintro ⟨-, hcond⟩
  have hle := hcond {2} (by simp) (by simp)
  have hN : (pathGraph 4).finsetClosedNeighborFinset {2} = {1, 2, 3} := by
    ext u; simp only [mem_finsetClosedNeighborFinset, Finset.mem_singleton, exists_eq_left,
      pathGraph_adj, Finset.mem_insert]
    fin_cases u <;> decide
  rw [hN] at hle
  revert hle; decide

theorem secureDominationNumber_pathGraph_four : (pathGraph 4).secureDominationNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hS := isSecureDominatingSet_pathGraph_four_middle
    have hcoe : ({1, 2} : Set (Fin 4)) = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
    rw [hcoe] at hS
    exact ((pathGraph 4).secureDominationNumber_le_of_isSecureDominatingSet hS).trans_eq (by
      decide)
  · simpa using (pathGraph 4).ceil_half_card_le_secureDominationNumber

end Witnesses

end SimpleGraph
