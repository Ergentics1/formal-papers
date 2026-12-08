module

public import PaperLib.Combinatorics.TotalDomination.MakerBreaker
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Max

/-!
# Maker–Breaker Domination Games: Game Tree, Determinacy, and Invariants

Core foundations for the Maker–Breaker domination (MBD) game on canonical `SimpleGraph` carriers,
proved in Lean with standard axioms. Given a graph `G`, **Dominator** (Maker) and **Staller**
(Breaker) alternately claim unplayed vertices: Dominator wins by forming a dominating set of `G`,
while Staller wins by claiming the entire closed neighborhood $N_G[v]$ of some vertex `v`.

This module defines Staller winning sets and hypergraph transversal duality, the bounded-move
game-tree predicates for both starting-player conventions (the **D-game** and **S-game**), the
No-Skip and monotonicity lemmas, finite determinacy, graph-isomorphism invariance, bridges to the
canonical finite-board invariants `SimpleGraph.mbdNumber` ($\gamma_{\mathrm{MB}}(G)$) and
`SimpleGraph.mbdSecondNumber` ($\gamma_{\mathrm{MB}}'(G)$) and outcome type
`SimpleGraph.GameOutcome`, the Staller invariants `SimpleGraph.smbdNumber`
($\gamma_{\mathrm{SMB}}(G)$) and `SimpleGraph.smbdSecondNumber` ($\gamma_{\mathrm{SMB}}'(G)$),
the outcome `SimpleGraph.mbdOutcome` ($o(G) \in \{\mathcal{D}, \mathcal{S}, \mathcal{N}\}$),
fundamental move bounds, and edge-deletion monotonicity. Pairing strategies, disjoint unions,
Cartesian products, and concrete benchmarks live in
`PaperLib.Combinatorics.SimpleGraph.MakerBreakerDomination`.

## Main declarations

- **Staller winning sets and duality**: `SimpleGraph.IsStallerWinningSet`,
  `SimpleGraph.isStallerWinningSet_iff`, `SimpleGraph.IsStallerWinningSet.mono`,
  `SimpleGraph.IsStallerWinningSet.anti_le`, `SimpleGraph.Iso.isStallerWinningSet_image_iff`,
  `SimpleGraph.isDominatingSet_iff_not_isStallerWinningSet_compl`,
  `SimpleGraph.isStallerWinningSet_iff_not_isDominatingSet_compl`.
- **Bounded-move and game-level predicates**: `SimpleGraph.DominatorWinsIn`,
  `SimpleGraph.StallerTurnDomWinsIn`, `SimpleGraph.StallerWinsIn`,
  `SimpleGraph.DominatorTurnStallerWinsIn`, `SimpleGraph.DominatorWinsDGame`,
  `SimpleGraph.DominatorWinsSGame`, `SimpleGraph.StallerWinsDGame`,
  `SimpleGraph.StallerWinsSGame`.
- **No-Skip Lemma, Finite Determinacy, and Positional-Game Bridges**:
  `SimpleGraph.StallerTurnDomWinsIn.to_dominatorWinsIn`, `SimpleGraph.DominatorWinsIn.mono`,
  `SimpleGraph.StallerTurnDomWinsIn.mono`,
  `SimpleGraph.DominatorTurnStallerWinsIn.to_stallerWinsIn`,
  `SimpleGraph.StallerWinsIn.mono`, `SimpleGraph.DominatorTurnStallerWinsIn.mono`,
  `SimpleGraph.stallerWinsDGame_iff_not_dominatorWinsDGame`,
  `SimpleGraph.stallerWinsSGame_iff_not_dominatorWinsSGame`,
  `SimpleGraph.dominatorWinsIn_coe_iff_makerWins`,
  `SimpleGraph.stallerTurnDomWinsIn_coe_iff_makerWinsAfterBreaker`.
- **Invariants, outcomes, bounds, and edge deletion**: `SimpleGraph.mbdNumber_eq_iInf`,
  `SimpleGraph.mbdSecondNumber_eq_iInf`, `SimpleGraph.smbdNumber`,
  `SimpleGraph.smbdSecondNumber`, `SimpleGraph.smbdSecondNumber_le_smbdNumber`,
  `SimpleGraph.mbdOutcome`, `SimpleGraph.mbdOutcome_eq_D_iff`,
  `SimpleGraph.mbdOutcome_eq_S_iff`, `SimpleGraph.mbdOutcome_eq_N_iff`,
  `SimpleGraph.natCast_le_smbdSecondNumber_of_forall_le_ncard_closedNeighborSet`,
  `SimpleGraph.mbdNumber_le_card_add_one_div_two`,
  `SimpleGraph.mbdSecondNumber_le_card_div_two`,
  `SimpleGraph.mbdOutcome_eq_D_of_deleteEdges`, `SimpleGraph.mbdOutcome_deleteEdges_eq_S`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Staller Winning Sets and Duality with Domination -/

section WinningSets
variable {V W : Type*}

/-- A vertex subset `S` is a **Staller winning set** in `G` if `S` contains the entire closed
neighborhood $N_G[v]$ of at least one vertex `v`. -/
def IsStallerWinningSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ v : V, G.closedNeighborSet v ⊆ S

lemma isStallerWinningSet_def (G : SimpleGraph V) (S : Set V) :
    G.IsStallerWinningSet S = ∃ v : V, G.closedNeighborSet v ⊆ S := rfl

@[grind =] lemma isStallerWinningSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsStallerWinningSet S ↔ ∃ v : V, G.closedNeighborSet v ⊆ S := Iff.rfl

@[simp] lemma not_isStallerWinningSet_empty (G : SimpleGraph V) : ¬ G.IsStallerWinningSet ∅ :=
  fun ⟨v, hv⟩ ↦ hv (G.self_mem_closedNeighborSet v)

@[simp] lemma isStallerWinningSet_univ_iff (G : SimpleGraph V) :
    G.IsStallerWinningSet Set.univ ↔ Nonempty V :=
  ⟨fun ⟨v, _⟩ ↦ ⟨v⟩, fun ⟨v⟩ ↦ ⟨v, Set.subset_univ _⟩⟩

@[simp] lemma not_isStallerWinningSet_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (S : Set V) :
    ¬ G.IsStallerWinningSet S := fun ⟨v, _⟩ ↦ isEmptyElim v

lemma IsStallerWinningSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsStallerWinningSet S) (hST : S ⊆ T) : G.IsStallerWinningSet T :=
  let ⟨v, hv⟩ := hS; ⟨v, hv.trans hST⟩

lemma IsStallerWinningSet.anti_le {G G' : SimpleGraph V} {S : Set V}
    (hGG' : G ≤ G') (hS : G'.IsStallerWinningSet S) : G.IsStallerWinningSet S :=
  let ⟨v, hv⟩ := hS; ⟨v, (closedNeighborSet_mono hGG' v).trans hv⟩

lemma Iso.isStallerWinningSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (S : Set V) : H.IsStallerWinningSet (e '' S) ↔ G.IsStallerWinningSet S := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.symm w, fun u hu ↦ ?_⟩, fun ⟨v, hv⟩ ↦ ⟨e v, ?_⟩⟩
  · have hmem : e u ∈ H.closedNeighborSet w := by
      rw [← e.apply_symm_apply w, ← e.image_closedNeighborSet]; exact ⟨u, hu, rfl⟩
    obtain ⟨u', hu', heq⟩ := hw hmem; exact e.injective heq ▸ hu'
  · rw [← e.image_closedNeighborSet]; exact Set.image_mono hv

lemma Iso.isStallerWinningSet_preimage_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : Set W) : G.IsStallerWinningSet (e ⁻¹' T) ↔ H.IsStallerWinningSet T := by
  rw [← e.isStallerWinningSet_image_iff, e.surjective.image_preimage]

/-- Hypergraph transversal duality: `D` dominates `G` iff `Dᶜ` contains no closed neighborhood. -/
theorem isDominatingSet_iff_not_isStallerWinningSet_compl (G : SimpleGraph V) (D : Set V) :
    G.IsDominatingSet D ↔ ¬ G.IsStallerWinningSet Dᶜ := by
  simp only [isDominatingSet_iff, isStallerWinningSet_iff, Set.subset_def, mem_closedNeighborSet,
    Set.mem_compl_iff]
  push Not
  refine forall_congr' fun u ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with huD | ⟨v, hvD, hadj⟩
    · exact ⟨u, Or.inl rfl, huD⟩
    · exact ⟨v, Or.inr hadj, hvD⟩
  · obtain ⟨v, rfl | hadj, hvD⟩ := h
    · exact Or.inl hvD
    · exact Or.inr ⟨v, hvD, hadj⟩

/-- Dual transversal characterization: `S` is a Staller winning set iff `Sᶜ` does not dominate
`G`. -/
theorem isStallerWinningSet_iff_not_isDominatingSet_compl (G : SimpleGraph V) (S : Set V) :
    G.IsStallerWinningSet S ↔ ¬ G.IsDominatingSet Sᶜ := by
  rw [isDominatingSet_iff_not_isStallerWinningSet_compl, compl_compl, not_not]

lemma IsDominatingSet.not_isStallerWinningSet_of_disjoint {G : SimpleGraph V} {X Y : Set V}
    (hX : G.IsDominatingSet X) (hXY : Disjoint X Y) : ¬ G.IsStallerWinningSet Y :=
  fun hY ↦ (G.isDominatingSet_iff_not_isStallerWinningSet_compl X).mp hX
    (hY.mono hXY.subset_compl_left)

lemma IsStallerWinningSet.not_isDominatingSet_of_disjoint {G : SimpleGraph V} {X Y : Set V}
    (hY : G.IsStallerWinningSet Y) (hXY : Disjoint X Y) : ¬ G.IsDominatingSet X :=
  fun hX ↦ hX.not_isStallerWinningSet_of_disjoint hXY hY

lemma exists_notMem_union_of_not_dom_not_staller {G : SimpleGraph V} {X Y : Set V}
    (hX : ¬ G.IsDominatingSet X) (hY : ¬ G.IsStallerWinningSet Y) : ∃ v : V, v ∉ X ∪ Y := by
  obtain ⟨u, hu⟩ := (G.isStallerWinningSet_iff Xᶜ).mp
    (not_not.mp (mt (G.isDominatingSet_iff_not_isStallerWinningSet_compl X).mpr hX))
  by_contra hall; push Not at hall
  exact hY ⟨u, fun w hw ↦ (hall w).resolve_left (hu hw)⟩

lemma IsStallerWinningSet.exists_ncard_closedNeighborSet_le {G : SimpleGraph V} {S : Set V}
    (hS : G.IsStallerWinningSet S) (hfin : S.Finite := by toFinite_tac) :
    ∃ v : V, (G.closedNeighborSet v).ncard ≤ S.ncard :=
  let ⟨v, hv⟩ := hS; ⟨v, Set.ncard_le_ncard hv hfin⟩

end WinningSets

/-! ### 2. Bounded-Move Game-Tree Predicates, No-Skip Lemma, and Finite Determinacy -/

section GameTree
variable {V W : Type*}

/-- `G.DominatorWinsIn k X Y`: from `(X, Y)` with Dominator to move, Dominator forces a dominating
set within `k` moves before Staller claims a closed neighborhood. -/
def DominatorWinsIn (G : SimpleGraph V) : ℕ → Set V → Set V → Prop
  | 0, X, _ => G.IsDominatingSet X
  | k + 1, X, Y => G.IsDominatingSet X ∨ (¬ G.IsStallerWinningSet Y ∧ ∃ d, d ∉ X ∪ Y ∧
      (G.IsDominatingSet (insert d X) ∨ (¬ G.IsStallerWinningSet Y ∧ (∃ s, s ∉ insert d X ∪ Y) ∧
        ∀ s, s ∉ insert d X ∪ Y → DominatorWinsIn G k (insert d X) (insert s Y))))

/-- `G.StallerTurnDomWinsIn k X Y`: from `(X, Y)` with Staller to move, Dominator forces a
dominating set within `k` moves before Staller claims a closed neighborhood. -/
def StallerTurnDomWinsIn (G : SimpleGraph V) (k : ℕ) (X Y : Set V) : Prop :=
  G.IsDominatingSet X ∨ (¬ G.IsStallerWinningSet Y ∧ (∃ s, s ∉ X ∪ Y) ∧
    ∀ s, s ∉ X ∪ Y → G.DominatorWinsIn k X (insert s Y))

/-- `G.StallerWinsIn k X Y`: from `(X, Y)` with Staller to move, Staller claims a closed
neighborhood within `k` moves before Dominator dominates `G`. -/
def StallerWinsIn (G : SimpleGraph V) : ℕ → Set V → Set V → Prop
  | 0, _, Y => G.IsStallerWinningSet Y
  | k + 1, X, Y => G.IsStallerWinningSet Y ∨ (¬ G.IsDominatingSet X ∧ ∃ s, s ∉ X ∪ Y ∧
      (G.IsStallerWinningSet (insert s Y) ∨ (¬ G.IsDominatingSet X ∧ (∃ d, d ∉ X ∪ insert s Y) ∧
        ∀ d, d ∉ X ∪ insert s Y → StallerWinsIn G k (insert d X) (insert s Y))))

/-- `G.DominatorTurnStallerWinsIn k X Y`: from `(X, Y)` with Dominator to move, Staller claims a
closed neighborhood within `k` moves before Dominator dominates `G`. -/
def DominatorTurnStallerWinsIn (G : SimpleGraph V) (k : ℕ) (X Y : Set V) : Prop :=
  G.IsStallerWinningSet Y ∨ (¬ G.IsDominatingSet X ∧ (∃ d, d ∉ X ∪ Y) ∧
    ∀ d, d ∉ X ∪ Y → G.StallerWinsIn k (insert d X) Y)

@[simp, grind =] lemma dominatorWinsIn_zero (G : SimpleGraph V) (X Y : Set V) :
    G.DominatorWinsIn 0 X Y ↔ G.IsDominatingSet X := Iff.rfl

@[simp, grind =] lemma dominatorWinsIn_succ (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    G.DominatorWinsIn (k + 1) X Y ↔ G.IsDominatingSet X ∨
      (¬ G.IsStallerWinningSet Y ∧ ∃ d, d ∉ X ∪ Y ∧ G.StallerTurnDomWinsIn k (insert d X) Y) :=
  Iff.rfl

@[grind =] lemma stallerTurnDomWinsIn_iff (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    G.StallerTurnDomWinsIn k X Y ↔ G.IsDominatingSet X ∨
      (¬ G.IsStallerWinningSet Y ∧ (∃ s, s ∉ X ∪ Y) ∧
        ∀ s, s ∉ X ∪ Y → G.DominatorWinsIn k X (insert s Y)) := Iff.rfl

@[simp] lemma stallerTurnDomWinsIn_zero (G : SimpleGraph V) (X Y : Set V) :
    G.StallerTurnDomWinsIn 0 X Y ↔ G.IsDominatingSet X :=
  ⟨fun h ↦ h.elim id fun ⟨_, ⟨s, hs⟩, hall⟩ ↦ hall s hs, Or.inl⟩

@[simp, grind =] lemma stallerWinsIn_zero (G : SimpleGraph V) (X Y : Set V) :
    G.StallerWinsIn 0 X Y ↔ G.IsStallerWinningSet Y := Iff.rfl

@[simp, grind =] lemma stallerWinsIn_succ (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    G.StallerWinsIn (k + 1) X Y ↔ G.IsStallerWinningSet Y ∨
      (¬ G.IsDominatingSet X ∧ ∃ s, s ∉ X ∪ Y ∧ G.DominatorTurnStallerWinsIn k X (insert s Y)) :=
  Iff.rfl

@[grind =] lemma dominatorTurnStallerWinsIn_iff (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    G.DominatorTurnStallerWinsIn k X Y ↔ G.IsStallerWinningSet Y ∨
      (¬ G.IsDominatingSet X ∧ (∃ d, d ∉ X ∪ Y) ∧
        ∀ d, d ∉ X ∪ Y → G.StallerWinsIn k (insert d X) Y) := Iff.rfl

@[simp] lemma dominatorTurnStallerWinsIn_zero (G : SimpleGraph V) (X Y : Set V) :
    G.DominatorTurnStallerWinsIn 0 X Y ↔ G.IsStallerWinningSet Y :=
  ⟨fun h ↦ h.elim id fun ⟨_, ⟨d, hd⟩, hall⟩ ↦ hall d hd, Or.inl⟩

lemma DominatorWinsIn.of_isDominatingSet {G : SimpleGraph V} {X Y : Set V}
    (hX : G.IsDominatingSet X) : ∀ k : ℕ, G.DominatorWinsIn k X Y | 0 => hX | _ + 1 => Or.inl hX

lemma StallerTurnDomWinsIn.of_isDominatingSet {G : SimpleGraph V} {X Y : Set V}
    (hX : G.IsDominatingSet X) (k : ℕ) : G.StallerTurnDomWinsIn k X Y := Or.inl hX

lemma StallerWinsIn.of_isStallerWinningSet {G : SimpleGraph V} {X Y : Set V}
    (hY : G.IsStallerWinningSet Y) : ∀ k : ℕ, G.StallerWinsIn k X Y | 0 => hY | _ + 1 => Or.inl hY

lemma DominatorTurnStallerWinsIn.of_isStallerWinningSet {G : SimpleGraph V} {X Y : Set V}
    (hY : G.IsStallerWinningSet Y) (k : ℕ) : G.DominatorTurnStallerWinsIn k X Y := Or.inl hY

/-- Dominator wins the **D-game** on `G` (starting from `(∅, ∅)` with Dominator first). -/
def DominatorWinsDGame (G : SimpleGraph V) : Prop := ∃ k, G.DominatorWinsIn k ∅ ∅

lemma dominatorWinsDGame_def (G : SimpleGraph V) :
    G.DominatorWinsDGame = ∃ k, G.DominatorWinsIn k ∅ ∅ := rfl

@[grind =] lemma dominatorWinsDGame_iff (G : SimpleGraph V) :
    G.DominatorWinsDGame ↔ ∃ k, G.DominatorWinsIn k ∅ ∅ := Iff.rfl

/-- Dominator wins the **S-game** on `G` (starting from `(∅, ∅)` with Staller first). -/
def DominatorWinsSGame (G : SimpleGraph V) : Prop := ∃ k, G.StallerTurnDomWinsIn k ∅ ∅

lemma dominatorWinsSGame_def (G : SimpleGraph V) :
    G.DominatorWinsSGame = ∃ k, G.StallerTurnDomWinsIn k ∅ ∅ := rfl

@[grind =] lemma dominatorWinsSGame_iff (G : SimpleGraph V) :
    G.DominatorWinsSGame ↔ ∃ k, G.StallerTurnDomWinsIn k ∅ ∅ := Iff.rfl

/-- Staller wins the **D-game** on `G` (starting from `(∅, ∅)` with Dominator first). -/
def StallerWinsDGame (G : SimpleGraph V) : Prop := ∃ k, G.DominatorTurnStallerWinsIn k ∅ ∅

lemma stallerWinsDGame_def (G : SimpleGraph V) :
    G.StallerWinsDGame = ∃ k, G.DominatorTurnStallerWinsIn k ∅ ∅ := rfl

@[grind =] lemma stallerWinsDGame_iff (G : SimpleGraph V) :
    G.StallerWinsDGame ↔ ∃ k, G.DominatorTurnStallerWinsIn k ∅ ∅ := Iff.rfl

/-- Staller wins the **S-game** on `G` (starting from `(∅, ∅)` with Staller first). -/
def StallerWinsSGame (G : SimpleGraph V) : Prop := ∃ k, G.StallerWinsIn k ∅ ∅

lemma stallerWinsSGame_def (G : SimpleGraph V) :
    G.StallerWinsSGame = ∃ k, G.StallerWinsIn k ∅ ∅ := rfl

@[grind =] lemma stallerWinsSGame_iff (G : SimpleGraph V) :
    G.StallerWinsSGame ↔ ∃ k, G.StallerWinsIn k ∅ ∅ := Iff.rfl

private def gameWins (P Q : Set V → Prop) : ℕ → Set V → Set V → Prop
  | 0, A, _ => P A
  | k + 1, A, B => P A ∨ (¬ Q B ∧ ∃ m, m ∉ A ∪ B ∧
      (P (insert m A) ∨ (¬ Q B ∧ (∃ b, b ∉ insert m A ∪ B) ∧
        ∀ b, b ∉ insert m A ∪ B → gameWins P Q k (insert m A) (insert b B))))

private def oppWins (P Q : Set V → Prop) (k : ℕ) (A B : Set V) : Prop :=
  P A ∨ (¬ Q B ∧ (∃ b, b ∉ A ∪ B) ∧ ∀ b, b ∉ A ∪ B → gameWins P Q k A (insert b B))

private lemma dominatorWinsIn_eq_gameWins (G : SimpleGraph V) :
    ∀ k X Y, G.DominatorWinsIn k X Y ↔ gameWins G.IsDominatingSet G.IsStallerWinningSet k X Y
  | 0, _, _ => Iff.rfl
  | k + 1, X, Y => or_congr Iff.rfl <| and_congr Iff.rfl <| exists_congr fun d ↦
      and_congr Iff.rfl <| or_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
        forall_congr' fun s ↦ imp_congr_right fun _ ↦
          dominatorWinsIn_eq_gameWins G k (insert d X) (insert s Y)

private lemma stallerTurnDomWinsIn_eq_oppWins (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    G.StallerTurnDomWinsIn k X Y ↔ oppWins G.IsDominatingSet G.IsStallerWinningSet k X Y :=
  or_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    forall_congr' fun s ↦ imp_congr_right fun _ ↦ dominatorWinsIn_eq_gameWins G k X (insert s Y)

private lemma stallerWinsIn_eq_gameWins (G : SimpleGraph V) :
    ∀ k X Y, G.StallerWinsIn k X Y ↔ gameWins G.IsStallerWinningSet G.IsDominatingSet k Y X
  | 0, _, _ => Iff.rfl
  | k + 1, X, Y => by
    refine or_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun s ↦ and_congr
      (by rw [Set.union_comm]) (or_congr Iff.rfl (and_congr Iff.rfl (and_congr
        (exists_congr fun _ ↦ by rw [Set.union_comm]) ?_)))))
    exact forall_congr' fun d ↦ imp_congr (by rw [Set.union_comm])
      (stallerWinsIn_eq_gameWins G k (insert d X) (insert s Y))

private lemma dominatorTurnStallerWinsIn_eq_oppWins (G : SimpleGraph V) (k : ℕ) (X Y : Set V) :
    G.DominatorTurnStallerWinsIn k X Y ↔ oppWins G.IsStallerWinningSet G.IsDominatingSet k Y X :=
  or_congr Iff.rfl <| and_congr Iff.rfl <| and_congr
    (exists_congr fun _ ↦ by rw [Set.union_comm]) <|
    forall_congr' fun d ↦ imp_congr (by rw [Set.union_comm])
      (stallerWinsIn_eq_gameWins G k (insert d X) Y)

private lemma gameWins_succ {P Q : Set V → Prop} :
    ∀ {k : ℕ} {A B : Set V}, gameWins P Q k A B → gameWins P Q (k + 1) A B
  | 0, _, _, h => Or.inl h
  | _ + 1, _, _, Or.inl h => Or.inl h
  | _ + 1, _, _, Or.inr ⟨hB, m, hm, hnext⟩ =>
      Or.inr ⟨hB, m, hm, hnext.imp_right fun ⟨hB', hne, hall⟩ ↦
        ⟨hB', hne, fun b hb ↦ gameWins_succ (hall b hb)⟩⟩

private lemma gameWins_mono_steps {P Q : Set V → Prop} {j k : ℕ} {A B : Set V}
    (hjk : j ≤ k) (h : gameWins P Q j A B) : gameWins P Q k A B := by
  induction hjk with | refl => exact h | step _ ih => exact gameWins_succ ih

private theorem gameWins_no_skip {P Q : Set V → Prop}
    (hP : ∀ {S T}, S ⊆ T → P S → P T) (hQ : ∀ {S T}, S ⊆ T → Q S → Q T)
    (hcompl : ∀ {A B}, ¬ P A → ¬ Q B → ∃ v, v ∉ A ∪ B) :
    ∀ k : ℕ, (∀ {A B}, oppWins P Q k A B → gameWins P Q k A B) ∧
      (∀ {A A' B B'}, A ⊆ A' → B' ⊆ B → gameWins P Q k A B → gameWins P Q k A' B') ∧
      (∀ {A A' B B'}, A ⊆ A' → B' ⊆ B → oppWins P Q k A B → oppWins P Q k A' B')
  | 0 =>
    ⟨fun h ↦ h.elim id fun ⟨_, ⟨b, hb⟩, hall⟩ ↦ hall b hb, fun hA _ h ↦ hP hA h,
     fun hA _ h ↦ Or.inl (hP hA (h.elim id fun ⟨_, ⟨b, hb⟩, hall⟩ ↦ hall b hb))⟩
  | k + 1 => by
    obtain ⟨_, ihM, ihO⟩ := gameWins_no_skip hP hQ hcompl k
    have hSkip : ∀ {A B}, oppWins P Q (k + 1) A B → gameWins P Q (k + 1) A B := by
      rintro A B (hA | ⟨hB, ⟨b₀, hb₀⟩, hall⟩)
      · exact Or.inl hA
      · rcases hall b₀ hb₀ with hA | ⟨_, m, hm, hnext⟩
        · exact Or.inl hA
        · exact Or.inr ⟨hB, m, fun hmem ↦ hm (hmem.imp_right (Set.subset_insert b₀ B ·)),
            ihO Set.Subset.rfl (Set.subset_insert b₀ B) hnext⟩
    have hMonoM : ∀ {A A' B B'}, A ⊆ A' → B' ⊆ B →
        gameWins P Q (k + 1) A B → gameWins P Q (k + 1) A' B' := by
      intro A A' B B' hAA' hBB' h
      by_cases hPA' : P A'
      · exact Or.inl hPA'
      · rcases h with hPA | ⟨hQB, m, hm, hnext⟩
        · exact absurd (hP hAA' hPA) hPA'
        · have hQB' : ¬ Q B' := fun hq ↦ hQB (hQ hBB' hq)
          by_cases hm' : m ∈ A' ∪ B'
          · have hmA' : m ∈ A' := hm'.resolve_right fun hmB' ↦ hm (Or.inr (hBB' hmB'))
            rcases ihO (Set.insert_subset hmA' hAA') hBB' hnext with hPA'' | ⟨_, ⟨m', hm'_u⟩, hall'⟩
            · exact Or.inl hPA''
            · refine Or.inr ⟨hQB', m', hm'_u, ?_⟩
              by_cases hPins : P (insert m' A')
              · exact Or.inl hPins
              · refine Or.inr ⟨hQB', hcompl hPins hQB', fun b hb ↦
                  ihM (Set.subset_insert m' A') Set.Subset.rfl
                    (hall' b fun hmem ↦ hb (hmem.imp_left (Set.subset_insert m' A' ·)))⟩
          · exact Or.inr ⟨hQB', m, hm', ihO (Set.insert_subset_insert hAA') hBB' hnext⟩
    have hMonoO : ∀ {A A' B B'}, A ⊆ A' → B' ⊆ B →
        oppWins P Q (k + 1) A B → oppWins P Q (k + 1) A' B' := by
      intro A A' B B' hAA' hBB' h
      by_cases hPA' : P A'
      · exact Or.inl hPA'
      · rcases h with hPA | ⟨hQB, hne, hall⟩
        · exact absurd (hP hAA' hPA) hPA'
        · have hQB' : ¬ Q B' := fun hq ↦ hQB (hQ hBB' hq)
          refine Or.inr ⟨hQB', hcompl hPA' hQB', fun b hb ↦ ?_⟩
          by_cases hbAB : b ∈ A ∪ B
          · have hbB : b ∈ B := hbAB.resolve_left fun hbA ↦ hb (Or.inl (hAA' hbA))
            exact hMonoM hAA' (Set.insert_subset hbB hBB') (hSkip (Or.inr ⟨hQB, hne, hall⟩))
          · exact hMonoM hAA' (Set.insert_subset_insert hBB') (hall b hbAB)
    exact ⟨hSkip, hMonoM, hMonoO⟩

private lemma gameWins_covariant {P₁ P₂ Q₁ Q₂ : Set V → Prop}
    (hP : ∀ {S}, P₁ S → P₂ S) (hQ : ∀ {S}, Q₂ S → Q₁ S) :
    ∀ k {A B}, gameWins P₁ Q₁ k A B → gameWins P₂ Q₂ k A B
  | 0, _, _, h => hP h
  | _ + 1, _, _, Or.inl h => Or.inl (hP h)
  | k + 1, _, _, Or.inr ⟨hB, m, hm, hnext⟩ =>
      Or.inr ⟨mt hQ hB, m, hm, hnext.imp hP fun ⟨hB', hne, hall⟩ ↦
        ⟨mt hQ hB', hne, fun b hb ↦ gameWins_covariant hP hQ k (hall b hb)⟩⟩

private lemma symm_notMem_of_notMem_image {e : V ≃ W} {X Y : Set V} {w : W}
    (hw : w ∉ e '' X ∪ e '' Y) : e.symm w ∉ X ∪ Y := by
  rw [← Set.image_union] at hw; exact fun hm ↦ hw ⟨e.symm w, hm, e.apply_symm_apply w⟩

private lemma oppWins_equiv_image_aux {P₁ Q₁ : Set V → Prop} {P₂ Q₂ : Set W → Prop} (e : V ≃ W)
    (hP : ∀ S, P₂ (e '' S) ↔ P₁ S) (hQ : ∀ S, Q₂ (e '' S) ↔ Q₁ S) {k : ℕ}
    (ih : ∀ A B, gameWins P₂ Q₂ k (e '' A) (e '' B) ↔ gameWins P₁ Q₁ k A B) (A B : Set V) :
    oppWins P₂ Q₂ k (e '' A) (e '' B) ↔ oppWins P₁ Q₁ k A B := by
  have himg : ∀ v : V, e v ∉ e '' A ∪ e '' B ↔ v ∉ A ∪ B := fun v ↦ by
    rw [← Set.image_union, e.injective.mem_set_image]
  refine or_congr (hP A) (and_congr (not_congr (hQ B)) ⟨?_, ?_⟩)
  · rintro ⟨⟨w₀, hw₀⟩, hall⟩
    refine ⟨⟨e.symm w₀, symm_notMem_of_notMem_image hw₀⟩, fun b hb ↦ ?_⟩
    exact (ih A (insert b B)).mp (by simpa [Set.image_insert_eq] using hall (e b) ((himg b).mpr hb))
  · rintro ⟨⟨b₀, hb₀⟩, hall⟩
    refine ⟨⟨e b₀, (himg b₀).mpr hb₀⟩, fun w hw ↦ ?_⟩
    simpa [Set.image_insert_eq] using
      (ih A (insert (e.symm w) B)).mpr (hall _ (symm_notMem_of_notMem_image hw))

private lemma gameWins_equiv_image {P₁ Q₁ : Set V → Prop} {P₂ Q₂ : Set W → Prop} (e : V ≃ W)
    (hP : ∀ S, P₂ (e '' S) ↔ P₁ S) (hQ : ∀ S, Q₂ (e '' S) ↔ Q₁ S) :
    ∀ k A B, gameWins P₂ Q₂ k (e '' A) (e '' B) ↔ gameWins P₁ Q₁ k A B
  | 0, A, _ => hP A
  | k + 1, A, B => by
    have himg : ∀ v : V, e v ∉ e '' A ∪ e '' B ↔ v ∉ A ∪ B := fun v ↦ by
      rw [← Set.image_union, e.injective.mem_set_image]
    have ih := gameWins_equiv_image e hP hQ k
    refine or_congr (hP A) (and_congr (not_congr (hQ B)) ⟨?_, ?_⟩)
    · rintro ⟨w, hw, hnext⟩
      have heq : insert w (e '' A) = e '' insert (e.symm w) A := by
        rw [Set.image_insert_eq, e.apply_symm_apply]
      exact ⟨e.symm w, symm_notMem_of_notMem_image hw,
        (oppWins_equiv_image_aux e hP hQ ih _ B).mp (heq ▸ hnext)⟩
    · rintro ⟨m, hm, hnext⟩
      refine ⟨e m, (himg m).mpr hm, ?_⟩
      rw [← Set.image_insert_eq]
      exact (oppWins_equiv_image_aux e hP hQ ih (insert m A) B).mpr hnext

private lemma exists_ncard_le_of_gameWins [Finite V] {P Q : Set V → Prop} :
    ∀ {k : ℕ} {A B : Set V}, gameWins P Q k A B → ∃ W, P W ∧ W.ncard ≤ A.ncard + k
  | 0, A, _, h => ⟨A, h, by omega⟩
  | k + 1, A, _, Or.inl h => ⟨A, h, by omega⟩
  | k + 1, A, B, Or.inr ⟨_, m, hm, hnext⟩ => by
    have hcard : (insert m A).ncard = A.ncard + 1 :=
      Set.ncard_insert_of_notMem fun hmA ↦ hm (Or.inl hmA)
    rcases hnext with hPA | ⟨_, ⟨b₀, hb₀⟩, hall⟩
    · exact ⟨insert m A, hPA, by omega⟩
    · obtain ⟨W, hW, hle⟩ := exists_ncard_le_of_gameWins (hall b₀ hb₀); exact ⟨W, hW, by omega⟩

private theorem gameWins_upper_bounds [Finite V] (P Q : Set V → Prop) (r : ℕ) :
    ∀ {A B : Set V}, ((A ∪ B)ᶜ).ncard = r →
      (((∃ k, gameWins P Q k A B) → gameWins P Q ((r + 1) / 2) A B) ∧
       ((∃ k, oppWins P Q k A B) → oppWins P Q (r / 2) A B)) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro A B hcard; refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · by_cases hPA : P A
      · exact gameWins_mono_steps (Nat.zero_le _) hPA
      · cases k with
        | zero => exact absurd hk hPA
        | succ k =>
          rcases hk with hPA' | ⟨hQB, m, hm, hnext⟩
          · exact absurd hPA' hPA
          · have hm_mem : m ∈ (A ∪ B)ᶜ := hm
            have hr_pos : 1 ≤ r := by
              have := Set.ncard_ne_zero_of_mem (s := (A ∪ B)ᶜ) hm_mem; omega
            have hdiff : ((insert m A ∪ B)ᶜ) = (A ∪ B)ᶜ \ {m} := by
              ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
                Set.mem_sdiff, Set.mem_singleton_iff, not_or]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h2, h3⟩, h1⟩, fun ⟨⟨h2, h3⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
            have hrcard : ((insert m A ∪ B)ᶜ).ncard = r - 1 := by
              rw [hdiff, Set.ncard_sdiff_singleton_of_mem hm_mem, hcard]
            have hO := (ih (r - 1) (by omega) hrcard).2 ⟨k, hnext⟩
            exact (by omega : (r - 1) / 2 + 1 = (r + 1) / 2) ▸ Or.inr ⟨hQB, m, hm, hO⟩
    · by_cases hPA : P A
      · exact Or.inl hPA
      · rcases hk with hPA' | ⟨hQB, ⟨b₀, hb₀⟩, hall⟩
        · exact absurd hPA' hPA
        · have hb_mem : b₀ ∈ (A ∪ B)ᶜ := hb₀
          have hr_pos : 1 ≤ r := by
            have := Set.ncard_ne_zero_of_mem (s := (A ∪ B)ᶜ) hb_mem; omega
          refine Or.inr ⟨hQB, ⟨b₀, hb₀⟩, fun b hb ↦ ?_⟩
          have hdiff : ((A ∪ insert b B)ᶜ) = (A ∪ B)ᶜ \ {b} := by
            ext x; simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff,
              Set.mem_sdiff, Set.mem_singleton_iff, not_or]
            exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
          have hrcard : ((A ∪ insert b B)ᶜ).ncard = r - 1 := by
            rw [hdiff, Set.ncard_sdiff_singleton_of_mem hb, hcard]
          have hM := (ih (r - 1) (by omega) hrcard).1 ⟨k, hall b hb⟩
          exact (by omega : (r - 1 + 1) / 2 = r / 2) ▸ hM

lemma DominatorWinsIn.mono_steps {G : SimpleGraph V} {j k : ℕ} {X Y : Set V}
    (hjk : j ≤ k) (h : G.DominatorWinsIn j X Y) : G.DominatorWinsIn k X Y :=
  (dominatorWinsIn_eq_gameWins G k X Y).mpr
    (gameWins_mono_steps hjk ((dominatorWinsIn_eq_gameWins G j X Y).mp h))

lemma StallerTurnDomWinsIn.mono_steps {G : SimpleGraph V} {j k : ℕ} {X Y : Set V}
    (hjk : j ≤ k) (h : G.StallerTurnDomWinsIn j X Y) : G.StallerTurnDomWinsIn k X Y :=
  h.imp_right fun ⟨hY, hne, hall⟩ ↦ ⟨hY, hne, fun s hs ↦ (hall s hs).mono_steps hjk⟩

lemma StallerWinsIn.mono_steps {G : SimpleGraph V} {j k : ℕ} {X Y : Set V}
    (hjk : j ≤ k) (h : G.StallerWinsIn j X Y) : G.StallerWinsIn k X Y :=
  (stallerWinsIn_eq_gameWins G k X Y).mpr
    (gameWins_mono_steps hjk ((stallerWinsIn_eq_gameWins G j X Y).mp h))

lemma DominatorTurnStallerWinsIn.mono_steps {G : SimpleGraph V} {j k : ℕ} {X Y : Set V}
    (hjk : j ≤ k) (h : G.DominatorTurnStallerWinsIn j X Y) :
    G.DominatorTurnStallerWinsIn k X Y :=
  h.imp_right fun ⟨hX, hne, hall⟩ ↦ ⟨hX, hne, fun d hd ↦ (hall d hd).mono_steps hjk⟩

private lemma staller_compl {G : SimpleGraph V} {Y X : Set V}
    (hY : ¬ G.IsStallerWinningSet Y) (hX : ¬ G.IsDominatingSet X) : ∃ v, v ∉ Y ∪ X :=
  let ⟨v, hv⟩ := exists_notMem_union_of_not_dom_not_staller hX hY; ⟨v, by rwa [Set.union_comm]⟩

/-- **No-Skip Lemma (Dominator)**: winning on Staller's turn implies winning on Dominator's turn
within the same move bound. -/
theorem StallerTurnDomWinsIn.to_dominatorWinsIn {G : SimpleGraph V} {k : ℕ} {X Y : Set V}
    (h : G.StallerTurnDomWinsIn k X Y) : G.DominatorWinsIn k X Y :=
  (dominatorWinsIn_eq_gameWins G k X Y).mpr <|
    (gameWins_no_skip (fun hST hS ↦ hS.mono hST) (fun hST hS ↦ hS.mono hST)
      (fun hX hY ↦ exists_notMem_union_of_not_dom_not_staller hX hY) k).1
      ((stallerTurnDomWinsIn_eq_oppWins G k X Y).mp h)

/-- Board monotonicity for `DominatorWinsIn`. -/
theorem DominatorWinsIn.mono {G : SimpleGraph V} {k : ℕ} {X X' Y Y' : Set V}
    (hX : X ⊆ X') (hY : Y' ⊆ Y) (h : G.DominatorWinsIn k X Y) : G.DominatorWinsIn k X' Y' :=
  (dominatorWinsIn_eq_gameWins G k X' Y').mpr <|
    (gameWins_no_skip (fun hST hS ↦ hS.mono hST) (fun hST hS ↦ hS.mono hST)
      (fun hX hY ↦ exists_notMem_union_of_not_dom_not_staller hX hY) k).2.1 hX hY
      ((dominatorWinsIn_eq_gameWins G k X Y).mp h)

/-- Board monotonicity for `StallerTurnDomWinsIn`. -/
theorem StallerTurnDomWinsIn.mono {G : SimpleGraph V} {k : ℕ} {X X' Y Y' : Set V}
    (hX : X ⊆ X') (hY : Y' ⊆ Y) (h : G.StallerTurnDomWinsIn k X Y) :
    G.StallerTurnDomWinsIn k X' Y' :=
  (stallerTurnDomWinsIn_eq_oppWins G k X' Y').mpr <|
    (gameWins_no_skip (fun hST hS ↦ hS.mono hST) (fun hST hS ↦ hS.mono hST)
      (fun hX hY ↦ exists_notMem_union_of_not_dom_not_staller hX hY) k).2.2 hX hY
      ((stallerTurnDomWinsIn_eq_oppWins G k X Y).mp h)

/-- **No-Skip Lemma (Staller)**: winning on Dominator's turn implies winning on Staller's turn
within the same move bound. -/
theorem DominatorTurnStallerWinsIn.to_stallerWinsIn {G : SimpleGraph V} {k : ℕ} {X Y : Set V}
    (h : G.DominatorTurnStallerWinsIn k X Y) : G.StallerWinsIn k X Y :=
  (stallerWinsIn_eq_gameWins G k X Y).mpr <|
    (gameWins_no_skip (fun hST hS ↦ hS.mono hST) (fun hST hS ↦ hS.mono hST) staller_compl k).1
      ((dominatorTurnStallerWinsIn_eq_oppWins G k X Y).mp h)

/-- Board monotonicity for `StallerWinsIn`. -/
theorem StallerWinsIn.mono {G : SimpleGraph V} {k : ℕ} {X X' Y Y' : Set V}
    (hX : X' ⊆ X) (hY : Y ⊆ Y') (h : G.StallerWinsIn k X Y) : G.StallerWinsIn k X' Y' :=
  (stallerWinsIn_eq_gameWins G k X' Y').mpr <|
    (gameWins_no_skip (fun hST hS ↦ hS.mono hST) (fun hST hS ↦ hS.mono hST)
      staller_compl k).2.1 hY hX ((stallerWinsIn_eq_gameWins G k X Y).mp h)

/-- Board monotonicity for `DominatorTurnStallerWinsIn`. -/
theorem DominatorTurnStallerWinsIn.mono {G : SimpleGraph V} {k : ℕ} {X X' Y Y' : Set V}
    (hX : X' ⊆ X) (hY : Y ⊆ Y') (h : G.DominatorTurnStallerWinsIn k X Y) :
    G.DominatorTurnStallerWinsIn k X' Y' :=
  (dominatorTurnStallerWinsIn_eq_oppWins G k X' Y').mpr <|
    (gameWins_no_skip (fun hST hS ↦ hS.mono hST) (fun hST hS ↦ hS.mono hST)
      staller_compl k).2.2 hY hX ((dominatorTurnStallerWinsIn_eq_oppWins G k X Y).mp h)

/-- Winning the S-game implies winning the D-game for Dominator. -/
theorem DominatorWinsSGame.dominatorWinsDGame {G : SimpleGraph V} (h : G.DominatorWinsSGame) :
    G.DominatorWinsDGame := let ⟨k, hk⟩ := h; ⟨k, hk.to_dominatorWinsIn⟩

/-- Winning the D-game implies winning the S-game for Staller. -/
theorem StallerWinsDGame.stallerWinsSGame {G : SimpleGraph V} (h : G.StallerWinsDGame) :
    G.StallerWinsSGame := let ⟨k, hk⟩ := h; ⟨k, hk.to_stallerWinsIn⟩

private lemma iff_not_swap {a b : Prop} (h : a ↔ ¬ b) : b ↔ ¬ a :=
  ⟨fun hb ha ↦ h.mp ha hb, fun hna ↦ Classical.byContradiction fun hnb ↦ hna (h.mpr hnb)⟩

private theorem determinacy_opp_iff [Finite V] (n : ℕ) :
    ∀ {P Q : Set V → Prop}, (∀ {A B}, Disjoint A B → P A → ¬ Q B) →
      (∀ {A B}, ¬ P A → ¬ Q B → ∃ v, v ∉ A ∪ B) →
      ∀ {A B : Set V}, ((A ∪ B)ᶜ).ncard = n → Disjoint A B →
        ((∃ k, oppWins Q P k B A) ↔ ¬ ∃ k, gameWins P Q k A B) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P Q hexcl hcompl A B hcard hAB
    cases nonempty_fintype V; classical
    by_cases hPA : P A
    · have hnQB : ¬ Q B := hexcl hAB hPA
      exact ⟨fun ⟨k, hk⟩ _ ↦ hk.elim hnQB fun ⟨ha, _⟩ ↦ ha hPA, fun h ↦ absurd ⟨0, hPA⟩ h⟩
    · by_cases hQB : Q B
      · refine ⟨fun _ ⟨k, hk⟩ ↦ ?_, fun _ ↦ ⟨0, Or.inl hQB⟩⟩
        cases k with | zero => exact hPA hk | succ _ => exact hk.elim hPA fun ⟨hb, _⟩ ↦ hb hQB
      · obtain ⟨m₀, hm₀⟩ := hcompl hPA hQB
        have hM : (∃ k, gameWins P Q k A B) ↔
            ∃ m, m ∉ A ∪ B ∧ ∃ k, oppWins P Q k (insert m A) B := by
          refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨m, hm, k, hk⟩ ↦ ⟨k + 1, Or.inr ⟨hQB, m, hm, hk⟩⟩⟩
          cases k with
          | zero => exact absurd hk hPA
          | succ k => exact hk.elim (fun h ↦ absurd h hPA) fun ⟨_, m, hm, hk'⟩ ↦ ⟨m, hm, k, hk'⟩
        have hO : (∃ k, oppWins Q P k B A) ↔
            ∀ m, m ∉ A ∪ B → ∃ k, gameWins Q P k B (insert m A) := by
          refine ⟨fun ⟨k, hk⟩ m hm ↦ hk.elim (fun h ↦ absurd h hQB)
            fun ⟨_, _, hall⟩ ↦ ⟨k, hall m (by rwa [Set.union_comm])⟩, fun hall ↦ ?_⟩
          let U : Finset V := Finset.univ.filter (· ∉ A ∪ B)
          choose f hf using fun m : U ↦ hall m.1 (Finset.mem_filter.mp m.2).2
          refine ⟨Finset.univ.sup f, Or.inr ⟨hPA, ⟨m₀, by rwa [Set.union_comm]⟩, fun m hm ↦ ?_⟩⟩
          have hmU : m ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ m, by rwa [Set.union_comm]⟩
          exact gameWins_mono_steps (Finset.le_sup (f := f) (Finset.mem_univ ⟨m, hmU⟩))
            (hf ⟨m, hmU⟩)
        rw [hM, hO, not_exists]; refine forall_congr' fun m ↦ ?_
        rw [not_and]; refine imp_congr_right fun hm ↦ ?_
        have hlt : ((B ∪ insert m A)ᶜ).ncard < n := by
          subst hcard
          refine Set.ncard_lt_ncard ⟨fun v (hv : v ∉ B ∪ insert m A) (hmem : v ∈ A ∪ B) ↦ hv ?_,
            fun hsub ↦ hsub (show m ∈ (A ∪ B)ᶜ from hm) (Or.inr (Set.mem_insert m A))⟩
          exact hmem.elim (fun ha ↦ Or.inr (Set.mem_insert_of_mem m ha)) Or.inl
        exact iff_not_swap <| ih _ hlt (fun hBA hB hA ↦ hexcl hBA.symm hA hB)
          (fun hB hA ↦ let ⟨v, hv⟩ := hcompl hA hB; ⟨v, by rwa [Set.union_comm]⟩)
          rfl (Set.disjoint_insert_right.mpr ⟨fun hmB ↦ hm (Or.inr hmB), hAB.symm⟩)

/-- Finite determinacy from any disjoint board configuration `(X, Y)` with Dominator to move. -/
theorem stallerWinsDGameFrom_iff_not_dominatorWinsDGameFrom [Finite V] (G : SimpleGraph V)
    {X Y : Set V} (hXY : Disjoint X Y) :
    (∃ k, G.DominatorTurnStallerWinsIn k X Y) ↔ ¬ ∃ k, G.DominatorWinsIn k X Y := by
  simp only [dominatorTurnStallerWinsIn_eq_oppWins, dominatorWinsIn_eq_gameWins]
  exact determinacy_opp_iff _ (fun hAB hA ↦ hA.not_isStallerWinningSet_of_disjoint hAB)
    (fun hA hB ↦ exists_notMem_union_of_not_dom_not_staller hA hB) rfl hXY

/-- Finite determinacy from any disjoint board configuration `(X, Y)` with Staller to move. -/
theorem stallerWinsSGameFrom_iff_not_dominatorWinsSGameFrom [Finite V] (G : SimpleGraph V)
    {X Y : Set V} (hXY : Disjoint X Y) :
    (∃ k, G.StallerWinsIn k X Y) ↔ ¬ ∃ k, G.StallerTurnDomWinsIn k X Y := by
  simp only [stallerWinsIn_eq_gameWins, stallerTurnDomWinsIn_eq_oppWins]
  exact iff_not_swap <| determinacy_opp_iff _
    (fun hBA hB ↦ hB.not_isDominatingSet_of_disjoint hBA.symm) staller_compl rfl hXY.symm

@[simp] theorem stallerWinsDGame_iff_not_dominatorWinsDGame [Finite V] (G : SimpleGraph V) :
    G.StallerWinsDGame ↔ ¬ G.DominatorWinsDGame :=
  G.stallerWinsDGameFrom_iff_not_dominatorWinsDGameFrom disjoint_bot_left

@[simp] theorem stallerWinsSGame_iff_not_dominatorWinsSGame [Finite V] (G : SimpleGraph V) :
    G.StallerWinsSGame ↔ ¬ G.DominatorWinsSGame :=
  G.stallerWinsSGameFrom_iff_not_dominatorWinsSGameFrom disjoint_bot_left

theorem dominatorWinsDGame_iff_not_stallerWinsDGame [Finite V] (G : SimpleGraph V) :
    G.DominatorWinsDGame ↔ ¬ G.StallerWinsDGame := by
  rw [stallerWinsDGame_iff_not_dominatorWinsDGame, not_not]

theorem dominatorWinsSGame_iff_not_stallerWinsSGame [Finite V] (G : SimpleGraph V) :
    G.DominatorWinsSGame ↔ ¬ G.StallerWinsSGame := by
  rw [stallerWinsSGame_iff_not_dominatorWinsSGame, not_not]

/-- Dominator cannot win the S-game while Staller wins the D-game. -/
theorem not_dominatorWinsSGame_and_stallerWinsDGame [Finite V] (G : SimpleGraph V) :
    ¬ (G.DominatorWinsSGame ∧ G.StallerWinsDGame) :=
  fun ⟨hS, hD⟩ ↦ (G.stallerWinsDGame_iff_not_dominatorWinsDGame.mp hD) hS.dominatorWinsDGame

/-- Spanning-subgraph covariance for `DominatorWinsIn`. -/
theorem DominatorWinsIn.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {X Y : Set V}
    (h : G.DominatorWinsIn k X Y) : H.DominatorWinsIn k X Y :=
  (dominatorWinsIn_eq_gameWins H k X Y).mpr <|
    gameWins_covariant (fun hx ↦ hx.of_le hGH) (fun hy ↦ hy.anti_le hGH) k
      ((dominatorWinsIn_eq_gameWins G k X Y).mp h)

/-- Spanning-subgraph covariance for `StallerTurnDomWinsIn`. -/
theorem StallerTurnDomWinsIn.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {X Y : Set V}
    (h : G.StallerTurnDomWinsIn k X Y) : H.StallerTurnDomWinsIn k X Y :=
  h.imp (fun hx ↦ hx.of_le hGH) fun ⟨hY, hne, hall⟩ ↦
    ⟨fun hy ↦ hY (hy.anti_le hGH), hne, fun s hs ↦ (hall s hs).of_le hGH⟩

/-- Spanning-subgraph contravariance for `StallerWinsIn`. -/
theorem StallerWinsIn.anti_le {G H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {X Y : Set V}
    (h : H.StallerWinsIn k X Y) : G.StallerWinsIn k X Y :=
  (stallerWinsIn_eq_gameWins G k X Y).mpr <|
    gameWins_covariant (fun hy ↦ hy.anti_le hGH) (fun hx ↦ hx.of_le hGH) k
      ((stallerWinsIn_eq_gameWins H k X Y).mp h)

/-- Spanning-subgraph contravariance for `DominatorTurnStallerWinsIn`. -/
theorem DominatorTurnStallerWinsIn.anti_le {G H : SimpleGraph V} (hGH : G ≤ H)
    {k : ℕ} {X Y : Set V} (h : H.DominatorTurnStallerWinsIn k X Y) :
    G.DominatorTurnStallerWinsIn k X Y :=
  h.imp (fun hy ↦ hy.anti_le hGH) fun ⟨hX, hne, hall⟩ ↦
    ⟨fun hx ↦ hX (hx.of_le hGH), hne, fun d hd ↦ (hall d hd).anti_le hGH⟩

lemma Iso.dominatorWinsIn_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (X Y : Set V) : H.DominatorWinsIn k (e '' X) (e '' Y) ↔ G.DominatorWinsIn k X Y := by
  rw [dominatorWinsIn_eq_gameWins, dominatorWinsIn_eq_gameWins]
  exact gameWins_equiv_image e.toEquiv e.isDominatingSet_image_iff e.isStallerWinningSet_image_iff
    k X Y

lemma Iso.stallerTurnDomWinsIn_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (X Y : Set V) :
    H.StallerTurnDomWinsIn k (e '' X) (e '' Y) ↔ G.StallerTurnDomWinsIn k X Y := by
  rw [stallerTurnDomWinsIn_eq_oppWins, stallerTurnDomWinsIn_eq_oppWins]
  exact oppWins_equiv_image_aux e.toEquiv e.isDominatingSet_image_iff
    e.isStallerWinningSet_image_iff
    (gameWins_equiv_image e.toEquiv e.isDominatingSet_image_iff e.isStallerWinningSet_image_iff k)
    X Y

lemma Iso.stallerWinsIn_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (X Y : Set V) : H.StallerWinsIn k (e '' X) (e '' Y) ↔ G.StallerWinsIn k X Y := by
  rw [stallerWinsIn_eq_gameWins, stallerWinsIn_eq_gameWins]
  exact gameWins_equiv_image e.toEquiv e.isStallerWinningSet_image_iff e.isDominatingSet_image_iff
    k Y X

lemma Iso.dominatorTurnStallerWinsIn_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) (X Y : Set V) :
    H.DominatorTurnStallerWinsIn k (e '' X) (e '' Y) ↔ G.DominatorTurnStallerWinsIn k X Y := by
  rw [dominatorTurnStallerWinsIn_eq_oppWins, dominatorTurnStallerWinsIn_eq_oppWins]
  exact oppWins_equiv_image_aux e.toEquiv e.isStallerWinningSet_image_iff
    e.isDominatingSet_image_iff
    (gameWins_equiv_image e.toEquiv e.isStallerWinningSet_image_iff e.isDominatingSet_image_iff k)
    Y X

lemma Iso.dominatorWinsDGame_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.DominatorWinsDGame ↔ H.DominatorWinsDGame :=
  exists_congr fun k ↦ by simpa using (e.dominatorWinsIn_image_iff k ∅ ∅).symm

lemma Iso.dominatorWinsSGame_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.DominatorWinsSGame ↔ H.DominatorWinsSGame :=
  exists_congr fun k ↦ by simpa using (e.stallerTurnDomWinsIn_image_iff k ∅ ∅).symm

lemma Iso.stallerWinsDGame_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.StallerWinsDGame ↔ H.StallerWinsDGame :=
  exists_congr fun k ↦ by simpa using (e.dominatorTurnStallerWinsIn_image_iff k ∅ ∅).symm

lemma Iso.stallerWinsSGame_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.StallerWinsSGame ↔ H.StallerWinsSGame :=
  exists_congr fun k ↦ by simpa using (e.stallerWinsIn_image_iff k ∅ ∅).symm

end GameTree

/-! ### 3. MBD / SMBD Numbers in `ℕ∞` and Outcome Classification -/

section Invariants
variable {V W : Type*}

private noncomputable def minStepENat (P : ℕ → Prop) : ℕ∞ := ⨅ (k : ℕ) (_ : P k), (k : ℕ∞)

private lemma minStepENat_eq_top_iff {P : ℕ → Prop} : minStepENat P = ⊤ ↔ ¬ ∃ k, P k := by
  simp [minStepENat, iInf_eq_top]

private lemma minStepENat_ne_top_iff {P : ℕ → Prop} : minStepENat P ≠ ⊤ ↔ ∃ k, P k := by
  rw [ne_eq, minStepENat_eq_top_iff, not_not]

private lemma minStepENat_le_natCast_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃j k⦄, j ≤ k → P j → P k) (k : ℕ) : minStepENat P ≤ (k : ℕ∞) ↔ P k := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  classical
  have hex : ∃ m, P m := minStepENat_ne_top_iff.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle)
  have hm : (Nat.find hex : ℕ∞) ≤ minStepENat P :=
    le_iInf₂ fun j hj ↦ Nat.cast_le.mpr (Nat.find_min' hex hj)
  exact hmono (Nat.cast_le.mp (hm.trans hle)) (Nat.find_spec hex)

private lemma minStepENat_eq_natCast_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃j k⦄, j ≤ k → P j → P k) (k : ℕ) :
    minStepENat P = (k : ℕ∞) ↔ P k ∧ ∀ j < k, ¬ P j := by
  refine ⟨fun heq ↦ ⟨(minStepENat_le_natCast_iff hmono k).mp heq.le, fun j hj hPj ↦ ?_⟩,
    fun ⟨hk, hmin⟩ ↦ le_antisymm (iInf₂_le k hk) (le_iInf₂ fun j hj ↦
      Nat.cast_le.mpr (not_lt.mp fun hjlt ↦ hmin j hjlt hj))⟩
  have hle : minStepENat P ≤ (j : ℕ∞) := iInf₂_le j hPj
  rw [heq] at hle; exact hj.not_ge (Nat.cast_le.mp hle)

private lemma minStepENat_congr {P Q : ℕ → Prop} (h : ∀ k, P k ↔ Q k) :
    minStepENat P = minStepENat Q := iInf_congr fun k ↦ by rw [propext (h k)]

private lemma dominatorWinsIn_not_isStallerWinningSet {G : SimpleGraph V} {k : ℕ} {X Y : Set V}
    (hXY : Disjoint X Y) (h : G.DominatorWinsIn k X Y) : ¬ G.IsStallerWinningSet Y := by
  cases k with
  | zero => exact h.not_isStallerWinningSet_of_disjoint hXY
  | succ _ => exact h.elim (fun hX ↦ hX.not_isStallerWinningSet_of_disjoint hXY) And.left

private lemma stallerTurnDomWinsIn_not_isStallerWinningSet {G : SimpleGraph V} {k : ℕ}
    {X Y : Set V} (hXY : Disjoint X Y) (h : G.StallerTurnDomWinsIn k X Y) :
    ¬ G.IsStallerWinningSet Y :=
  h.elim (fun hX ↦ hX.not_isStallerWinningSet_of_disjoint hXY) And.left

private lemma winsIn_coe_iff_maker_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∀ k : ℕ,
      (∀ {D S : Finset V}, Disjoint D S →
        (G.DominatorWinsIn k (D : Set V) (S : Set V) ↔
          Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily k D S)) ∧
      (∀ {D S : Finset V}, Disjoint D S →
        (G.StallerTurnDomWinsIn k (D : Set V) (S : Set V) ↔
          Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily k D S))
  | 0 =>
    ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  | k + 1 => by
    obtain ⟨ihD, ihS⟩ := winsIn_coe_iff_maker_aux G k
    have hD : ∀ {D S : Finset V}, Disjoint D S →
        (G.DominatorWinsIn (k + 1) (D : Set V) (S : Set V) ↔
          Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily (k + 1) D S) := by
      intro D S hDS
      rw [dominatorWinsIn_succ, Combinatorics.makerWins_succ_iff]
      refine ⟨?_, ?_⟩
      · rintro (hdom | ⟨_, d, hd, hnext⟩)
        · exact Or.inl hdom
        · have hd_fin : d ∈ Finset.univ \ (D ∪ S) := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
            exact fun hm ↦ hd (hm.imp Finset.mem_coe.mpr Finset.mem_coe.mpr)
          have hDS' : Disjoint (insert d D) S :=
            Finset.disjoint_insert_left.mpr ⟨fun hm ↦ hd (Or.inr hm), hDS⟩
          rw [← Finset.coe_insert] at hnext
          exact Or.inr ⟨d, hd_fin, (ihS hDS').mp hnext⟩
      · rintro (hdom | ⟨d, hd_fin, hnext⟩)
        · exact Or.inl hdom
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
            at hd_fin
          have hDS' : Disjoint (insert d D) S :=
            Finset.disjoint_insert_left.mpr ⟨hd_fin.2, hDS⟩
          have hnext' : G.StallerTurnDomWinsIn k (insert d (D : Set V)) (S : Set V) := by
            simpa only [Finset.coe_insert] using (ihS hDS').mpr hnext
          have hnoS : ¬ G.IsStallerWinningSet (S : Set V) :=
            stallerTurnDomWinsIn_not_isStallerWinningSet
              (Finset.disjoint_coe.mpr hDS' |> fun h ↦ by simpa using h) hnext'
          exact Or.inr ⟨hnoS, d, fun hm ↦ hm.elim hd_fin.1 hd_fin.2, hnext'⟩
    have hS : ∀ {D S : Finset V}, Disjoint D S →
        (G.StallerTurnDomWinsIn (k + 1) (D : Set V) (S : Set V) ↔
          Combinatorics.MakerWinsAfterBreaker
            Finset.univ G.dominatingFinsetFamily (k + 1) D S) := by
      intro D S hDS
      rw [stallerTurnDomWinsIn_iff, Combinatorics.makerWinsAfterBreaker_iff]
      refine ⟨?_, ?_⟩
      · rintro (hdom | ⟨_, ⟨s₀, hs₀⟩, hall⟩)
        · exact Or.inl hdom
        · refine Or.inr ⟨⟨s₀, by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
            exact fun hm ↦ hs₀ (hm.imp Finset.mem_coe.mpr Finset.mem_coe.mpr)⟩, fun s hs_fin ↦ ?_⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
            at hs_fin
          have hDS' : Disjoint D (insert s S) :=
            Finset.disjoint_insert_right.mpr ⟨hs_fin.1, hDS⟩
          have hs_un : s ∉ (D : Set V) ∪ (S : Set V) := fun hm ↦ hm.elim hs_fin.1 hs_fin.2
          exact (hD hDS').mp (by simpa only [Finset.coe_insert] using hall s hs_un)
      · rintro (hdom | ⟨⟨s₀, hs₀_fin⟩, hall⟩)
        · exact Or.inl hdom
        · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
            at hs₀_fin
          have hDS₀ : Disjoint D (insert s₀ S) :=
            Finset.disjoint_insert_right.mpr ⟨hs₀_fin.1, hDS⟩
          have h₀ : G.DominatorWinsIn (k + 1) (D : Set V) (insert s₀ (S : Set V)) := by
            simpa only [Finset.coe_insert] using
              (hD hDS₀).mpr (hall s₀ (by simp [hs₀_fin.1, hs₀_fin.2]))
          have hnoS_ins : ¬ G.IsStallerWinningSet (insert s₀ (S : Set V)) :=
            dominatorWinsIn_not_isStallerWinningSet
              (by simpa using Finset.disjoint_coe.mpr hDS₀) h₀
          have hnoS : ¬ G.IsStallerWinningSet (S : Set V) :=
            fun hY ↦ hnoS_ins (hY.mono (Set.subset_insert s₀ _))
          refine Or.inr ⟨hnoS, ⟨s₀, fun hm ↦ hm.elim hs₀_fin.1 hs₀_fin.2⟩, fun s hs_un ↦ ?_⟩
          have hs_fin : s ∈ Finset.univ \ (D ∪ S) := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]
            exact fun hm ↦ hs_un (hm.imp Finset.mem_coe.mpr Finset.mem_coe.mpr)
          have hDS' : Disjoint D (insert s S) :=
            Finset.disjoint_insert_right.mpr ⟨fun hm ↦ hs_un (Or.inl hm), hDS⟩
          simpa only [Finset.coe_insert] using (hD hDS').mpr (hall s hs_fin)
    exact ⟨hD, hS⟩

/-- Equivalence between `SimpleGraph.DominatorWinsIn` and `Combinatorics.MakerWins` on the
dominating-set hypergraph of a finite graph. -/
theorem dominatorWinsIn_coe_iff_makerWins [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ)
    {D S : Finset V} (hDS : Disjoint D S) :
    G.DominatorWinsIn k (D : Set V) (S : Set V) ↔
      Combinatorics.MakerWins Finset.univ G.dominatingFinsetFamily k D S :=
  (winsIn_coe_iff_maker_aux G k).1 hDS

/-- Equivalence between `SimpleGraph.StallerTurnDomWinsIn` and
`Combinatorics.MakerWinsAfterBreaker` on the dominating-set hypergraph of a finite graph. -/
theorem stallerTurnDomWinsIn_coe_iff_makerWinsAfterBreaker [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) {D S : Finset V} (hDS : Disjoint D S) :
    G.StallerTurnDomWinsIn k (D : Set V) (S : Set V) ↔
      Combinatorics.MakerWinsAfterBreaker Finset.univ G.dominatingFinsetFamily k D S :=
  (winsIn_coe_iff_maker_aux G k).2 hDS

/-- The **D-game Staller–Maker–Breaker domination number**
$\gamma_{\mathrm{SMB}}(G) \in \mathbb{N}_\infty$. -/
noncomputable def smbdNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.DominatorTurnStallerWinsIn k ∅ ∅), (k : ℕ∞)

/-- The **S-game Staller–Maker–Breaker domination number**
$\gamma_{\mathrm{SMB}}'(G) \in \mathbb{N}_\infty$. -/
noncomputable def smbdSecondNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.StallerWinsIn k ∅ ∅), (k : ℕ∞)

lemma smbdNumber_def (G : SimpleGraph V) :
    G.smbdNumber = ⨅ (k : ℕ) (_ : G.DominatorTurnStallerWinsIn k ∅ ∅), (k : ℕ∞) := rfl

lemma smbdSecondNumber_def (G : SimpleGraph V) :
    G.smbdSecondNumber = ⨅ (k : ℕ) (_ : G.StallerWinsIn k ∅ ∅), (k : ℕ∞) := rfl

@[simp, grind =] lemma mbdNumber_le_natCast_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.mbdNumber ≤ (k : ℕ∞) ↔ G.DominatorWinsIn k ∅ ∅ := by
  classical
  rw [G.mbdNumber_le_iff]
  simpa using (G.dominatorWinsIn_coe_iff_makerWins k (D := ∅) (S := ∅) disjoint_bot_left).symm

/-- Game-tree `iInf` characterization of `SimpleGraph.mbdNumber`. -/
theorem mbdNumber_eq_iInf [Fintype V] (G : SimpleGraph V) :
    G.mbdNumber = ⨅ (k : ℕ) (_ : G.DominatorWinsIn k ∅ ∅), (k : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun k hk ↦ (G.mbdNumber_le_natCast_iff k).mpr hk) ?_
  by_cases htop : G.mbdNumber = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    exact iInf₂_le k ((G.mbdNumber_le_natCast_iff k).mp hk.symm.le)

@[simp, grind =] lemma mbdNumber_eq_top_iff_not_dominatorWinsDGame [Fintype V]
    (G : SimpleGraph V) : G.mbdNumber = ⊤ ↔ ¬ G.DominatorWinsDGame := by
  rw [G.mbdNumber_eq_iInf]; exact minStepENat_eq_top_iff

lemma mbdNumber_ne_top_iff [Fintype V] (G : SimpleGraph V) :
    G.mbdNumber ≠ ⊤ ↔ G.DominatorWinsDGame := by
  rw [G.mbdNumber_eq_iInf]; exact minStepENat_ne_top_iff

lemma mbdNumber_eq_natCast_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.mbdNumber = (k : ℕ∞) ↔ G.DominatorWinsIn k ∅ ∅ ∧ ∀ j < k, ¬ G.DominatorWinsIn j ∅ ∅ := by
  rw [G.mbdNumber_eq_iInf]; exact minStepENat_eq_natCast_iff (fun _ _ hjk h ↦ h.mono_steps hjk) k

@[simp, grind =] lemma mbdSecondNumber_le_natCast_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.mbdSecondNumber ≤ (k : ℕ∞) ↔ G.StallerTurnDomWinsIn k ∅ ∅ := by
  classical
  rw [G.mbdSecondNumber_le_iff]
  simpa using
    (G.stallerTurnDomWinsIn_coe_iff_makerWinsAfterBreaker k (D := ∅) (S := ∅)
      disjoint_bot_left).symm

/-- Game-tree `iInf` characterization of `SimpleGraph.mbdSecondNumber`. -/
theorem mbdSecondNumber_eq_iInf [Fintype V] (G : SimpleGraph V) :
    G.mbdSecondNumber = ⨅ (k : ℕ) (_ : G.StallerTurnDomWinsIn k ∅ ∅), (k : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun k hk ↦ (G.mbdSecondNumber_le_natCast_iff k).mpr hk) ?_
  by_cases htop : G.mbdSecondNumber = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    exact iInf₂_le k ((G.mbdSecondNumber_le_natCast_iff k).mp hk.symm.le)

@[simp, grind =] lemma mbdSecondNumber_eq_top_iff_not_dominatorWinsSGame [Fintype V]
    (G : SimpleGraph V) : G.mbdSecondNumber = ⊤ ↔ ¬ G.DominatorWinsSGame := by
  rw [G.mbdSecondNumber_eq_iInf]; exact minStepENat_eq_top_iff

lemma mbdSecondNumber_ne_top_iff [Fintype V] (G : SimpleGraph V) :
    G.mbdSecondNumber ≠ ⊤ ↔ G.DominatorWinsSGame := by
  rw [G.mbdSecondNumber_eq_iInf]; exact minStepENat_ne_top_iff

lemma mbdSecondNumber_eq_natCast_iff [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.mbdSecondNumber = (k : ℕ∞) ↔
      G.StallerTurnDomWinsIn k ∅ ∅ ∧ ∀ j < k, ¬ G.StallerTurnDomWinsIn j ∅ ∅ := by
  rw [G.mbdSecondNumber_eq_iInf]
  exact minStepENat_eq_natCast_iff (fun _ _ hjk h ↦ h.mono_steps hjk) k

@[simp, grind =] lemma smbdNumber_eq_top_iff (G : SimpleGraph V) :
    G.smbdNumber = ⊤ ↔ ¬ G.StallerWinsDGame := minStepENat_eq_top_iff

lemma smbdNumber_ne_top_iff (G : SimpleGraph V) :
    G.smbdNumber ≠ ⊤ ↔ G.StallerWinsDGame := minStepENat_ne_top_iff

@[simp, grind =] lemma smbdNumber_le_natCast_iff (G : SimpleGraph V) (k : ℕ) :
    G.smbdNumber ≤ (k : ℕ∞) ↔ G.DominatorTurnStallerWinsIn k ∅ ∅ :=
  minStepENat_le_natCast_iff (fun _ _ hjk h ↦ h.mono_steps hjk) k

lemma smbdNumber_eq_natCast_iff (G : SimpleGraph V) (k : ℕ) :
    G.smbdNumber = (k : ℕ∞) ↔
      G.DominatorTurnStallerWinsIn k ∅ ∅ ∧ ∀ j < k, ¬ G.DominatorTurnStallerWinsIn j ∅ ∅ :=
  minStepENat_eq_natCast_iff (fun _ _ hjk h ↦ h.mono_steps hjk) k

@[simp, grind =] lemma smbdSecondNumber_eq_top_iff (G : SimpleGraph V) :
    G.smbdSecondNumber = ⊤ ↔ ¬ G.StallerWinsSGame := minStepENat_eq_top_iff

lemma smbdSecondNumber_ne_top_iff (G : SimpleGraph V) :
    G.smbdSecondNumber ≠ ⊤ ↔ G.StallerWinsSGame := minStepENat_ne_top_iff

@[simp, grind =] lemma smbdSecondNumber_le_natCast_iff (G : SimpleGraph V) (k : ℕ) :
    G.smbdSecondNumber ≤ (k : ℕ∞) ↔ G.StallerWinsIn k ∅ ∅ :=
  minStepENat_le_natCast_iff (fun _ _ hjk h ↦ h.mono_steps hjk) k

lemma smbdSecondNumber_eq_natCast_iff (G : SimpleGraph V) (k : ℕ) :
    G.smbdSecondNumber = (k : ℕ∞) ↔ G.StallerWinsIn k ∅ ∅ ∧ ∀ j < k, ¬ G.StallerWinsIn j ∅ ∅ :=
  minStepENat_eq_natCast_iff (fun _ _ hjk h ↦ h.mono_steps hjk) k

/-- Starting first is never a disadvantage for Staller:
$\gamma_{\mathrm{SMB}}'(G) \le \gamma_{\mathrm{SMB}}(G)$. -/
theorem smbdSecondNumber_le_smbdNumber (G : SimpleGraph V) :
    G.smbdSecondNumber ≤ G.smbdNumber :=
  le_iInf₂ fun k hk ↦ iInf₂_le k hk.to_stallerWinsIn

/-- The **outcome** $o(G) \in \{\mathcal{D}, \mathcal{S}, \mathcal{N}\}$ of the Maker–Breaker
domination game on a graph `G`. -/
noncomputable def mbdOutcome (G : SimpleGraph V) : GameOutcome := by
  classical
  exact if G.DominatorWinsDGame ∧ G.DominatorWinsSGame then .D
    else if G.StallerWinsDGame ∧ G.StallerWinsSGame then .S else .N

lemma mbdOutcome_def (G : SimpleGraph V) :
    G.mbdOutcome = (by
      classical
      exact if G.DominatorWinsDGame ∧ G.DominatorWinsSGame then .D
        else if G.StallerWinsDGame ∧ G.StallerWinsSGame then .S else .N) := rfl

/-- Characterization of outcome $\mathcal{D}$: Dominator wins both the D-game and the S-game. -/
theorem mbdOutcome_eq_D_iff (G : SimpleGraph V) :
    G.mbdOutcome = .D ↔ G.DominatorWinsDGame ∧ G.DominatorWinsSGame := by
  classical
  rw [mbdOutcome_def]; split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by decide) h1
  · exact iff_of_false (by decide) h1

/-- Single-game characterization of outcome $\mathcal{D}$ via the S-game. -/
theorem mbdOutcome_eq_D_iff_sGame (G : SimpleGraph V) :
    G.mbdOutcome = .D ↔ G.DominatorWinsSGame :=
  (G.mbdOutcome_eq_D_iff).trans ⟨And.right, fun h ↦ ⟨h.dominatorWinsDGame, h⟩⟩

/-- Move-number characterization of outcome $\mathcal{D}$ on a finite graph. -/
theorem mbdOutcome_eq_D_iff_mbdSecondNumber_ne_top [Fintype V] (G : SimpleGraph V) :
    G.mbdOutcome = .D ↔ G.mbdSecondNumber ≠ ⊤ :=
  (G.mbdOutcome_eq_D_iff_sGame).trans G.mbdSecondNumber_ne_top_iff.symm

/-- Characterization of outcome $\mathcal{S}$ on a finite graph: Staller wins both games. -/
theorem mbdOutcome_eq_S_iff [Finite V] (G : SimpleGraph V) :
    G.mbdOutcome = .S ↔ G.StallerWinsDGame ∧ G.StallerWinsSGame := by
  classical
  rw [mbdOutcome_def]; split_ifs with h1 h2
  · exact iff_of_false (by decide) fun ⟨hSD, _⟩ ↦
      (G.stallerWinsDGame_iff_not_dominatorWinsDGame.mp hSD) h1.1
  · exact iff_of_true rfl h2
  · exact iff_of_false (by decide) h2

/-- Single-game characterization of outcome $\mathcal{S}$ via the D-game. -/
theorem mbdOutcome_eq_S_iff_dGame [Finite V] (G : SimpleGraph V) :
    G.mbdOutcome = .S ↔ G.StallerWinsDGame :=
  (G.mbdOutcome_eq_S_iff).trans ⟨And.left, fun h ↦ ⟨h, h.stallerWinsSGame⟩⟩

/-- Move-number characterization of outcome $\mathcal{S}$ on a finite graph. -/
theorem mbdOutcome_eq_S_iff_mbdNumber_eq_top [Fintype V] (G : SimpleGraph V) :
    G.mbdOutcome = .S ↔ G.mbdNumber = ⊤ := by
  rw [mbdOutcome_eq_S_iff_dGame, stallerWinsDGame_iff_not_dominatorWinsDGame,
    mbdNumber_eq_top_iff_not_dominatorWinsDGame]

/-- Characterization of outcome $\mathcal{N}$ on a finite graph: the first player wins both
games. -/
theorem mbdOutcome_eq_N_iff [Finite V] (G : SimpleGraph V) :
    G.mbdOutcome = .N ↔ G.DominatorWinsDGame ∧ G.StallerWinsSGame := by
  classical
  rw [mbdOutcome_def]; split_ifs with h1 h2
  · exact iff_of_false (by decide) fun ⟨_, hSS⟩ ↦
      (G.stallerWinsSGame_iff_not_dominatorWinsSGame.mp hSS) h1.2
  · exact iff_of_false (by decide) fun ⟨hDD, _⟩ ↦
      (G.stallerWinsDGame_iff_not_dominatorWinsDGame.mp h2.1) hDD
  · refine iff_of_true rfl ⟨?_, ?_⟩
    · by_contra hDD
      have hSD := G.stallerWinsDGame_iff_not_dominatorWinsDGame.mpr hDD
      exact h2 ⟨hSD, hSD.stallerWinsSGame⟩
    · by_contra hSS
      have hDS := G.dominatorWinsSGame_iff_not_stallerWinsSGame.mpr hSS
      exact h1 ⟨hDS.dominatorWinsDGame, hDS⟩

/-- Move-number characterization of outcome $\mathcal{N}$ on a finite graph. -/
theorem mbdOutcome_eq_N_iff_mbdNumber [Fintype V] (G : SimpleGraph V) :
    G.mbdOutcome = .N ↔ G.mbdNumber ≠ ⊤ ∧ G.mbdSecondNumber = ⊤ := by
  rw [mbdOutcome_eq_N_iff, mbdNumber_ne_top_iff, mbdSecondNumber_eq_top_iff_not_dominatorWinsSGame,
    stallerWinsSGame_iff_not_dominatorWinsSGame]

lemma Iso.smbdNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.smbdNumber = H.smbdNumber :=
  minStepENat_congr fun k ↦ by simpa using (e.dominatorTurnStallerWinsIn_image_iff k ∅ ∅).symm

lemma Iso.smbdSecondNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.smbdSecondNumber = H.smbdSecondNumber :=
  minStepENat_congr fun k ↦ by simpa using (e.stallerWinsIn_image_iff k ∅ ∅).symm

lemma Iso.mbdOutcome_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.mbdOutcome = H.mbdOutcome := by
  classical
  simp only [mbdOutcome_def, e.dominatorWinsDGame_iff, e.dominatorWinsSGame_iff,
    e.stallerWinsDGame_iff, e.stallerWinsSGame_iff]

end Invariants

/-! ### 4. Fundamental Bounds and Edge-Deletion Monotonicity -/

section BoundsAndMonotonicity
variable {V : Type*}

/-- Minimum closed-neighborhood cardinality lower bound on $\gamma_{\mathrm{SMB}}'(G)$. -/
theorem natCast_le_smbdSecondNumber_of_forall_le_ncard_closedNeighborSet [Finite V]
    {G : SimpleGraph V} {m : ℕ} (hm : ∀ v : V, m ≤ (G.closedNeighborSet v).ncard) :
    (m : ℕ∞) ≤ G.smbdSecondNumber := by
  refine le_iInf₂ fun k hk ↦ ?_
  obtain ⟨S, hS, hle⟩ := exists_ncard_le_of_gameWins ((stallerWinsIn_eq_gameWins G k ∅ ∅).mp hk)
  obtain ⟨v, hv⟩ := hS.exists_ncard_closedNeighborSet_le
  exact Nat.cast_le.mpr ((hm v).trans (hv.trans (by simpa using hle)))

/-- Minimum closed-neighborhood cardinality lower bound on $\gamma_{\mathrm{SMB}}(G)$. -/
theorem natCast_le_smbdNumber_of_forall_le_ncard_closedNeighborSet [Finite V]
    {G : SimpleGraph V} {m : ℕ} (hm : ∀ v : V, m ≤ (G.closedNeighborSet v).ncard) :
    (m : ℕ∞) ≤ G.smbdNumber :=
  (natCast_le_smbdSecondNumber_of_forall_le_ncard_closedNeighborSet hm).trans
    G.smbdSecondNumber_le_smbdNumber

/-- On a nonempty finite graph, $\gamma_{\mathrm{MB}}(G) \ge 1$. -/
theorem one_le_mbdNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.mbdNumber := by
  rw [G.mbdNumber_eq_iInf]
  exact le_iInf₂ fun k hk ↦ by
    cases k with
    | zero => exact absurd ((G.isDominatingSet_empty_iff).mp hk) (not_isEmpty_of_nonempty V)
    | succ _ => exact Order.one_le_iff_ne_zero.mpr (by simp)

/-- On a nonempty finite graph, $\gamma_{\mathrm{MB}}'(G) \ge 1$. -/
theorem one_le_mbdSecondNumber [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.mbdSecondNumber :=
  (one_le_mbdNumber G).trans G.mbdNumber_le_mbdSecondNumber

/-- On any graph, $\gamma_{\mathrm{SMB}}'(G) \ge 1$. -/
theorem one_le_smbdSecondNumber (G : SimpleGraph V) : 1 ≤ G.smbdSecondNumber :=
  le_iInf₂ fun k hk ↦ by
    cases k with
    | zero => exact absurd hk G.not_isStallerWinningSet_empty
    | succ _ => exact Order.one_le_iff_ne_zero.mpr (by simp)

/-- On any graph, $\gamma_{\mathrm{SMB}}(G) \ge 1$. -/
theorem one_le_smbdNumber (G : SimpleGraph V) : 1 ≤ G.smbdNumber :=
  (one_le_smbdSecondNumber G).trans G.smbdSecondNumber_le_smbdNumber

/-- **Sharp D-game Move Upper Bound**: $\gamma_{\mathrm{MB}}(G) \le \lceil |V| / 2 \rceil$ when
$\gamma_{\mathrm{MB}}(G) \ne \top$. -/
theorem mbdNumber_le_card_add_one_div_two [Fintype V] {G : SimpleGraph V}
    (h : G.mbdNumber ≠ ⊤) : G.mbdNumber ≤ ↑((Fintype.card V + 1) / 2) := by
  rw [mbdNumber_le_natCast_iff, dominatorWinsIn_eq_gameWins]
  have hcard : (((∅ : Set V) ∪ ∅)ᶜ).ncard = Fintype.card V := by simp [Set.ncard_univ]
  obtain ⟨k, hk⟩ := G.mbdNumber_ne_top_iff.mp h
  exact (gameWins_upper_bounds G.IsDominatingSet G.IsStallerWinningSet (Fintype.card V) hcard).1
    ⟨k, (dominatorWinsIn_eq_gameWins G k ∅ ∅).mp hk⟩

/-- **Sharp S-game Move Upper Bound**: $\gamma_{\mathrm{MB}}'(G) \le \lfloor |V| / 2 \rfloor$ when
$\gamma_{\mathrm{MB}}'(G) \ne \top$. -/
theorem mbdSecondNumber_le_card_div_two [Fintype V] {G : SimpleGraph V}
    (h : G.mbdSecondNumber ≠ ⊤) : G.mbdSecondNumber ≤ ↑(Fintype.card V / 2) := by
  rw [mbdSecondNumber_le_natCast_iff, stallerTurnDomWinsIn_eq_oppWins]
  have hcard : (((∅ : Set V) ∪ ∅)ᶜ).ncard = Fintype.card V := by simp [Set.ncard_univ]
  obtain ⟨k, hk⟩ := G.mbdSecondNumber_ne_top_iff.mp h
  exact (gameWins_upper_bounds G.IsDominatingSet G.IsStallerWinningSet (Fintype.card V) hcard).2
    ⟨k, (stallerTurnDomWinsIn_eq_oppWins G k ∅ ∅).mp hk⟩

/-- Spanning-subgraph antitonicity of $\gamma_{\mathrm{MB}}$. -/
theorem mbdNumber_anti_le [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.mbdNumber ≤ G.mbdNumber := by
  rw [H.mbdNumber_eq_iInf, G.mbdNumber_eq_iInf]
  exact le_iInf₂ fun k hk ↦ iInf₂_le k (hk.of_le hGH)

/-- Spanning-subgraph antitonicity of $\gamma_{\mathrm{MB}}'$. -/
theorem mbdSecondNumber_anti_le [Fintype V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    H.mbdSecondNumber ≤ G.mbdSecondNumber := by
  rw [H.mbdSecondNumber_eq_iInf, G.mbdSecondNumber_eq_iInf]
  exact le_iInf₂ fun k hk ↦ iInf₂_le k (hk.of_le hGH)

/-- Spanning-subgraph monotonicity of $\gamma_{\mathrm{SMB}}$. -/
theorem smbdNumber_mono_le {G H : SimpleGraph V} (hGH : G ≤ H) : G.smbdNumber ≤ H.smbdNumber :=
  le_iInf₂ fun k hk ↦ iInf₂_le k (hk.anti_le hGH)

/-- Spanning-subgraph monotonicity of $\gamma_{\mathrm{SMB}}'$. -/
theorem smbdSecondNumber_mono_le {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.smbdSecondNumber ≤ H.smbdSecondNumber :=
  le_iInf₂ fun k hk ↦ iInf₂_le k (hk.anti_le hGH)

/-- Spanning-subgraph preservation of Dominator outcome $\mathcal{D}$. -/
theorem mbdOutcome_eq_D_of_le {G H : SimpleGraph V} (hGH : G ≤ H)
    (hG : G.mbdOutcome = .D) : H.mbdOutcome = .D := by
  rw [mbdOutcome_eq_D_iff_sGame] at hG ⊢; exact let ⟨k, hk⟩ := hG; ⟨k, hk.of_le hGH⟩

/-- Spanning-subgraph downward preservation of Staller outcome $\mathcal{S}$. -/
theorem mbdOutcome_eq_S_of_ge [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H)
    (hH : H.mbdOutcome = .S) : G.mbdOutcome = .S := by
  rw [mbdOutcome_eq_S_iff_dGame] at hH ⊢; exact let ⟨k, hk⟩ := hH; ⟨k, hk.anti_le hGH⟩

/-- Edge-deletion upward transfer of outcome $\mathcal{D}$. -/
theorem mbdOutcome_eq_D_of_deleteEdges (G : SimpleGraph V) (s : Set (Sym2 V))
    (h : (G.deleteEdges s).mbdOutcome = .D) : G.mbdOutcome = .D :=
  mbdOutcome_eq_D_of_le (G.deleteEdges_le s) h

/-- Deleting edges cannot decrease $\gamma_{\mathrm{MB}}(G)$. -/
theorem mbdNumber_le_deleteEdges [Fintype V] (G : SimpleGraph V) (s : Set (Sym2 V)) :
    G.mbdNumber ≤ (G.deleteEdges s).mbdNumber := mbdNumber_anti_le (G.deleteEdges_le s)

/-- Deleting edges cannot decrease $\gamma_{\mathrm{MB}}'(G)$. -/
theorem mbdSecondNumber_le_deleteEdges [Fintype V] (G : SimpleGraph V) (s : Set (Sym2 V)) :
    G.mbdSecondNumber ≤ (G.deleteEdges s).mbdSecondNumber :=
  mbdSecondNumber_anti_le (G.deleteEdges_le s)

/-- Edge-deletion downward transfer of outcome $\mathcal{S}$. -/
theorem mbdOutcome_deleteEdges_eq_S [Finite V] (G : SimpleGraph V) (s : Set (Sym2 V))
    (h : G.mbdOutcome = .S) : (G.deleteEdges s).mbdOutcome = .S :=
  mbdOutcome_eq_S_of_ge (G.deleteEdges_le s) h

/-- Deleting edges cannot increase $\gamma_{\mathrm{SMB}}(G)$. -/
theorem smbdNumber_deleteEdges_le (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (G.deleteEdges s).smbdNumber ≤ G.smbdNumber := smbdNumber_mono_le (G.deleteEdges_le s)

/-- Deleting edges cannot increase $\gamma_{\mathrm{SMB}}'(G)$. -/
theorem smbdSecondNumber_deleteEdges_le (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (G.deleteEdges s).smbdSecondNumber ≤ G.smbdSecondNumber :=
  smbdSecondNumber_mono_le (G.deleteEdges_le s)

end BoundsAndMonotonicity

end SimpleGraph
