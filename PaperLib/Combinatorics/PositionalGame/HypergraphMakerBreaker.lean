module

public import PaperLib.Combinatorics.Hypergraph.Component
public import PaperLib.Combinatorics.Hypergraph.Transversal

/-!
# Maker–Breaker Positional Games on Hypergraphs

Unbiased Maker–Breaker positional games on set-based undirected hypergraphs (`Hypergraph V`),
defined without finiteness or decidable equality on `V` in declaration signatures, under standard
Lean axioms. From `(M, B)` with unclaimed board `V(H) \ (M ∪ B)`, Maker and Breaker alternately
claim unclaimed vertices; Maker wins by completing some `e ∈ E(H)` (`e ⊆ M`) in finitely many
moves (inductive / least fixed point), and Breaker wins by maintaining a safe-reply invariant
preventing Maker from ever completing a hyperedge (coinductive / greatest fixed point).

## Main declarations

- `Hypergraph.MakerWinsFrom`, `Hypergraph.BreakerWinsFrom`, `Hypergraph.BreakerWinsFrom.coind`,
  `Hypergraph.BreakerWinsFrom.done`, `Hypergraph.BreakerWinsFrom.step`, `Hypergraph.MakerWins`,
  `Hypergraph.BreakerWins`, `Hypergraph.makerWinsFrom_iff`, `Hypergraph.breakerWinsFrom_iff`,
  `Hypergraph.breakerWinsFrom_iff_isVertexCover_of_subset_union`: inductive/coinductive strategy
  predicates, two-ply unfoldings, full-board vertex-cover duality, edgeless cases, and
  singleton-loop wins.
- `Hypergraph.MakerWinsFrom.not_breakerWinsFrom`,
  `Hypergraph.BreakerWinsFrom.of_not_makerWinsFrom`,
  `Hypergraph.not_makerWinsFrom_iff_breakerWinsFrom`,
  `Hypergraph.not_makerWins_iff_breakerWins`,
  `Hypergraph.breakerWinsFrom_iff_not_makerWinsFrom`, `Hypergraph.MakerWinsFrom.mono_state`,
  `Hypergraph.BreakerWinsFrom.mono_state`,
  `Hypergraph.MakerWins.makerWinsFrom_of_forall_exists_subset_union`,
  `Hypergraph.MakerWins.mono_isSubhypergraph`, `Hypergraph.BreakerWins.anti_isSubhypergraph`,
  `Hypergraph.BreakerWins.of_forall_exists_subset`, `Hypergraph.MakerWins.of_forall_exists_subset`,
  `Hypergraph.makerWins_image_iff_of_injOn`, `Hypergraph.breakerWins_image_iff_of_injOn`,
  `Hypergraph.makerWins_induce_sdiff_iff_of_isIsolated`,
  `Hypergraph.breakerWins_induce_sdiff_iff_of_isIsolated`: mutual exclusion, unconditional
  Gale–Stewart open determinacy and finite Zermelo determinacy, monotonicity, preset-stone
  transfer, injective-image equivariance, and isolated-vertex deletion.
- `Hypergraph.BreakerWins.of_pairwiseDisjoint_family`,
  `Hypergraph.breakerWins_iff_forall_mem_components`,
  `Hypergraph.makerWins_iff_exists_mem_components`, `Hypergraph.BreakerWinsFrom.of_pairing`,
  `Hypergraph.BreakerWins.of_pairing`, `Hypergraph.BreakerWinsFrom.of_pairwiseDisjoint_pairs`,
  `Hypergraph.BreakerWins.of_pairwiseDisjoint_pairs`: disjoint-family decomposition, componentwise
  characterizations, and the finite and unconditional Hales–Jewett / Beck pairing strategies.
- `Hypergraph.exists_isUniform_makerWins_and_breakerWins_fin_one`,
  `Hypergraph.exists_isConnected_isUniform_breakerWins_fin_two`,
  `Hypergraph.makerWins_starHypergraphFinThree`,
  `Hypergraph.exists_infinite_isUniform_breakerWins_nat`: concrete benchmarks on `Fin 1`, `Fin 2`,
  `Fin 3`, and infinite disjoint pairs on `ℕ`.
-/

public section

namespace Hypergraph

/-! ### Maker–Breaker Game Predicates and Boundary API -/

section GamePredicates
variable {V : Type*}

/-- Maker has a winning strategy in the unbiased Maker–Breaker game on `H` from `(M, B)`. -/
inductive MakerWinsFrom (H : Hypergraph V) : Set V → Set V → Prop where
  | done {M B : Set V} {e : Set V} (he : e ∈ E(H)) (hsub : e ⊆ M) : MakerWinsFrom H M B
  | now {M B : Set V} (v : V) (hv : v ∈ V(H) \ (M ∪ B)) {e : Set V}
      (he : e ∈ E(H)) (hsub : e ⊆ insert v M) : MakerWinsFrom H M B
  | step {M B : Set V} (v : V) (hv : v ∈ V(H) \ (M ∪ B))
      (hne : (V(H) \ (insert v M ∪ B)).Nonempty)
      (hWins : ∀ w ∈ V(H) \ (insert v M ∪ B), MakerWinsFrom H (insert v M) (insert w B)) :
      MakerWinsFrom H M B

/-- Unified move constructor for `Hypergraph.MakerWinsFrom`. -/
theorem MakerWinsFrom.move {H : Hypergraph V} {M B : Set V} (v : V) (hv : v ∈ V(H) \ (M ∪ B))
    (hStep : (∃ e ∈ E(H), e ⊆ insert v M) ∨
      ((V(H) \ (insert v M ∪ B)).Nonempty ∧
        ∀ w ∈ V(H) \ (insert v M ∪ B), H.MakerWinsFrom (insert v M) (insert w B))) :
    H.MakerWinsFrom M B :=
  hStep.elim (fun ⟨_, he, hsub⟩ ↦ .now v hv he hsub) (fun ⟨hne, hWins⟩ ↦ .step v hv hne hWins)

/-- Breaker has a winning strategy in the unbiased Maker–Breaker game on `H` from `(M, B)`,
defined coinductively as the greatest fixed point of the two-ply safe-reply operator: there exists
a state invariant `R` containing `(M, B)` such that from every state `(M', B')` in `R`, Maker has
not completed a hyperedge and every legal Maker move `v ∈ V(H) \ (M' ∪ B')` leaves all hyperedges
uncompleted and either fills the board or admits a legal Breaker reply `w` keeping
`(insert v M', insert w B')` in `R`. -/
def BreakerWinsFrom (H : Hypergraph V) (M B : Set V) : Prop :=
  ∃ R : Set V → Set V → Prop, R M B ∧
    ∀ M' B', R M' B' →
      (∀ e ∈ E(H), ¬ e ⊆ M') ∧
        ∀ v ∈ V(H) \ (M' ∪ B'),
          (∀ e ∈ E(H), ¬ e ⊆ insert v M') ∧
            (V(H) \ (insert v M' ∪ B') = ∅ ∨
              ∃ w ∈ V(H) \ (insert v M' ∪ B'), R (insert v M') (insert w B'))

/-- Coinduction principle for `Hypergraph.BreakerWinsFrom`. -/
theorem BreakerWinsFrom.coind {H : Hypergraph V} (R : Set V → Set V → Prop)
    (hInv : ∀ M B, R M B → (∀ e ∈ E(H), ¬ e ⊆ M) ∧ ∀ v ∈ V(H) \ (M ∪ B),
      (∀ e ∈ E(H), ¬ e ⊆ insert v M) ∧ (V(H) \ (insert v M ∪ B) = ∅ ∨
        ∃ w ∈ V(H) \ (insert v M ∪ B), R (insert v M) (insert w B)))
    {M B : Set V} (hR : R M B) : H.BreakerWinsFrom M B :=
  ⟨R, hR, hInv⟩

/-- If no hyperedge of `H` is contained in `M ∪ (V(H) \ B)`, Breaker wins from `(M, B)`. -/
theorem BreakerWinsFrom.done {H : Hypergraph V} {M B : Set V}
    (hBlock : ∀ e ∈ E(H), ¬ e ⊆ M ∪ (V(H) \ B)) : H.BreakerWinsFrom M B := by
  refine .coind (fun M' B' ↦ ∀ e ∈ E(H), ¬ e ⊆ M' ∪ (V(H) \ B')) (fun M' B' hB' ↦ ?_) hBlock
  refine ⟨fun e he hsub ↦ hB' e he (by grind), fun v hv ↦
    ⟨fun e he hsub ↦ hB' e he (by grind), ?_⟩⟩
  rcases (V(H) \ (insert v M' ∪ B')).eq_empty_or_nonempty with hEmp | ⟨w, hw⟩
  · exact Or.inl hEmp
  · exact Or.inr ⟨w, hw, fun e he hsub ↦ hB' e he (by grind)⟩

/-- Maker has a winning strategy from `(∅, ∅)` in the Maker–Breaker game on `H`. -/
def MakerWins (H : Hypergraph V) : Prop := H.MakerWinsFrom ∅ ∅

lemma makerWins_def (H : Hypergraph V) : H.MakerWins ↔ H.MakerWinsFrom ∅ ∅ := Iff.rfl

@[grind =] theorem makerWins_iff {H : Hypergraph V} :
    H.MakerWins ↔ H.MakerWinsFrom ∅ ∅ := Iff.rfl

/-- Breaker has a winning strategy from `(∅, ∅)` in the Maker–Breaker game on `H`. -/
def BreakerWins (H : Hypergraph V) : Prop := H.BreakerWinsFrom ∅ ∅

lemma breakerWins_def (H : Hypergraph V) : H.BreakerWins ↔ H.BreakerWinsFrom ∅ ∅ := Iff.rfl

@[grind =] theorem breakerWins_iff {H : Hypergraph V} :
    H.BreakerWins ↔ H.BreakerWinsFrom ∅ ∅ := Iff.rfl

/-- Two-ply unfolding characterization of `Hypergraph.MakerWinsFrom`. -/
theorem makerWinsFrom_iff {H : Hypergraph V} {M B : Set V} :
    H.MakerWinsFrom M B ↔
      (∃ e ∈ E(H), e ⊆ M) ∨
        ∃ v ∈ V(H) \ (M ∪ B),
          (∃ e ∈ E(H), e ⊆ insert v M) ∨
            ((V(H) \ (insert v M ∪ B)).Nonempty ∧
              ∀ w ∈ V(H) \ (insert v M ∪ B), H.MakerWinsFrom (insert v M) (insert w B)) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨he, hsub⟩ | ⟨v, hv, he, hsub⟩ | ⟨v, hv, hne, hWins⟩)
    · exact Or.inl ⟨_, he, hsub⟩
    · exact Or.inr ⟨v, hv, Or.inl ⟨_, he, hsub⟩⟩
    · exact Or.inr ⟨v, hv, Or.inr ⟨hne, hWins⟩⟩
  · rintro (⟨_, he, hsub⟩ | ⟨v, hv, hStep⟩); · exact .done he hsub
    · exact .move v hv hStep

/-- Two-ply unfolding characterization of `Hypergraph.BreakerWinsFrom`. -/
theorem breakerWinsFrom_iff {H : Hypergraph V} {M B : Set V} :
    H.BreakerWinsFrom M B ↔ (∀ e ∈ E(H), ¬ e ⊆ M) ∧ ∀ v ∈ V(H) \ (M ∪ B),
      (∀ e ∈ E(H), ¬ e ⊆ insert v M) ∧ (V(H) \ (insert v M ∪ B) = ∅ ∨
        ∃ w ∈ V(H) \ (insert v M ∪ B), H.BreakerWinsFrom (insert v M) (insert w B)) := by
  have hMp : ∀ {M' B'}, H.BreakerWinsFrom M' B' → (∀ e ∈ E(H), ¬ e ⊆ M') ∧
      ∀ v ∈ V(H) \ (M' ∪ B'), (∀ e ∈ E(H), ¬ e ⊆ insert v M') ∧
        (V(H) \ (insert v M' ∪ B') = ∅ ∨
          ∃ w ∈ V(H) \ (insert v M' ∪ B'), H.BreakerWinsFrom (insert v M') (insert w B')) := by
    rintro M' B' ⟨R, hR, hInv⟩
    have hStep := hInv M' B' hR
    refine ⟨hStep.1, fun v hv ↦ ⟨(hStep.2 v hv).1, (hStep.2 v hv).2.elim Or.inl ?_⟩⟩
    rintro ⟨w, hw, hRw⟩
    exact Or.inr ⟨w, hw, R, hRw, hInv⟩
  refine ⟨hMp, fun h ↦ .coind (fun M' B' ↦ H.BreakerWinsFrom M' B' ∨ (M' = M ∧ B' = B)) ?_
    (Or.inr ⟨rfl, rfl⟩)⟩
  rintro M' B' (hW | ⟨rfl, rfl⟩)
  · have hStep := hMp hW
    refine ⟨hStep.1, fun v hv ↦ ⟨(hStep.2 v hv).1, (hStep.2 v hv).2.elim Or.inl ?_⟩⟩
    rintro ⟨w, hw, hBw⟩
    exact Or.inr ⟨w, hw, Or.inl hBw⟩
  · refine ⟨h.1, fun v hv ↦ ⟨(h.2 v hv).1, (h.2 v hv).2.elim Or.inl ?_⟩⟩
    rintro ⟨w, hw, hBw⟩
    exact Or.inr ⟨w, hw, Or.inl hBw⟩

/-- Existential two-ply introduction rule for `Hypergraph.BreakerWinsFrom`. -/
theorem BreakerWinsFrom.of_step {H : Hypergraph V} {M B : Set V} (hSafe : ∀ e ∈ E(H), ¬ e ⊆ M)
    (hReply : ∀ v ∈ V(H) \ (M ∪ B), (∀ e ∈ E(H), ¬ e ⊆ insert v M) ∧
      (V(H) \ (insert v M ∪ B) = ∅ ∨
        ∃ w ∈ V(H) \ (insert v M ∪ B), H.BreakerWinsFrom (insert v M) (insert w B))) :
    H.BreakerWinsFrom M B :=
  breakerWinsFrom_iff.mpr ⟨hSafe, hReply⟩

/-- Explicit-reply two-ply introduction rule for `Hypergraph.BreakerWinsFrom`. -/
theorem BreakerWinsFrom.step {H : Hypergraph V} {M B : Set V}
    (hSafe : ∀ e ∈ E(H), ¬ e ⊆ M)
    (hSafeMove : ∀ v ∈ V(H) \ (M ∪ B), ∀ e ∈ E(H), ¬ e ⊆ insert v M)
    (reply : ∀ v ∈ V(H) \ (M ∪ B), (V(H) \ (insert v M ∪ B)).Nonempty → V)
    (hMem : ∀ (v : V) (hv : v ∈ V(H) \ (M ∪ B)) (hne : (V(H) \ (insert v M ∪ B)).Nonempty),
      reply v hv hne ∈ V(H) \ (insert v M ∪ B))
    (hNext : ∀ (v : V) (hv : v ∈ V(H) \ (M ∪ B)) (hne : (V(H) \ (insert v M ∪ B)).Nonempty),
      H.BreakerWinsFrom (insert v M) (insert (reply v hv hne) B)) :
    H.BreakerWinsFrom M B := by
  refine .of_step hSafe fun v hv ↦ ⟨hSafeMove v hv, ?_⟩
  rcases (V(H) \ (insert v M ∪ B)).eq_empty_or_nonempty with hEmp | hne
  · exact Or.inl hEmp
  · exact Or.inr ⟨reply v hv hne, hMem v hv hne, hNext v hv hne⟩

/-- Full-board characterization of `Hypergraph.MakerWinsFrom`. -/
theorem makerWinsFrom_iff_of_sdiff_eq_empty {H : Hypergraph V} {M B : Set V}
    (hFull : V(H) \ (M ∪ B) = ∅) : H.MakerWinsFrom M B ↔ ∃ e ∈ E(H), e ⊆ M := by
  rw [makerWinsFrom_iff, hFull]; simp

/-- Full-board characterization of `Hypergraph.BreakerWinsFrom`. -/
theorem breakerWinsFrom_iff_of_sdiff_eq_empty {H : Hypergraph V} {M B : Set V}
    (hFull : V(H) \ (M ∪ B) = ∅) : H.BreakerWinsFrom M B ↔ ∀ e ∈ E(H), ¬ e ⊆ M := by
  rw [breakerWinsFrom_iff, hFull]; simp

/-- When `V(H) ⊆ M ∪ B` and `Disjoint M B`, Breaker wins from `(M, B)` iff `B` is a vertex cover
of `H`. -/
theorem breakerWinsFrom_iff_isVertexCover_of_subset_union {H : Hypergraph V} {M B : Set V}
    (hCov : V(H) ⊆ M ∪ B) (hDisj : Disjoint M B) :
    H.BreakerWinsFrom M B ↔ H.IsVertexCover B := by
  rw [breakerWinsFrom_iff_of_sdiff_eq_empty (Set.sdiff_eq_empty.mpr hCov), isVertexCover_iff]
  refine forall₂_congr fun e he ↦ ⟨fun hNotSub ↦ ?_, fun ⟨x, hxe, hxB⟩ hSub ↦
    Set.disjoint_left.mp hDisj (hSub hxe) hxB⟩
  by_contra hEmp; rw [Set.not_nonempty_iff_eq_empty] at hEmp
  refine hNotSub fun x hxe ↦ (hCov (H.mem_vertexSet_of_mem_edgeSet he hxe)).resolve_right
    fun hxB ↦ ?_
  have hxMem : x ∈ e ∩ B := ⟨hxe, hxB⟩
  rw [hEmp] at hxMem; exact hxMem

/-- Breaker wins on the empty hypergraph `⊥`. -/
@[simp] theorem bot_breakerWins : (⊥ : Hypergraph V).BreakerWins := .done (by simp)

/-- Maker does not win on the empty hypergraph `⊥`. -/
@[simp] theorem not_bot_makerWins : ¬ (⊥ : Hypergraph V).MakerWins := by
  rw [makerWins_iff]; intro h; cases h <;> simp_all

/-- Breaker wins on the edgeless hypergraph `trivialOn s`. -/
@[simp] theorem trivialOn_breakerWins (s : Set V) : (trivialOn s).BreakerWins := .done (by simp)

/-- Maker does not win on the edgeless hypergraph `trivialOn s`. -/
@[simp] theorem not_trivialOn_makerWins (s : Set V) : ¬ (trivialOn s).MakerWins := by
  suffices ∀ M B, ¬ (trivialOn s).MakerWinsFrom M B from this ∅ ∅
  intro M B h; induction h with
  | done he _ | now _ _ he _ => simp at he
  | step _ _ hne _ ih => obtain ⟨w, hw⟩ := hne; exact ih w hw

/-- If `{v} ∈ E(H)`, Maker wins on `H` by claiming `v` on the opening move. -/
theorem MakerWins.of_singleton_mem {H : Hypergraph V} {v : V} (he : {v} ∈ E(H)) : H.MakerWins :=
  .now v ⟨H.mem_vertexSet_of_mem_edgeSet he (Set.mem_singleton v), by simp⟩ he (by simp)

end GamePredicates

/-! ### Mutual Exclusion, Finite Determinacy, and Monotonicity -/

section DeterminacyAndMonotonicity
variable {V : Type*}

/-- Unconditional mutual exclusion: Maker and Breaker cannot both win from `(M, B)`. -/
theorem MakerWinsFrom.not_breakerWinsFrom {H : Hypergraph V} {M B : Set V}
    (hM : H.MakerWinsFrom M B) : ¬ H.BreakerWinsFrom M B := by
  induction hM with
  | done he hsub => exact fun hB ↦ (breakerWinsFrom_iff.mp hB).1 _ he hsub
  | now v hv he hsub => exact fun hB ↦ ((breakerWinsFrom_iff.mp hB).2 v hv).1 _ he hsub
  | step v hv hne _ ih =>
    exact fun hB ↦ (((breakerWinsFrom_iff.mp hB).2 v hv).2).elim hne.ne_empty
      fun ⟨w, hw, hBw⟩ ↦ ih w hw hBw

/-- Unconditional mutual exclusion from `(∅, ∅)`: Maker and Breaker cannot both win on `H`. -/
theorem MakerWins.not_breakerWins {H : Hypergraph V} (hM : H.MakerWins) : ¬ H.BreakerWins :=
  MakerWinsFrom.not_breakerWinsFrom hM

/-- **Gale–Stewart open determinacy (state level)**: on any hypergraph `H` (finite or infinite),
if Maker does not win from `(M, B)`, then Breaker wins from `(M, B)`. -/
theorem BreakerWinsFrom.of_not_makerWinsFrom {H : Hypergraph V} {M B : Set V}
    (hNM : ¬ H.MakerWinsFrom M B) : H.BreakerWinsFrom M B := by
  refine .coind (fun M' B' ↦ ¬ H.MakerWinsFrom M' B') (fun M' B' hMW ↦ ?_) hNM
  refine ⟨fun _ he hsub ↦ hMW (.done he hsub), fun v hv ↦
    ⟨fun _ he hsub ↦ hMW (.now v hv he hsub), ?_⟩⟩
  rcases (V(H) \ (insert v M' ∪ B')).eq_empty_or_nonempty with hEmp | hne
  · exact Or.inl hEmp
  · have hEx : ∃ w ∈ V(H) \ (insert v M' ∪ B'),
        ¬ H.MakerWinsFrom (insert v M') (insert w B') := by
      by_contra! hAll; exact hMW (.step v hv hne hAll)
    exact Or.inr hEx

/-- **Unconditional open determinacy (state level)**: on any hypergraph `H`, Maker does not win
from `(M, B)` iff Breaker wins from `(M, B)`. -/
theorem not_makerWinsFrom_iff_breakerWinsFrom {H : Hypergraph V} {M B : Set V} :
    ¬ H.MakerWinsFrom M B ↔ H.BreakerWinsFrom M B :=
  ⟨BreakerWinsFrom.of_not_makerWinsFrom, fun hB hM ↦ hM.not_breakerWinsFrom hB⟩

/-- **Unconditional open determinacy (initial board)**: on any hypergraph `H`, Maker does not win
on `H` iff Breaker wins on `H`. -/
theorem not_makerWins_iff_breakerWins {H : Hypergraph V} :
    ¬ H.MakerWins ↔ H.BreakerWins :=
  not_makerWinsFrom_iff_breakerWinsFrom

private lemma ncard_sdiff_insert_pair_lt {U M B : Set V} (hU : U.Finite) {v : V}
    (hv : v ∈ U \ (M ∪ B)) (w : V) :
    (U \ (insert v M ∪ insert w B)).ncard < (U \ (M ∪ B)).ncard :=
  Set.ncard_lt_ncard ⟨by grind, fun hSub ↦ (hSub hv).2 (Or.inl (Set.mem_insert v M))⟩ hU.sdiff

/-- **Finite Zermelo determinacy (state level)**: when `V(H)` is finite, either Maker or Breaker
has a winning strategy from `(M, B)`. -/
theorem makerWinsFrom_or_breakerWinsFrom {H : Hypergraph V} (hV : V(H).Finite) (M B : Set V) :
    H.MakerWinsFrom M B ∨ H.BreakerWinsFrom M B := by
  suffices ∀ k M' B', (V(H) \ (M' ∪ B')).ncard = k →
      H.MakerWinsFrom M' B' ∨ H.BreakerWinsFrom M' B' from this _ M B rfl
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M' B' hk
    by_cases hMW : H.MakerWinsFrom M' B'
    · exact Or.inl hMW
    · refine Or.inr (.of_step (fun _ he hsub ↦ hMW (.done he hsub)) fun v hv ↦
        ⟨fun _ he hsub ↦ hMW (.now v hv he hsub), ?_⟩)
      rcases (V(H) \ (insert v M' ∪ B')).eq_empty_or_nonempty with hEmp | hne
      · exact Or.inl hEmp
      · have hEx : ∃ w ∈ V(H) \ (insert v M' ∪ B'),
            ¬ H.MakerWinsFrom (insert v M') (insert w B') := by
          by_contra! hAll; exact hMW (.step v hv hne hAll)
        obtain ⟨w, hw, hNW⟩ := hEx
        exact Or.inr ⟨w, hw, (ih _ (hk ▸ ncard_sdiff_insert_pair_lt hV hv w)
          (insert v M') (insert w B') rfl).resolve_left hNW⟩

/-- **Finite Zermelo determinacy**: when `V(H)` is finite, Breaker wins from `(M, B)` iff Maker
does not win from `(M, B)`. -/
theorem breakerWinsFrom_iff_not_makerWinsFrom {H : Hypergraph V} (hV : V(H).Finite) {M B : Set V} :
    H.BreakerWinsFrom M B ↔ ¬ H.MakerWinsFrom M B :=
  ⟨fun hB hM ↦ hM.not_breakerWinsFrom hB, (makerWinsFrom_or_breakerWinsFrom hV M B).resolve_left⟩

/-- **Finite Zermelo determinacy**: when `V(H)` is finite, Maker wins from `(M, B)` iff Breaker
does not win from `(M, B)`. -/
theorem makerWinsFrom_iff_not_breakerWinsFrom {H : Hypergraph V} (hV : V(H).Finite) {M B : Set V} :
    H.MakerWinsFrom M B ↔ ¬ H.BreakerWinsFrom M B :=
  ⟨MakerWinsFrom.not_breakerWinsFrom, (makerWinsFrom_or_breakerWinsFrom hV M B).resolve_right⟩

/-- **Finite Zermelo determinacy (initial board)**: either Maker or Breaker wins on finite `H`. -/
theorem makerWins_or_breakerWins {H : Hypergraph V} (hV : V(H).Finite) :
    H.MakerWins ∨ H.BreakerWins := makerWinsFrom_or_breakerWinsFrom hV ∅ ∅

/-- When `V(H)` is finite, Breaker wins on `H` iff Maker does not win on `H`. -/
theorem breakerWins_iff_not_makerWins {H : Hypergraph V} (hV : V(H).Finite) :
    H.BreakerWins ↔ ¬ H.MakerWins := breakerWinsFrom_iff_not_makerWinsFrom hV

/-- When `V(H)` is finite, Maker wins on `H` iff Breaker does not win on `H`. -/
theorem makerWins_iff_not_breakerWins {H : Hypergraph V} (hV : V(H).Finite) :
    H.MakerWins ↔ ¬ H.BreakerWins := makerWinsFrom_iff_not_breakerWinsFrom hV

/-- Any Maker-winning state `(M, B)` has at least one hyperedge contained in `M ∪ (V(H) \ B)`. -/
theorem MakerWinsFrom.exists_edge_subset {H : Hypergraph V} {M B : Set V}
    (h : H.MakerWinsFrom M B) : ∃ e ∈ E(H), e ⊆ M ∪ (V(H) \ B) := by
  induction h with
  | done he _ | now _ _ he _ => exact ⟨_, he, by grind⟩
  | step _ _ hne _ ih =>
    obtain ⟨w, hw⟩ := hne; obtain ⟨e, he, _⟩ := ih w hw; exact ⟨e, he, by grind⟩

/-- **State-and-preset-stone transfer for Maker**: if `V(H₁) ⊆ V(H₂)`, `M₁ ∪ M₀ ⊆ M₂`,
`B₂ ∩ V(H₁) ⊆ B₁`, and every `e₁ ∈ E(H₁)` admits `e₂ ∈ E(H₂)` with `e₂ ⊆ e₁ ∪ M₀`, then any
Maker winning strategy on `H₁` from `(M₁, B₁)` transfers to `H₂` from `(M₂, B₂)`. -/
theorem MakerWinsFrom.of_forall_exists_subset_union {H₁ H₂ : Hypergraph V}
    {M₁ B₁ M₂ B₂ M₀ : Set V} (h : H₁.MakerWinsFrom M₁ B₁) (hV : V(H₁) ⊆ V(H₂))
    (hM : M₁ ∪ M₀ ⊆ M₂) (hB : B₂ ∩ V(H₁) ⊆ B₁)
    (hE : ∀ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e₂ ⊆ e₁ ∪ M₀) : H₂.MakerWinsFrom M₂ B₂ := by
  induction h generalizing M₂ B₂ with
  | done he₁ hsub₁ =>
    obtain ⟨e₂, he₂, hsub₂⟩ := hE _ he₁; exact .done he₂ (by grind)
  | @now M₁ B₁ v hv _ he₁ hsub₁ =>
    obtain ⟨e₂, he₂, hsub₂⟩ := hE _ he₁
    by_cases hvM₂ : v ∈ M₂
    · exact .done he₂ (by grind)
    · exact .now v (by grind) he₂ (by grind)
  | @step M₁ B₁ v hv hne₁ hWins₁ ih =>
    obtain ⟨w₀, hw₀⟩ := hne₁
    by_cases hvM₂ : v ∈ M₂
    · exact ih w₀ hw₀ (by grind) (by grind)
    · have hv₂ : v ∈ V(H₂) \ (M₂ ∪ B₂) := by grind
      rcases (V(H₂) \ (insert v M₂ ∪ B₂)).eq_empty_or_nonempty with hEmp₂ | hne₂
      · obtain ⟨e₁, he₁, hsub₁⟩ := (MakerWinsFrom.step v hv ⟨w₀, hw₀⟩ hWins₁).exists_edge_subset
        obtain ⟨e₂, he₂, hsub₂⟩ := hE e₁ he₁
        refine .now v hv₂ he₂ (hsub₂.trans fun x hx ↦ ?_)
        have hNot : ∀ y ∈ V(H₂), y ∉ B₂ → y ∈ insert v M₂ := fun y hyV hyB ↦
          Classical.byContradiction fun hyM ↦ by
            have hyMem : y ∈ V(H₂) \ (insert v M₂ ∪ B₂) := ⟨hyV, by grind⟩
            rw [hEmp₂] at hyMem; exact hyMem
        grind
      · refine .step v hv₂ hne₂ fun w hw ↦ ?_
        by_cases hw₁ : w ∈ V(H₁) \ (insert v M₁ ∪ B₁)
        · exact ih w hw₁ (by grind) (by grind)
        · exact ih w₀ hw₀ (by grind) (by grind)

/-- **State monotonicity for Maker**: enlarging `M` and shrinking `B` preserves `MakerWinsFrom`. -/
theorem MakerWinsFrom.mono_state {H : Hypergraph V} {M₁ M₂ B₁ B₂ : Set V}
    (hM : M₁ ⊆ M₂) (hB : B₂ ⊆ B₁) (h : H.MakerWinsFrom M₁ B₁) : H.MakerWinsFrom M₂ B₂ :=
  h.of_forall_exists_subset_union (M₀ := ∅) Set.Subset.rfl (by simpa using hM)
    (Set.inter_subset_left.trans hB) (fun e he ↦ ⟨e, he, by simp⟩)

/-- **State monotonicity for Breaker**: when `V(H)` is finite, shrinking `M` and enlarging `B`
preserves `BreakerWinsFrom`. -/
theorem BreakerWinsFrom.mono_state {H : Hypergraph V} (hV : V(H).Finite) {M₁ M₂ B₁ B₂ : Set V}
    (hM : M₂ ⊆ M₁) (hB : B₁ ⊆ B₂) (h : H.BreakerWinsFrom M₁ B₁) : H.BreakerWinsFrom M₂ B₂ := by
  rw [breakerWinsFrom_iff_not_makerWinsFrom hV] at h ⊢
  exact fun hMW ↦ h (hMW.mono_state hM hB)

/-- **Preset-stone Maker transfer**: if `V(H₁) ⊆ V(H₂)`, `Disjoint V(H₁) B`, `H₁.MakerWins`, and
every `e₁ ∈ E(H₁)` admits `e₂ ∈ E(H₂)` with `e₂ ⊆ e₁ ∪ M`, then `H₂.MakerWinsFrom M B`. -/
theorem MakerWins.makerWinsFrom_of_forall_exists_subset_union {H₁ H₂ : Hypergraph V} {M B : Set V}
    (hV : V(H₁) ⊆ V(H₂)) (hDisj : Disjoint V(H₁) B) (h₁ : H₁.MakerWins)
    (hE : ∀ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e₂ ⊆ e₁ ∪ M) : H₂.MakerWinsFrom M B :=
  h₁.of_forall_exists_subset_union (M₀ := M) hV (by simp)
    (fun _ ⟨hxB, hxV₁⟩ ↦ Set.disjoint_left.mp hDisj hxV₁ hxB) hE

/-- **Subhypergraph monotonicity for Maker**: if `H'` is a subhypergraph of `H`, then
`H'.MakerWins → H.MakerWins`. -/
theorem MakerWins.mono_isSubhypergraph {H' H : Hypergraph V} (hsub : H'.IsSubhypergraph H)
    (h : H'.MakerWins) : H.MakerWins :=
  h.of_forall_exists_subset_union (M₀ := ∅) hsub.1 (by simp) (by simp)
    (fun e he ↦ ⟨e, hsub.2 he, by simp⟩)

/-- **Subhypergraph antitonicity for Breaker**: when `V(H)` is finite and `H'.IsSubhypergraph H`,
`H.BreakerWins → H'.BreakerWins`. -/
theorem BreakerWins.anti_isSubhypergraph {H' H : Hypergraph V} (hV : V(H).Finite)
    (hsub : H'.IsSubhypergraph H) (h : H.BreakerWins) : H'.BreakerWins := by
  rw [breakerWins_iff_not_makerWins (hV.subset hsub.1)]; rw [breakerWins_iff_not_makerWins hV] at h
  exact fun hM' ↦ h (hM'.mono_isSubhypergraph hsub)

end DeterminacyAndMonotonicity

/-! ### Disjoint-Board Decomposition, Refinement Monotonicity, and Pairing Strategy -/

section DecompositionAndPairing
variable {V : Type*}

private lemma insert_inter_of_mem {S T : Set V} {x : V} (hx : x ∈ T) :
    insert x S ∩ T = insert x (S ∩ T) := by ext; grind

private lemma insert_inter_of_notMem {S T : Set V} {x : V} (hx : x ∉ T) :
    insert x S ∩ T = S ∩ T := by ext; grind

/-- **Disjoint-family Breaker theorem**: if `(H_i)_{i : ι}` has pairwise-disjoint vertex sets in a
finite board `V(H)` refining `E(H)` and Breaker wins on every `H_i i`, then Breaker wins on `H`. -/
theorem BreakerWins.of_pairwiseDisjoint_family {H : Hypergraph V} (hV : V(H).Finite) {ι : Type*}
    (H_i : ι → Hypergraph V) (hDisj : Pairwise (fun i j ↦ Disjoint V(H_i i) V(H_i j)))
    (hSub : ∀ i, V(H_i i) ⊆ V(H)) (hCov : ∀ e ∈ E(H), ∃ i, ∃ e' ∈ E(H_i i), e' ⊆ e)
    (hWins : ∀ i, (H_i i).BreakerWins) : H.BreakerWins := by
  suffices ∀ k M B, (V(H) \ (M ∪ B)).ncard = k →
      (∀ i, (H_i i).BreakerWinsFrom (M ∩ V(H_i i)) (B ∩ V(H_i i))) → H.BreakerWinsFrom M B from
    this V(H).ncard ∅ ∅ (by simp) fun i ↦ by simpa [breakerWins_def] using hWins i
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M B hk hInv; refine .of_step (fun e he hsub ↦ ?_) fun v hv ↦ ?_
    · obtain ⟨i, e', he', he'e⟩ := hCov e he
      exact (breakerWinsFrom_iff.mp (hInv i)).1 e' he'
        (Set.subset_inter (he'e.trans hsub) ((H_i i).subset_vertexSet_of_mem_edgeSet he'))
    · refine ⟨fun e he hsub ↦ ?_, ?_⟩
      · obtain ⟨i, e', he', he'e⟩ := hCov e he
        have he'V : e' ⊆ V(H_i i) := (H_i i).subset_vertexSet_of_mem_edgeSet he'
        by_cases hvi : v ∈ V(H_i i)
        · exact ((breakerWinsFrom_iff.mp (hInv i)).2 v (by grind)).1 e' he'
            (insert_inter_of_mem hvi ▸ Set.subset_inter (he'e.trans hsub) he'V)
        · exact (breakerWinsFrom_iff.mp (hInv i)).1 e' he'
            (insert_inter_of_notMem hvi ▸ Set.subset_inter (he'e.trans hsub) he'V)
      · rcases (V(H) \ (insert v M ∪ B)).eq_empty_or_nonempty with hEmp | hne
        · exact Or.inl hEmp
        · by_cases hex : ∃ i₀, v ∈ V(H_i i₀)
          · obtain ⟨i₀, hvi₀⟩ := hex
            obtain ⟨hSafe₀, hEmp₀ | ⟨w, hw₀, hBw₀⟩⟩ :=
              (breakerWinsFrom_iff.mp (hInv i₀)).2 v (by grind)
            · obtain ⟨w, hw⟩ := hne
              refine Or.inr ⟨w, hw, ih _ (hk ▸ ncard_sdiff_insert_pair_lt hV hv w)
                (insert v M) (insert w B) rfl fun j ↦ ?_⟩
              by_cases hj : j = i₀
              · subst hj
                have hwNot : w ∉ V(H_i j) := fun hwj ↦ hEmp₀.subset (by grind : w ∈ _)
                rw [insert_inter_of_mem hvi₀, insert_inter_of_notMem hwNot]
                exact (breakerWinsFrom_iff_of_sdiff_eq_empty hEmp₀).mpr hSafe₀
              · rw [insert_inter_of_notMem (Set.disjoint_left.mp (hDisj (Ne.symm hj)) hvi₀)]
                exact (hInv j).mono_state (hV.subset (hSub j)) Set.Subset.rfl
                  (Set.inter_subset_inter_left _ (Set.subset_insert w B))
            · have hw : w ∈ V(H) \ (insert v M ∪ B) := ⟨hSub i₀ hw₀.1, by grind⟩
              refine Or.inr ⟨w, hw, ih _ (hk ▸ ncard_sdiff_insert_pair_lt hV hv w)
                (insert v M) (insert w B) rfl fun j ↦ ?_⟩
              by_cases hj : j = i₀
              · subst hj; rwa [insert_inter_of_mem hvi₀, insert_inter_of_mem hw₀.1]
              · rw [insert_inter_of_notMem (Set.disjoint_left.mp (hDisj (Ne.symm hj)) hvi₀),
                  insert_inter_of_notMem (Set.disjoint_left.mp (hDisj (Ne.symm hj)) hw₀.1)]
                exact hInv j
          · push Not at hex; obtain ⟨w, hw⟩ := hne
            refine Or.inr ⟨w, hw, ih _ (hk ▸ ncard_sdiff_insert_pair_lt hV hv w)
              (insert v M) (insert w B) rfl fun j ↦ ?_⟩
            rw [insert_inter_of_notMem (hex j)]
            exact (hInv j).mono_state (hV.subset (hSub j)) Set.Subset.rfl
              (Set.inter_subset_inter_left _ (Set.subset_insert w B))

/-- **Refinement / coarsening monotonicity for Breaker**: if `V(H₁)` and `V(H₂)` are finite and
every `e₂ ∈ E(H₂)` contains some `e₁ ∈ E(H₁)`, then `H₁.BreakerWins → H₂.BreakerWins`. -/
theorem BreakerWins.of_forall_exists_subset {H₁ H₂ : Hypergraph V} (hV₁ : V(H₁).Finite)
    (hV₂ : V(H₂).Finite) (hE : ∀ e₂ ∈ E(H₂), ∃ e₁ ∈ E(H₁), e₁ ⊆ e₂) (h₁ : H₁.BreakerWins) :
    H₂.BreakerWins := by
  refine BreakerWins.of_pairwiseDisjoint_family hV₂ (fun _ : Unit ↦ H₁.induce V(H₂))
    (fun _ _ hne ↦ absurd (Subsingleton.elim _ _) hne) (fun _ ↦ Set.inter_subset_right) ?_
    fun _ ↦ h₁.anti_isSubhypergraph hV₁ (H₁.isSubhypergraph_induce V(H₂))
  intro e₂ he₂; obtain ⟨e₁, he₁, hsub⟩ := hE e₂ he₂
  exact ⟨(), e₁,
    mem_induce_edgeSet_iff.mpr ⟨he₁, hsub.trans (H₂.subset_vertexSet_of_mem_edgeSet he₂)⟩, hsub⟩

/-- **Refinement / coarsening monotonicity for Maker**: if `V(H₁)` and `V(H₂)` are finite and every
`e₂ ∈ E(H₂)` contains some `e₁ ∈ E(H₁)`, then `H₂.MakerWins → H₁.MakerWins`. -/
theorem MakerWins.of_forall_exists_subset {H₁ H₂ : Hypergraph V} (hV₁ : V(H₁).Finite)
    (hV₂ : V(H₂).Finite) (hE : ∀ e₂ ∈ E(H₂), ∃ e₁ ∈ E(H₁), e₁ ⊆ e₂) (h₂ : H₂.MakerWins) :
    H₁.MakerWins := by
  rw [makerWins_iff_not_breakerWins hV₁]; rw [makerWins_iff_not_breakerWins hV₂] at h₂
  exact fun hB₁ ↦ h₂ (hB₁.of_forall_exists_subset hV₁ hV₂ hE)

/-- **Connected-component characterization for Breaker**: when `V(H)` is finite and `H` has
nonempty hyperedges, Breaker wins on `H` iff Breaker wins on `H.induce C` for all
`C ∈ H.components`. -/
theorem breakerWins_iff_forall_mem_components {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.BreakerWins ↔ ∀ C ∈ H.components, (H.induce C).BreakerWins := by
  refine ⟨fun hB C _ ↦ hB.anti_isSubhypergraph hV (H.isSubhypergraph_induce C), fun hAll ↦ ?_⟩
  refine BreakerWins.of_pairwiseDisjoint_family hV (fun C : H.components ↦ H.induce C.1)
    (fun C₁ C₂ hneC ↦ (H.pairwiseDisjoint_components C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hneC)).mono
      Set.inter_subset_right Set.inter_subset_right) (fun _ ↦ Set.inter_subset_left) ?_
    fun C ↦ hAll C.1 C.2
  intro e he; obtain ⟨u, hue⟩ := hne e he
  exact ⟨⟨H.componentOf u, H.componentOf_mem_components (H.mem_vertexSet_of_mem_edgeSet he hue)⟩,
    e, mem_induce_edgeSet_iff.mpr ⟨he, H.subset_componentOf_of_mem_edgeSet he hue⟩, Set.Subset.rfl⟩

/-- **Connected-component characterization for Maker**: when `V(H)` is finite and `H` has nonempty
hyperedges, Maker wins on `H` iff Maker wins on `H.induce C` for some `C ∈ H.components`. -/
theorem makerWins_iff_exists_mem_components {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) :
    H.MakerWins ↔ ∃ C ∈ H.components, (H.induce C).MakerWins := by
  rw [makerWins_iff_not_breakerWins hV, breakerWins_iff_forall_mem_components hV hne]; push Not
  exact exists_congr fun C ↦ and_congr_right fun _ ↦
    (makerWins_iff_not_breakerWins (hV.subset Set.inter_subset_left)).symm

/-- **Hales–Jewett / Beck pairing strategy for Breaker (from a disjoint state)**. -/
theorem BreakerWinsFrom.of_pairing {H : Hypergraph V} (hV : V(H).Finite) {M B : Set V}
    (hMB : Disjoint M B) {P : Set (Set V)} (hDisj : P.PairwiseDisjoint id)
    (hPair : ∀ p ∈ P, p ⊆ V(H) \ (M ∪ B) ∧ p.ncard = 2)
    (hCov : ∀ e ∈ E(H), e ⊆ V(H) \ B → ∃ p ∈ P, p ⊆ e) : H.BreakerWinsFrom M B := by
  suffices ∀ k M' B' (P' : Set (Set V)), (V(H) \ (M' ∪ B')).ncard = k → Disjoint M' B' →
      P'.PairwiseDisjoint id → (∀ p ∈ P', p ⊆ V(H) \ (M' ∪ B') ∧ p.ncard = 2) →
      (∀ e ∈ E(H), e ⊆ V(H) \ B' → ∃ p ∈ P', p ⊆ e) → H.BreakerWinsFrom M' B' from
    this _ M B P rfl hMB hDisj hPair hCov
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro M B P hk hMB hDisj hPair hCov
    rw [Set.disjoint_left] at hMB
    refine .of_step (fun e he hsub ↦ ?_) fun v hv ↦ ?_
    · obtain ⟨p, hpP, hpSub⟩ := hCov e he fun x hx ↦
        ⟨H.mem_vertexSet_of_mem_edgeSet he hx, by grind⟩
      have hpEmp : p = ∅ := Set.subset_empty_iff.mp fun x hx ↦
        ((hPair p hpP).1 hx).2 (Or.inl (hsub (hpSub hx)))
      have hc2 := (hPair p hpP).2; simp [hpEmp] at hc2
    · have hSafeMove : ∀ e ∈ E(H), ¬ e ⊆ insert v M := fun e he hsub ↦ by
        obtain ⟨p, hpP, hpSub⟩ := hCov e he fun x hx ↦
          ⟨H.mem_vertexSet_of_mem_edgeSet he hx, by grind⟩
        have hpSing : p ⊆ {v} := fun x hx ↦ by
          have hpMem := (hPair p hpP).1 hx; grind
        have hle := Set.ncard_le_ncard hpSing (Set.finite_singleton v)
        rw [Set.ncard_singleton, (hPair p hpP).2] at hle; omega
      refine ⟨hSafeMove, ?_⟩
      rcases (V(H) \ (insert v M ∪ B)).eq_empty_or_nonempty with hEmp | hne
      · exact Or.inl hEmp
      · have hStep : ∀ w ∈ V(H) \ (insert v M ∪ B), (∀ p ∈ P, w ∉ p → v ∉ p) →
            H.BreakerWinsFrom (insert v M) (insert w B) := fun w hw hNoV ↦ by
          refine ih _ (hk ▸ ncard_sdiff_insert_pair_lt hV hv w) (insert v M) (insert w B)
            {p ∈ P | w ∉ p} rfl (Set.disjoint_left.mpr (by grind))
            (hDisj.subset fun _ hp ↦ hp.1) (fun p ⟨hpP, hwp⟩ ↦ ⟨fun x hx ↦ by
              have hpMem := (hPair p hpP).1 hx; grind, (hPair p hpP).2⟩) fun e he heB' ↦ ?_
          obtain ⟨p, hpP, hpSub⟩ := hCov e he (by grind)
          exact ⟨p, ⟨hpP, by grind⟩, hpSub⟩
        by_cases hHit : ∃ p₀ ∈ P, v ∈ p₀
        · obtain ⟨p₀, hp₀P, hvp₀⟩ := hHit
          obtain ⟨x, y, hxy, hp₀Eq⟩ := Set.ncard_eq_two.mp (hPair p₀ hp₀P).2
          obtain ⟨w, hwp₀, hwv⟩ : ∃ w ∈ p₀, w ≠ v := by
            rw [hp₀Eq] at hvp₀ ⊢
            exact hvp₀.elim (fun hvx ↦ ⟨y, Or.inr (Set.mem_singleton y), hvx ▸ hxy.symm⟩)
              fun hvy ↦ ⟨x, Or.inl rfl, (Set.mem_singleton_iff.mp hvy) ▸ hxy⟩
          have hwSd : w ∈ V(H) \ (insert v M ∪ B) := by
            have hpMem := (hPair p₀ hp₀P).1 hwp₀; grind
          refine Or.inr ⟨w, hwSd, hStep w hwSd fun p hp hwp hvp ↦ hwp ?_⟩
          have hpEq : p = p₀ := Classical.byContradiction fun hneP ↦
            Set.disjoint_left.mp (hDisj hp hp₀P hneP) hvp hvp₀
          exact hpEq ▸ hwp₀
        · push Not at hHit; obtain ⟨w, hw⟩ := hne
          exact Or.inr ⟨w, hw, hStep w hw fun p hp _ ↦ hHit p hp⟩

/-- **Hales–Jewett / Beck pairing strategy for Breaker**: if `V(H)` is finite and `P` is a
pairwise-disjoint family of `2`-element subsets of `V(H)` covering every `e ∈ E(H)`, then Breaker
wins on `H`. -/
theorem BreakerWins.of_pairing {H : Hypergraph V} (hV : V(H).Finite) {P : Set (Set V)}
    (hDisj : P.PairwiseDisjoint id) (hPair : ∀ p ∈ P, p ⊆ V(H) ∧ p.ncard = 2)
    (hCov : ∀ e ∈ E(H), ∃ p ∈ P, p ⊆ e) : H.BreakerWins :=
  BreakerWinsFrom.of_pairing hV (Set.disjoint_left.mpr fun _ h _ ↦ h) hDisj
    (by simpa using hPair) (fun e he _ ↦ hCov e he)

/-- **Unconditional Hales–Jewett / Beck pairing strategy for Breaker (from a disjoint state)**:
holds on arbitrary (finite or infinite) hypergraphs by coinduction. -/
theorem BreakerWinsFrom.of_pairwiseDisjoint_pairs {H : Hypergraph V} {M B : Set V}
    (hMB : Disjoint M B) {P : Set (Set V)} (hDisj : P.PairwiseDisjoint id)
    (hPair : ∀ p ∈ P, p ⊆ V(H) \ (M ∪ B) ∧ p.ncard = 2)
    (hCov : ∀ e ∈ E(H), e ⊆ V(H) \ B → ∃ p ∈ P, p ⊆ e) : H.BreakerWinsFrom M B := by
  let R : Set V → Set V → Prop := fun M' B' ↦
    Disjoint M' B' ∧ ∃ P' : Set (Set V), P'.PairwiseDisjoint id ∧
      (∀ p ∈ P', p ⊆ V(H) \ (M' ∪ B') ∧ p.ncard = 2) ∧
      (∀ e ∈ E(H), e ⊆ V(H) \ B' → ∃ p ∈ P', p ⊆ e)
  refine .coind R (fun M' B' ⟨hMB', P', hDisj', hPair', hCov'⟩ ↦ ?_)
    ⟨hMB, P, hDisj, hPair, hCov⟩
  rw [Set.disjoint_left] at hMB'
  refine ⟨fun e he hsub ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨p, hpP, hpSub⟩ := hCov' e he fun x hx ↦
      ⟨H.mem_vertexSet_of_mem_edgeSet he hx, by grind⟩
    have hpEmp : p = ∅ := Set.subset_empty_iff.mp fun x hx ↦
      ((hPair' p hpP).1 hx).2 (Or.inl (hsub (hpSub hx)))
    have hc2 := (hPair' p hpP).2; simp [hpEmp] at hc2
  · have hSafeMove : ∀ e ∈ E(H), ¬ e ⊆ insert v M' := fun e he hsub ↦ by
      obtain ⟨p, hpP, hpSub⟩ := hCov' e he fun x hx ↦
        ⟨H.mem_vertexSet_of_mem_edgeSet he hx, by grind⟩
      have hpSing : p ⊆ {v} := fun x hx ↦ by
        have hpMem := (hPair' p hpP).1 hx; grind
      have hle := Set.ncard_le_ncard hpSing (Set.finite_singleton v)
      rw [Set.ncard_singleton, (hPair' p hpP).2] at hle; omega
    refine ⟨hSafeMove, ?_⟩
    rcases (V(H) \ (insert v M' ∪ B')).eq_empty_or_nonempty with hEmp | hne
    · exact Or.inl hEmp
    · have hStep : ∀ w ∈ V(H) \ (insert v M' ∪ B'), (∀ p ∈ P', w ∉ p → v ∉ p) →
          R (insert v M') (insert w B') := fun w hw hNoV ↦ by
        refine ⟨Set.disjoint_left.mpr (by grind), {p ∈ P' | w ∉ p},
          hDisj'.subset fun _ hp ↦ hp.1, fun p ⟨hpP, hwp⟩ ↦ ⟨fun x hx ↦ by
            have hpMem := (hPair' p hpP).1 hx; grind, (hPair' p hpP).2⟩, fun e he heB' ↦ ?_⟩
        obtain ⟨p, hpP, hpSub⟩ := hCov' e he (by grind)
        exact ⟨p, ⟨hpP, by grind⟩, hpSub⟩
      by_cases hHit : ∃ p₀ ∈ P', v ∈ p₀
      · obtain ⟨p₀, hp₀P, hvp₀⟩ := hHit
        obtain ⟨x, y, hxy, hp₀Eq⟩ := Set.ncard_eq_two.mp (hPair' p₀ hp₀P).2
        obtain ⟨w, hwp₀, hwv⟩ : ∃ w ∈ p₀, w ≠ v := by
          rw [hp₀Eq] at hvp₀ ⊢
          exact hvp₀.elim (fun hvx ↦ ⟨y, Or.inr (Set.mem_singleton y), hvx ▸ hxy.symm⟩)
            fun hvy ↦ ⟨x, Or.inl rfl, (Set.mem_singleton_iff.mp hvy) ▸ hxy⟩
        have hwSd : w ∈ V(H) \ (insert v M' ∪ B') := by
          have hpMem := (hPair' p₀ hp₀P).1 hwp₀; grind
        refine Or.inr ⟨w, hwSd, hStep w hwSd fun p hp hwp hvp ↦ hwp ?_⟩
        have hpEq : p = p₀ := Classical.byContradiction fun hneP ↦
          Set.disjoint_left.mp (hDisj' hp hp₀P hneP) hvp hvp₀
        exact hpEq ▸ hwp₀
      · push Not at hHit; obtain ⟨w, hw⟩ := hne
        exact Or.inr ⟨w, hw, hStep w hw fun p hp _ ↦ hHit p hp⟩

/-- **Unconditional Hales–Jewett / Beck pairing strategy for Breaker**: on any hypergraph `H`
(finite or infinite), if `P` is a pairwise-disjoint family of `2`-element subsets of `V(H)`
covering every `e ∈ E(H)`, then Breaker wins on `H`. -/
theorem BreakerWins.of_pairwiseDisjoint_pairs {H : Hypergraph V} {P : Set (Set V)}
    (hDisj : P.PairwiseDisjoint id) (hPair : ∀ p ∈ P, p ⊆ V(H) ∧ p.ncard = 2)
    (hCov : ∀ e ∈ E(H), ∃ p ∈ P, p ⊆ e) : H.BreakerWins :=
  BreakerWinsFrom.of_pairwiseDisjoint_pairs (Set.disjoint_left.mpr fun _ h _ ↦ h) hDisj
    (by simpa using hPair) (fun e he _ ↦ hCov e he)

end DecompositionAndPairing

/-! ### Injective Image Equivariance and Isolated-Vertex Invariance -/

section EquivarianceAndIsolated
variable {V W : Type*}

private lemma image_sdiff_union_eq {U M B : Set V} {f : V → W} (hf : Set.InjOn f U)
    (hM : M ⊆ U) (hB : B ⊆ U) : f '' U \ (f '' M ∪ f '' B) = f '' (U \ (M ∪ B)) := by
  ext y; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_image]; constructor
  · rintro ⟨⟨x, hxU, rfl⟩, hNot⟩
    exact ⟨x, ⟨hxU, fun hMB ↦ hNot <|
      hMB.elim (fun hxM ↦ Or.inl ⟨x, hxM, rfl⟩) (fun hxB ↦ Or.inr ⟨x, hxB, rfl⟩)⟩, rfl⟩
  · rintro ⟨x, ⟨hxU, hxMB⟩, rfl⟩
    refine ⟨⟨x, hxU, rfl⟩, fun hU ↦ hU.elim ?_ ?_⟩
    · rintro ⟨x', hx'M, hEq⟩; exact hxMB (Or.inl (hf (hM hx'M) hxU hEq ▸ hx'M))
    · rintro ⟨x', hx'B, hEq⟩; exact hxMB (Or.inr (hf (hB hx'B) hxU hEq ▸ hx'B))

private lemma image_sdiff_insert_eq {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    {M B : Set V} {v : V} (hvM : insert v M ⊆ V(H)) (hB : B ⊆ V(H)) :
    V(H.image f) \ (insert (f v) (f '' M) ∪ f '' B) = f '' (V(H) \ (insert v M ∪ B)) := by
  change f '' V(H) \ (insert (f v) (f '' M) ∪ f '' B) = _
  rw [← Set.image_insert_eq, image_sdiff_union_eq hf hvM hB]

private lemma mem_image_sdiff_of_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    {M B : Set V} (hM : M ⊆ V(H)) (hB : B ⊆ V(H)) {v : V} (hv : v ∈ V(H) \ (M ∪ B)) :
    f v ∈ V(H.image f) \ (f '' M ∪ f '' B) := by
  change f v ∈ f '' V(H) \ (f '' M ∪ f '' B)
  rw [image_sdiff_union_eq hf hM hB]; exact Set.mem_image_of_mem f hv

private lemma exists_leftInv_on_image {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    (hne : V(H).Nonempty) : ∃ g : W → V, Set.InjOn g V(H.image f) ∧ (H.image f).image g = H := by
  classical
  obtain ⟨v₀, _⟩ := hne
  let g : W → V := fun w ↦ if h : ∃ x ∈ V(H), f x = w then h.choose else v₀
  have hgf : ∀ x ∈ V(H), g (f x) = x := fun x hx ↦ by
    have hEx : ∃ x' ∈ V(H), f x' = f x := ⟨x, hx, rfl⟩
    simp only [g, hEx, ↓reduceDIte]; exact hf hEx.choose_spec.1 hx hEx.choose_spec.2
  have hImgS : ∀ S ⊆ V(H), g '' (f '' S) = S := fun S hS ↦ by
    ext x; simp only [Set.mem_image]
    exact ⟨fun ⟨_, ⟨x', hx'S, rfl⟩, hEq⟩ ↦ (hgf x' (hS hx'S) ▸ hEq) ▸ hx'S,
      fun hxS ↦ ⟨f x, ⟨x, hxS, rfl⟩, hgf x (hS hxS)⟩⟩
  refine ⟨g, ?_, ?_⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ hEq
    rw [hgf x₁ hx₁, hgf x₂ hx₂] at hEq; exact congrArg f hEq
  · ext x; · simp only [Hypergraph.image_vertexSet, hImgS V(H) Set.Subset.rfl]
    · simp only [mem_edgeSet_image]
      refine ⟨?_, fun hx ↦ ⟨f '' x, ⟨x, hx, rfl⟩, hImgS x (H.subset_vertexSet_of_mem_edgeSet hx)⟩⟩
      rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; rwa [hImgS e (H.subset_vertexSet_of_mem_edgeSet he)]

private lemma makerWins_image_of_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H))
    (h₀ : H.MakerWins) : (H.image f).MakerWins := by
  suffices ∀ {M B}, M ⊆ V(H) → B ⊆ V(H) → H.MakerWinsFrom M B →
      (H.image f).MakerWinsFrom (f '' M) (f '' B) by
    simpa [makerWins_def] using this (Set.empty_subset _) (Set.empty_subset _) h₀
  intro M B hM hB h; induction h with
  | done he hsub => exact .done (H.image_mem_edgeSet_image he) (Set.image_mono hsub)
  | @now M B v hv _ he hsub =>
    exact .now (f v) (mem_image_sdiff_of_injOn hf hM hB hv) (H.image_mem_edgeSet_image he)
      (Set.image_insert_eq ▸ Set.image_mono hsub)
  | @step M B v hv hne _ ih =>
    have hvM : insert v M ⊆ V(H) := Set.insert_subset hv.1 hM
    have hSd := image_sdiff_insert_eq hf hvM hB
    refine .step (f v) (mem_image_sdiff_of_injOn hf hM hB hv) (hSd ▸ hne.image f) fun y hy ↦ ?_
    rw [hSd] at hy; obtain ⟨w, hw, rfl⟩ := hy; rw [← Set.image_insert_eq, ← Set.image_insert_eq]
    exact ih w hw hvM (Set.insert_subset hw.1 hB)

/-- **Injective-image invariance of `Hypergraph.MakerWins`**: for `f : V → W` injective on `V(H)`,
`(H.image f).MakerWins ↔ H.MakerWins`. -/
theorem makerWins_image_iff_of_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H)) :
    (H.image f).MakerWins ↔ H.MakerWins := by
  refine ⟨fun hImg ↦ ?_, makerWins_image_of_injOn hf⟩
  rcases V(H).eq_empty_or_nonempty with hEmp | hne
  · rw [makerWins_def, makerWinsFrom_iff_of_sdiff_eq_empty (by simp [hEmp])] at hImg ⊢
    obtain ⟨_, ⟨e, he, rfl⟩, _⟩ := hImg
    exact ⟨e, he, (H.subset_vertexSet_of_mem_edgeSet he).trans hEmp.subset⟩
  · obtain ⟨g, hgInj, hgH⟩ := exists_leftInv_on_image hf hne
    exact hgH ▸ makerWins_image_of_injOn hgInj hImg

/-- **Injective-image invariance of `Hypergraph.BreakerWins`**: for `f : V → W` injective on `V(H)`,
`(H.image f).BreakerWins ↔ H.BreakerWins`. -/
theorem breakerWins_image_iff_of_injOn {H : Hypergraph V} {f : V → W} (hf : Set.InjOn f V(H)) :
    (H.image f).BreakerWins ↔ H.BreakerWins := by
  rw [← not_makerWins_iff_breakerWins, ← not_makerWins_iff_breakerWins,
    makerWins_image_iff_of_injOn hf]

private lemma induce_sdiff_edgeSet_eq_of_isIsolated {H : Hypergraph V} {V₀ : Set V}
    (hIso : ∀ v ∈ V₀, H.IsIsolated v) : E(H.induce (V(H) \ V₀)) = E(H) := by
  ext e; rw [mem_induce_edgeSet_iff]
  exact ⟨fun h ↦ h.1, fun he ↦ ⟨he, fun x hxe ↦
    ⟨H.mem_vertexSet_of_mem_edgeSet he hxe, fun hx₀ ↦ hIso x hx₀ e he hxe⟩⟩⟩

/-- **Isolated-vertex invariance for Maker**: when `V(H)` is finite and every `v ∈ V₀` is isolated
in `H`, `(H.induce (V(H) \ V₀)).MakerWins ↔ H.MakerWins`. -/
theorem makerWins_induce_sdiff_iff_of_isIsolated {H : Hypergraph V} (hV : V(H).Finite)
    {V₀ : Set V} (hIso : ∀ v ∈ V₀, H.IsIsolated v) :
    (H.induce (V(H) \ V₀)).MakerWins ↔ H.MakerWins :=
  ⟨fun h ↦ h.mono_isSubhypergraph (H.isSubhypergraph_induce _),
    fun h ↦ h.of_forall_exists_subset (hV.subset Set.inter_subset_left) hV fun e he ↦
      ⟨e, (induce_sdiff_edgeSet_eq_of_isIsolated hIso).symm ▸ he, Set.Subset.rfl⟩⟩

/-- **Isolated-vertex invariance for Breaker**: when `V(H)` is finite and every `v ∈ V₀` is
isolated in `H`, `(H.induce (V(H) \ V₀)).BreakerWins ↔ H.BreakerWins`. -/
theorem breakerWins_induce_sdiff_iff_of_isIsolated {H : Hypergraph V} (hV : V(H).Finite)
    {V₀ : Set V} (hIso : ∀ v ∈ V₀, H.IsIsolated v) :
    (H.induce (V(H) \ V₀)).BreakerWins ↔ H.BreakerWins := by
  rw [breakerWins_iff_not_makerWins (hV.subset Set.inter_subset_left),
    breakerWins_iff_not_makerWins hV, makerWins_induce_sdiff_iff_of_isIsolated hV hIso]

end EquivarianceAndIsolated

/-! ### Concrete Benchmarks on `Fin 1`, `Fin 2`, and `Fin 3` -/

section Benchmarks

private lemma breakerWins_of_single_pair {V : Type*} [Finite V] {H : Hypergraph V} {a b : V}
    (hab : a ≠ b) (hSubV : ({a, b} : Set V) ⊆ V(H)) (hCov : ∀ e ∈ E(H), ({a, b} : Set V) ⊆ e) :
    H.BreakerWins :=
  BreakerWins.of_pairing (Set.toFinite _) (P := {{a, b}})
    (fun _ hp _ hq hne ↦ absurd (hp.trans hq.symm) hne)
    (by rintro _ rfl; exact ⟨hSubV, Set.ncard_pair hab⟩) (fun e he ↦ ⟨{a, b}, rfl, hCov e he⟩)

/-- On `Fin 1`, the `1`-uniform single-loop hypergraph `({0}, {{0}})` is a Maker win, whereas
`trivialOn Set.univ` is a Breaker win. -/
theorem exists_isUniform_makerWins_and_breakerWins_fin_one :
    (∃ H : Hypergraph (Fin 1), H.IsUniform 1 ∧ H.MakerWins) ∧
      (trivialOn (Set.univ : Set (Fin 1))).BreakerWins := by
  let H : Hypergraph (Fin 1) := ⟨Set.univ, {{0}}, fun _ _ ↦ Set.subset_univ _⟩
  refine ⟨⟨H, ?_, MakerWins.of_singleton_mem (v := 0) rfl⟩, trivialOn_breakerWins _⟩
  rintro _ rfl; exact ⟨Set.finite_singleton 0, Set.ncard_singleton 0⟩

/-- On `Fin 2`, the connected `2`-uniform single-edge hypergraph `({0, 1}, {{0, 1}})` is a Breaker
win (so Maker does not win). -/
theorem exists_isConnected_isUniform_breakerWins_fin_two :
    ∃ H : Hypergraph (Fin 2), H.IsUniform 2 ∧ H.IsConnected ∧ H.BreakerWins ∧ ¬ H.MakerWins := by
  let H : Hypergraph (Fin 2) := ⟨Set.univ, {{0, 1}}, fun _ _ ↦ Set.subset_univ _⟩
  have hB : H.BreakerWins := breakerWins_of_single_pair (a := 0) (b := 1) (by decide)
    (Set.subset_univ _) fun _ he ↦ he.symm.subset
  refine ⟨H, ?_, ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩, hB, fun hM ↦ hM.not_breakerWins hB⟩
  · rintro _ rfl; exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩
  · exact VertReachable.of_mem_edgeSet (H := H) (e := {0, 1}) rfl
      (by fin_cases u <;> simp) (by fin_cases v <;> simp)

/-- Maker wins on the `2`-uniform `2`-edge star `starHypergraphFinThree` (`{{0, 1}, {0, 2}}` on
`Fin 3`) while Breaker wins on each single-edge spanning subhypergraph. -/
theorem makerWins_starHypergraphFinThree :
    starHypergraphFinThree.MakerWins ∧
      ∀ e ∈ E(starHypergraphFinThree),
        (starHypergraphFinThree.spanningSub (E(starHypergraphFinThree) \ {e})).BreakerWins := by
  refine ⟨?_, fun e he ↦ ?_⟩
  · refine MakerWinsFrom.step 0 (by simp) ⟨1, by simp⟩ fun w hw ↦ ?_
    have hw_ne0 : w ≠ 0 := fun hEq ↦ hw.2 (Or.inl (hEq ▸ Set.mem_insert (0 : Fin 3) ∅))
    fin_cases w
    · exact absurd rfl hw_ne0
    · exact MakerWinsFrom.now 2 (by simp) (e := {0, 2}) (by simp) (by grind)
    · exact MakerWinsFrom.now 1 (by simp) (e := {0, 1}) (by simp) (by grind)
  · rcases he with rfl | rfl
    · exact breakerWins_of_single_pair (a := 0) (b := 2) (by decide) (Set.subset_univ _)
        fun f hf ↦ hf.2.elim (fun hEq ↦ absurd (hEq ▸ Set.mem_singleton _) hf.1.2) (·.symm.subset)
    · exact breakerWins_of_single_pair (a := 0) (b := 1) (by decide) (Set.subset_univ _)
        fun f hf ↦ hf.2.elim (·.symm.subset) fun hEq ↦ absurd (hEq ▸ Set.mem_singleton _) hf.1.2

/-- On `ℕ`, Breaker wins on the infinite `2`-uniform hypergraph of pairwise-disjoint pairs
`{{2 * n, 2 * n + 1} | n : ℕ}` (so Maker does not win). -/
theorem exists_infinite_isUniform_breakerWins_nat :
    ∃ H : Hypergraph ℕ, V(H).Infinite ∧ H.IsUniform 2 ∧ H.BreakerWins ∧ ¬ H.MakerWins := by
  let P : Set (Set ℕ) := {p | ∃ n : ℕ, p = {2 * n, 2 * n + 1}}
  let H : Hypergraph ℕ := ⟨Set.univ, P, fun _ _ ↦ Set.subset_univ _⟩
  have hPair : ∀ p ∈ P, p ⊆ V(H) ∧ p.ncard = 2 := by
    rintro _ ⟨n, rfl⟩
    exact ⟨Set.subset_univ _, Set.ncard_pair (by omega)⟩
  have hDisj : P.PairwiseDisjoint id := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    refine Set.disjoint_left.mpr fun x hxm hxn ↦ hne ?_
    simp only [id, Set.mem_insert_iff, Set.mem_singleton_iff] at hxm hxn
    have hmn : m = n := by omega
    rw [hmn]
  have hB : H.BreakerWins := BreakerWins.of_pairwiseDisjoint_pairs hDisj hPair fun e he ↦
    ⟨e, he, Set.Subset.rfl⟩
  refine ⟨H, Set.infinite_univ, ?_, hB, fun hM ↦ hM.not_breakerWins hB⟩
  rintro _ ⟨n, rfl⟩
  exact ⟨(Set.finite_singleton _).insert _, Set.ncard_pair (by omega)⟩

end Benchmarks

end Hypergraph
