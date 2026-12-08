module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.TotalDomination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PathNumber
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Domination Games, Total Domination Games, and Pass Variants on Simple Graphs

Reusable foundations for the Dominator–Staller domination game
($\gamma_{\mathrm{g}}(G)$, $\gamma_{\mathrm{g}}'(G)$) and total domination game
($\gamma_{\mathrm{tg}}(G)$, $\gamma_{\mathrm{tg}}'(G)$) on partially dominated graphs $G \mid A$,
Staller-pass and Dominator-pass variants, the Continuation Principle, the $\pm 1$ start-player
difference bound, fundamental sandwich bounds between domination, game domination, and Grundy
domination numbers (including $\gamma_{\mathrm{g}}(G) \le 2\gamma(G) - 1$ and
$\gamma_{\mathrm{tg}}(G) \le 2\gamma_{\mathrm{t}}(G) - 1$), and the canonical open
$1/2$-conjectures of Rall and Bujtás–Iršič–Klavžar. All theorems are proved under standard Lean
axioms.

## Main declarations

- **Partially dominated games & pass variants**: `SimpleGraph.gameLegalMoves`,
  `SimpleGraph.gameTotalLegalMoves`, `SimpleGraph.gameDominationNumberFrom`,
  `SimpleGraph.stallerGameDominationNumberFrom`, `SimpleGraph.gameDominationNumber`,
  `SimpleGraph.stallerGameDominationNumber`, `SimpleGraph.gameTotalDominationNumberFrom`,
  `SimpleGraph.stallerGameTotalDominationNumberFrom`, `SimpleGraph.gameTotalDominationNumber`,
  `SimpleGraph.stallerGameTotalDominationNumber`,
  `SimpleGraph.stallerPassGameDominationNumberFrom`,
  `SimpleGraph.stallerPassStallerGameDominationNumberFrom`,
  `SimpleGraph.dominatorPassGameDominationNumberFrom`,
  `SimpleGraph.dominatorPassStallerGameDominationNumberFrom`,
  `SimpleGraph.dominatorPassGameTotalDominationNumberFrom`,
  `SimpleGraph.dominatorPassStallerGameTotalDominationNumberFrom`.
- **Core theorems**: Continuation Principle (`*_anti`), start-player difference at most `1`
  (`abs_*_sub_*_le_one`), and fundamental bounds (`dominationNumber_le_gameDominationNumber`,
  `gameDominationNumber_le_grundyDominationNumber`,
  `gameDominationNumber_le_two_mul_dominationNumber_sub_one`,
  `stallerGameDominationNumber_le_two_mul_dominationNumber`, and total analogs).
- **Traceability & open conjectures**: `SimpleGraph.IsHamiltonian.isTraceable`,
  `SimpleGraph.isTraceable_top_fin_two_and_not_isHamiltonian`,
  `SimpleGraph.RallTraceableDominationGameConjecture`,
  `SimpleGraph.HalfMinDegreeDominationGameConjecture`.
-/

public section
namespace SimpleGraph

open PaperLib.SimpleGraph
section CovEngine
private inductive PassMode | none | staller | dominator

private def passBit : PassMode → Bool → ℕ
  | .staller, false => 1 | .dominator, true => 1 | _, _ => 0

private lemma attach_inf'_eq {α : Type*} (s : Finset α) (h' : s.attach.Nonempty) (hs : s.Nonempty)
    (f : α → ℕ) : (s.attach.inf' h' fun x ↦ f x.1) = s.inf' hs f :=
  le_antisymm (Finset.le_inf' hs _ fun v hv ↦ Finset.inf'_le _ (Finset.mem_attach _ ⟨v, hv⟩))
    (Finset.le_inf' h' _ fun x _ ↦ Finset.inf'_le _ x.2)

private lemma attach_sup'_eq {α : Type*} (s : Finset α) (h' : s.attach.Nonempty) (hs : s.Nonempty)
    (f : α → ℕ) : (s.attach.sup' h' fun x ↦ f x.1) = s.sup' hs f :=
  le_antisymm (Finset.sup'_le h' _ fun x _ ↦ Finset.le_sup' f x.2)
    (Finset.sup'_le hs _ fun v hv ↦
      Finset.le_sup' (fun x : {x // x ∈ s} ↦ f x.1) (Finset.mem_attach _ ⟨v, hv⟩))

private lemma inf'_map_equiv {α β : Type*} (e : α ≃ β) {s : Finset α} {t : Finset β}
    (hst : t = s.map e.toEmbedding) (hs : s.Nonempty) (ht : t.Nonempty)
    (f : α → ℕ) (g : β → ℕ) (hfg : ∀ x ∈ s, f x = g (e x)) : s.inf' hs f = t.inf' ht g :=
  le_antisymm
    (Finset.le_inf' ht _ fun w hw ↦ by
      have hv : e.symm w ∈ s := by rw [hst, Finset.mem_map_equiv] at hw; exact hw
      rw [← e.apply_symm_apply w, ← hfg _ hv]; exact Finset.inf'_le f hv)
    (Finset.le_inf' hs _ fun v hv ↦
      (hfg v hv).trans_ge (Finset.inf'_le g (hst ▸ Finset.mem_map_of_mem _ hv)))

private lemma sup'_map_equiv {α β : Type*} (e : α ≃ β) {s : Finset α} {t : Finset β}
    (hst : t = s.map e.toEmbedding) (hs : s.Nonempty) (ht : t.Nonempty)
    (f : α → ℕ) (g : β → ℕ) (hfg : ∀ x ∈ s, f x = g (e x)) : s.sup' hs f = t.sup' ht g :=
  le_antisymm
    (Finset.sup'_le hs _ fun v hv ↦
      (hfg v hv).trans_le (Finset.le_sup' g (hst ▸ Finset.mem_map_of_mem _ hv)))
    (Finset.sup'_le ht _ fun w hw ↦ by
      have hv : e.symm w ∈ s := by rw [hst, Finset.mem_map_equiv] at hw; exact hw
      rw [← e.apply_symm_apply w, ← hfg _ hv]; exact Finset.le_sup' f hv)

private def IsCovPlay {V : Type*} (cov : V → Set V) (A : Set V) : List V → Prop
  | [] => ∀ v : V, cov v ⊆ A
  | v :: L => ¬ cov v ⊆ A ∧ IsCovPlay cov (A ∪ cov v) L

private lemma isCovPlay_subset_biUnion {V : Type*} {cov : V → Set V} {A : Set V} {L : List V}
    (hL : IsCovPlay cov A L) (w : V) : cov w ⊆ A ∪ ⋃ x ∈ {x | x ∈ L}, cov x := by
  induction L generalizing A with
  | nil => simpa using hL w
  | cons v L' ih =>
    intro u hu; rcases ih hL.2 hu with (hA | hv) | hmem
    · exact Or.inl hA
    · exact Or.inr (Set.mem_biUnion (by simp) hv)
    · rw [Set.mem_iUnion₂] at hmem; obtain ⟨x, hx, hux⟩ := hmem
      refine Or.inr (Set.mem_biUnion ?_ hux)
      simp only [List.mem_cons, Set.mem_ofPred_eq] at hx ⊢; exact Or.inr hx

private lemma isCovPlay_footprint_nonempty {V : Type*} {cov : V → Set V} {A : Set V} {L : List V}
    (hL : IsCovPlay cov A L) (i : Fin L.length) :
    ∃ u ∈ cov L[i], u ∉ A ∧ ∀ j : Fin L.length, j < i → u ∉ cov L[j] := by
  induction L generalizing A with
  | nil => exact Fin.elim0 i
  | cons v L' ih =>
    rcases hL with ⟨hv, hL'⟩; rcases i with ⟨_ | k, hk⟩
    · obtain ⟨u, huv, huA⟩ := Set.not_subset.mp hv
      exact ⟨u, huv, huA, fun j hj ↦ absurd hj (by simp)⟩
    · obtain ⟨u, huk, huAv, hprev⟩ := ih hL' ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      refine ⟨u, huk, fun hA ↦ huAv (Or.inl hA), fun j hj ↦ ?_⟩
      rcases j with ⟨_ | m, hm⟩
      · exact fun huv ↦ huAv (Or.inr huv)
      · exact hprev ⟨m, Nat.lt_of_succ_lt_succ hm⟩ (Nat.lt_of_succ_lt_succ hj)

section FiniteCarrier

variable {V : Type*} [Fintype V]

private noncomputable def covUncovered (A : Set V) : Finset V := by
  classical exact Finset.univ.filter fun u ↦ u ∉ A

private noncomputable def covMeasure (A : Set V) : ℕ := (covUncovered A).card

private lemma mem_covUncovered {A : Set V} {u : V} : u ∈ covUncovered A ↔ u ∉ A := by
  classical simp [covUncovered]

private lemma covMeasure_lt_of_subset {A B : Set V} (hBA : B ⊆ A) {u : V}
    (huA : u ∈ A) (huB : u ∉ B) : covMeasure A < covMeasure B :=
  Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
    ⟨fun _ hx ↦ mem_covUncovered.mpr fun hB ↦ mem_covUncovered.mp hx (hBA hB),
      fun heq ↦ mem_covUncovered.mp (heq ▸ mem_covUncovered.mpr huB) huA⟩

private lemma covMeasure_union_lt {cov : V → Set V} {A : Set V} {v : V} (hv : ¬ cov v ⊆ A) :
    covMeasure (A ∪ cov v) < covMeasure A :=
  let ⟨_, huc, huA⟩ := Set.not_subset.mp hv
  covMeasure_lt_of_subset Set.subset_union_left (Or.inr huc) huA

private noncomputable def covLegal (cov : V → Set V) (A : Set V) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ ¬ cov v ⊆ A

private lemma mem_covLegal {cov : V → Set V} {A : Set V} {v : V} :
    v ∈ covLegal cov A ↔ ¬ cov v ⊆ A := by classical simp [covLegal]

private lemma covLegal_nonempty_iff {cov : V → Set V} {A : Set V} :
    (covLegal cov A).Nonempty ↔ ∃ v : V, ¬ cov v ⊆ A := by simp [Finset.Nonempty, mem_covLegal]

private noncomputable def covVal (m : PassMode) (cov : V → Set V) (turn : Bool) (A : Set V) : ℕ :=
  if h : (covLegal cov A).Nonempty then
    match m, turn with
    | .none, true =>
      (covLegal cov A).attach.inf' h.attach fun v ↦ 1 + covVal .none cov false (A ∪ cov v.1)
    | .none, false =>
      (covLegal cov A).attach.sup' h.attach fun v ↦ 1 + covVal .none cov true (A ∪ cov v.1)
    | .staller, true =>
      (covLegal cov A).attach.inf' h.attach fun v ↦ 1 + covVal .staller cov false (A ∪ cov v.1)
    | .staller, false =>
      max (covVal .staller cov true A)
        ((covLegal cov A).attach.sup' h.attach fun v ↦ 1 + covVal .staller cov true (A ∪ cov v.1))
    | .dominator, true =>
      min (covVal .dominator cov false A)
        ((covLegal cov A).attach.inf' h.attach fun v ↦
          1 + covVal .dominator cov false (A ∪ cov v.1))
    | .dominator, false =>
      (covLegal cov A).attach.sup' h.attach fun v ↦ 1 + covVal .dominator cov true (A ∪ cov v.1)
  else 0
termination_by 2 * covMeasure A + passBit m turn
decreasing_by
  all_goals simp only [passBit]; try have hlt := covMeasure_union_lt (mem_covLegal.mp v.2)
  all_goals omega

private lemma covVal_of_not_nonempty {m : PassMode} {cov : V → Set V} {turn : Bool} {A : Set V}
    (h : ¬ (covLegal cov A).Nonempty) : covVal m cov turn A = 0 := by
  rw [covVal]; simp only [h, ↓reduceDIte]

private lemma covVal_of_forall_subset {m : PassMode} {cov : V → Set V} {turn : Bool} {A : Set V}
    (hA : ∀ v, cov v ⊆ A) : covVal m cov turn A = 0 :=
  covVal_of_not_nonempty (by rw [covLegal_nonempty_iff]; push Not; exact hA)

private lemma covVal_none_true_ite (cov : V → Set V) (A : Set V) :
    covVal .none cov true A = if h : (covLegal cov A).Nonempty then
      (covLegal cov A).inf' h fun v ↦ 1 + covVal .none cov false (A ∪ cov v) else 0 := by
  rw [covVal]; split_ifs with h <;>
    [exact attach_inf'_eq _ _ h fun v ↦ 1 + covVal .none cov false (A ∪ cov v); rfl]

private lemma covVal_none_false_ite (cov : V → Set V) (A : Set V) :
    covVal .none cov false A = if h : (covLegal cov A).Nonempty then
      (covLegal cov A).sup' h fun v ↦ 1 + covVal .none cov true (A ∪ cov v) else 0 := by
  rw [covVal]; split_ifs with h <;>
    [exact attach_sup'_eq _ _ h fun v ↦ 1 + covVal .none cov true (A ∪ cov v); rfl]

private lemma covVal_staller_true_ite (cov : V → Set V) (A : Set V) :
    covVal .staller cov true A = if h : (covLegal cov A).Nonempty then
      (covLegal cov A).inf' h fun v ↦ 1 + covVal .staller cov false (A ∪ cov v) else 0 := by
  rw [covVal]; split_ifs with h <;>
    [exact attach_inf'_eq _ _ h fun v ↦ 1 + covVal .staller cov false (A ∪ cov v); rfl]

private lemma covVal_staller_false_ite (cov : V → Set V) (A : Set V) :
    covVal .staller cov false A = if h : (covLegal cov A).Nonempty then
      max (covVal .staller cov true A)
        ((covLegal cov A).sup' h fun v ↦ 1 + covVal .staller cov true (A ∪ cov v)) else 0 := by
  rw [covVal]; split_ifs with h <;> [exact congrArg (max _)
    (attach_sup'_eq _ _ h fun v ↦ 1 + covVal .staller cov true (A ∪ cov v)); rfl]

private lemma covVal_dominator_true_ite (cov : V → Set V) (A : Set V) :
    covVal .dominator cov true A = if h : (covLegal cov A).Nonempty then
      min (covVal .dominator cov false A)
        ((covLegal cov A).inf' h fun v ↦ 1 + covVal .dominator cov false (A ∪ cov v)) else 0 := by
  rw [covVal]; split_ifs with h <;> [exact congrArg (min _)
    (attach_inf'_eq _ _ h fun v ↦ 1 + covVal .dominator cov false (A ∪ cov v)); rfl]

private lemma covVal_dominator_false_ite (cov : V → Set V) (A : Set V) :
    covVal .dominator cov false A = if h : (covLegal cov A).Nonempty then
      (covLegal cov A).sup' h fun v ↦ 1 + covVal .dominator cov true (A ∪ cov v) else 0 := by
  rw [covVal]; split_ifs with h <;>
    [exact attach_sup'_eq _ _ h fun v ↦ 1 + covVal .dominator cov true (A ∪ cov v); rfl]

private lemma covVal_true_le_one_add {m : PassMode} {cov : V → Set V} {A : Set V} {v : V}
    (hv : ¬ cov v ⊆ A) : covVal m cov true A ≤ 1 + covVal m cov false (A ∪ cov v) := by
  have hm := mem_covLegal.mpr hv; have hne : (covLegal cov A).Nonempty := ⟨v, hm⟩
  cases m with
  | none => simp only [covVal_none_true_ite, hne, ↓reduceDIte]; exact Finset.inf'_le _ hm
  | staller => simp only [covVal_staller_true_ite, hne, ↓reduceDIte]; exact Finset.inf'_le _ hm
  | dominator =>
    simp only [covVal_dominator_true_ite, hne, ↓reduceDIte]
    exact (min_le_right _ _).trans (Finset.inf'_le _ hm)

private lemma one_add_le_covVal_false {m : PassMode} {cov : V → Set V} {A : Set V} {v : V}
    (hv : ¬ cov v ⊆ A) : 1 + covVal m cov true (A ∪ cov v) ≤ covVal m cov false A := by
  have hm := mem_covLegal.mpr hv; have hne : (covLegal cov A).Nonempty := ⟨v, hm⟩
  cases m with
  | none =>
    simp only [covVal_none_false_ite, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun w ↦ 1 + covVal .none cov true (A ∪ cov w)) hm
  | staller =>
    simp only [covVal_staller_false_ite, hne, ↓reduceDIte]
    exact (Finset.le_sup' (fun w ↦ 1 + covVal .staller cov true (A ∪ cov w)) hm).trans
      (le_max_right _ _)
  | dominator =>
    simp only [covVal_dominator_false_ite, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun w ↦ 1 + covVal .dominator cov true (A ∪ cov w)) hm

private lemma covVal_staller_true_le_false (cov : V → Set V) (A : Set V) :
    covVal .staller cov true A ≤ covVal .staller cov false A := by
  rw [covVal_staller_false_ite]; split_ifs with h
  · exact le_max_left _ _
  · simp [covVal_of_not_nonempty h]

private lemma covVal_dominator_true_le_false (cov : V → Set V) (A : Set V) :
    covVal .dominator cov true A ≤ covVal .dominator cov false A := by
  rw [covVal_dominator_true_ite]; split_ifs with h
  · exact min_le_left _ _
  · simp [covVal_of_not_nonempty h]

private lemma exists_covLegal_inf' {cov : V → Set V} {A : Set V} (hne : (covLegal cov A).Nonempty)
    (f : V → ℕ) : ∃ v, ¬ cov v ⊆ A ∧ (covLegal cov A).inf' hne f = f v :=
  let ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf' hne f; ⟨v, mem_covLegal.mp hv, heq⟩

private lemma exists_covLegal_sup' {cov : V → Set V} {A : Set V} (hne : (covLegal cov A).Nonempty)
    (f : V → ℕ) : ∃ v, ¬ cov v ⊆ A ∧ (covLegal cov A).sup' hne f = f v :=
  let ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup' hne f; ⟨v, mem_covLegal.mp hv, heq⟩

private lemma exists_covVal_none_true {cov : V → Set V} {A : Set V} (h : ∃ v, ¬ cov v ⊆ A) :
    ∃ v, ¬ cov v ⊆ A ∧ covVal .none cov true A = 1 + covVal .none cov false (A ∪ cov v) := by
  have hne := covLegal_nonempty_iff.mpr h; simp only [covVal_none_true_ite, hne, ↓reduceDIte]
  exact exists_covLegal_inf' hne _

private lemma exists_covVal_none_false {cov : V → Set V} {A : Set V} (h : ∃ v, ¬ cov v ⊆ A) :
    ∃ v, ¬ cov v ⊆ A ∧ covVal .none cov false A = 1 + covVal .none cov true (A ∪ cov v) := by
  have hne := covLegal_nonempty_iff.mpr h; simp only [covVal_none_false_ite, hne, ↓reduceDIte]
  exact exists_covLegal_sup' hne _

private lemma exists_covVal_staller_true {cov : V → Set V} {A : Set V} (h : ∃ v, ¬ cov v ⊆ A) :
    ∃ v, ¬ cov v ⊆ A ∧ covVal .staller cov true A = 1 + covVal .staller cov false (A ∪ cov v) := by
  have hne := covLegal_nonempty_iff.mpr h; simp only [covVal_staller_true_ite, hne, ↓reduceDIte]
  exact exists_covLegal_inf' hne _

private lemma eq_or_exists_covVal_staller_false {cov : V → Set V} {A : Set V}
    (h : ∃ v, ¬ cov v ⊆ A) : covVal .staller cov false A = covVal .staller cov true A ∨
      ∃ v, ¬ cov v ⊆ A ∧
        covVal .staller cov false A = 1 + covVal .staller cov true (A ∪ cov v) := by
  have hne := covLegal_nonempty_iff.mpr h; simp only [covVal_staller_false_ite, hne, ↓reduceDIte]
  rcases max_choice (covVal .staller cov true A)
    ((covLegal cov A).sup' hne fun w ↦ 1 + covVal .staller cov true (A ∪ cov w)) with hm | hm
  · exact Or.inl hm
  · obtain ⟨v, hv, heq⟩ := exists_covLegal_sup' hne
      fun w ↦ 1 + covVal .staller cov true (A ∪ cov w)
    exact Or.inr ⟨v, hv, hm.trans heq⟩

private lemma eq_or_exists_covVal_dominator_true {cov : V → Set V} {A : Set V}
    (h : ∃ v, ¬ cov v ⊆ A) : covVal .dominator cov true A = covVal .dominator cov false A ∨
      ∃ v, ¬ cov v ⊆ A ∧
        covVal .dominator cov true A = 1 + covVal .dominator cov false (A ∪ cov v) := by
  have hne := covLegal_nonempty_iff.mpr h; simp only [covVal_dominator_true_ite, hne, ↓reduceDIte]
  rcases min_choice (covVal .dominator cov false A)
    ((covLegal cov A).inf' hne fun w ↦ 1 + covVal .dominator cov false (A ∪ cov w)) with hm | hm
  · exact Or.inl hm
  · obtain ⟨v, hv, heq⟩ := exists_covLegal_inf' hne
      fun w ↦ 1 + covVal .dominator cov false (A ∪ cov w)
    exact Or.inr ⟨v, hv, hm.trans heq⟩

private lemma exists_covVal_dominator_false {cov : V → Set V} {A : Set V} (h : ∃ v, ¬ cov v ⊆ A) :
    ∃ v, ¬ cov v ⊆ A ∧
      covVal .dominator cov false A = 1 + covVal .dominator cov true (A ∪ cov v) := by
  have hne := covLegal_nonempty_iff.mpr h; simp only [covVal_dominator_false_ite, hne, ↓reduceDIte]
  exact exists_covLegal_sup' hne _

private lemma covVal_eq_zero_iff {m : PassMode} {cov : V → Set V} {turn : Bool} {A : Set V} :
    covVal m cov turn A = 0 ↔ ∀ v, cov v ⊆ A := by
  refine ⟨fun h0 ↦ ?_, covVal_of_forall_subset⟩
  by_contra hnot; push Not at hnot; obtain ⟨v, hv⟩ := hnot
  cases m with
  | none =>
    cases turn
    · have := one_add_le_covVal_false (m := .none) hv; omega
    · obtain ⟨_, _, heq⟩ := exists_covVal_none_true ⟨v, hv⟩; omega
  | staller =>
    obtain ⟨_, _, heq⟩ := exists_covVal_staller_true ⟨v, hv⟩
    cases turn <;> [have := covVal_staller_true_le_false cov A; skip] <;> omega
  | dominator =>
    have hs := one_add_le_covVal_false (m := .dominator) hv
    cases turn
    · omega
    · rcases eq_or_exists_covVal_dominator_true ⟨v, hv⟩ with hp | ⟨_, _, hm⟩ <;> omega

private lemma covVal_dominator_le_none (cov : V → Set V) (turn : Bool) (A : Set V) :
    covVal .dominator cov turn A ≤ covVal .none cov turn A := by
  suffices ∀ n A turn, covMeasure A = n →
      covVal .dominator cov turn A ≤ covVal .none cov turn A from this _ A turn rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A turn hmeas; by_cases hne : (covLegal cov A).Nonempty
  · cases turn
    · simp only [covVal_dominator_false_ite, covVal_none_false_ite, hne, ↓reduceDIte]
      exact Finset.sup'_le hne _ fun v hv ↦ (Nat.add_le_add_left
        (ih _ (hmeas ▸ covMeasure_union_lt (mem_covLegal.mp hv)) _ true rfl) 1).trans
        (Finset.le_sup' (fun w ↦ 1 + covVal .none cov true (A ∪ cov w)) hv)
    · simp only [covVal_dominator_true_ite, covVal_none_true_ite, hne, ↓reduceDIte]
      exact (min_le_right _ _).trans (Finset.le_inf' hne _ fun v hv ↦ (Finset.inf'_le _ hv).trans
        (Nat.add_le_add_left (ih _ (hmeas ▸ covMeasure_union_lt (mem_covLegal.mp hv)) _ false rfl)
          1))
  · simp [covVal_of_not_nonempty hne]

private lemma covVal_none_le_staller (cov : V → Set V) (turn : Bool) (A : Set V) :
    covVal .none cov turn A ≤ covVal .staller cov turn A := by
  suffices ∀ n A turn, covMeasure A = n →
      covVal .none cov turn A ≤ covVal .staller cov turn A from this _ A turn rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A turn hmeas; by_cases hne : (covLegal cov A).Nonempty
  · cases turn
    · simp only [covVal_none_false_ite, covVal_staller_false_ite, hne, ↓reduceDIte]
      exact (Finset.sup'_le hne _ fun v hv ↦ (Nat.add_le_add_left
        (ih _ (hmeas ▸ covMeasure_union_lt (mem_covLegal.mp hv)) _ true rfl) 1).trans
        (Finset.le_sup' (fun w ↦ 1 + covVal .staller cov true (A ∪ cov w)) hv)).trans
        (le_max_right _ _)
    · simp only [covVal_none_true_ite, covVal_staller_true_ite, hne, ↓reduceDIte]
      exact Finset.le_inf' hne _ fun v hv ↦ (Finset.inf'_le _ hv).trans
        (Nat.add_le_add_left (ih _ (hmeas ▸ covMeasure_union_lt (mem_covLegal.mp hv)) _ false rfl)
          1)
  · simp [covVal_of_not_nonempty hne]

private lemma covVal_none_anti_and_diff (cov : V → Set V) :
    ∀ n : ℕ, ((∀ A B : Set V, covMeasure B = n → B ⊆ A →
        covVal .none cov true A ≤ covVal .none cov true B ∧
        covVal .none cov false A ≤ covVal .none cov false B) ∧
      (∀ A : Set V, covMeasure A = n →
        covVal .none cov true A ≤ covVal .none cov false A + 1 ∧
        covVal .none cov false A ≤ covVal .none cov true A + 1)) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  have hDiff : ∀ A : Set V, covMeasure A = n →
      covVal .none cov true A ≤ covVal .none cov false A + 1 ∧
      covVal .none cov false A ≤ covVal .none cov true A + 1 := fun A hmeas ↦ by
    by_cases hex : ∃ v, ¬ cov v ⊆ A
    · obtain ⟨v, hv, hSv⟩ := exists_covVal_none_false hex
      obtain ⟨w, hw, hDw⟩ := exists_covVal_none_true hex
      have hlt_v : covMeasure (A ∪ cov v) < n := hmeas ▸ covMeasure_union_lt hv
      have hlt_w : covMeasure (A ∪ cov w) < n := hmeas ▸ covMeasure_union_lt hw
      refine ⟨?_, ?_⟩
      · have h1 := covVal_true_le_one_add (m := .none) hv
        have h2 := (ih _ hlt_v).2 (A ∪ cov v) rfl |>.2; omega
      · by_cases hwv : ¬ cov w ⊆ A ∪ cov v
        · have h1 := covVal_true_le_one_add (m := .none) hwv
          have hsub : A ∪ cov w ⊆ (A ∪ cov v) ∪ cov w :=
            fun _ hx ↦ hx.elim (fun hA ↦ Or.inl (Or.inl hA)) Or.inr
          have h2 := (ih _ hlt_w).1 _ (A ∪ cov w) rfl hsub |>.2; omega
        · push Not at hwv
          have hsub : A ∪ cov w ⊆ A ∪ cov v := Set.union_subset Set.subset_union_left hwv
          have h1 := (ih _ hlt_w).1 (A ∪ cov v) (A ∪ cov w) rfl hsub |>.1
          have h2 := (ih _ hlt_w).2 (A ∪ cov w) rfl |>.1; omega
    · push Not at hex; simp [covVal_of_forall_subset hex]
  refine ⟨fun A B hmeas hBA ↦ ?_, hDiff⟩
  by_cases hexA : ∃ v, ¬ cov v ⊆ A
  · have hexB : ∃ v, ¬ cov v ⊆ B := let ⟨v, hv⟩ := hexA; ⟨v, fun hs ↦ hv (hs.trans hBA)⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨w, hwB, hDB⟩ := exists_covVal_none_true hexB
      have hlt_w : covMeasure (B ∪ cov w) < n := hmeas ▸ covMeasure_union_lt hwB
      by_cases hwA : ¬ cov w ⊆ A
      · have h1 := covVal_true_le_one_add (m := .none) hwA
        have h2 := (ih _ hlt_w).1 (A ∪ cov w) (B ∪ cov w) rfl
          (Set.union_subset_union_left _ hBA) |>.2; omega
      · push Not at hwA; obtain ⟨_, huw, huB⟩ := Set.not_subset.mp hwB
        have hlt_A : covMeasure A < n := hmeas ▸ covMeasure_lt_of_subset hBA (hwA huw) huB
        have h1 := (ih _ hlt_w).1 A (B ∪ cov w) rfl (Set.union_subset hBA hwA) |>.2
        have h2 := (ih _ hlt_A).2 A rfl |>.1; omega
    · obtain ⟨v, hvA, hSA⟩ := exists_covVal_none_false hexA
      have hvB : ¬ cov v ⊆ B := fun hs ↦ hvA (hs.trans hBA)
      have h1 := one_add_le_covVal_false (m := .none) hvB
      have h2 := (ih _ (hmeas ▸ covMeasure_union_lt hvB)).1 (A ∪ cov v) (B ∪ cov v) rfl
        (Set.union_subset_union_left _ hBA) |>.1; omega
  · push Not at hexA; simp [covVal_of_forall_subset hexA]

private lemma covVal_anti {m : PassMode} {cov : V → Set V} {turn : Bool} {A B : Set V}
    (hBA : B ⊆ A) : covVal m cov turn A ≤ covVal m cov turn B := by
  suffices ∀ n A B, covMeasure B = n → B ⊆ A →
      (covVal .staller cov true A ≤ covVal .staller cov true B ∧
       covVal .staller cov false A ≤ covVal .staller cov false B) ∧
      (covVal .dominator cov true A ≤ covVal .dominator cov true B ∧
       covVal .dominator cov false A ≤ covVal .dominator cov false B) by
    cases m with
    | none =>
      have h := (covVal_none_anti_and_diff cov (covMeasure B)).1 A B rfl hBA
      cases turn <;> [exact h.2; exact h.1]
    | staller =>
      have h := (this (covMeasure B) A B rfl hBA).1; cases turn <;> [exact h.2; exact h.1]
    | dominator =>
      have h := (this (covMeasure B) A B rfl hBA).2; cases turn <;> [exact h.2; exact h.1]
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A B hmeas hBA
  by_cases hexA : ∃ v, ¬ cov v ⊆ A
  · have hexB : ∃ v, ¬ cov v ⊆ B := let ⟨v, hv⟩ := hexA; ⟨v, fun hs ↦ hv (hs.trans hBA)⟩
    have hSpD : covVal .staller cov true A ≤ covVal .staller cov true B := by
      obtain ⟨w, hwB, hDB⟩ := exists_covVal_staller_true hexB
      have hlt := hmeas ▸ covMeasure_union_lt hwB
      by_cases hwA : ¬ cov w ⊆ A
      · have h1 := covVal_true_le_one_add (m := .staller) hwA
        have h2 := (ih _ hlt (A ∪ cov w) (B ∪ cov w) rfl
          (Set.union_subset_union_left _ hBA)).1.2; omega
      · push Not at hwA; have h1 := covVal_staller_true_le_false cov A
        have h2 := (ih _ hlt A (B ∪ cov w) rfl (Set.union_subset hBA hwA)).1.2; omega
    have hDpS : covVal .dominator cov false A ≤ covVal .dominator cov false B := by
      obtain ⟨v, hvA, hSA⟩ := exists_covVal_dominator_false hexA
      have hvB : ¬ cov v ⊆ B := fun hs ↦ hvA (hs.trans hBA)
      have h1 := one_add_le_covVal_false (m := .dominator) hvB
      have h2 := (ih _ (hmeas ▸ covMeasure_union_lt hvB) (A ∪ cov v) (B ∪ cov v) rfl
        (Set.union_subset_union_left _ hBA)).2.1; omega
    refine ⟨⟨hSpD, ?_⟩, ⟨?_, hDpS⟩⟩
    · rcases eq_or_exists_covVal_staller_false hexA with hp | ⟨v, hvA, hSA⟩
      · exact hp.trans_le (hSpD.trans (covVal_staller_true_le_false cov B))
      · have hvB : ¬ cov v ⊆ B := fun hs ↦ hvA (hs.trans hBA)
        have h1 := one_add_le_covVal_false (m := .staller) hvB
        have h2 := (ih _ (hmeas ▸ covMeasure_union_lt hvB) (A ∪ cov v) (B ∪ cov v) rfl
          (Set.union_subset_union_left _ hBA)).1.1; omega
    · rcases eq_or_exists_covVal_dominator_true hexB with hp | ⟨w, hwB, hDB⟩
      · exact (covVal_dominator_true_le_false cov A).trans (hDpS.trans_eq hp.symm)
      · have hlt := hmeas ▸ covMeasure_union_lt hwB
        by_cases hwA : ¬ cov w ⊆ A
        · have h1 := covVal_true_le_one_add (m := .dominator) hwA
          have h2 := (ih _ hlt (A ∪ cov w) (B ∪ cov w) rfl
            (Set.union_subset_union_left _ hBA)).2.2; omega
        · push Not at hwA; have h1 := covVal_dominator_true_le_false cov A
          have h2 := (ih _ hlt A (B ∪ cov w) rfl (Set.union_subset hBA hwA)).2.2; omega
  · push Not at hexA; simp [covVal_of_forall_subset hexA]

private lemma covVal_none_true_le_false_add_one (cov : V → Set V) (A : Set V) :
    covVal .none cov true A ≤ covVal .none cov false A + 1 :=
  (covVal_none_anti_and_diff cov (covMeasure A)).2 A rfl |>.1

private lemma covVal_none_false_le_true_add_one (cov : V → Set V) (A : Set V) :
    covVal .none cov false A ≤ covVal .none cov true A + 1 :=
  (covVal_none_anti_and_diff cov (covMeasure A)).2 A rfl |>.2

private lemma abs_covVal_none_sub_le_one (cov : V → Set V) (A : Set V) :
    |(covVal .none cov true A : ℤ) - (covVal .none cov false A : ℤ)| ≤ 1 := by
  have h1 := covVal_none_true_le_false_add_one cov A
  have h2 := covVal_none_false_le_true_add_one cov A
  rw [abs_le]; omega

private lemma exists_isCovPlay_length_eq (cov : V → Set V) (turn : Bool) (A : Set V) :
    ∃ L : List V, IsCovPlay cov A L ∧ L.length = covVal .none cov turn A := by
  suffices ∀ n A turn, covMeasure A = n →
      ∃ L : List V, IsCovPlay cov A L ∧ L.length = covVal .none cov turn A from this _ A turn rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A turn hmeas; by_cases hex : ∃ v, ¬ cov v ⊆ A
  · cases turn
    · obtain ⟨v, hv, heq⟩ := exists_covVal_none_false hex
      obtain ⟨L, hL, hlen⟩ := ih _ (hmeas ▸ covMeasure_union_lt hv) (A ∪ cov v) true rfl
      exact ⟨v :: L, ⟨hv, hL⟩, by simp [heq, hlen, add_comm]⟩
    · obtain ⟨v, hv, heq⟩ := exists_covVal_none_true hex
      obtain ⟨L, hL, hlen⟩ := ih _ (hmeas ▸ covMeasure_union_lt hv) (A ∪ cov v) false rfl
      exact ⟨v :: L, ⟨hv, hL⟩, by simp [heq, hlen, add_comm]⟩
  · push Not at hex; exact ⟨[], hex, (covVal_of_forall_subset hex).symm⟩

private lemma covVal_none_le_two_mul_card {cov : V → Set V} {S : Finset V}
    (hcov : ∀ w : V, cov w ⊆ ⋃ x ∈ (S : Set V), cov x) :
    covVal .none cov true ∅ ≤ 2 * S.card - 1 ∧ covVal .none cov false ∅ ≤ 2 * S.card := by
  classical
  let rem : Set V → Finset V := fun A ↦ S.filter fun x ↦ ¬ cov x ⊆ A
  have hrem_zero : ∀ {A : Set V}, rem A = ∅ → ∀ w : V, cov w ⊆ A := fun {A} h0 w u huw ↦ by
    obtain ⟨x, hxS, hux⟩ := Set.mem_iUnion₂.mp (hcov w huw)
    by_contra huA
    exact Finset.notMem_empty x (h0 ▸ Finset.mem_filter.mpr ⟨hxS, fun hs ↦ huA (hs hux)⟩)
  suffices ∀ n A, covMeasure A = n →
      covVal .none cov true A ≤ 2 * (rem A).card - 1 ∧
        covVal .none cov false A ≤ 2 * (rem A).card by
    have h0 := this _ ∅ rfl; have hle : (rem ∅).card ≤ S.card := Finset.card_filter_le _ _
    exact ⟨h0.1.trans (by omega), h0.2.trans (by omega)⟩
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A hmeas; by_cases hne : (rem A).Nonempty
  · have hpos : 1 ≤ (rem A).card := Finset.card_pos.mpr hne
    refine ⟨?_, ?_⟩
    · obtain ⟨u, hu⟩ := hne; have huS := Finset.mem_filter.mp hu
      have hstep := covVal_true_le_one_add (m := .none) huS.2
      have hsub : rem (A ∪ cov u) ⊆ (rem A).erase u := fun x hx ↦ by
        have hx' := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨fun hxu ↦ hx'.2 (hxu ▸ Set.subset_union_right),
          Finset.mem_filter.mpr ⟨hx'.1, fun hs ↦ hx'.2 (hs.trans Set.subset_union_left)⟩⟩
      have hcard : (rem (A ∪ cov u)).card ≤ (rem A).card - 1 :=
        (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem hu])
      have hih := (ih _ (hmeas ▸ covMeasure_union_lt huS.2) (A ∪ cov u) rfl).2; omega
    · by_cases hex : ∃ v, ¬ cov v ⊆ A
      · obtain ⟨v, hv, hSv⟩ := exists_covVal_none_false hex
        have hlt : covMeasure (A ∪ cov v) < n := hmeas ▸ covMeasure_union_lt hv
        have hcard : (rem (A ∪ cov v)).card ≤ (rem A).card := Finset.card_le_card fun x hx ↦ by
          have hx' := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨hx'.1, fun hs ↦ hx'.2 (hs.trans Set.subset_union_left)⟩
        by_cases hrem' : (rem (A ∪ cov v)).Nonempty
        · have hpos' : 1 ≤ (rem (A ∪ cov v)).card := Finset.card_pos.mpr hrem'
          have hih := (ih _ hlt (A ∪ cov v) rfl).1; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hrem'
          rw [hSv, covVal_of_forall_subset (hrem_zero hrem')]; omega
      · push Not at hex; simp [covVal_of_forall_subset hex]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [covVal_of_forall_subset (hrem_zero hne)]

end FiniteCarrier

private lemma covVal_eq_of_equiv {V W : Type*} [Fintype V] [Fintype W] (m : PassMode)
    {cov₁ : V → Set V} {cov₂ : W → Set W} (e : V ≃ W) (he : ∀ v, e '' cov₁ v = cov₂ (e v))
    (turn : Bool) (A : Set V) : covVal m cov₁ turn A = covVal m cov₂ turn (e '' A) := by
  have hmap : ∀ B : Set V, covLegal cov₂ (e '' B) = (covLegal cov₁ B).map e.toEmbedding := by
    intro B; ext w; simp only [mem_covLegal, Finset.mem_map_equiv]
    rw [← e.apply_symm_apply w, ← he (e.symm w), Set.image_subset_image_iff e.injective,
      e.apply_symm_apply]
  suffices ∀ n A, covMeasure A = n →
      covVal m cov₁ true A = covVal m cov₂ true (e '' A) ∧
      covVal m cov₁ false A = covVal m cov₂ false (e '' A) by
    have h := this _ A rfl; cases turn <;> [exact h.2; exact h.1]
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro A hmeas; by_cases hne : (covLegal cov₁ A).Nonempty
  · have hne₂ : (covLegal cov₂ (e '' A)).Nonempty := (hmap A) ▸ hne.map
    have hstep : ∀ b v, v ∈ covLegal cov₁ A →
        1 + covVal m cov₁ b (A ∪ cov₁ v) = 1 + covVal m cov₂ b (e '' A ∪ cov₂ (e v)) := by
      intro b v hv
      have hi := ih _ (hmeas ▸ covMeasure_union_lt (mem_covLegal.mp hv)) (A ∪ cov₁ v) rfl
      rw [← he v, ← Set.image_union]; cases b <;> [exact congrArg (1 + ·) hi.2;
        exact congrArg (1 + ·) hi.1]
    cases m with
    | none =>
      exact ⟨by simp only [covVal_none_true_ite, hne, hne₂, ↓reduceDIte]
                exact inf'_map_equiv e (hmap A) hne hne₂ _ _ (hstep false),
             by simp only [covVal_none_false_ite, hne, hne₂, ↓reduceDIte]
                exact sup'_map_equiv e (hmap A) hne hne₂ _ _ (hstep true)⟩
    | staller =>
      have hD : covVal .staller cov₁ true A = covVal .staller cov₂ true (e '' A) := by
        simp only [covVal_staller_true_ite, hne, hne₂, ↓reduceDIte]
        exact inf'_map_equiv e (hmap A) hne hne₂ _ _ (hstep false)
      refine ⟨hD, ?_⟩; simp only [covVal_staller_false_ite, hne, hne₂, ↓reduceDIte, hD]
      exact congrArg (max _) (sup'_map_equiv e (hmap A) hne hne₂ _ _ (hstep true))
    | dominator =>
      have hS : covVal .dominator cov₁ false A = covVal .dominator cov₂ false (e '' A) := by
        simp only [covVal_dominator_false_ite, hne, hne₂, ↓reduceDIte]
        exact sup'_map_equiv e (hmap A) hne hne₂ _ _ (hstep true)
      refine ⟨?_, hS⟩; simp only [covVal_dominator_true_ite, hne, hne₂, ↓reduceDIte, hS]
      exact congrArg (min _) (inf'_map_equiv e (hmap A) hne hne₂ _ _ (hstep false))
  · have hne₂ : ¬ (covLegal cov₂ (e '' A)).Nonempty := by rw [hmap A]; simpa using hne
    exact ⟨by simp [covVal_of_not_nonempty hne, covVal_of_not_nonempty hne₂],
           by simp [covVal_of_not_nonempty hne, covVal_of_not_nonempty hne₂]⟩

private lemma iso_image_neighborSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : e '' G.neighborSet v = H.neighborSet (e v) := by
  ext w; exact ⟨fun ⟨_, hu, hwu⟩ ↦ hwu ▸ (by simpa [mem_neighborSet, e.map_rel_iff] using hu),
    fun hw ↦ ⟨e.symm w, by simpa [mem_neighborSet, ← e.map_rel_iff] using hw, e.apply_symm_apply w⟩⟩

private lemma forall_closedNeighborSet_subset_iff {V : Type*} {G : SimpleGraph V} {A : Set V} :
    (∀ v : V, G.closedNeighborSet v ⊆ A) ↔ A = Set.univ :=
  ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun v ↦ h v (G.self_mem_closedNeighborSet v),
    fun h _ ↦ h ▸ Set.subset_univ _⟩

private lemma exists_not_closedNeighborSet_subset_iff {V : Type*} {G : SimpleGraph V} {A : Set V} :
    (∃ v : V, ¬ G.closedNeighborSet v ⊆ A) ↔ A ≠ Set.univ := by
  rw [ne_eq, ← forall_closedNeighborSet_subset_iff, not_forall]

end CovEngine

/-! ### 1. Partially Dominated Domination Games, Total Domination Games, and Pass Variants -/

section PartiallyDominatedGames
section SingleGraph
variable {V : Type*} [Fintype V]
/-- Finset of legal domination-game moves on `G | A`: vertices `v` with $N[v] \not\subseteq A$. -/
noncomputable def gameLegalMoves (G : SimpleGraph V) (A : Set V) : Finset V :=
  covLegal G.closedNeighborSet A

@[simp, grind =] lemma mem_gameLegalMoves (G : SimpleGraph V) (A : Set V) (v : V) :
    v ∈ G.gameLegalMoves A ↔ ¬ G.closedNeighborSet v ⊆ A := mem_covLegal

/-- Finset of legal total-domination-game moves on `G | A`: vertices `v` with
$N(v) \not\subseteq A$. -/
noncomputable def gameTotalLegalMoves (G : SimpleGraph V) (A : Set V) : Finset V :=
  covLegal G.neighborSet A

@[simp, grind =] lemma mem_gameTotalLegalMoves (G : SimpleGraph V) (A : Set V) (v : V) :
    v ∈ G.gameTotalLegalMoves A ↔ ¬ G.neighborSet v ⊆ A := mem_covLegal

/-- The **Dominator-start game domination number** $\gamma_{\mathrm{g}}(G \mid A)$ on `G | A`. -/
noncomputable def gameDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .none G.closedNeighborSet true A

/-- The **Staller-start game domination number** $\gamma_{\mathrm{g}}'(G \mid A)$ on `G | A`. -/
noncomputable def stallerGameDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .none G.closedNeighborSet false A

/-- The **game domination number** $\gamma_{\mathrm{g}}(G) = \gamma_{\mathrm{g}}(G \mid \emptyset)$.
-/
@[expose] noncomputable def gameDominationNumber (G : SimpleGraph V) : ℕ :=
  G.gameDominationNumberFrom ∅

/-- The **Staller-start game domination number**
$\gamma_{\mathrm{g}}'(G) = \gamma_{\mathrm{g}}'(G \mid \emptyset)$. -/
@[expose] noncomputable def stallerGameDominationNumber (G : SimpleGraph V) : ℕ :=
  G.stallerGameDominationNumberFrom ∅

/-- The **Dominator-start game total domination number** $\gamma_{\mathrm{tg}}(G \mid A)$ on
`G | A`. -/
noncomputable def gameTotalDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .none G.neighborSet true A

/-- The **Staller-start game total domination number** $\gamma_{\mathrm{tg}}'(G \mid A)$ on `G | A`.
-/
noncomputable def stallerGameTotalDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .none G.neighborSet false A

/-- The **game total domination number**
$\gamma_{\mathrm{tg}}(G) = \gamma_{\mathrm{tg}}(G \mid \emptyset)$. -/
@[expose] noncomputable def gameTotalDominationNumber (G : SimpleGraph V) : ℕ :=
  G.gameTotalDominationNumberFrom ∅

/-- The **Staller-start game total domination number**
$\gamma_{\mathrm{tg}}'(G) = \gamma_{\mathrm{tg}}'(G \mid \emptyset)$. -/
@[expose] noncomputable def stallerGameTotalDominationNumber (G : SimpleGraph V) : ℕ :=
  G.stallerGameTotalDominationNumberFrom ∅

/-- Dominator-start value of the **Staller-pass** domination game on `G | A`. -/
noncomputable def stallerPassGameDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .staller G.closedNeighborSet true A

/-- Staller-start value of the **Staller-pass** domination game on `G | A`. -/
noncomputable def stallerPassStallerGameDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .staller G.closedNeighborSet false A

/-- Dominator-start value of the **Dominator-pass** domination game on `G | A`. -/
noncomputable def dominatorPassGameDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .dominator G.closedNeighborSet true A

/-- Staller-start value of the **Dominator-pass** domination game on `G | A`. -/
noncomputable def dominatorPassStallerGameDominationNumberFrom (G : SimpleGraph V)
    (A : Set V) : ℕ := covVal .dominator G.closedNeighborSet false A

/-- Dominator-start value of the **Dominator-pass** total domination game on `G | A`. -/
noncomputable def dominatorPassGameTotalDominationNumberFrom (G : SimpleGraph V) (A : Set V) : ℕ :=
  covVal .dominator G.neighborSet true A

/-- Staller-start value of the **Dominator-pass** total domination game on `G | A`. -/
noncomputable def dominatorPassStallerGameTotalDominationNumberFrom (G : SimpleGraph V)
    (A : Set V) : ℕ := covVal .dominator G.neighborSet false A

lemma gameDominationNumber_def (G : SimpleGraph V) :
    G.gameDominationNumber = G.gameDominationNumberFrom ∅ := rfl

lemma stallerGameDominationNumber_def (G : SimpleGraph V) :
    G.stallerGameDominationNumber = G.stallerGameDominationNumberFrom ∅ := rfl

lemma gameTotalDominationNumber_def (G : SimpleGraph V) :
    G.gameTotalDominationNumber = G.gameTotalDominationNumberFrom ∅ := rfl

lemma stallerGameTotalDominationNumber_def (G : SimpleGraph V) :
    G.stallerGameTotalDominationNumber = G.stallerGameTotalDominationNumberFrom ∅ := rfl

lemma gameDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.gameDominationNumberFrom A = if h : (G.gameLegalMoves A).Nonempty then
      (G.gameLegalMoves A).inf' h fun v ↦
        1 + G.stallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) else 0 :=
  covVal_none_true_ite G.closedNeighborSet A

lemma stallerGameDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.stallerGameDominationNumberFrom A = if h : (G.gameLegalMoves A).Nonempty then
      (G.gameLegalMoves A).sup' h fun v ↦
        1 + G.gameDominationNumberFrom (A ∪ G.closedNeighborSet v) else 0 :=
  covVal_none_false_ite G.closedNeighborSet A

lemma gameTotalDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.gameTotalDominationNumberFrom A = if h : (G.gameTotalLegalMoves A).Nonempty then
      (G.gameTotalLegalMoves A).inf' h fun v ↦
        1 + G.stallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v) else 0 :=
  covVal_none_true_ite G.neighborSet A

lemma stallerGameTotalDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.stallerGameTotalDominationNumberFrom A = if h : (G.gameTotalLegalMoves A).Nonempty then
      (G.gameTotalLegalMoves A).sup' h fun v ↦
        1 + G.gameTotalDominationNumberFrom (A ∪ G.neighborSet v) else 0 :=
  covVal_none_false_ite G.neighborSet A

lemma stallerPassGameDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.stallerPassGameDominationNumberFrom A = if h : (G.gameLegalMoves A).Nonempty then
      (G.gameLegalMoves A).inf' h fun v ↦
        1 + G.stallerPassStallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) else 0 :=
  covVal_staller_true_ite G.closedNeighborSet A

lemma stallerPassStallerGameDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.stallerPassStallerGameDominationNumberFrom A = if h : (G.gameLegalMoves A).Nonempty then
      max (G.stallerPassGameDominationNumberFrom A) ((G.gameLegalMoves A).sup' h fun v ↦
        1 + G.stallerPassGameDominationNumberFrom (A ∪ G.closedNeighborSet v)) else 0 :=
  covVal_staller_false_ite G.closedNeighborSet A

lemma dominatorPassGameDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassGameDominationNumberFrom A = if h : (G.gameLegalMoves A).Nonempty then
      min (G.dominatorPassStallerGameDominationNumberFrom A) ((G.gameLegalMoves A).inf' h fun v ↦
        1 + G.dominatorPassStallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v)) else 0 :=
  covVal_dominator_true_ite G.closedNeighborSet A

lemma dominatorPassStallerGameDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassStallerGameDominationNumberFrom A = if h : (G.gameLegalMoves A).Nonempty then
      (G.gameLegalMoves A).sup' h fun v ↦
        1 + G.dominatorPassGameDominationNumberFrom (A ∪ G.closedNeighborSet v) else 0 :=
  covVal_dominator_false_ite G.closedNeighborSet A

lemma dominatorPassGameTotalDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassGameTotalDominationNumberFrom A = if h : (G.gameTotalLegalMoves A).Nonempty then
      min (G.dominatorPassStallerGameTotalDominationNumberFrom A)
        ((G.gameTotalLegalMoves A).inf' h fun v ↦
          1 + G.dominatorPassStallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v)) else 0 :=
  covVal_dominator_true_ite G.neighborSet A

lemma dominatorPassStallerGameTotalDominationNumberFrom_def (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassStallerGameTotalDominationNumberFrom A =
      if h : (G.gameTotalLegalMoves A).Nonempty then (G.gameTotalLegalMoves A).sup' h fun v ↦
        1 + G.dominatorPassGameTotalDominationNumberFrom (A ∪ G.neighborSet v) else 0 :=
  covVal_dominator_false_ite G.neighborSet A

@[simp, grind =] lemma gameDominationNumberFrom_eq_zero_iff (G : SimpleGraph V) (A : Set V) :
    G.gameDominationNumberFrom A = 0 ↔ A = Set.univ :=
  covVal_eq_zero_iff.trans forall_closedNeighborSet_subset_iff

@[simp, grind =] lemma stallerGameDominationNumberFrom_eq_zero_iff (G : SimpleGraph V) (A : Set V) :
    G.stallerGameDominationNumberFrom A = 0 ↔ A = Set.univ :=
  covVal_eq_zero_iff.trans forall_closedNeighborSet_subset_iff

@[simp, grind =] lemma stallerPassGameDominationNumberFrom_eq_zero_iff (G : SimpleGraph V)
    (A : Set V) : G.stallerPassGameDominationNumberFrom A = 0 ↔ A = Set.univ :=
  covVal_eq_zero_iff.trans forall_closedNeighborSet_subset_iff

@[simp, grind =] lemma stallerPassStallerGameDominationNumberFrom_eq_zero_iff (G : SimpleGraph V)
    (A : Set V) : G.stallerPassStallerGameDominationNumberFrom A = 0 ↔ A = Set.univ :=
  covVal_eq_zero_iff.trans forall_closedNeighborSet_subset_iff

@[simp, grind =] lemma dominatorPassGameDominationNumberFrom_eq_zero_iff (G : SimpleGraph V)
    (A : Set V) : G.dominatorPassGameDominationNumberFrom A = 0 ↔ A = Set.univ :=
  covVal_eq_zero_iff.trans forall_closedNeighborSet_subset_iff

@[simp, grind =] lemma dominatorPassStallerGameDominationNumberFrom_eq_zero_iff (G : SimpleGraph V)
    (A : Set V) : G.dominatorPassStallerGameDominationNumberFrom A = 0 ↔ A = Set.univ :=
  covVal_eq_zero_iff.trans forall_closedNeighborSet_subset_iff

@[simp, grind =] lemma gameTotalDominationNumberFrom_eq_zero_iff (G : SimpleGraph V) (A : Set V) :
    G.gameTotalDominationNumberFrom A = 0 ↔ ∀ v : V, G.neighborSet v ⊆ A := covVal_eq_zero_iff

@[simp, grind =] lemma stallerGameTotalDominationNumberFrom_eq_zero_iff (G : SimpleGraph V)
    (A : Set V) : G.stallerGameTotalDominationNumberFrom A = 0 ↔ ∀ v : V, G.neighborSet v ⊆ A :=
  covVal_eq_zero_iff

@[simp, grind =] lemma dominatorPassGameTotalDominationNumberFrom_eq_zero_iff (G : SimpleGraph V)
    (A : Set V) :
    G.dominatorPassGameTotalDominationNumberFrom A = 0 ↔ ∀ v : V, G.neighborSet v ⊆ A :=
  covVal_eq_zero_iff

@[simp, grind =] lemma dominatorPassStallerGameTotalDominationNumberFrom_eq_zero_iff
    (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassStallerGameTotalDominationNumberFrom A = 0 ↔ ∀ v : V, G.neighborSet v ⊆ A :=
  covVal_eq_zero_iff

lemma gameDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V} (hA : A = Set.univ) :
    G.gameDominationNumberFrom A = 0 := by simp [hA]

lemma stallerGameDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.stallerGameDominationNumberFrom A = 0 := by simp [hA]

lemma gameTotalDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V} (hA : A = Set.univ) :
    G.gameTotalDominationNumberFrom A = 0 := by simp [hA]

lemma stallerGameTotalDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.stallerGameTotalDominationNumberFrom A = 0 := by simp [hA]

lemma stallerPassGameDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.stallerPassGameDominationNumberFrom A = 0 := by simp [hA]

lemma stallerPassStallerGameDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.stallerPassStallerGameDominationNumberFrom A = 0 := by simp [hA]

lemma dominatorPassGameDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.dominatorPassGameDominationNumberFrom A = 0 := by simp [hA]

lemma dominatorPassStallerGameDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.dominatorPassStallerGameDominationNumberFrom A = 0 := by simp [hA]

lemma dominatorPassGameTotalDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.dominatorPassGameTotalDominationNumberFrom A = 0 := by simp [hA]

lemma dominatorPassStallerGameTotalDominationNumberFrom_of_eq_univ (G : SimpleGraph V) {A : Set V}
    (hA : A = Set.univ) : G.dominatorPassStallerGameTotalDominationNumberFrom A = 0 := by simp [hA]

@[simp] lemma gameDominationNumberFrom_univ (G : SimpleGraph V) :
    G.gameDominationNumberFrom Set.univ = 0 := G.gameDominationNumberFrom_of_eq_univ rfl

@[simp] lemma stallerGameDominationNumberFrom_univ (G : SimpleGraph V) :
    G.stallerGameDominationNumberFrom Set.univ = 0 :=
  G.stallerGameDominationNumberFrom_of_eq_univ rfl

@[simp] lemma gameTotalDominationNumberFrom_univ (G : SimpleGraph V) :
    G.gameTotalDominationNumberFrom Set.univ = 0 := G.gameTotalDominationNumberFrom_of_eq_univ rfl

@[simp] lemma stallerGameTotalDominationNumberFrom_univ (G : SimpleGraph V) :
    G.stallerGameTotalDominationNumberFrom Set.univ = 0 :=
  G.stallerGameTotalDominationNumberFrom_of_eq_univ rfl

@[simp] lemma gameDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.gameDominationNumber = 0 := G.gameDominationNumberFrom_of_eq_univ (Subsingleton.elim _ _)

@[simp] lemma stallerGameDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.stallerGameDominationNumber = 0 :=
  G.stallerGameDominationNumberFrom_of_eq_univ (Subsingleton.elim _ _)

lemma gameDominationNumberFrom_le_one_add {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.closedNeighborSet v ⊆ A) : G.gameDominationNumberFrom A ≤
      1 + G.stallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) := covVal_true_le_one_add hv

lemma one_add_gameDominationNumberFrom_le {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.closedNeighborSet v ⊆ A) :
    1 + G.gameDominationNumberFrom (A ∪ G.closedNeighborSet v) ≤
      G.stallerGameDominationNumberFrom A := one_add_le_covVal_false hv

/-- On any non-terminal state `A ≠ Set.univ`, Dominator has an optimal legal move in `G | A`. -/
theorem exists_move_gameDominationNumberFrom {G : SimpleGraph V} {A : Set V} (hA : A ≠ Set.univ) :
    ∃ v : V, ¬ G.closedNeighborSet v ⊆ A ∧ G.gameDominationNumberFrom A =
      1 + G.stallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  exists_covVal_none_true (exists_not_closedNeighborSet_subset_iff.mpr hA)

/-- On any non-terminal state `A ≠ Set.univ`, Staller has an optimal legal move in `G | A`. -/
theorem exists_move_stallerGameDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : A ≠ Set.univ) : ∃ v : V, ¬ G.closedNeighborSet v ⊆ A ∧
      G.stallerGameDominationNumberFrom A =
        1 + G.gameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  exists_covVal_none_false (exists_not_closedNeighborSet_subset_iff.mpr hA)

lemma le_gameDominationNumberFrom_of_forall {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (hA : A ≠ Set.univ) (h : ∀ v, ¬ G.closedNeighborSet v ⊆ A →
      k ≤ 1 + G.stallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v)) :
    k ≤ G.gameDominationNumberFrom A :=
  let ⟨v, hv, heq⟩ := exists_move_gameDominationNumberFrom hA; heq ▸ h v hv

lemma stallerGameDominationNumberFrom_le_of_forall {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (h : ∀ v, ¬ G.closedNeighborSet v ⊆ A →
      1 + G.gameDominationNumberFrom (A ∪ G.closedNeighborSet v) ≤ k) :
    G.stallerGameDominationNumberFrom A ≤ k := by
  by_cases hA : A = Set.univ
  · exact (G.stallerGameDominationNumberFrom_of_eq_univ hA).trans_le (Nat.zero_le k)
  · obtain ⟨v, hv, heq⟩ := exists_move_stallerGameDominationNumberFrom hA; exact heq ▸ h v hv

lemma gameTotalDominationNumberFrom_le_one_add {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.neighborSet v ⊆ A) : G.gameTotalDominationNumberFrom A ≤
      1 + G.stallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v) := covVal_true_le_one_add hv

lemma one_add_gameTotalDominationNumberFrom_le {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.neighborSet v ⊆ A) : 1 + G.gameTotalDominationNumberFrom (A ∪ G.neighborSet v) ≤
      G.stallerGameTotalDominationNumberFrom A := one_add_le_covVal_false hv

/-- When a legal total-domination move exists at `A`, Dominator has an optimal legal move. -/
theorem exists_move_gameTotalDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : ∃ v : V, ¬ G.neighborSet v ⊆ A) : ∃ v : V, ¬ G.neighborSet v ⊆ A ∧
      G.gameTotalDominationNumberFrom A =
        1 + G.stallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v) :=
  exists_covVal_none_true hA

/-- When a legal total-domination move exists at `A`, Staller has an optimal legal move. -/
theorem exists_move_stallerGameTotalDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : ∃ v : V, ¬ G.neighborSet v ⊆ A) : ∃ v : V, ¬ G.neighborSet v ⊆ A ∧
      G.stallerGameTotalDominationNumberFrom A =
        1 + G.gameTotalDominationNumberFrom (A ∪ G.neighborSet v) :=
  exists_covVal_none_false hA

lemma le_gameTotalDominationNumberFrom_of_forall {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (hA : ∃ v, ¬ G.neighborSet v ⊆ A) (h : ∀ v, ¬ G.neighborSet v ⊆ A →
      k ≤ 1 + G.stallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v)) :
    k ≤ G.gameTotalDominationNumberFrom A :=
  let ⟨v, hv, heq⟩ := exists_move_gameTotalDominationNumberFrom hA; heq ▸ h v hv

lemma stallerGameTotalDominationNumberFrom_le_of_forall {G : SimpleGraph V} {A : Set V} {k : ℕ}
    (h : ∀ v, ¬ G.neighborSet v ⊆ A →
      1 + G.gameTotalDominationNumberFrom (A ∪ G.neighborSet v) ≤ k) :
    G.stallerGameTotalDominationNumberFrom A ≤ k := by
  by_cases hA : ∃ v, ¬ G.neighborSet v ⊆ A
  · obtain ⟨v, hv, heq⟩ := exists_move_stallerGameTotalDominationNumberFrom hA; exact heq ▸ h v hv
  · push Not at hA
    exact ((G.stallerGameTotalDominationNumberFrom_eq_zero_iff A).mpr hA).trans_le (Nat.zero_le k)

lemma stallerPassGameDominationNumberFrom_le_one_add {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.closedNeighborSet v ⊆ A) :
    G.stallerPassGameDominationNumberFrom A ≤
      1 + G.stallerPassStallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  covVal_true_le_one_add hv

lemma one_add_stallerPassGameDominationNumberFrom_le {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.closedNeighborSet v ⊆ A) :
    1 + G.stallerPassGameDominationNumberFrom (A ∪ G.closedNeighborSet v) ≤
      G.stallerPassStallerGameDominationNumberFrom A := one_add_le_covVal_false hv

/-- On `A ≠ Set.univ`, Dominator has an optimal legal move in the Staller-pass game. -/
theorem exists_move_stallerPassGameDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : A ≠ Set.univ) : ∃ v : V, ¬ G.closedNeighborSet v ⊆ A ∧
      G.stallerPassGameDominationNumberFrom A =
        1 + G.stallerPassStallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  exists_covVal_staller_true (exists_not_closedNeighborSet_subset_iff.mpr hA)

/-- On `A ≠ Set.univ`, Staller optimally passes or plays a legal move in the Staller-pass game. -/
theorem eq_or_exists_move_stallerPassStallerGameDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : A ≠ Set.univ) :
    G.stallerPassStallerGameDominationNumberFrom A = G.stallerPassGameDominationNumberFrom A ∨
      ∃ v : V, ¬ G.closedNeighborSet v ⊆ A ∧ G.stallerPassStallerGameDominationNumberFrom A =
        1 + G.stallerPassGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  eq_or_exists_covVal_staller_false (exists_not_closedNeighborSet_subset_iff.mpr hA)

lemma dominatorPassGameDominationNumberFrom_le_one_add {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.closedNeighborSet v ⊆ A) :
    G.dominatorPassGameDominationNumberFrom A ≤
      1 + G.dominatorPassStallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  covVal_true_le_one_add hv

lemma one_add_dominatorPassGameDominationNumberFrom_le {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.closedNeighborSet v ⊆ A) :
    1 + G.dominatorPassGameDominationNumberFrom (A ∪ G.closedNeighborSet v) ≤
      G.dominatorPassStallerGameDominationNumberFrom A := one_add_le_covVal_false hv

/-- On `A ≠ Set.univ`, Dominator optimally passes or plays a legal move in the Dominator-pass game.
-/
theorem eq_or_exists_move_dominatorPassGameDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : A ≠ Set.univ) :
    G.dominatorPassGameDominationNumberFrom A = G.dominatorPassStallerGameDominationNumberFrom A ∨
      ∃ v : V, ¬ G.closedNeighborSet v ⊆ A ∧ G.dominatorPassGameDominationNumberFrom A =
        1 + G.dominatorPassStallerGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  eq_or_exists_covVal_dominator_true (exists_not_closedNeighborSet_subset_iff.mpr hA)

/-- On `A ≠ Set.univ`, Staller has an optimal legal move in the Dominator-pass game. -/
theorem exists_move_dominatorPassStallerGameDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : A ≠ Set.univ) : ∃ v : V, ¬ G.closedNeighborSet v ⊆ A ∧
      G.dominatorPassStallerGameDominationNumberFrom A =
        1 + G.dominatorPassGameDominationNumberFrom (A ∪ G.closedNeighborSet v) :=
  exists_covVal_dominator_false (exists_not_closedNeighborSet_subset_iff.mpr hA)

lemma dominatorPassGameTotalDominationNumberFrom_le_one_add {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.neighborSet v ⊆ A) :
    G.dominatorPassGameTotalDominationNumberFrom A ≤
      1 + G.dominatorPassStallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v) :=
  covVal_true_le_one_add hv

lemma one_add_dominatorPassGameTotalDominationNumberFrom_le {G : SimpleGraph V} {A : Set V} {v : V}
    (hv : ¬ G.neighborSet v ⊆ A) :
    1 + G.dominatorPassGameTotalDominationNumberFrom (A ∪ G.neighborSet v) ≤
      G.dominatorPassStallerGameTotalDominationNumberFrom A := one_add_le_covVal_false hv

/-- When a legal total-domination move exists at `A`, Dominator optimally passes or plays a move. -/
theorem eq_or_exists_move_dominatorPassGameTotalDominationNumberFrom {G : SimpleGraph V} {A : Set V}
    (hA : ∃ v : V, ¬ G.neighborSet v ⊆ A) :
    G.dominatorPassGameTotalDominationNumberFrom A =
        G.dominatorPassStallerGameTotalDominationNumberFrom A ∨
      ∃ v : V, ¬ G.neighborSet v ⊆ A ∧ G.dominatorPassGameTotalDominationNumberFrom A =
        1 + G.dominatorPassStallerGameTotalDominationNumberFrom (A ∪ G.neighborSet v) :=
  eq_or_exists_covVal_dominator_true hA

/-- When a legal total-domination move exists at `A`, Staller has an optimal legal move in the
Dominator-pass total domination game. -/
theorem exists_move_dominatorPassStallerGameTotalDominationNumberFrom {G : SimpleGraph V}
    {A : Set V} (hA : ∃ v : V, ¬ G.neighborSet v ⊆ A) : ∃ v : V, ¬ G.neighborSet v ⊆ A ∧
      G.dominatorPassStallerGameTotalDominationNumberFrom A =
        1 + G.dominatorPassGameTotalDominationNumberFrom (A ∪ G.neighborSet v) :=
  exists_covVal_dominator_false hA

/-- Passing by Staller never decreases Staller's value relative to Dominator-start. -/
theorem stallerPassGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.stallerPassGameDominationNumberFrom A ≤ G.stallerPassStallerGameDominationNumberFrom A :=
  covVal_staller_true_le_false G.closedNeighborSet A

/-- Passing by Dominator never increases Dominator's value relative to Staller-start. -/
theorem dominatorPassGameDominationNumberFrom_le_dominatorPassStallerGameDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassGameDominationNumberFrom A ≤ G.dominatorPassStallerGameDominationNumberFrom A :=
  covVal_dominator_true_le_false G.closedNeighborSet A

/-- Passing by Dominator never increases Dominator's value in the total domination game. -/
theorem
    dominatorPassGameTotalDominationNumberFrom_le_dominatorPassStallerGameTotalDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassGameTotalDominationNumberFrom A ≤
      G.dominatorPassStallerGameTotalDominationNumberFrom A :=
  covVal_dominator_true_le_false G.neighborSet A

/-- Allowing Dominator to pass can only decrease the Dominator-start game value. -/
theorem dominatorPassGameDominationNumberFrom_le_gameDominationNumberFrom (G : SimpleGraph V)
    (A : Set V) : G.dominatorPassGameDominationNumberFrom A ≤ G.gameDominationNumberFrom A :=
  covVal_dominator_le_none G.closedNeighborSet true A

/-- Allowing Staller to pass can only increase the Dominator-start game value. -/
theorem gameDominationNumberFrom_le_stallerPassGameDominationNumberFrom (G : SimpleGraph V)
    (A : Set V) : G.gameDominationNumberFrom A ≤ G.stallerPassGameDominationNumberFrom A :=
  covVal_none_le_staller G.closedNeighborSet true A

/-- Allowing Dominator to pass can only decrease the Staller-start game value. -/
theorem dominatorPassStallerGameDominationNumberFrom_le_stallerGameDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassStallerGameDominationNumberFrom A ≤ G.stallerGameDominationNumberFrom A :=
  covVal_dominator_le_none G.closedNeighborSet false A

/-- Allowing Staller to pass can only increase the Staller-start game value. -/
theorem stallerGameDominationNumberFrom_le_stallerPassStallerGameDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.stallerGameDominationNumberFrom A ≤ G.stallerPassStallerGameDominationNumberFrom A :=
  covVal_none_le_staller G.closedNeighborSet false A

/-- Allowing Dominator to pass can only decrease the Dominator-start total game value. -/
theorem dominatorPassGameTotalDominationNumberFrom_le_gameTotalDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassGameTotalDominationNumberFrom A ≤ G.gameTotalDominationNumberFrom A :=
  covVal_dominator_le_none G.neighborSet true A

/-- Allowing Dominator to pass can only decrease the Staller-start total game value. -/
theorem dominatorPassStallerGameTotalDominationNumberFrom_le_stallerGameTotalDominationNumberFrom
    (G : SimpleGraph V) (A : Set V) :
    G.dominatorPassStallerGameTotalDominationNumberFrom A ≤
      G.stallerGameTotalDominationNumberFrom A :=
  covVal_dominator_le_none G.neighborSet false A

end SingleGraph
section IsoInvariance
variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
lemma Iso.gameDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.gameDominationNumberFrom A = H.gameDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .none e.toEquiv e.image_closedNeighborSet true A

lemma Iso.stallerGameDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.stallerGameDominationNumberFrom A = H.stallerGameDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .none e.toEquiv e.image_closedNeighborSet false A

lemma Iso.gameDominationNumber_eq (e : G ≃g H) :
    G.gameDominationNumber = H.gameDominationNumber := by
  simpa [gameDominationNumber_def] using e.gameDominationNumberFrom_eq ∅

lemma Iso.stallerGameDominationNumber_eq (e : G ≃g H) :
    G.stallerGameDominationNumber = H.stallerGameDominationNumber := by
  simpa [stallerGameDominationNumber_def] using e.stallerGameDominationNumberFrom_eq ∅

lemma Iso.gameTotalDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.gameTotalDominationNumberFrom A = H.gameTotalDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .none e.toEquiv (iso_image_neighborSet e) true A

lemma Iso.stallerGameTotalDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.stallerGameTotalDominationNumberFrom A = H.stallerGameTotalDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .none e.toEquiv (iso_image_neighborSet e) false A

lemma Iso.gameTotalDominationNumber_eq (e : G ≃g H) :
    G.gameTotalDominationNumber = H.gameTotalDominationNumber := by
  simpa [gameTotalDominationNumber_def] using e.gameTotalDominationNumberFrom_eq ∅

lemma Iso.stallerGameTotalDominationNumber_eq (e : G ≃g H) :
    G.stallerGameTotalDominationNumber = H.stallerGameTotalDominationNumber := by
  simpa [stallerGameTotalDominationNumber_def] using e.stallerGameTotalDominationNumberFrom_eq ∅

lemma Iso.stallerPassGameDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.stallerPassGameDominationNumberFrom A = H.stallerPassGameDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .staller e.toEquiv e.image_closedNeighborSet true A

lemma Iso.stallerPassStallerGameDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.stallerPassStallerGameDominationNumberFrom A =
      H.stallerPassStallerGameDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .staller e.toEquiv e.image_closedNeighborSet false A

lemma Iso.dominatorPassGameDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.dominatorPassGameDominationNumberFrom A = H.dominatorPassGameDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .dominator e.toEquiv e.image_closedNeighborSet true A

lemma Iso.dominatorPassStallerGameDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.dominatorPassStallerGameDominationNumberFrom A =
      H.dominatorPassStallerGameDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .dominator e.toEquiv e.image_closedNeighborSet false A

lemma Iso.dominatorPassGameTotalDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.dominatorPassGameTotalDominationNumberFrom A =
      H.dominatorPassGameTotalDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .dominator e.toEquiv (iso_image_neighborSet e) true A

lemma Iso.dominatorPassStallerGameTotalDominationNumberFrom_eq (e : G ≃g H) (A : Set V) :
    G.dominatorPassStallerGameTotalDominationNumberFrom A =
      H.dominatorPassStallerGameTotalDominationNumberFrom (e '' A) :=
  covVal_eq_of_equiv .dominator e.toEquiv (iso_image_neighborSet e) false A

end IsoInvariance
end PartiallyDominatedGames

/-! ### 2. Continuation Principle, Start-Player Difference, and Fundamental Bounds -/

section CoreTheorems
variable {V : Type*} [Fintype V]
/-- **Continuation Principle** (Dominator-start): `B ⊆ A` implies
$\gamma_{\mathrm{g}}(G \mid A) \le \gamma_{\mathrm{g}}(G \mid B)$. -/
theorem gameDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V} (hBA : B ⊆ A) :
    G.gameDominationNumberFrom A ≤ G.gameDominationNumberFrom B := covVal_anti hBA

/-- **Continuation Principle** (Staller-start): `B ⊆ A` implies
$\gamma_{\mathrm{g}}'(G \mid A) \le \gamma_{\mathrm{g}}'(G \mid B)$. -/
theorem stallerGameDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V} (hBA : B ⊆ A) :
    G.stallerGameDominationNumberFrom A ≤ G.stallerGameDominationNumberFrom B := covVal_anti hBA

/-- **Total Continuation Principle** (Dominator-start): `B ⊆ A` implies
$\gamma_{\mathrm{tg}}(G \mid A) \le \gamma_{\mathrm{tg}}(G \mid B)$. -/
theorem gameTotalDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V} (hBA : B ⊆ A) :
    G.gameTotalDominationNumberFrom A ≤ G.gameTotalDominationNumberFrom B := covVal_anti hBA

/-- **Total Continuation Principle** (Staller-start): `B ⊆ A` implies
$\gamma_{\mathrm{tg}}'(G \mid A) \le \gamma_{\mathrm{tg}}'(G \mid B)$. -/
theorem stallerGameTotalDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V} (hBA : B ⊆ A) :
    G.stallerGameTotalDominationNumberFrom A ≤ G.stallerGameTotalDominationNumberFrom B :=
  covVal_anti hBA

/-- **Continuation Principle** for the Dominator-start Staller-pass domination game. -/
theorem stallerPassGameDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V} (hBA : B ⊆ A) :
    G.stallerPassGameDominationNumberFrom A ≤ G.stallerPassGameDominationNumberFrom B :=
  covVal_anti hBA

/-- **Continuation Principle** for the Staller-start Staller-pass domination game. -/
theorem stallerPassStallerGameDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V}
    (hBA : B ⊆ A) : G.stallerPassStallerGameDominationNumberFrom A ≤
      G.stallerPassStallerGameDominationNumberFrom B := covVal_anti hBA

/-- **Continuation Principle** for the Dominator-start Dominator-pass domination game. -/
theorem dominatorPassGameDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V} (hBA : B ⊆ A) :
    G.dominatorPassGameDominationNumberFrom A ≤ G.dominatorPassGameDominationNumberFrom B :=
  covVal_anti hBA

/-- **Continuation Principle** for the Staller-start Dominator-pass domination game. -/
theorem dominatorPassStallerGameDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V}
    (hBA : B ⊆ A) : G.dominatorPassStallerGameDominationNumberFrom A ≤
      G.dominatorPassStallerGameDominationNumberFrom B := covVal_anti hBA

/-- **Total Continuation Principle** for the Dominator-start Dominator-pass total game. -/
theorem dominatorPassGameTotalDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V}
    (hBA : B ⊆ A) : G.dominatorPassGameTotalDominationNumberFrom A ≤
      G.dominatorPassGameTotalDominationNumberFrom B := covVal_anti hBA

/-- **Total Continuation Principle** for the Staller-start Dominator-pass total game. -/
theorem dominatorPassStallerGameTotalDominationNumberFrom_anti {G : SimpleGraph V} {A B : Set V}
    (hBA : B ⊆ A) : G.dominatorPassStallerGameTotalDominationNumberFrom A ≤
      G.dominatorPassStallerGameTotalDominationNumberFrom B := covVal_anti hBA

lemma gameDominationNumberFrom_le_gameDominationNumber (G : SimpleGraph V) (A : Set V) :
    G.gameDominationNumberFrom A ≤ G.gameDominationNumber :=
  gameDominationNumberFrom_anti (Set.empty_subset A)

lemma stallerGameDominationNumberFrom_le_stallerGameDominationNumber (G : SimpleGraph V)
    (A : Set V) : G.stallerGameDominationNumberFrom A ≤ G.stallerGameDominationNumber :=
  stallerGameDominationNumberFrom_anti (Set.empty_subset A)

lemma gameTotalDominationNumberFrom_le_gameTotalDominationNumber (G : SimpleGraph V) (A : Set V) :
    G.gameTotalDominationNumberFrom A ≤ G.gameTotalDominationNumber :=
  gameTotalDominationNumberFrom_anti (Set.empty_subset A)

lemma stallerGameTotalDominationNumberFrom_le_stallerGameTotalDominationNumber (G : SimpleGraph V)
    (A : Set V) : G.stallerGameTotalDominationNumberFrom A ≤ G.stallerGameTotalDominationNumber :=
  stallerGameTotalDominationNumberFrom_anti (Set.empty_subset A)

lemma gameDominationNumberFrom_le_stallerGameDominationNumberFrom_add_one (G : SimpleGraph V)
    (A : Set V) : G.gameDominationNumberFrom A ≤ G.stallerGameDominationNumberFrom A + 1 :=
  covVal_none_true_le_false_add_one G.closedNeighborSet A

lemma stallerGameDominationNumberFrom_le_gameDominationNumberFrom_add_one (G : SimpleGraph V)
    (A : Set V) : G.stallerGameDominationNumberFrom A ≤ G.gameDominationNumberFrom A + 1 :=
  covVal_none_false_le_true_add_one G.closedNeighborSet A

/-- On `G | A`, $|\gamma_{\mathrm{g}}(G \mid A) - \gamma_{\mathrm{g}}'(G \mid A)| \le 1$. -/
theorem abs_gameDominationNumberFrom_sub_stallerGameDominationNumberFrom_le_one (G : SimpleGraph V)
    (A : Set V) : |(G.gameDominationNumberFrom A : ℤ) - (G.stallerGameDominationNumberFrom A : ℤ)| ≤
      1 := abs_covVal_none_sub_le_one G.closedNeighborSet A

/-- For every finite graph `G`, $|\gamma_{\mathrm{g}}(G) - \gamma_{\mathrm{g}}'(G)| \le 1$. -/
theorem abs_gameDominationNumber_sub_stallerGameDominationNumber_le_one (G : SimpleGraph V) :
    |(G.gameDominationNumber : ℤ) - (G.stallerGameDominationNumber : ℤ)| ≤ 1 :=
  G.abs_gameDominationNumberFrom_sub_stallerGameDominationNumberFrom_le_one ∅

lemma gameTotalDominationNumberFrom_le_stallerGameTotalDominationNumberFrom_add_one
    (G : SimpleGraph V) (A : Set V) :
    G.gameTotalDominationNumberFrom A ≤ G.stallerGameTotalDominationNumberFrom A + 1 :=
  covVal_none_true_le_false_add_one G.neighborSet A

lemma stallerGameTotalDominationNumberFrom_le_gameTotalDominationNumberFrom_add_one
    (G : SimpleGraph V) (A : Set V) :
    G.stallerGameTotalDominationNumberFrom A ≤ G.gameTotalDominationNumberFrom A + 1 :=
  covVal_none_false_le_true_add_one G.neighborSet A

/-- On `G | A`, $|\gamma_{\mathrm{tg}}(G \mid A) - \gamma_{\mathrm{tg}}'(G \mid A)| \le 1$. -/
theorem abs_gameTotalDominationNumberFrom_sub_stallerGameTotalDominationNumberFrom_le_one
    (G : SimpleGraph V) (A : Set V) : |(G.gameTotalDominationNumberFrom A : ℤ) -
      (G.stallerGameTotalDominationNumberFrom A : ℤ)| ≤ 1 :=
  abs_covVal_none_sub_le_one G.neighborSet A

/-- For every finite graph `G`, $|\gamma_{\mathrm{tg}}(G) - \gamma_{\mathrm{tg}}'(G)| \le 1$. -/
theorem abs_gameTotalDominationNumber_sub_stallerGameTotalDominationNumber_le_one
    (G : SimpleGraph V) :
    |(G.gameTotalDominationNumber : ℤ) - (G.stallerGameTotalDominationNumber : ℤ)| ≤ 1 :=
  G.abs_gameTotalDominationNumberFrom_sub_stallerGameTotalDominationNumberFrom_le_one ∅

private lemma dom_le_covVal_closed (G : SimpleGraph V) (turn : Bool) :
    G.dominationNumber ≤ covVal .none G.closedNeighborSet turn ∅ := by
  classical
  obtain ⟨L, hL, hlen⟩ := exists_isCovPlay_length_eq G.closedNeighborSet turn ∅
  have hdom : G.IsDominatingSet (L.toFinset : Set V) := by
    rw [isDominatingSet_iff_setClosedNeighborSet_eq_univ,
      setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.eq_univ_iff_forall]
    exact fun u ↦ by simpa using isCovPlay_subset_biUnion hL u (G.self_mem_closedNeighborSet u)
  exact (G.dominationNumber_le_of_isDominatingSet hdom).trans (hlen ▸ List.toFinset_card_le L)

/-- Every finite graph satisfies $\gamma(G) \le \gamma_{\mathrm{g}}(G)$. -/
theorem dominationNumber_le_gameDominationNumber (G : SimpleGraph V) :
    G.dominationNumber ≤ G.gameDominationNumber := dom_le_covVal_closed G true

/-- Every finite graph satisfies $\gamma(G) \le \gamma_{\mathrm{g}}'(G)$. -/
theorem dominationNumber_le_stallerGameDominationNumber (G : SimpleGraph V) :
    G.dominationNumber ≤ G.stallerGameDominationNumber := dom_le_covVal_closed G false

private lemma covVal_closed_le_grundy (G : SimpleGraph V) (turn : Bool) :
    covVal .none G.closedNeighborSet turn ∅ ≤ G.grundyDominationNumber := by
  obtain ⟨L, hL, hlen⟩ := exists_isCovPlay_length_eq G.closedNeighborSet turn ∅
  have hG : G.IsGrundySeq L := (G.isGrundySeq_iff L).mpr fun i ↦
    let ⟨u, hu, _, hprev⟩ := isCovPlay_footprint_nonempty hL i
    ⟨u, (G.mem_grundyFootprint_iff L i u).mpr ⟨hu, hprev⟩⟩
  exact hlen ▸ hG.length_le_grundyDominationNumber

/-- Every finite graph satisfies $\gamma_{\mathrm{g}}(G) \le \gamma_{\mathrm{gr}}(G)$. -/
theorem gameDominationNumber_le_grundyDominationNumber (G : SimpleGraph V) :
    G.gameDominationNumber ≤ G.grundyDominationNumber := covVal_closed_le_grundy G true

/-- Every finite graph satisfies $\gamma_{\mathrm{g}}'(G) \le \gamma_{\mathrm{gr}}(G)$. -/
theorem stallerGameDominationNumber_le_grundyDominationNumber (G : SimpleGraph V) :
    G.stallerGameDominationNumber ≤ G.grundyDominationNumber := covVal_closed_le_grundy G false

/-- Every nonempty finite graph satisfies $\gamma_{\mathrm{g}}(G) \le 2\gamma(G) - 1$
(Brešar–Klavžar–Rall, 2010). -/
theorem gameDominationNumber_le_two_mul_dominationNumber_sub_one [Nonempty V] (G : SimpleGraph V) :
    G.gameDominationNumber ≤ 2 * G.dominationNumber - 1 := by
  have hpos : 1 ≤ G.dominationNumber := G.one_le_dominationNumber_of_nonempty
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have huniv := (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ (S : Set V)).mp hS
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet] at huniv
  have hbound := (covVal_none_le_two_mul_card fun w ↦ huniv.symm ▸ Set.subset_univ _).1
  rw [← hcard] at hpos ⊢; exact hbound

/-- Every finite graph satisfies $\gamma_{\mathrm{g}}'(G) \le 2\gamma(G)$. -/
theorem stallerGameDominationNumber_le_two_mul_dominationNumber (G : SimpleGraph V) :
    G.stallerGameDominationNumber ≤ 2 * G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have huniv := (G.isDominatingSet_iff_setClosedNeighborSet_eq_univ (S : Set V)).mp hS
  rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet] at huniv
  exact hcard ▸ (covVal_none_le_two_mul_card fun w ↦ huniv.symm ▸ Set.subset_univ _).2

private lemma totalDom_le_covVal_open {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (turn : Bool) :
    totalDominationNumber G ≤ covVal .none G.neighborSet turn ∅ := by
  classical
  obtain ⟨L, hL, hlen⟩ := exists_isCovPlay_length_eq G.neighborSet turn ∅
  have htdom : IsTotalDominatingSet G (L.toFinset : Set V) :=
    (isTotalDominatingSet_iff G _).mpr fun u ↦ by
      obtain ⟨w, hw⟩ := G.hasNoIsolatedVertices_iff.mp hG u
      have hsub := isCovPlay_subset_biUnion hL w hw.symm
      simp only [Set.empty_union, Set.mem_iUnion₂, Set.mem_ofPred_eq] at hsub
      obtain ⟨v, hv, huv⟩ := hsub; exact ⟨v, List.mem_toFinset.mpr hv, huv.symm⟩
  exact (totalDominationNumber_le_of_isTotalDominatingSet htdom).trans
    (hlen ▸ List.toFinset_card_le L)

/-- Isolate-free finite graphs satisfy $\gamma_{\mathrm{t}}(G) \le \gamma_{\mathrm{tg}}(G)$. -/
theorem totalDominationNumber_le_gameTotalDominationNumber {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G ≤ G.gameTotalDominationNumber := totalDom_le_covVal_open hG true

/-- Isolate-free finite graphs satisfy $\gamma_{\mathrm{t}}(G) \le \gamma_{\mathrm{tg}}'(G)$. -/
theorem totalDominationNumber_le_stallerGameTotalDominationNumber {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    totalDominationNumber G ≤ G.stallerGameTotalDominationNumber :=
  totalDom_le_covVal_open hG false

private lemma covVal_open_le_totalGrundy (G : SimpleGraph V) (turn : Bool) :
    covVal .none G.neighborSet turn ∅ ≤ G.totalGrundyDominationNumber := by
  obtain ⟨L, hL, hlen⟩ := exists_isCovPlay_length_eq G.neighborSet turn ∅
  have hG : G.IsTotalGrundySeq L := (G.isTotalGrundySeq_iff L).mpr fun i ↦
    let ⟨u, hu, _, hprev⟩ := isCovPlay_footprint_nonempty hL i
    ⟨u, (G.mem_totalGrundyFootprint_iff L i u).mpr ⟨hu, hprev⟩⟩
  exact hlen ▸ hG.length_le_totalGrundyDominationNumber

/-- Every finite graph satisfies $\gamma_{\mathrm{tg}}(G) \le \gamma_{\mathrm{gr}}^{\mathrm{t}}(G)$.
-/
theorem gameTotalDominationNumber_le_totalGrundyDominationNumber (G : SimpleGraph V) :
    G.gameTotalDominationNumber ≤ G.totalGrundyDominationNumber :=
  covVal_open_le_totalGrundy G true

/-- Every finite graph satisfies
$\gamma_{\mathrm{tg}}'(G) \le \gamma_{\mathrm{gr}}^{\mathrm{t}}(G)$. -/
theorem stallerGameTotalDominationNumber_le_totalGrundyDominationNumber (G : SimpleGraph V) :
    G.stallerGameTotalDominationNumber ≤ G.totalGrundyDominationNumber :=
  covVal_open_le_totalGrundy G false

/-- Every nonempty isolate-free finite graph satisfies
$\gamma_{\mathrm{tg}}(G) \le 2\gamma_{\mathrm{t}}(G) - 1$ (Henning–Klavžar–Rall, 2015). -/
theorem gameTotalDominationNumber_le_two_mul_totalDominationNumber_sub_one [Nonempty V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    G.gameTotalDominationNumber ≤ 2 * totalDominationNumber G - 1 := by
  have htwo : 2 ≤ totalDominationNumber G := two_le_totalDominationNumber_of_nonempty hG
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  have hcov : ∀ w : V, G.neighborSet w ⊆ ⋃ x ∈ (S : Set V), G.neighborSet x := fun _ u _ ↦
    let ⟨x, hx, hux⟩ := (isTotalDominatingSet_iff G _).mp hS u; Set.mem_biUnion hx hux.symm
  have hbound := (covVal_none_le_two_mul_card hcov).1
  rw [← hcard] at htwo ⊢; exact hbound

/-- Isolate-free finite graphs satisfy $\gamma_{\mathrm{tg}}'(G) \le 2\gamma_{\mathrm{t}}(G)$. -/
theorem stallerGameTotalDominationNumber_le_two_mul_totalDominationNumber {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    G.stallerGameTotalDominationNumber ≤ 2 * totalDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  have hcov : ∀ w : V, G.neighborSet w ⊆ ⋃ x ∈ (S : Set V), G.neighborSet x := fun _ u _ ↦
    let ⟨x, hx, hux⟩ := (isTotalDominatingSet_iff G _).mp hS u; Set.mem_biUnion hx hux.symm
  exact hcard ▸ (covVal_none_le_two_mul_card hcov).2

/-- Every nonempty finite complete graph has game domination number `1`. -/
theorem gameDominationNumber_top [Nonempty V] : (⊤ : SimpleGraph V).gameDominationNumber = 1 :=
  le_antisymm ((⊤ : SimpleGraph V).gameDominationNumber_le_grundyDominationNumber.trans_eq
    grundyDominationNumber_top) ((⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty.trans
    (⊤ : SimpleGraph V).dominationNumber_le_gameDominationNumber)

/-- Every nonempty finite complete graph has Staller-start game domination number `1`. -/
theorem stallerGameDominationNumber_top [Nonempty V] :
    (⊤ : SimpleGraph V).stallerGameDominationNumber = 1 :=
  le_antisymm ((⊤ : SimpleGraph V).stallerGameDominationNumber_le_grundyDominationNumber.trans_eq
    grundyDominationNumber_top) ((⊤ : SimpleGraph V).one_le_dominationNumber_of_nonempty.trans
    (⊤ : SimpleGraph V).dominationNumber_le_stallerGameDominationNumber)

private lemma dominationNumber_bot_eq_card :
    (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
  refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
  obtain ⟨S, hS, hcard⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
  have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
    by_contra hu; obtain ⟨v, _, hadj⟩ := (isDominatingSet_iff.mp hS u).resolve_left hu
    exact (bot_adj u v).mp hadj
  rw [← hcard, huniv, Finset.card_univ]

/-- The edgeless graph on a finite vertex set has game domination number `Fintype.card V`. -/
theorem gameDominationNumber_bot : (⊥ : SimpleGraph V).gameDominationNumber = Fintype.card V :=
  le_antisymm ((⊥ : SimpleGraph V).gameDominationNumber_le_grundyDominationNumber.trans_eq
    (grundyDominationNumber_bot.trans Nat.card_eq_fintype_card))
    (dominationNumber_bot_eq_card.symm.trans_le
      (⊥ : SimpleGraph V).dominationNumber_le_gameDominationNumber)

/-- The edgeless graph on a finite vertex set has Staller-start game domination number
`Fintype.card V`. -/
theorem stallerGameDominationNumber_bot :
    (⊥ : SimpleGraph V).stallerGameDominationNumber = Fintype.card V :=
  le_antisymm ((⊥ : SimpleGraph V).stallerGameDominationNumber_le_grundyDominationNumber.trans_eq
    (grundyDominationNumber_bot.trans Nat.card_eq_fintype_card))
    (dominationNumber_bot_eq_card.symm.trans_le
      (⊥ : SimpleGraph V).dominationNumber_le_stallerGameDominationNumber)

/-- Every edgeless finite graph has game total domination number `0`. -/
@[simp] theorem gameTotalDominationNumber_bot : (⊥ : SimpleGraph V).gameTotalDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero <|
    (⊥ : SimpleGraph V).gameTotalDominationNumber_le_totalGrundyDominationNumber.trans_eq
      totalGrundyDominationNumber_bot

/-- Every nontrivial finite complete graph has game total domination number `2`. -/
theorem gameTotalDominationNumber_top [Nontrivial V] :
    (⊤ : SimpleGraph V).gameTotalDominationNumber = 2 :=
  le_antisymm
    ((⊤ : SimpleGraph V).gameTotalDominationNumber_le_totalGrundyDominationNumber.trans_eq
      totalGrundyDominationNumber_top)
    (totalDominationNumber_top.symm.trans_le
      ((⊤ : SimpleGraph V).totalDominationNumber_le_gameTotalDominationNumber
        PaperLib.SimpleGraph.HasNoIsolatedVertices.top))

/-- Every nontrivial finite complete graph has Staller-start game total domination number `2`. -/
theorem stallerGameTotalDominationNumber_top [Nontrivial V] :
    (⊤ : SimpleGraph V).stallerGameTotalDominationNumber = 2 :=
  le_antisymm
    ((⊤ : SimpleGraph V).stallerGameTotalDominationNumber_le_totalGrundyDominationNumber.trans_eq
      totalGrundyDominationNumber_top)
    (totalDominationNumber_top.symm.trans_le
      ((⊤ : SimpleGraph V).totalDominationNumber_le_stallerGameTotalDominationNumber
        PaperLib.SimpleGraph.HasNoIsolatedVertices.top))

end CoreTheorems

/-! ### 3. Traceable Graphs and Canonical Open $1/2$-Conjectures -/

section OpenConjectures

variable {V W : Type*}

/-- Every Hamiltonian finite graph is traceable. -/
theorem IsHamiltonian.isTraceable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsHamiltonian) : G.IsTraceable := by
  rw [SimpleGraph.isTraceable_iff]
  by_cases h1 : Fintype.card V = 1
  · have : Unique V := Fintype.card_eq_one_iff_nonempty_unique.mp h1 |>.some
    exact ⟨default, default, .nil, Walk.IsHamiltonian.of_subsingleton⟩
  · obtain ⟨a, p, hp⟩ := hG h1; exact ⟨_, a, p.tail, hp.isHamiltonian_tail⟩

/-- `K_2` is traceable yet not Hamiltonian, separating `IsTraceable` from `IsHamiltonian`. -/
theorem isTraceable_top_fin_two_and_not_isHamiltonian :
    (⊤ : SimpleGraph (Fin 2)).IsTraceable ∧ ¬ (⊤ : SimpleGraph (Fin 2)).IsHamiltonian :=
  ⟨SimpleGraph.isTraceable_iff.mpr ⟨0, 1, Walk.cons (by decide) .nil, fun a ↦ by
    fin_cases a <;> rfl⟩, not_isHamiltonian_of_card_eq_two (by simp)⟩

/-- **Rall's Traceable Domination Game Conjecture** (Brešar–Henning–Klavžar–Rall, *Domination Games
Played on Graphs*, Springer, 2021, Conjecture 2.41): every finite traceable graph `G` satisfies
$\gamma_{\mathrm{g}}(G) \le \lceil |V(G)| / 2 \rceil = \lfloor (|V(G)| + 1) / 2 \rfloor$. -/
def RallTraceableDominationGameConjecture : Prop :=
  ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
    G.IsTraceable → G.gameDominationNumber ≤ (Fintype.card U + 1) / 2

lemma rallTraceableDominationGameConjecture_def :
    RallTraceableDominationGameConjecture = ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
      G.IsTraceable → G.gameDominationNumber ≤ (Fintype.card U + 1) / 2 := by rfl

@[simp, grind =] lemma rallTraceableDominationGameConjecture_iff :
    RallTraceableDominationGameConjecture ↔ ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
      G.IsTraceable → G.gameDominationNumber ≤ (Fintype.card U + 1) / 2 := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.RallTraceableDominationGameConjecture`. -/
theorem RallTraceableDominationGameConjecture.gameDominationNumber_le [Fintype V]
    {G : SimpleGraph V} (h : RallTraceableDominationGameConjecture) (htr : G.IsTraceable) :
    G.gameDominationNumber ≤ (Fintype.card V + 1) / 2 := by
  let e := Fintype.equivFin V; let iso : G ≃g G.comap e.symm := ⟨e, by simp⟩
  rw [iso.gameDominationNumber_eq]
  exact (h (Fin (Fintype.card V)) _ (iso.isTraceable_iff.mp htr)).trans_eq (by simp)

/-- **The Minimum-Degree-2 $1/2$-Conjecture for the Domination Game** (Bujtás–Iršič–Klavžar,
*European J. Combin.* 101 (2022), Paper 103467, Conjecture 1.2): every finite graph `G` with
minimum degree $\delta(G) \ge 2$ satisfies
$\gamma_{\mathrm{g}}(G) \le \lceil |V(G)| / 2 \rceil = \lfloor (|V(G)| + 1) / 2 \rfloor$. -/
def HalfMinDegreeDominationGameConjecture : Prop :=
  ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
    (∀ v : U, 2 ≤ (G.neighborSet v).ncard) → G.gameDominationNumber ≤ (Fintype.card U + 1) / 2

lemma halfMinDegreeDominationGameConjecture_def :
    HalfMinDegreeDominationGameConjecture = ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
      (∀ v : U, 2 ≤ (G.neighborSet v).ncard) →
        G.gameDominationNumber ≤ (Fintype.card U + 1) / 2 := by rfl

@[simp, grind =] lemma halfMinDegreeDominationGameConjecture_iff :
    HalfMinDegreeDominationGameConjecture ↔ ∀ (U : Type) [Fintype U] (G : SimpleGraph U),
      (∀ v : U, 2 ≤ (G.neighborSet v).ncard) →
        G.gameDominationNumber ≤ (Fintype.card U + 1) / 2 := Iff.rfl

/-- Universe-polymorphic elimination of `SimpleGraph.HalfMinDegreeDominationGameConjecture`. -/
theorem HalfMinDegreeDominationGameConjecture.gameDominationNumber_le [Fintype V]
    {G : SimpleGraph V} (h : HalfMinDegreeDominationGameConjecture)
    (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    G.gameDominationNumber ≤ (Fintype.card V + 1) / 2 := by
  let e := Fintype.equivFin V; let iso : G ≃g G.comap e.symm := ⟨e, by simp⟩
  rw [iso.gameDominationNumber_eq]
  refine (h (Fin (Fintype.card V)) _ fun i ↦ ?_).trans_eq (by simp)
  have hnb : (G.comap e.symm).neighborSet i = e '' G.neighborSet (e.symm i) := by
    ext j; simp only [mem_neighborSet, comap_adj, Set.mem_image]
    exact ⟨fun hj ↦ ⟨e.symm j, hj, e.apply_symm_apply j⟩,
      fun ⟨v, hv, hvj⟩ ↦ by simpa [← hvj] using hv⟩
  rw [hnb, Set.ncard_image_of_injective _ e.injective]; exact hdeg (e.symm i)

end OpenConjectures

end SimpleGraph

end
