module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity

/-!
# Balogh–Morris–Samotij Hypergraph Container Proof via the Weighted Scythe Algorithm

This module proves the fingerprint-form Balogh–Morris–Samotij hypergraph container theorem
(`TauCeti.UniformHypergraph.exists_hypergraph_container`) under standard Lean axioms by induction
on the uniformity `r ≥ 1` over real-weighted `r`-uniform hypergraphs:

1. **Weighted hypergraph calculus**: `WeightedHypergraph`, total weight, codegrees, induced
   restrictions, handshaking (`sum_codegree_powersetCard`, `sum_codegree_singleton`), and exact
   embedding of simple `TauCeti.UniformHypergraph` instances.
2. **Replayable container iteration**: any single-step constant-fraction container theorem with
   the oracle-replay property (`f I ⊆ T ⊆ I → f T = f I ∧ g T = g I`) iterates to an arbitrary
   edge-density threshold `ε > 0` using a single combined fingerprint `Finset V`.
3. **Deterministic weighted scythe algorithm**: restricting to high-degree vertices `Vhigh` and
   iteratively querying maximum-degree vertices builds an auxiliary `r`-uniform weighted
   hypergraph whose codegrees stay bounded by `2 * K * τ ^ ℓ * ‖w‖ / |V|`, yielding either a
   direct vertex-deletion container or a `(K', τ)`-codegree bounded `r`-uniform subproblem for
   the induction hypothesis.

## Main declarations

- `TauCeti.UniformHypergraph.exists_hypergraph_container`
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Weighted uniform hypergraphs and handshaking calculus -/

section WeightedHypergraph

/-- A nonnegative real-weighted `r`-uniform hypergraph on `V`. -/
@[ext]
private structure WeightedHypergraph (r : ℕ) (V : Type*) where
  weight : Finset V → ℝ
  weight_nonneg : ∀ e, 0 ≤ weight e
  weight_eq_zero_of_card_ne : ∀ e, #e ≠ r → weight e = 0

namespace WeightedHypergraph

variable {r : ℕ} {V : Type*}

private def totalWeight [Fintype V] (w : WeightedHypergraph r V) : ℝ :=
  ∑ e : Finset V, w.weight e

private def codegree [Fintype V] [DecidableEq V] (w : WeightedHypergraph r V) (T : Finset V) : ℝ :=
  ∑ e : Finset V, if T ⊆ e then w.weight e else 0

private def induce [DecidableEq V] (w : WeightedHypergraph r V) (U : Finset V) :
    WeightedHypergraph r V where
  weight e := if e ⊆ U then w.weight e else 0
  weight_nonneg e := by split_ifs; exacts [w.weight_nonneg e, le_rfl]
  weight_eq_zero_of_card_ne e he := by
    split_ifs
    · exact w.weight_eq_zero_of_card_ne e he
    · rfl

private def IsStrongIndep (w : WeightedHypergraph r V) (I : Finset V) : Prop :=
  ∀ e, 0 < w.weight e → ¬ e ⊆ I

private def IsCodegreeBounded [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (K τ : ℝ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
    w.codegree T * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * w.totalWeight

private lemma card_eq_of_weight_pos {w : WeightedHypergraph r V} {e : Finset V}
    (he : 0 < w.weight e) : #e = r := by
  by_contra hne
  linarith [w.weight_eq_zero_of_card_ne e hne]

private lemma totalWeight_nonneg [Fintype V] (w : WeightedHypergraph r V) :
    0 ≤ w.totalWeight :=
  sum_nonneg fun e _ ↦ w.weight_nonneg e

private lemma codegree_nonneg [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (T : Finset V) : 0 ≤ w.codegree T :=
  sum_nonneg fun e _ ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]

private lemma totalWeight_induce_le [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (U : Finset V) :
    (w.induce U).totalWeight ≤ w.totalWeight :=
  sum_le_sum fun e _ ↦ by
    dsimp only [induce]; split_ifs; exacts [le_rfl, w.weight_nonneg e]

private lemma codegree_induce_le [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (U T : Finset V) :
    (w.induce U).codegree T ≤ w.codegree T :=
  sum_le_sum fun e _ ↦ by
    by_cases hT : T ⊆ e <;> by_cases hU : e ⊆ U <;> simp [induce, hT, hU, w.weight_nonneg e]

private lemma induce_induce [DecidableEq V] (w : WeightedHypergraph r V) (U W : Finset V) :
    (w.induce U).induce W = w.induce (U ∩ W) := by
  ext e
  dsimp only [induce]
  by_cases hW : e ⊆ W <;> by_cases hU : e ⊆ U <;> simp [hW, hU, subset_inter_iff]

private lemma induce_univ [Fintype V] [DecidableEq V] (w : WeightedHypergraph r V) :
    w.induce univ = w := by
  ext e; simp [induce]

private lemma IsStrongIndep.induce [DecidableEq V] {w : WeightedHypergraph r V} {I : Finset V}
    (hI : w.IsStrongIndep I) (U : Finset V) : (w.induce U).IsStrongIndep I := by
  intro e he
  dsimp only [WeightedHypergraph.induce] at he
  split_ifs at he with hsub
  · exact hI e he
  · exact absurd he (lt_irrefl 0)

private lemma isCodegreeBounded_induce [Fintype V] [DecidableEq V]
    {w : WeightedHypergraph r V} {U : Finset V} {K τ ε : ℝ}
    (hbdd : w.IsCodegreeBounded K τ) (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (hge : ε * w.totalWeight ≤ (w.induce U).totalWeight) :
    (w.induce U).IsCodegreeBounded (K / ε) τ := by
  intro ℓ h1 h2 T hT
  have h1' : (w.induce U).codegree T * (Fintype.card V : ℝ) ≤
      K * τ ^ (ℓ - 1) * w.totalWeight :=
    (mul_le_mul_of_nonneg_right (w.codegree_induce_le U T) (Nat.cast_nonneg _)).trans
      (hbdd ℓ h1 h2 T hT)
  have hfac : K * τ ^ (ℓ - 1) * w.totalWeight =
      (K / ε) * τ ^ (ℓ - 1) * (ε * w.totalWeight) := by
    field_simp [hε.ne']
  rw [hfac] at h1'
  exact h1'.trans (mul_le_mul_of_nonneg_left hge (by positivity))

private lemma sum_codegree_powersetCard [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (ℓ : ℕ) :
    ∑ T ∈ (univ : Finset V).powersetCard ℓ, w.codegree T = (r.choose ℓ : ℝ) * w.totalWeight := by
  simp only [codegree, totalWeight]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases her : #e = r
  · have hfilt : ((univ : Finset V).powersetCard ℓ).filter (· ⊆ e) = e.powersetCard ℓ := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, and_comm]
    rw [← sum_filter, hfilt, sum_const, card_powersetCard, her, nsmul_eq_mul]
  · simp [w.weight_eq_zero_of_card_ne e her]

private lemma sum_codegree_singleton [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) :
    ∑ v : V, w.codegree {v} = (r : ℝ) * w.totalWeight := by
  have hbij : ∑ v : V, w.codegree {v} =
      ∑ T ∈ (univ : Finset V).powersetCard 1, w.codegree T := by
    refine sum_bij (fun v _ ↦ ({v} : Finset V))
      (fun v _ ↦ mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩)
      (fun _ _ _ _ hEq ↦ singleton_injective hEq) ?_ (fun _ _ ↦ rfl)
    intro T hT
    rcases card_eq_one.mp (mem_powersetCard.mp hT).2 with ⟨v, rfl⟩
    exact ⟨v, mem_univ v, rfl⟩
  rw [hbij, sum_codegree_powersetCard, Nat.choose_one_right]

private lemma totalWeight_sub_induce_le_sum_codegree [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) {S : Finset V}
    (hS : ∀ e, 0 < w.weight e → e ⊆ S) (C : Finset V) :
    w.totalWeight - (w.induce C).totalWeight ≤ ∑ v ∈ S \ C, w.codegree {v} := by
  have hlhs : w.totalWeight - (w.induce C).totalWeight =
      ∑ e : Finset V, if ¬ e ⊆ C then w.weight e else 0 := by
    rw [totalWeight, totalWeight, ← sum_sub_distrib]
    refine sum_congr rfl fun e _ ↦ ?_
    dsimp only [induce]; split_ifs <;> ring
  have hrhs : ∑ v ∈ S \ C, w.codegree {v} =
      ∑ e : Finset V, ∑ v ∈ S \ C, if v ∈ e then w.weight e else 0 := by
    simp only [codegree, singleton_subset_iff]
    exact sum_comm
  rw [hlhs, hrhs]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases hC : e ⊆ C
  · simp only [hC, not_true_eq_false, ↓reduceIte]
    exact sum_nonneg fun u _ ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]
  · simp only [hC, not_false_eq_true, ↓reduceIte]
    by_cases hpos : 0 < w.weight e
    · rcases not_subset.mp hC with ⟨v, hve, hvC⟩
      have hvmem : v ∈ S \ C := mem_sdiff.mpr ⟨hS e hpos hve, hvC⟩
      calc w.weight e = (if v ∈ e then w.weight e else 0) := by simp [hve]
        _ ≤ ∑ u ∈ S \ C, if u ∈ e then w.weight e else 0 :=
            single_le_sum (f := fun u ↦ if u ∈ e then w.weight e else 0)
              (fun u _ ↦ by split_ifs; exacts [w.weight_nonneg e, le_rfl]) hvmem
    · have hzero : w.weight e = 0 := le_antisymm (not_lt.mp hpos) (w.weight_nonneg e)
      simp [hzero]

private lemma sum_codegree_le_mul_totalWeight_sub_induce [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) {A C : Finset V} (hdisj : Disjoint A C) :
    ∑ v ∈ A, w.codegree {v} ≤ (r : ℝ) * (w.totalWeight - (w.induce C).totalWeight) := by
  have hlhs : ∑ v ∈ A, w.codegree {v} =
      ∑ e : Finset V, ∑ v ∈ A, if v ∈ e then w.weight e else 0 := by
    simp only [codegree, singleton_subset_iff]
    exact sum_comm
  have hrhs : (r : ℝ) * (w.totalWeight - (w.induce C).totalWeight) =
      ∑ e : Finset V, if ¬ e ⊆ C then (r : ℝ) * w.weight e else 0 := by
    rw [totalWeight, totalWeight, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    dsimp only [induce]; split_ifs <;> ring
  rw [hlhs, hrhs]
  refine sum_le_sum fun e _ ↦ ?_
  by_cases hpos : 0 < w.weight e
  · have her : #e = r := w.card_eq_of_weight_pos hpos
    by_cases hC : e ⊆ C
    · simp only [hC, not_true_eq_false, ↓reduceIte]
      have hzero : ∑ v ∈ A, (if v ∈ e then w.weight e else 0) = 0 :=
        sum_eq_zero fun v hv ↦ ite_eq_right fun hve ↦ Finset.disjoint_left.mp hdisj hv (hC hve)
      rw [hzero]
    · simp only [hC, not_false_eq_true, ↓reduceIte]
      have hsum_eq : (∑ v ∈ A, if v ∈ e then w.weight e else 0) =
          (#(A.filter (· ∈ e)) : ℝ) * w.weight e := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hsum_eq]
      have hcard : #(A.filter (· ∈ e)) ≤ r :=
        her ▸ card_le_card fun v hv ↦ (mem_filter.mp hv).2
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hpos.le
  · have hzero : w.weight e = 0 := le_antisymm (not_lt.mp hpos) (w.weight_nonneg e)
    simp [hzero]

private def ofUniform [DecidableEq V] (H : UniformHypergraph r V) : WeightedHypergraph r V where
  weight e := if e ∈ H.edges then 1 else 0
  weight_nonneg e := by split_ifs <;> norm_num
  weight_eq_zero_of_card_ne e he := ite_eq_right fun hmem ↦ he (H.edge_card e hmem)

private lemma totalWeight_ofUniform [Fintype V] [DecidableEq V] (H : UniformHypergraph r V) :
    (ofUniform H).totalWeight = (#H.edges : ℝ) := by
  simp only [totalWeight, ofUniform]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one]

private lemma totalWeight_induce_ofUniform [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    ((ofUniform H).induce U).totalWeight = (#(H.induce U).edges : ℝ) := by
  have heq : (ofUniform H).induce U = ofUniform (H.induce U) := by
    ext e
    simp only [induce, ofUniform, mem_induce_edges_iff]
    by_cases hU : e ⊆ U <;> by_cases hH : e ∈ H.edges <;> simp [hU, hH]
  rw [heq, totalWeight_ofUniform]

private lemma codegree_ofUniform [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (T : Finset V) :
    (ofUniform H).codegree T = (H.codegree T : ℝ) := by
  simp only [codegree, ofUniform, UniformHypergraph.codegree_def]
  have hEq : (∑ e : Finset V, if T ⊆ e then if e ∈ H.edges then (1 : ℝ) else 0 else 0) =
      ∑ e ∈ H.edges.filter (T ⊆ ·), (1 : ℝ) := by
    rw [sum_filter, ← sum_subset (subset_univ H.edges)]
    · refine sum_congr rfl fun e he ↦ ?_
      by_cases hT : T ⊆ e <;> simp [he, hT]
    · intro e _ he
      by_cases hT : T ⊆ e <;> simp [he, hT]
  rw [hEq, sum_const, nsmul_eq_mul, mul_one]

private lemma isStrongIndep_ofUniform_iff [DecidableEq V]
    (H : UniformHypergraph r V) (I : Finset V) :
    (ofUniform H).IsStrongIndep I ↔ H.IsWeakIndep I := by
  simp only [IsStrongIndep, ofUniform, isWeakIndep_iff]
  refine ⟨fun h e he ↦ h e (by simp [he]), fun h e hpos ↦ ?_⟩
  by_cases he : e ∈ H.edges
  · exact h e he
  · simp [he] at hpos

end WeightedHypergraph

end WeightedHypergraph

/-! ### Replayable containers and single-step iteration -/

section ReplayableIteration

private def HasReplayableContainer {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w : WeightedHypergraph r V) (C τ ε : ℝ) : Prop :=
  ∃ f g : Finset V → Finset V,
    ∀ I : Finset V, w.IsStrongIndep I →
      f I ⊆ I ∧
      (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
      I ⊆ g I ∧
      (w.induce (g I)).totalWeight ≤ ε * w.totalWeight ∧
      (∀ T : Finset V, f I ⊆ T → T ⊆ I → f T = f I ∧ g T = g I)

private def iterStep {V : Type*} [Fintype V] [DecidableEq V]
    (stepFG : Finset V → (Finset V → Finset V) × (Finset V → Finset V)) :
    ℕ → Finset V → Finset V × Finset V
  | 0, _ => (∅, univ)
  | k + 1, X =>
    let p := iterStep stepFG k X
    (p.1 ∪ (stepFG p.2).1 X, (stepFG p.2).2 X)

private lemma iterStep_inv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w : WeightedHypergraph r V} {C₁ τ ε δ : ℝ}
    {stepFG : Finset V → (Finset V → Finset V) × (Finset V → Finset V)}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε0 : 0 ≤ ε)
    (hstep : ∀ U I : Finset V, w.IsStrongIndep I → I ⊆ U →
      (stepFG U).1 I ⊆ I ∧
      (#((stepFG U).1 I) : ℝ) ≤ C₁ * τ * (Fintype.card V : ℝ) ∧
      I ⊆ (stepFG U).2 I ∧
      ((w.induce ((stepFG U).2 I)).totalWeight ≤ ε * w.totalWeight ∨
        (w.induce ((stepFG U).2 I)).totalWeight ≤ (1 - δ) * (w.induce U).totalWeight) ∧
      (∀ T : Finset V, (stepFG U).1 I ⊆ T → T ⊆ I →
        (stepFG U).1 T = (stepFG U).1 I ∧ (stepFG U).2 T = (stepFG U).2 I)) :
    ∀ k : ℕ, ∀ I : Finset V, w.IsStrongIndep I →
      let p := iterStep stepFG k I
      p.1 ⊆ I ∧
      (#p.1 : ℝ) ≤ (k : ℝ) * C₁ * τ * (Fintype.card V : ℝ) ∧
      I ⊆ p.2 ∧
      ((w.induce p.2).totalWeight ≤ ε * w.totalWeight ∨
        (w.induce p.2).totalWeight ≤ (1 - δ) ^ k * w.totalWeight) ∧
      (∀ T : Finset V, p.1 ⊆ T → T ⊆ I → iterStep stepFG k T = p)
  | 0, I, _ => by
    refine ⟨empty_subset I, by simp [iterStep], subset_univ I, Or.inr ?_, fun _ _ _ ↦ rfl⟩
    simp [iterStep, WeightedHypergraph.induce_univ]
  | k + 1, I, hI => by
    obtain ⟨hSsub, hScard, hIU, hUwt, hrep⟩ := iterStep_inv hδ0 hδ1 hε0 hstep k I hI
    set p := iterStep stepFG k I
    obtain ⟨hfsub, hfcard, hIg, hgwt, hfgrep⟩ := hstep p.2 I hI hIU
    have h1δ : 0 ≤ 1 - δ := by linarith
    refine ⟨union_subset hSsub hfsub, ?_, hIg, ?_, ?_⟩
    · dsimp only [iterStep]
      have hcu : (#(p.1 ∪ (stepFG p.2).1 I) : ℝ) ≤
          (#p.1 : ℝ) + (#((stepFG p.2).1 I) : ℝ) := by
        exact_mod_cast card_union_le p.1 ((stepFG p.2).1 I)
      push_cast
      linarith
    · rcases hgwt with hleε | hstep_wt
      · exact Or.inl hleε
      · rcases hUwt with hUε | hUδ
        · refine Or.inl (hstep_wt.trans ?_)
          calc (1 - δ) * (w.induce p.2).totalWeight
              ≤ (1 - δ) * (ε * w.totalWeight) := mul_le_mul_of_nonneg_left hUε h1δ
            _ ≤ 1 * (ε * w.totalWeight) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε0 w.totalWeight_nonneg)
            _ = ε * w.totalWeight := one_mul _
        · exact Or.inr (hstep_wt.trans ((mul_le_mul_of_nonneg_left hUδ h1δ).trans_eq
            (by rw [pow_succ', mul_assoc])))
    · intro T hST hTI
      have hpT : iterStep stepFG k T = p := hrep T (subset_union_left.trans hST) hTI
      obtain ⟨hfT, hgT⟩ := hfgrep T (subset_union_right.trans hST) hTI
      dsimp only [iterStep]
      rw [hpT, hfT, hgT]

private lemma replayableContainer_of_singleStep.{u} {r : ℕ}
    (hsingle : ∀ {K' : ℝ}, 0 < K' →
      ∃ C₁ δ : ℝ, 0 < C₁ ∧ 0 < δ ∧ δ < 1 ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (w : WeightedHypergraph r V) {τ : ℝ},
          0 < τ → τ ≤ 1 → w.IsCodegreeBounded K' τ →
          HasReplayableContainer w C₁ τ (1 - δ))
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : WeightedHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 → w.IsCodegreeBounded K τ →
        HasReplayableContainer w C τ ε := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, fun {V} _ _ w {τ} hτ0 _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ univ, fun I _ ↦ ?_⟩⟩
    refine ⟨empty_subset I, by simp only [card_empty, Nat.cast_zero, one_mul]; positivity,
      subset_univ I, ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    rw [WeightedHypergraph.induce_univ]
    exact le_mul_of_one_le_left w.totalWeight_nonneg hε1
  · obtain ⟨C₁, δ, hC₁, hδ0, hδ1, hcont⟩ := hsingle (div_pos hK hε)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by linarith : 1 - δ < 1)
    refine ⟨((m : ℝ) + 1) * C₁, by positivity, fun {V} _ _ w {τ} hτ0 hτ1 hbdd ↦ ?_⟩
    classical
    let stepFG : Finset V → (Finset V → Finset V) × (Finset V → Finset V) := fun U ↦
      if hle : (w.induce U).totalWeight ≤ ε * w.totalWeight then
        (fun _ ↦ ∅, fun _ ↦ U)
      else
        let hbddU := w.isCodegreeBounded_induce hbdd hK.le hτ0.le hε (not_le.mp hle).le
        let hfg := hcont (w.induce U) hτ0 hτ1 hbddU
        (hfg.choose, fun X ↦ U ∩ hfg.choose_spec.choose X)
    have hstep : ∀ U I : Finset V, w.IsStrongIndep I → I ⊆ U →
        (stepFG U).1 I ⊆ I ∧
        (#((stepFG U).1 I) : ℝ) ≤ C₁ * τ * (Fintype.card V : ℝ) ∧
        I ⊆ (stepFG U).2 I ∧
        ((w.induce ((stepFG U).2 I)).totalWeight ≤ ε * w.totalWeight ∨
          (w.induce ((stepFG U).2 I)).totalWeight ≤ (1 - δ) * (w.induce U).totalWeight) ∧
        (∀ T : Finset V, (stepFG U).1 I ⊆ T → T ⊆ I →
          (stepFG U).1 T = (stepFG U).1 I ∧ (stepFG U).2 T = (stepFG U).2 I) := by
      intro U I hI hIU
      dsimp only [stepFG]
      split_ifs with hle
      · exact ⟨empty_subset I, by simp only [card_empty, Nat.cast_zero]; positivity,
          hIU, Or.inl hle, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
      · set hbddU := w.isCodegreeBounded_induce hbdd hK.le hτ0.le hε (not_le.mp hle).le
        set hfg := hcont (w.induce U) hτ0 hτ1 hbddU
        obtain ⟨hfsub, hfcard, hIg, hgwt, hfgrep⟩ := hfg.choose_spec.choose_spec I (hI.induce U)
        refine ⟨hfsub, hfcard, subset_inter hIU hIg, Or.inr ?_, fun T hT1 hT2 ↦ ?_⟩
        · rw [← WeightedHypergraph.induce_induce]; exact hgwt
        · obtain ⟨hfT, hgT⟩ := hfgrep T hT1 hT2
          exact ⟨hfT, congrArg (U ∩ ·) hgT⟩
    refine ⟨fun X ↦ (iterStep stepFG m X).1, fun X ↦ (iterStep stepFG m X).2, fun I hI ↦ ?_⟩
    obtain ⟨hSsub, hScard, hIU, hUwt, hrep⟩ := iterStep_inv hδ0.le hδ1.le hε.le hstep m I hI
    refine ⟨hSsub, hScard.trans ?_, hIU, ?_, fun T hT1 hT2 ↦ ?_⟩
    · have hmle : (m : ℝ) * C₁ ≤ ((m : ℝ) + 1) * C₁ := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmle hτ0.le) (Nat.cast_nonneg _)
    · rcases hUwt with hle | hpow
      · exact hle
      · exact hpow.trans (mul_le_mul_of_nonneg_right hm.le w.totalWeight_nonneg)
    · have hEq := hrep T hT1 hT2
      exact ⟨congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩

end ReplayableIteration

/-! ### Base case `r = 1` -/

section BaseCaseOne

private lemma singleStep_one.{u} {K : ℝ} (_hK : 0 < K) :
    ∃ C₁ δ : ℝ, 0 < C₁ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : WeightedHypergraph 1 V) {τ : ℝ},
        0 < τ → τ ≤ 1 → w.IsCodegreeBounded K τ →
        HasReplayableContainer w C₁ τ (1 - δ) := by
  refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, fun {V} _ _ w {τ} hτ0 _ _ ↦ ?_⟩
  classical
  refine ⟨fun _ ↦ ∅, fun _ ↦ univ.filter fun v : V ↦ w.weight {v} = 0, fun I hI ↦ ?_⟩
  refine ⟨empty_subset I, by simp only [card_empty, Nat.cast_zero, one_mul]; positivity,
    ?_, ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
  · intro v hv
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    by_contra hne
    have hpos : 0 < w.weight {v} := lt_of_le_of_ne (w.weight_nonneg {v}) (Ne.symm hne)
    exact hI {v} hpos (singleton_subset_iff.mpr hv)
  · have hzero : (w.induce (univ.filter fun v : V ↦ w.weight {v} = 0)).totalWeight = 0 := by
      refine sum_eq_zero fun e _ ↦ ?_
      dsimp only [WeightedHypergraph.induce]
      split_ifs with hsub
      · by_cases he1 : #e = 1
        · rcases card_eq_one.mp he1 with ⟨v, rfl⟩
          exact (mem_filter.mp (hsub (mem_singleton_self v))).2
        · exact w.weight_eq_zero_of_card_ne e he1
      · rfl
    rw [hzero]
    have hnn := w.totalWeight_nonneg
    linarith

end BaseCaseOne

/-! ### Weighted scythe algorithm and inductive step `r → r + 1` -/

section ScytheAlgorithm

private def actWeight {r : ℕ} {V : Type*} (w₁ : WeightedHypergraph (r + 1) V)
    (act : Finset (Finset V)) : ℝ :=
  ∑ e ∈ act, w₁.weight e

private def actDeg {r : ℕ} {V : Type*} [DecidableEq V] (w₁ : WeightedHypergraph (r + 1) V)
    (act : Finset (Finset V)) (v : V) : ℝ :=
  ∑ e ∈ act, if v ∈ e then w₁.weight e else 0

private def codegreeFn {V : Type*} [Fintype V] [DecidableEq V] (a : Finset V → ℝ)
    (T : Finset V) : ℝ :=
  ∑ e : Finset V, if T ⊆ e then a e else 0

private noncomputable def pickMaxDeg {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (act : Finset (Finset V)) : V :=
  (Finset.exists_max_image univ (actDeg w₁ act) hVne).choose

private lemma actDeg_le_pickMaxDeg {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (act : Finset (Finset V)) (u : V) :
    actDeg w₁ act u ≤ actDeg w₁ act (pickMaxDeg hVne w₁ act) :=
  (Finset.exists_max_image univ (actDeg w₁ act) hVne).choose_spec.2 u (mem_univ u)

private structure ScytheState (V : Type*) where
  act : Finset (Finset V)
  aWeight : Finset V → ℝ
  S : Finset V
  W : Finset V
  E2 : Finset (Finset V)

private noncomputable def addLink {r : ℕ} {V : Type*} [DecidableEq V]
    (w₁ : WeightedHypergraph (r + 1) V) (act : Finset (Finset V)) (v : V)
    (a : Finset V → ℝ) (e' : Finset V) : ℝ :=
  a e' + if v ∉ e' ∧ insert v e' ∈ act then w₁.weight (insert v e') else 0

private noncomputable def scytheStep {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (D : ℕ → ℝ) (X : Finset V) (st : ScytheState V) : ScytheState V := by
  classical
  let v := pickMaxDeg hVne w₁ st.act
  exact if v ∈ X then
    let a' := addLink w₁ st.act v st.aWeight
    let act' := st.act.filter fun e ↦
      v ∉ e ∧ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → codegreeFn a' T < D #T
    ⟨act', a', insert v st.S, st.W, st.E2 ∪ st.act.filter (v ∈ ·)⟩
  else
    ⟨st.act.filter (v ∉ ·), st.aWeight, st.S, insert v st.W, st.E2⟩

private noncomputable def scytheLoop {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (D : ℕ → ℝ) (X : Finset V) : ℕ → ScytheState V → ScytheState V
  | 0, st => st
  | k + 1, st => by
    classical
    exact if 2 * actWeight w₁ st.act ≤ w₁.totalWeight then st
    else scytheLoop hVne w₁ D X k (scytheStep hVne w₁ D X st)

private lemma scytheStep_S_subset {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (D : ℕ → ℝ) (X : Finset V) (st : ScytheState V) :
    st.S ⊆ (scytheStep hVne w₁ D X st).S := by
  classical
  dsimp only [scytheStep]
  split_ifs
  · exact subset_insert _ _
  · exact Subset.rfl

private lemma scytheLoop_S_subset {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (D : ℕ → ℝ) (X : Finset V) :
    ∀ (k : ℕ) (st : ScytheState V), st.S ⊆ (scytheLoop hVne w₁ D X k st).S
  | 0, _ => Subset.rfl
  | k + 1, st => by
    classical
    dsimp only [scytheLoop]
    split_ifs
    · exact Subset.rfl
    · exact (scytheStep_S_subset hVne w₁ D X st).trans
        (scytheLoop_S_subset hVne w₁ D X k (scytheStep hVne w₁ D X st))

private lemma scytheLoop_congr {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty) (w₁ : WeightedHypergraph (r + 1) V)
    (D : ℕ → ℝ) {I T : Finset V} :
    ∀ (k : ℕ) (st : ScytheState V),
      (scytheLoop hVne w₁ D I k st).S ⊆ T → T ⊆ I →
      scytheLoop hVne w₁ D T k st = scytheLoop hVne w₁ D I k st
  | 0, _, _, _ => rfl
  | k + 1, st, hST, hTI => by
    classical
    dsimp only [scytheLoop] at hST ⊢
    split_ifs at hST ⊢ with hhalt
    · rfl
    · set v := pickMaxDeg hVne w₁ st.act
      have hiff : v ∈ T ↔ v ∈ I := by
        refine ⟨fun hvT ↦ hTI hvT, fun hvI ↦ ?_⟩
        have hvS : v ∈ (scytheStep hVne w₁ D I st).S := by
          dsimp only [scytheStep]; simp [v, hvI]
        exact hST (scytheLoop_S_subset hVne w₁ D I k _ hvS)
      have hstepEq : scytheStep hVne w₁ D T st = scytheStep hVne w₁ D I st := by
        dsimp only [scytheStep]
        by_cases hvI : v ∈ I
        · have hvT : v ∈ T := hiff.mpr hvI
          simp [v, hvI, hvT]
        · have hvT : v ∉ T := fun h ↦ hvI (hiff.mp h)
          simp [v, hvI, hvT]
      rw [hstepEq]
      exact scytheLoop_congr hVne w₁ D k (scytheStep hVne w₁ D I st) hST hTI

private lemma sum_actDeg_eq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ : WeightedHypergraph (r + 1) V) {act : Finset (Finset V)}
    (hcard : ∀ e ∈ act, #e = r + 1) :
    ∑ v : V, actDeg w₁ act v = ((r + 1 : ℕ) : ℝ) * actWeight w₁ act := by
  simp only [actDeg, actWeight]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, hcard e he, nsmul_eq_mul]

private lemma actDeg_pickMaxDeg_gt {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w w₁ : WeightedHypergraph (r + 1) V} (hwpos : 0 < w.totalWeight)
    (hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight)
    {act : Finset (Finset V)} (hcard : ∀ e ∈ act, #e = r + 1)
    (hnot : ¬ 2 * actWeight w₁ act ≤ w₁.totalWeight) :
    w.totalWeight / (2 * (Fintype.card V : ℝ)) < actDeg w₁ act (pickMaxDeg hVne w₁ act) := by
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
  have hsum : ∑ v : V, actDeg w₁ act v ≤
      (Fintype.card V : ℝ) * actDeg w₁ act (pickMaxDeg hVne w₁ act) :=
    (sum_le_sum fun u _ ↦ actDeg_le_pickMaxDeg hVne w₁ act u).trans_eq
      (by rw [sum_const, card_univ, nsmul_eq_mul])
  rw [sum_actDeg_eq w₁ hcard] at hsum
  have hact_gt : w₁.totalWeight < 2 * actWeight w₁ act := not_le.mp hnot
  have hact_pos : 0 < actWeight w₁ act := by linarith
  have hr2 : (2 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hr
  have hmul : w.totalWeight / 2 <
      (Fintype.card V : ℝ) * actDeg w₁ act (pickMaxDeg hVne w₁ act) := by
    nlinarith
  rw [div_lt_iff₀ (by positivity)]
  linarith

private lemma exists_mem_act_of_actDeg_pos {r : ℕ} {V : Type*} [DecidableEq V]
    {w₁ : WeightedHypergraph (r + 1) V} {act : Finset (Finset V)} {v : V}
    (hpos : 0 < actDeg w₁ act v) : ∃ e ∈ act, v ∈ e := by
  by_contra hnone
  push Not at hnone
  have hzero : actDeg w₁ act v = 0 := sum_eq_zero fun e he ↦ ite_eq_right (hnone e he)
  linarith

private lemma card_act_scytheStep_lt {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w w₁ : WeightedHypergraph (r + 1) V} (hwpos : 0 < w.totalWeight)
    (hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight) (D : ℕ → ℝ) (X : Finset V)
    {st : ScytheState V} (hcard : ∀ e ∈ st.act, #e = r + 1)
    (hnot : ¬ 2 * actWeight w₁ st.act ≤ w₁.totalWeight) :
    #(scytheStep hVne w₁ D X st).act < #st.act := by
  classical
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
  have hdeg_pos : 0 < actDeg w₁ st.act (pickMaxDeg hVne w₁ st.act) :=
    lt_trans (by positivity) (actDeg_pickMaxDeg_gt hr hVne hwpos hw₁_ge hcard hnot)
  obtain ⟨e₀, he₀act, hv₀⟩ := exists_mem_act_of_actDeg_pos hdeg_pos
  have hsub : (scytheStep hVne w₁ D X st).act ⊆ st.act := by
    dsimp only [scytheStep]; split_ifs <;> exact filter_subset _ _
  have hnotmem : e₀ ∉ (scytheStep hVne w₁ D X st).act := by
    dsimp only [scytheStep]; split_ifs <;> simp [hv₀]
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hnotmem (hEq ▸ he₀act)⟩)

private lemma scytheLoop_halted {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w w₁ : WeightedHypergraph (r + 1) V} (hwpos : 0 < w.totalWeight)
    (hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight) (D : ℕ → ℝ) (X : Finset V) :
    ∀ (k : ℕ) (st : ScytheState V), (∀ e ∈ st.act, #e = r + 1) →
      2 * actWeight w₁ (scytheLoop hVne w₁ D X k st).act ≤ w₁.totalWeight ∨
      #(scytheLoop hVne w₁ D X k st).act + k ≤ #st.act
  | 0, _, _ => Or.inr (by simp [scytheLoop])
  | k + 1, st, hcard => by
    classical
    dsimp only [scytheLoop]
    split_ifs with hhalt
    · exact Or.inl hhalt
    · have hsub : (scytheStep hVne w₁ D X st).act ⊆ st.act := by
        dsimp only [scytheStep]; split_ifs <;> exact filter_subset _ _
      have hlt := card_act_scytheStep_lt hr hVne hwpos hw₁_ge D X hcard hhalt
      rcases scytheLoop_halted hr hVne hwpos hw₁_ge D X k (scytheStep hVne w₁ D X st)
          (fun e he ↦ hcard e (hsub he)) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by omega)

private lemma sum_addLink_eq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ : WeightedHypergraph (r + 1) V) (act : Finset (Finset V)) (v : V) (a : Finset V → ℝ) :
    ∑ e' : Finset V, addLink w₁ act v a e' = (∑ e' : Finset V, a e') + actDeg w₁ act v := by
  simp only [addLink, sum_add_distrib]
  congr 1
  rw [← sum_filter, actDeg, ← sum_filter]
  refine sum_bij (fun e' _ ↦ insert v e') ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e' he'
    rcases (mem_filter.mp he').2 with ⟨_, hins⟩
    exact mem_filter.mpr ⟨hins, mem_insert_self v e'⟩
  · intro e₁ h₁ e₂ h₂ hEq
    have hv₁ : v ∉ e₁ := (mem_filter.mp h₁).2.1
    have hv₂ : v ∉ e₂ := (mem_filter.mp h₂).2.1
    have := congrArg (fun s ↦ s.erase v) hEq
    rwa [erase_insert hv₁, erase_insert hv₂] at this
  · intro e he
    rcases mem_filter.mp he with ⟨heact, hve⟩
    exact ⟨e.erase v, mem_filter.mpr ⟨mem_univ _, notMem_erase v e, by rwa [insert_erase hve]⟩,
      insert_erase hve⟩

private lemma codegreeFn_addLink_eq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w₁ : WeightedHypergraph (r + 1) V) (act : Finset (Finset V)) (v : V)
    (a : Finset V → ℝ) (T : Finset V) :
    codegreeFn (addLink w₁ act v a) T = codegreeFn a T +
      if v ∈ T then 0 else ∑ e ∈ act, if insert v T ⊆ e then w₁.weight e else 0 := by
  have hsplit : codegreeFn (addLink w₁ act v a) T = codegreeFn a T +
      ∑ e' : Finset V, if T ⊆ e' then
        if v ∉ e' ∧ insert v e' ∈ act then w₁.weight (insert v e') else 0 else 0 := by
    simp only [codegreeFn, addLink, ← sum_add_distrib]
    refine sum_congr rfl fun e' _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  congr 1
  split_ifs with hvT
  · refine sum_eq_zero fun e' _ ↦ ?_
    split_ifs with hTe hcond
    · exact absurd (hTe hvT) hcond.1
    · rfl
    · rfl
  · have hrew : (∑ e' : Finset V, if T ⊆ e' then
        if v ∉ e' ∧ insert v e' ∈ act then w₁.weight (insert v e') else 0 else 0) =
        ∑ e' ∈ univ.filter (fun e' : Finset V ↦ T ⊆ e' ∧ v ∉ e' ∧ insert v e' ∈ act),
          w₁.weight (insert v e') := by
      rw [sum_filter]
      refine sum_congr rfl fun e' _ ↦ ?_
      by_cases h1 : T ⊆ e' <;> by_cases h2 : v ∉ e' ∧ insert v e' ∈ act <;> simp [h1, h2]
    rw [hrew, ← sum_filter]
    refine sum_bij (fun e' _ ↦ insert v e') ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro e' he'
      rcases (mem_filter.mp he').2 with ⟨hTe, _, hins⟩
      exact mem_filter.mpr ⟨hins, insert_subset_insert v hTe⟩
    · intro e₁ h₁ e₂ h₂ hEq
      have hv₁ : v ∉ e₁ := (mem_filter.mp h₁).2.2.1
      have hv₂ : v ∉ e₂ := (mem_filter.mp h₂).2.2.1
      have := congrArg (fun s ↦ s.erase v) hEq
      rwa [erase_insert hv₁, erase_insert hv₂] at this
    · intro e he
      rcases mem_filter.mp he with ⟨heact, hsub⟩
      have hve : v ∈ e := hsub (mem_insert_self v T)
      have hTe : T ⊆ e.erase v := fun x hx ↦
        mem_erase.mpr ⟨fun hxv ↦ hvT (hxv ▸ hx), hsub (mem_insert_of_mem hx)⟩
      exact ⟨e.erase v,
        mem_filter.mpr ⟨mem_univ _, hTe, notMem_erase v e, by rwa [insert_erase hve]⟩,
        insert_erase hve⟩

private structure ScytheInv {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w w₁ : WeightedHypergraph (r + 1) V) (Vhigh : Finset V) (supp₁ : Finset (Finset V))
    (K τ : ℝ) (D : ℕ → ℝ) (st : ScytheState V) : Prop where
  act_sub : st.act ⊆ supp₁
  a_nonneg : ∀ e', 0 ≤ st.aWeight e'
  a_card : ∀ e', #e' ≠ r → st.aWeight e' = 0
  a_high : ∀ e', 0 < st.aWeight e' → e' ⊆ Vhigh
  act_unsat : ∀ e ∈ st.act, ∀ T ⊆ e, 1 ≤ #T → #T ≤ r → codegreeFn st.aWeight T < D #T
  a_codeg : ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
    codegreeFn st.aWeight T ≤ 2 * K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)
  S_disj : ∀ v ∈ st.S, ∀ e ∈ st.act, v ∉ e
  S_card_le : (#st.S : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) ≤
    ∑ e' : Finset V, st.aWeight e'
  E2_disj : Disjoint st.E2 st.act
  E2_sub : st.E2 ⊆ supp₁
  E2_sum : ∑ e ∈ st.E2, w₁.weight e = ∑ e' : Finset V, st.aWeight e'
  removed : ∀ e ∈ supp₁, e ∉ st.act →
    (∃ u ∈ e, u ∈ st.W) ∨ e ∈ st.E2 ∨
      (∃ T ⊆ e, 1 ≤ #T ∧ #T ≤ r ∧ D #T ≤ codegreeFn st.aWeight T)

private lemma scytheInv_init {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w w₁ : WeightedHypergraph (r + 1) V} {Vhigh : Finset V} {supp₁ : Finset (Finset V)}
    {K τ : ℝ} (hK : 0 < K) (hτ0 : 0 < τ) (hwpos : 0 < w.totalWeight)
    (hVpos : (0 : ℝ) < (Fintype.card V : ℝ)) :
    ScytheInv w w₁ Vhigh supp₁ K τ (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ))
      ⟨supp₁, fun _ ↦ 0, ∅, ∅, ∅⟩ where
  act_sub := Subset.rfl
  a_nonneg _ := le_rfl
  a_card _ _ := rfl
  a_high _ h := absurd h (lt_irrefl 0)
  act_unsat _ _ T _ _ _ := by
    have hzero : codegreeFn (fun _ : Finset V ↦ (0 : ℝ)) T = 0 := by simp [codegreeFn]
    rw [hzero]; positivity
  a_codeg ℓ _ _ T _ := by
    have hzero : codegreeFn (fun _ : Finset V ↦ (0 : ℝ)) T = 0 := by simp [codegreeFn]
    rw [hzero]; positivity
  S_disj _ hv := absurd hv (notMem_empty _)
  S_card_le := by simp
  E2_disj := disjoint_empty_left _
  E2_sub := empty_subset _
  E2_sum := by simp
  removed _ he hne := absurd he hne

private lemma scytheInv_step {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} {Vhigh : Finset V} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hwpos : 0 < w.totalWeight)
    (hbdd : w.IsCodegreeBounded K τ)
    {w₁ : WeightedHypergraph (r + 1) V} (hw₁_eq : w₁ = w.induce Vhigh)
    (hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight)
    {supp₁ : Finset (Finset V)} (hsupp : ∀ e, e ∈ supp₁ ↔ 0 < w₁.weight e)
    (X : Finset V) {st : ScytheState V}
    (hinv : ScytheInv w w₁ Vhigh supp₁ K τ
      (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)) st)
    (hnot : ¬ 2 * actWeight w₁ st.act ≤ w₁.totalWeight) :
    ScytheInv w w₁ Vhigh supp₁ K τ
      (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ))
      (scytheStep hVne w₁ (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)) X st) := by
  classical
  set D : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)
  set v := pickMaxDeg hVne w₁ st.act
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
  have hcard_act : ∀ e ∈ st.act, #e = r + 1 := fun e he ↦
    w₁.card_eq_of_weight_pos ((hsupp e).mp (hinv.act_sub he))
  have hdeg_gt : w.totalWeight / (2 * (Fintype.card V : ℝ)) < actDeg w₁ st.act v :=
    actDeg_pickMaxDeg_gt hr hVne hwpos hw₁_ge hcard_act hnot
  dsimp only [scytheStep]
  split_ifs with hvX
  · set a' := addLink w₁ st.act v st.aWeight
    set act' := st.act.filter fun e ↦
      v ∉ e ∧ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → codegreeFn a' T < D #T
    have ha_le : ∀ e', st.aWeight e' ≤ a' e' := fun e' ↦ by
      dsimp only [a', addLink]
      have hterm : 0 ≤ (if v ∉ e' ∧ insert v e' ∈ st.act then w₁.weight (insert v e') else 0) := by
        split_ifs; exacts [w₁.weight_nonneg _, le_rfl]
      linarith
    have hcodeg_mono : ∀ T, codegreeFn st.aWeight T ≤ codegreeFn a' T := fun T ↦
      sum_le_sum fun e' _ ↦ by split_ifs; exacts [ha_le e', le_rfl]
    have hvnotS : v ∉ st.S := by
      intro hvS
      obtain ⟨e₀, he₀act, hv₀⟩ := exists_mem_act_of_actDeg_pos (lt_trans (by positivity) hdeg_gt)
      exact hinv.S_disj v hvS e₀ he₀act hv₀
    refine
      { act_sub := (filter_subset _ _).trans hinv.act_sub
        a_nonneg := fun e' ↦ (hinv.a_nonneg e').trans (ha_le e')
        a_card := fun e' hne ↦ by
          dsimp only [a', addLink]
          rw [hinv.a_card e' hne, zero_add]
          refine ite_eq_right fun ⟨hvnot, hins⟩ ↦ hne ?_
          have hcard_ins := hcard_act (insert v e') hins
          rw [card_insert_of_notMem hvnot] at hcard_ins
          omega
        a_high := fun e' hpos ↦ by
          dsimp only [a', addLink] at hpos
          by_cases hold : 0 < st.aWeight e'
          · exact hinv.a_high e' hold
          · have hzero : st.aWeight e' = 0 := le_antisymm (not_lt.mp hold) (hinv.a_nonneg e')
            rw [hzero, zero_add] at hpos
            split_ifs at hpos with hcond
            · have hw₁pos : 0 < w₁.weight (insert v e') := hpos
              rw [hw₁_eq] at hw₁pos
              dsimp only [WeightedHypergraph.induce] at hw₁pos
              split_ifs at hw₁pos with hsub
              · exact (subset_insert v e').trans hsub
              · exact absurd hw₁pos (lt_irrefl 0)
            · exact absurd hpos (lt_irrefl 0)
        act_unsat := fun e he T hTe h1 h2 ↦
          (mem_filter.mp he).2.2 T (mem_powerset.mpr hTe) h1 h2
        a_codeg := fun ℓ h1 h2 T hT ↦ by
          rw [codegreeFn_addLink_eq]
          by_cases hsat : D ℓ ≤ codegreeFn st.aWeight T
          · have hzero_add : (if v ∈ T then (0 : ℝ) else
                ∑ e ∈ st.act, if insert v T ⊆ e then w₁.weight e else 0) = 0 := by
              split_ifs with hvT
              · rfl
              · refine sum_eq_zero fun e heact ↦ ite_eq_right fun hins ↦ ?_
                have hlt := hinv.act_unsat e heact T ((subset_insert v T).trans hins)
                  (hT ▸ h1) (hT ▸ h2)
                rw [hT] at hlt
                linarith
            rw [hzero_add, add_zero]
            exact hinv.a_codeg ℓ h1 h2 T hT
          · push Not at hsat
            split_ifs with hvT
            · rw [add_zero]
              have hD_pos : 0 ≤ D ℓ := by dsimp only [D]; positivity
              have h2D : 2 * K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ) = 2 * D ℓ := by
                dsimp only [D]; ring
              rw [h2D]; linarith
            · have hsum_le : (∑ e ∈ st.act, if insert v T ⊆ e then w₁.weight e else 0) ≤
                  w.codegree (insert v T) := by
                calc (∑ e ∈ st.act, if insert v T ⊆ e then w₁.weight e else 0)
                    ≤ ∑ e : Finset V, if insert v T ⊆ e then w₁.weight e else 0 :=
                      sum_le_univ_sum_of_nonneg fun e ↦ by
                        split_ifs; exacts [w₁.weight_nonneg e, le_rfl]
                  _ = w₁.codegree (insert v T) := rfl
                  _ ≤ w.codegree (insert v T) := by rw [hw₁_eq]; exact w.codegree_induce_le Vhigh _
              have hins_card : #(insert v T) = ℓ + 1 := by rw [card_insert_of_notMem hvT, hT]
              have hbdd_ins := hbdd (ℓ + 1) (by omega) (by omega) (insert v T) hins_card
              have hsub1 : (ℓ + 1) - 1 = ℓ := by omega
              rw [hsub1] at hbdd_ins
              have hcodeg_le : w.codegree (insert v T) ≤ D ℓ := by
                dsimp only [D]; exact (le_div_iff₀ hVpos).mpr hbdd_ins
              have h2D : 2 * K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ) = 2 * D ℓ := by
                dsimp only [D]; ring
              rw [h2D]; linarith
        S_disj := fun u hu e he ↦ by
          rcases mem_insert.mp hu with rfl | huS
          · exact (mem_filter.mp he).2.1
          · exact hinv.S_disj u huS e (mem_filter.mp he).1
        S_card_le := by
          rw [sum_addLink_eq, card_insert_of_notMem hvnotS]
          push_cast
          have h1 := hinv.S_card_le
          linarith
        E2_disj := by
          refine Finset.disjoint_left.mpr fun e heE heact ↦ ?_
          rcases mem_union.mp heE with heE2 | hev
          · exact Finset.disjoint_left.mp hinv.E2_disj heE2 (mem_filter.mp heact).1
          · exact (mem_filter.mp heact).2.1 (mem_filter.mp hev).2
        E2_sub := union_subset hinv.E2_sub ((filter_subset _ _).trans hinv.act_sub)
        E2_sum := by
          have hdisj : Disjoint st.E2 (st.act.filter (v ∈ ·)) :=
            hinv.E2_disj.mono_right (filter_subset _ _)
          rw [sum_union hdisj, hinv.E2_sum, sum_addLink_eq, actDeg, sum_filter]
        removed := fun e hesupp henot ↦ by
          by_cases heact : e ∈ st.act
          · by_cases hve : v ∈ e
            · exact Or.inr (Or.inl (mem_union_right _ (mem_filter.mpr ⟨heact, hve⟩)))
            · have hfail : ¬ ∀ T ∈ e.powerset, 1 ≤ #T → #T ≤ r → codegreeFn a' T < D #T :=
                fun hall ↦ henot (mem_filter.mpr ⟨heact, hve, hall⟩)
              push Not at hfail
              rcases hfail with ⟨T, hTe, h1, h2, hge⟩
              exact Or.inr (Or.inr ⟨T, mem_powerset.mp hTe, h1, h2, hge⟩)
          · rcases hinv.removed e hesupp heact with hW | hE2 | ⟨T, hTe, h1, h2, hge⟩
            · exact Or.inl hW
            · exact Or.inr (Or.inl (mem_union_left _ hE2))
            · exact Or.inr (Or.inr ⟨T, hTe, h1, h2, hge.trans (hcodeg_mono T)⟩) }
  · refine
      { act_sub := (filter_subset _ _).trans hinv.act_sub
        a_nonneg := hinv.a_nonneg
        a_card := hinv.a_card
        a_high := hinv.a_high
        act_unsat := fun e he ↦ hinv.act_unsat e (mem_filter.mp he).1
        a_codeg := hinv.a_codeg
        S_disj := fun u hu e he ↦ hinv.S_disj u hu e (mem_filter.mp he).1
        S_card_le := hinv.S_card_le
        E2_disj := hinv.E2_disj.mono_right (filter_subset _ _)
        E2_sub := hinv.E2_sub
        E2_sum := hinv.E2_sum
        removed := fun e hesupp henot ↦ by
          by_cases heact : e ∈ st.act
          · have hve : v ∈ e := by
              by_contra hvnot
              exact henot (mem_filter.mpr ⟨heact, hvnot⟩)
            exact Or.inl ⟨v, hve, mem_insert_self v st.W⟩
          · rcases hinv.removed e hesupp heact with ⟨u, hue, huW⟩ | hE2 | hsat
            · exact Or.inl ⟨u, hue, mem_insert_of_mem huW⟩
            · exact Or.inr (Or.inl hE2)
            · exact Or.inr (Or.inr hsat) }

private lemma scytheInv_loop {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (hVne : (univ : Finset V).Nonempty)
    {w : WeightedHypergraph (r + 1) V} {Vhigh : Finset V} {K τ : ℝ}
    (hK : 0 < K) (hτ0 : 0 < τ) (hwpos : 0 < w.totalWeight)
    (hbdd : w.IsCodegreeBounded K τ)
    {w₁ : WeightedHypergraph (r + 1) V} (hw₁_eq : w₁ = w.induce Vhigh)
    (hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight)
    {supp₁ : Finset (Finset V)} (hsupp : ∀ e, e ∈ supp₁ ↔ 0 < w₁.weight e) (X : Finset V) :
    ∀ (k : ℕ) (st : ScytheState V),
      ScytheInv w w₁ Vhigh supp₁ K τ
        (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)) st →
      ScytheInv w w₁ Vhigh supp₁ K τ
        (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ))
        (scytheLoop hVne w₁ (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)) X k st)
  | 0, _, hinv => hinv
  | k + 1, st, hinv => by
    classical
    dsimp only [scytheLoop]
    split_ifs with hhalt
    · exact hinv
    · exact scytheInv_loop hr hVne hK hτ0 hwpos hbdd hw₁_eq hw₁_ge hsupp X k _
        (scytheInv_step hr hVne hK hτ0 hwpos hbdd hw₁_eq hw₁_ge hsupp X hinv hhalt)

private structure ScytheIndepInv {r : ℕ} {V : Type*}
    (w : WeightedHypergraph (r + 1) V) (I : Finset V) (st : ScytheState V) : Prop where
  S_sub : st.S ⊆ I
  W_disj : Disjoint st.W I
  a_indep : ∀ e', 0 < st.aWeight e' → ¬ e' ⊆ I

private lemma scytheIndepInv_step {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty)
    {w w₁ : WeightedHypergraph (r + 1) V} {Vhigh : Finset V} (hw₁_eq : w₁ = w.induce Vhigh)
    (D : ℕ → ℝ) {I : Finset V} (hI : w.IsStrongIndep I)
    {st : ScytheState V} (ha_nn : ∀ e', 0 ≤ st.aWeight e')
    (hind : ScytheIndepInv w I st) :
    ScytheIndepInv w I (scytheStep hVne w₁ D I st) := by
  classical
  set v := pickMaxDeg hVne w₁ st.act
  dsimp only [scytheStep]
  split_ifs with hvI
  · refine
      { S_sub := insert_subset hvI hind.S_sub
        W_disj := hind.W_disj
        a_indep := fun e' hpos he'I ↦ ?_ }
    dsimp only [addLink] at hpos
    by_cases hold : 0 < st.aWeight e'
    · exact hind.a_indep e' hold he'I
    · have hzero : st.aWeight e' = 0 := le_antisymm (not_lt.mp hold) (ha_nn e')
      rw [hzero, zero_add] at hpos
      split_ifs at hpos with hcond
      · have hwpos_e : 0 < w.weight (insert v e') := by
          have h' : 0 < (w.induce Vhigh).weight (insert v e') := by
            rw [← hw₁_eq]; exact hpos
          dsimp only [WeightedHypergraph.induce] at h'
          split_ifs at h'; exacts [h', absurd h' (lt_irrefl 0)]
        exact hI (insert v e') hwpos_e (insert_subset hvI he'I)
      · exact absurd hpos (lt_irrefl 0)
  · refine
      { S_sub := hind.S_sub
        W_disj := Finset.disjoint_insert_left.mpr ⟨hvI, hind.W_disj⟩
        a_indep := hind.a_indep }

private lemma scytheIndepInv_loop {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hVne : (univ : Finset V).Nonempty)
    {w w₁ : WeightedHypergraph (r + 1) V} {Vhigh : Finset V} (hw₁_eq : w₁ = w.induce Vhigh)
    (D : ℕ → ℝ) {I : Finset V} (hI : w.IsStrongIndep I) :
    ∀ (k : ℕ) (st : ScytheState V),
      (∀ e', 0 ≤ st.aWeight e') →
      ScytheIndepInv w I st → ScytheIndepInv w I (scytheLoop hVne w₁ D I k st)
  | 0, _, _, hind => hind
  | k + 1, st, ha_nn, hind => by
    classical
    dsimp only [scytheLoop]
    split_ifs with hhalt
    · exact hind
    · have ha_nn' : ∀ e', 0 ≤ (scytheStep hVne w₁ D I st).aWeight e' := by
        intro e'; dsimp only [scytheStep]
        split_ifs
        · dsimp only [addLink]
          exact add_nonneg (ha_nn e') (by split_ifs; exacts [w₁.weight_nonneg _, le_rfl])
        · exact ha_nn e'
      exact scytheIndepInv_loop hVne hw₁_eq D hI k _ ha_nn'
        (scytheIndepInv_step hVne hw₁_eq D hI ha_nn hind)

private lemma scythe_card_S_le {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) {w w₁ : WeightedHypergraph (r + 1) V} {Vhigh : Finset V}
    {supp₁ : Finset (Finset V)} {K τ : ℝ} (hK : 0 < K) (hτ0 : 0 < τ)
    (hwpos : 0 < w.totalWeight) (hVpos : (0 : ℝ) < (Fintype.card V : ℝ))
    {st : ScytheState V}
    (hinv : ScytheInv w w₁ Vhigh supp₁ K τ
      (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)) st) :
    (#st.S : ℝ) ≤ 4 * K * τ * (Fintype.card V : ℝ) := by
  let aHyp : WeightedHypergraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hsum_deg : (r : ℝ) * aHyp.totalWeight ≤ 2 * K * τ * w.totalWeight := by
    rw [← aHyp.sum_codegree_singleton]
    have hle : ∑ u : V, aHyp.codegree {u} ≤
        ∑ _u : V, (2 * K * τ * w.totalWeight / (Fintype.card V : ℝ)) :=
      sum_le_sum fun u _ ↦ by
        have h := hinv.a_codeg 1 le_rfl hr {u} (card_singleton u)
        simpa [aHyp, WeightedHypergraph.codegree, codegreeFn] using h
    refine hle.trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp [hVpos.ne']
  have ha_le : aHyp.totalWeight ≤ 2 * K * τ * w.totalWeight := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith [aHyp.totalWeight_nonneg]
  have hS := hinv.S_card_le
  change (#st.S : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) ≤ aHyp.totalWeight at hS
  have hS_le : (#st.S : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) ≤
      2 * K * τ * w.totalWeight := hS.trans ha_le
  have hmul : (#st.S : ℝ) * w.totalWeight ≤
      (4 * K * τ * (Fintype.card V : ℝ)) * w.totalWeight := by
    have h1 := mul_le_mul_of_nonneg_right hS_le (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ))
    have hEq : (#st.S : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) *
        (2 * (Fintype.card V : ℝ)) = (#st.S : ℝ) * w.totalWeight := by
      field_simp [hVpos.ne']
    linarith
  exact le_of_mul_le_mul_right hmul hwpos

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s₁ s₂ : Finset α) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  linarith [sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f),
    sum_nonneg fun x (_ : x ∈ s₁ ∩ s₂) ↦ hf x]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) (s : Finset ι) (g : ι → Finset α) :
    ∑ x ∈ s.biUnion g, f x ≤ ∑ i ∈ s, ∑ x ∈ g i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_of_nonneg hf (g a) (s.biUnion g)).trans (add_le_add le_rfl ih)

private lemma scythe_loss_bound {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w w₁ : WeightedHypergraph (r + 1) V} {Vhigh : Finset V}
    {supp₁ : Finset (Finset V)} {K τ : ℝ} (hK : 0 < K) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hwpos : 0 < w.totalWeight) (hVpos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hbdd : w.IsCodegreeBounded K τ)
    (hw₁_eq : w₁ = w.induce Vhigh) (hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight)
    (hsupp : ∀ e, e ∈ supp₁ ↔ 0 < w₁.weight e)
    {st : ScytheState V}
    (hinv : ScytheInv w w₁ Vhigh supp₁ K τ
      (fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)) st)
    (hhalt : 2 * actWeight w₁ st.act ≤ w₁.totalWeight) :
    w.totalWeight / 4 ≤
      (∑ e ∈ supp₁.filter (fun e ↦ ∃ u ∈ e, u ∈ st.W), w₁.weight e) +
      ((1 + (2 : ℝ) ^ r) / τ) * (∑ e' : Finset V, st.aWeight e') := by
  classical
  set D : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)
  let aHyp : WeightedHypergraph r V := ⟨st.aWeight, hinv.a_nonneg, hinv.a_card⟩
  have hsupp_sum : ∑ e ∈ supp₁, w₁.weight e = w₁.totalWeight := by
    rw [WeightedHypergraph.totalWeight, ← sum_subset (subset_univ supp₁)]
    intro e _ henot
    exact le_antisymm (not_lt.mp (mt (hsupp e).mpr henot)) (w₁.weight_nonneg e)
  have hremoved_wt : w.totalWeight / 4 ≤ ∑ e ∈ supp₁ \ st.act, w₁.weight e := by
    have hsplit : (∑ e ∈ supp₁ \ st.act, w₁.weight e) + actWeight w₁ st.act = w₁.totalWeight := by
      rw [actWeight, sum_sdiff hinv.act_sub, hsupp_sum]
    linarith
  let A₁ := supp₁.filter fun e ↦ ∃ u ∈ e, u ∈ st.W
  let Sat : ℕ → Finset (Finset V) := fun ℓ ↦
    ((univ : Finset V).powersetCard ℓ).filter fun T ↦ D ℓ ≤ aHyp.codegree T
  let A₃ := (Icc 1 r).biUnion fun ℓ ↦ (Sat ℓ).biUnion fun T ↦ supp₁.filter (T ⊆ ·)
  have hcov : supp₁ \ st.act ⊆ A₁ ∪ (st.E2 ∪ A₃) := by
    intro e he
    rcases mem_sdiff.mp he with ⟨hesupp, henot⟩
    rcases hinv.removed e hesupp henot with hW | hE2 | ⟨T, hTe, h1, h2, hge⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hesupp, hW⟩)
    · exact mem_union_right _ (mem_union_left _ hE2)
    · refine mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨#T, mem_Icc.mpr ⟨h1, h2⟩,
        mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ T, rfl⟩, hge⟩,
          mem_filter.mpr ⟨hesupp, hTe⟩⟩⟩))
  have hA₃ : ∑ e ∈ A₃, w₁.weight e ≤
      ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e := by
    dsimp only [A₃]
    refine (sum_biUnion_le_of_nonneg w₁.weight_nonneg (Icc 1 r)
      (fun ℓ ↦ (Sat ℓ).biUnion fun T ↦ supp₁.filter (T ⊆ ·))).trans ?_
    exact sum_le_sum fun ℓ _ ↦
      sum_biUnion_le_of_nonneg w₁.weight_nonneg (Sat ℓ) (fun T ↦ supp₁.filter (T ⊆ ·))
  have hstep1 : ∑ e ∈ supp₁ \ st.act, w₁.weight e ≤
      (∑ e ∈ A₁, w₁.weight e) + (∑ e ∈ st.E2, w₁.weight e) +
      ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e := by
    have h1 : ∑ e ∈ supp₁ \ st.act, w₁.weight e ≤ ∑ e ∈ A₁ ∪ (st.E2 ∪ A₃), w₁.weight e :=
      sum_le_sum_of_subset_of_nonneg hcov fun e _ _ ↦ w₁.weight_nonneg e
    have h2 := sum_union_le_of_nonneg w₁.weight_nonneg A₁ (st.E2 ∪ A₃)
    have h3 := sum_union_le_of_nonneg w₁.weight_nonneg st.E2 A₃
    linarith
  have hterm3_ell : ∀ ℓ ∈ Icc 1 r,
      ∑ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e ≤
        ((r.choose ℓ : ℝ) / τ) * aHyp.totalWeight := by
    intro ℓ hℓ
    rcases mem_Icc.mp hℓ with ⟨h1, h2⟩
    have hD_pos : 0 < D ℓ := by dsimp only [D]; positivity
    have hSat_card : (#(Sat ℓ) : ℝ) * D ℓ ≤ (r.choose ℓ : ℝ) * aHyp.totalWeight := by
      calc (#(Sat ℓ) : ℝ) * D ℓ
          = ∑ _T ∈ Sat ℓ, D ℓ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ T ∈ Sat ℓ, aHyp.codegree T := sum_le_sum fun T hT ↦ (mem_filter.mp hT).2
        _ ≤ ∑ T ∈ (univ : Finset V).powersetCard ℓ, aHyp.codegree T :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ ↦ aHyp.codegree_nonneg T
        _ = (r.choose ℓ : ℝ) * aHyp.totalWeight := aHyp.sum_codegree_powersetCard ℓ
    have hT_le : ∀ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e ≤ D ℓ / τ := by
      intro T hT
      have hTcard : #T = ℓ := (mem_powersetCard.mp (mem_filter.mp hT).1).2
      have hsub_le : ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e ≤ w.codegree T := by
        calc ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e
            = ∑ e ∈ supp₁, if T ⊆ e then w₁.weight e else 0 := by rw [sum_filter]
          _ ≤ ∑ e : Finset V, if T ⊆ e then w₁.weight e else 0 :=
              sum_le_univ_sum_of_nonneg fun e ↦ by split_ifs; exacts [w₁.weight_nonneg e, le_rfl]
          _ = w₁.codegree T := rfl
          _ ≤ w.codegree T := by rw [hw₁_eq]; exact w.codegree_induce_le Vhigh T
      have hbddT := hbdd ℓ h1 (by omega) T hTcard
      have hpow : τ ^ ℓ = τ * τ ^ (ℓ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel h1]
      have hD_div : K * τ ^ (ℓ - 1) * w.totalWeight / (Fintype.card V : ℝ) = D ℓ / τ := by
        dsimp only [D]; rw [hpow]; field_simp [hτ0.ne', hVpos.ne']
      exact hsub_le.trans (((le_div_iff₀ hVpos).mpr hbddT).trans_eq hD_div)
    calc ∑ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e
        ≤ ∑ _T ∈ Sat ℓ, (D ℓ / τ) := sum_le_sum hT_le
      _ = (#(Sat ℓ) : ℝ) * D ℓ / τ := by rw [sum_const, nsmul_eq_mul, mul_div_assoc]
      _ ≤ ((r.choose ℓ : ℝ) * aHyp.totalWeight) / τ := div_le_div_of_nonneg_right hSat_card hτ0.le
      _ = ((r.choose ℓ : ℝ) / τ) * aHyp.totalWeight := by ring
  have hterm3 : ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e ≤
      ((2 : ℝ) ^ r / τ) * aHyp.totalWeight := by
    calc ∑ ℓ ∈ Icc 1 r, ∑ T ∈ Sat ℓ, ∑ e ∈ supp₁.filter (T ⊆ ·), w₁.weight e
        ≤ ∑ ℓ ∈ Icc 1 r, ((r.choose ℓ : ℝ) / τ) * aHyp.totalWeight := sum_le_sum hterm3_ell
      _ = ((∑ ℓ ∈ Icc 1 r, (r.choose ℓ : ℝ)) / τ) * aHyp.totalWeight := by
          simp only [div_eq_mul_inv, ← sum_mul]
      _ ≤ ((2 : ℝ) ^ r / τ) * aHyp.totalWeight := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hτ0.le)
            aHyp.totalWeight_nonneg
          have hsub_rng : Icc 1 r ⊆ range (r + 1) := fun ℓ hℓ ↦
            mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hℓ).2)
          have hnat : ∑ ℓ ∈ Icc 1 r, r.choose ℓ ≤ 2 ^ r :=
            (sum_le_sum_of_subset hsub_rng).trans_eq (Nat.sum_range_choose r)
          exact_mod_cast hnat
  have hE2_le : ∑ e ∈ st.E2, w₁.weight e ≤ (1 / τ) * aHyp.totalWeight := by
    rw [hinv.E2_sum]
    change aHyp.totalWeight ≤ (1 / τ) * aHyp.totalWeight
    exact le_mul_of_one_le_left aHyp.totalWeight_nonneg ((one_le_div hτ0).mpr hτ1)
  have hrhs_eq : (1 / τ) * aHyp.totalWeight + ((2 : ℝ) ^ r / τ) * aHyp.totalWeight =
      ((1 + (2 : ℝ) ^ r) / τ) * aHyp.totalWeight := by ring
  change w.totalWeight / 4 ≤ (∑ e ∈ A₁, w₁.weight e) + ((1 + (2 : ℝ) ^ r) / τ) * aHyp.totalWeight
  linarith

private lemma scythe_case1_weight {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w w₁ : WeightedHypergraph (r + 1) V} {Vhigh : Finset V} (hw₁_eq : w₁ = w.induce Vhigh)
    {supp₁ : Finset (Finset V)} (W : Finset V)
    (hcase1 : w.totalWeight / 8 ≤ ∑ e ∈ supp₁.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w₁.weight e) :
    (w.induce (univ \ W)).totalWeight ≤ (1 - 1 / 8) * w.totalWeight := by
  have hle : ∑ e ∈ supp₁.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w₁.weight e ≤
      w.totalWeight - (w.induce (univ \ W)).totalWeight := by
    have hdiff : w.totalWeight - (w.induce (univ \ W)).totalWeight =
        ∑ e : Finset V, if ¬ e ⊆ univ \ W then w.weight e else 0 := by
      rw [WeightedHypergraph.totalWeight, WeightedHypergraph.totalWeight, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ ↦ ?_
      dsimp only [WeightedHypergraph.induce]; split_ifs <;> ring
    rw [hdiff]
    calc ∑ e ∈ supp₁.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w₁.weight e
        ≤ ∑ e ∈ supp₁.filter (fun e ↦ ∃ u ∈ e, u ∈ W),
            if ¬ e ⊆ univ \ W then w.weight e else 0 := by
          refine sum_le_sum fun e he ↦ ?_
          rcases (mem_filter.mp he).2 with ⟨u, hue, huW⟩
          have hnot : ¬ e ⊆ univ \ W := fun hsub ↦ (mem_sdiff.mp (hsub hue)).2 huW
          rw [ite_eq_left hnot, hw₁_eq]
          dsimp only [WeightedHypergraph.induce]
          split_ifs; exacts [le_rfl, w.weight_nonneg e]
      _ ≤ ∑ e : Finset V, if ¬ e ⊆ univ \ W then w.weight e else 0 :=
          sum_le_univ_sum_of_nonneg fun e ↦ by
            by_cases hC : e ⊆ univ \ W <;> simp [hC, w.weight_nonneg e]
  linarith

private lemma scythe_case2_weight {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {w : WeightedHypergraph (r + 1) V} {aHyp : WeightedHypergraph r V}
    {Vhigh C : Finset V} {K' : ℝ} (hK' : 0 < K')
    (hwpos : 0 < w.totalWeight) (hVpos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hapos : 0 < aHyp.totalWeight)
    (hVhigh : ∀ v ∈ Vhigh, w.totalWeight / (2 * (Fintype.card V : ℝ)) ≤ w.codegree {v})
    (ha_high : ∀ e', 0 < aHyp.weight e' → e' ⊆ Vhigh)
    (ha_deg : ∀ v : V, aHyp.codegree {v} * (Fintype.card V : ℝ) ≤ K' * aHyp.totalWeight)
    (ha_drop : (aHyp.induce C).totalWeight ≤ (1 / 2) * aHyp.totalWeight) :
    (w.induce C).totalWeight ≤ (1 - 1 / (4 * ((r + 1 : ℕ) : ℝ) * K')) * w.totalWeight := by
  have h1 : aHyp.totalWeight / 2 ≤ ∑ v ∈ Vhigh \ C, aHyp.codegree {v} := by
    have hsub := aHyp.totalWeight_sub_induce_le_sum_codegree ha_high C
    linarith
  have h2 : ∑ v ∈ Vhigh \ C, aHyp.codegree {v} ≤
      (#(Vhigh \ C) : ℝ) * (K' * aHyp.totalWeight / (Fintype.card V : ℝ)) :=
    (sum_le_sum fun v _ ↦ (le_div_iff₀ hVpos).mpr (ha_deg v)).trans_eq
      (by rw [sum_const, nsmul_eq_mul])
  have hcard_ge : (Fintype.card V : ℝ) / (2 * K') ≤ (#(Vhigh \ C) : ℝ) := by
    have hmul : (Fintype.card V : ℝ) * aHyp.totalWeight ≤
        (2 * K' * (#(Vhigh \ C) : ℝ)) * aHyp.totalWeight := by
      have h12 := mul_le_mul_of_nonneg_right (h1.trans h2)
        (by positivity : (0 : ℝ) ≤ 2 * (Fintype.card V : ℝ))
      have hEq : (#(Vhigh \ C) : ℝ) * (K' * aHyp.totalWeight / (Fintype.card V : ℝ)) *
          (2 * (Fintype.card V : ℝ)) = 2 * K' * (#(Vhigh \ C) : ℝ) * aHyp.totalWeight := by
        field_simp [hVpos.ne']
      linarith
    have hcancel := le_of_mul_le_mul_right hmul hapos
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hw_drop : w.totalWeight / (4 * K') ≤
      ((r + 1 : ℕ) : ℝ) * (w.totalWeight - (w.induce C).totalWeight) := by
    have hsum_w : w.totalWeight / (4 * K') ≤ ∑ v ∈ Vhigh \ C, w.codegree {v} := by
      calc w.totalWeight / (4 * K')
          = ((Fintype.card V : ℝ) / (2 * K')) *
              (w.totalWeight / (2 * (Fintype.card V : ℝ))) := by
            field_simp [hVpos.ne', hK'.ne']; ring
        _ ≤ (#(Vhigh \ C) : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_ge (by positivity)
        _ = ∑ _v ∈ Vhigh \ C, (w.totalWeight / (2 * (Fintype.card V : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Vhigh \ C, w.codegree {v} :=
            sum_le_sum fun v hv ↦ hVhigh v (mem_sdiff.mp hv).1
    exact hsum_w.trans (w.sum_codegree_le_mul_totalWeight_sub_induce disjoint_sdiff_self_left)
  have hrpos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hdiv : w.totalWeight / (4 * ((r + 1 : ℕ) : ℝ) * K') ≤
      w.totalWeight - (w.induce C).totalWeight := by
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hw_drop (by positivity : (0 : ℝ) ≤ 4 * K')
    have hEq : w.totalWeight / (4 * K') * (4 * K') = w.totalWeight := by
      field_simp [hK'.ne']
    linarith
  have hrhs : (1 - 1 / (4 * ((r + 1 : ℕ) : ℝ) * K')) * w.totalWeight =
      w.totalWeight - w.totalWeight / (4 * ((r + 1 : ℕ) : ℝ) * K') := by ring
  linarith

private lemma singleStep_succ.{u} {r : ℕ} (hr : 1 ≤ r)
    (ih : ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (w : WeightedHypergraph r V) {τ : ℝ},
          0 < τ → τ ≤ 1 → w.IsCodegreeBounded K τ →
          HasReplayableContainer w C τ ε)
    {K : ℝ} (hK : 0 < K) :
    ∃ C₁ δ : ℝ, 0 < C₁ ∧ 0 < δ ∧ δ < 1 ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (w : WeightedHypergraph (r + 1) V) {τ : ℝ},
        0 < τ → τ ≤ 1 → w.IsCodegreeBounded K τ →
        HasReplayableContainer w C₁ τ (1 - δ) := by
  set K' : ℝ := 16 * (1 + (2 : ℝ) ^ r) * K
  have hK' : 0 < K' := by positivity
  obtain ⟨C_ih, hC_ih, hIH⟩ := ih hK' (by norm_num : (0 : ℝ) < 1 / 2)
  set C₁ : ℝ := 4 * K + C_ih
  set δ : ℝ := min (1 / 8) (1 / (4 * ((r + 1 : ℕ) : ℝ) * K' + 1))
  have hC₁ : 0 < C₁ := by positivity
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨C₁, δ, hC₁, hδ0, hδ1, fun {V} _ _ w {τ} hτ0 hτ1 hbdd ↦ ?_⟩
  classical
  by_cases hw0 : w.totalWeight = 0
  · refine ⟨fun _ ↦ ∅, fun _ ↦ univ, fun I _ ↦ ?_⟩
    refine ⟨empty_subset I, by simp only [card_empty, Nat.cast_zero]; positivity,
      subset_univ I, ?_, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩
    rw [WeightedHypergraph.induce_univ, hw0, mul_zero]
  · have hwpos : 0 < w.totalWeight := lt_of_le_of_ne w.totalWeight_nonneg (Ne.symm hw0)
    have hVne : (univ : Finset V).Nonempty := by
      have hex : ∃ e : Finset V, 0 < w.weight e := by
        by_contra hnone
        push Not at hnone
        have hzero : w.totalWeight = 0 :=
          sum_eq_zero fun e _ ↦ le_antisymm (hnone e) (w.weight_nonneg e)
        exact hw0 hzero
      rcases hex with ⟨e, hepos⟩
      have her : #e = r + 1 := w.card_eq_of_weight_pos hepos
      rcases card_pos.mp (by omega : 0 < #e) with ⟨v, _⟩
      exact ⟨v, mem_univ v⟩
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨hVne.choose⟩)
    let Vhigh : Finset V :=
      univ.filter fun v ↦ w.totalWeight / (2 * (Fintype.card V : ℝ)) ≤ w.codegree {v}
    let w₁ : WeightedHypergraph (r + 1) V := w.induce Vhigh
    have hw₁_ge : w.totalWeight / 2 ≤ w₁.totalWeight := by
      have hdiff := w.totalWeight_sub_induce_le_sum_codegree
        (S := univ) (fun _ _ ↦ subset_univ _) Vhigh
      have hsum_le : ∑ v ∈ univ \ Vhigh, w.codegree {v} ≤ w.totalWeight / 2 := by
        calc ∑ v ∈ univ \ Vhigh, w.codegree {v}
            ≤ ∑ _v ∈ univ \ Vhigh, (w.totalWeight / (2 * (Fintype.card V : ℝ))) :=
              sum_le_sum fun v hv ↦ by
                have hnot : ¬ w.totalWeight / (2 * (Fintype.card V : ℝ)) ≤ w.codegree {v} :=
                  fun hle ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ v, hle⟩)
                exact (not_le.mp hnot).le
          _ = (#(univ \ Vhigh) : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card V : ℝ) * (w.totalWeight / (2 * (Fintype.card V : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ _)) (by positivity)
          _ = w.totalWeight / 2 := by field_simp [hVpos.ne']
      linarith
    let supp₁ : Finset (Finset V) := univ.filter fun e ↦ 0 < w₁.weight e
    have hsupp : ∀ e, e ∈ supp₁ ↔ 0 < w₁.weight e := fun e ↦ by simp [supp₁]
    let D : ℕ → ℝ := fun ℓ ↦ K * τ ^ ℓ * w.totalWeight / (Fintype.card V : ℝ)
    let init : ScytheState V := ⟨supp₁, fun _ ↦ 0, ∅, ∅, ∅⟩
    let endSt : Finset V → ScytheState V := fun X ↦ scytheLoop hVne w₁ D X #supp₁ init
    have hinv_end : ∀ X : Finset V, ScytheInv w w₁ Vhigh supp₁ K τ D (endSt X) := fun X ↦
      scytheInv_loop hr hVne hK hτ0 hwpos hbdd rfl hw₁_ge hsupp X #supp₁ init
        (scytheInv_init hK hτ0 hwpos hVpos)
    have hhalt_end : ∀ X : Finset V, 2 * actWeight w₁ (endSt X).act ≤ w₁.totalWeight := fun X ↦ by
      rcases scytheLoop_halted hr hVne hwpos hw₁_ge D X #supp₁ init
          (fun e he ↦ w₁.card_eq_of_weight_pos ((hsupp e).mp he)) with h1 | h2
      · exact h1
      · have hact0 : (endSt X).act = ∅ :=
          card_eq_zero.mp (by dsimp only [endSt, init] at h2 ⊢; omega)
        rw [hact0, actWeight, sum_empty, mul_zero]
        exact w₁.totalWeight_nonneg
    let aHypOf : Finset V → WeightedHypergraph r V := fun X ↦
      ⟨(endSt X).aWeight, (hinv_end X).a_nonneg, (hinv_end X).a_card⟩
    let subFG : WeightedHypergraph r V → (Finset V → Finset V) × (Finset V → Finset V) := fun a ↦
      if hb : a.IsCodegreeBounded K' τ then
        let hfg := hIH a hτ0 hτ1 hb
        (hfg.choose, hfg.choose_spec.choose)
      else (fun _ ↦ ∅, fun _ ↦ univ)
    let term1 : Finset V → ℝ := fun W ↦
      ∑ e ∈ supp₁.filter (fun e ↦ ∃ u ∈ e, u ∈ W), w₁.weight e
    let run : Finset V → Finset V × Finset V := fun X ↦
      if w.totalWeight / 8 ≤ term1 (endSt X).W then
        ((endSt X).S, univ \ (endSt X).W)
      else
        ((endSt X).S ∪ (subFG (aHypOf X)).1 X, (subFG (aHypOf X)).2 X)
    refine ⟨fun X ↦ (run X).1, fun X ↦ (run X).2, fun I hI ↦ ?_⟩
    have hind : ScytheIndepInv w I (endSt I) :=
      scytheIndepInv_loop hVne rfl D hI #supp₁ init (fun _ ↦ le_rfl)
        ⟨empty_subset I, disjoint_empty_left I, fun _ h ↦ absurd h (lt_irrefl 0)⟩
    have hScard : (#(endSt I).S : ℝ) ≤ 4 * K * τ * (Fintype.card V : ℝ) :=
      scythe_card_S_le hr hK hτ0 hwpos hVpos (hinv_end I)
    dsimp only [run]
    split_ifs with hcase1
    · refine ⟨hind.S_sub, hScard.trans (by nlinarith [hC_ih, hτ0, hVpos]), ?_, ?_, ?_⟩
      · intro v hv
        exact mem_sdiff.mpr ⟨mem_univ v, fun hvW ↦ Finset.disjoint_left.mp hind.W_disj hvW hv⟩
      · have h1 := scythe_case1_weight rfl (endSt I).W hcase1
        have hδle : δ ≤ 1 / 8 := min_le_left _ _
        nlinarith [hwpos]
      · intro T hT1 hT2
        have hendEq : endSt T = endSt I := scytheLoop_congr hVne w₁ D #supp₁ init hT1 hT2
        simp [hendEq, hcase1]
    · push Not at hcase1
      have hloss := scythe_loss_bound hK hτ0 hτ1 hwpos hVpos hbdd rfl hw₁_ge hsupp
        (hinv_end I) (hhalt_end I)
      have ha_lb : τ * w.totalWeight ≤ 8 * (1 + (2 : ℝ) ^ r) * (aHypOf I).totalWeight := by
        have h1 : w.totalWeight / 8 ≤ ((1 + (2 : ℝ) ^ r) / τ) * (aHypOf I).totalWeight := by
          change w.totalWeight / 4 ≤ term1 (endSt I).W +
            ((1 + (2 : ℝ) ^ r) / τ) * (aHypOf I).totalWeight at hloss
          linarith
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * τ)
        have hEq : ((1 + (2 : ℝ) ^ r) / τ) * (aHypOf I).totalWeight * (8 * τ) =
            8 * (1 + (2 : ℝ) ^ r) * (aHypOf I).totalWeight := by
          field_simp [hτ0.ne']
        linarith
      have hapos : 0 < (aHypOf I).totalWeight := by
        have hpos_lhs : 0 < τ * w.totalWeight := mul_pos hτ0 hwpos
        have hpos_fac : 0 < 8 * (1 + (2 : ℝ) ^ r) := by positivity
        nlinarith
      have ha_bdd : (aHypOf I).IsCodegreeBounded K' τ := by
        intro ℓ h1 h2 T hT
        have hc := (hinv_end I).a_codeg ℓ h1 h2 T hT
        have hc' : (aHypOf I).codegree T * (Fintype.card V : ℝ) ≤
            2 * K * τ ^ ℓ * w.totalWeight :=
          (le_div_iff₀ hVpos).mp hc
        have hpow : τ ^ ℓ = τ ^ (ℓ - 1) * τ := by rw [← pow_succ, Nat.sub_add_cancel h1]
        have hmul : 2 * K * τ ^ ℓ * w.totalWeight =
            2 * K * τ ^ (ℓ - 1) * (τ * w.totalWeight) := by rw [hpow]; ring
        rw [hmul] at hc'
        refine hc'.trans ((mul_le_mul_of_nonneg_left ha_lb (by positivity)).trans_eq ?_)
        dsimp only [K']; ring
      have hsub_eq : subFG (aHypOf I) =
          ((hIH (aHypOf I) hτ0 hτ1 ha_bdd).choose,
            (hIH (aHypOf I) hτ0 hτ1 ha_bdd).choose_spec.choose) := by
        dsimp only [subFG]; rw [dite_eq_left ha_bdd]
      obtain ⟨hfa_sub, hfa_card, hIa, ha_drop, ha_rep⟩ :=
        (hIH (aHypOf I) hτ0 hτ1 ha_bdd).choose_spec.choose_spec I hind.a_indep
      have ha_deg : ∀ v : V, (aHypOf I).codegree {v} * (Fintype.card V : ℝ) ≤
          K' * (aHypOf I).totalWeight := fun v ↦ by
        have h := ha_bdd 1 le_rfl hr {v} (card_singleton v)
        simpa using h
      have hw_drop := scythe_case2_weight hK' hwpos hVpos hapos
        (fun v hv ↦ (mem_filter.mp hv).2) (hinv_end I).a_high ha_deg ha_drop
      rw [hsub_eq]
      refine ⟨union_subset hind.S_sub hfa_sub, ?_, hIa, ?_, ?_⟩
      · have hcu : (#((endSt I).S ∪ (hIH (aHypOf I) hτ0 hτ1 ha_bdd).choose I) : ℝ) ≤
            (#(endSt I).S : ℝ) + (#((hIH (aHypOf I) hτ0 hτ1 ha_bdd).choose I) : ℝ) := by
          exact_mod_cast card_union_le _ _
        dsimp only [C₁]; linarith
      · have hδle : δ ≤ 1 / (4 * ((r + 1 : ℕ) : ℝ) * K') :=
          (min_le_right _ _).trans <|
            div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        nlinarith [hwpos]
      · intro T hT1 hT2
        have hendEq : endSt T = endSt I :=
          scytheLoop_congr hVne w₁ D #supp₁ init (subset_union_left.trans hT1) hT2
        have haEq : aHypOf T = aHypOf I := by
          ext e'; dsimp only [aHypOf]; rw [hendEq]
        obtain ⟨hfaT, hgaT⟩ := ha_rep T (subset_union_right.trans hT1) hT2
        have hnotI : ¬ w.totalWeight / 8 ≤ term1 (endSt I).W := not_le.mpr hcase1
        simp only [hendEq, hnotI, ↓reduceIte, haEq, hsub_eq, hfaT, hgaT, and_self]

end ScytheAlgorithm

/-! ### Induction on uniformity and bridge to `UniformHypergraph` -/

private theorem exists_weighted_container.{u} :
    ∀ r : ℕ, 1 ≤ r → ∀ {K ε : ℝ}, 0 < K → 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (w : WeightedHypergraph r V) {τ : ℝ},
          0 < τ → τ ≤ 1 → w.IsCodegreeBounded K τ →
          HasReplayableContainer w C τ ε
  | 0, hr, _, _, _, _ => absurd hr (by omega)
  | 1, _, _, _, hK, hε => replayableContainer_of_singleStep (fun hK' ↦ singleStep_one hK') hK hε
  | r + 2, _, _, _, hK, hε =>
      replayableContainer_of_singleStep
        (fun hK' ↦ singleStep_succ (r := r + 1) (by omega)
          (fun h1 h2 ↦ exists_weighted_container (r + 1) (by omega) h1 h2) hK') hK hε

/-- **Balogh–Morris–Samotij Hypergraph Container Theorem** (proved under standard Lean axioms via
the
deterministic weighted scythe algorithm): for every uniformity `r ≥ 1` and constants `K > 0`,
`ε > 0`, there exists `C > 0` such that every `(K, τ)`-codegree bounded `r`-uniform hypergraph `H`
on a finite vertex type `V` (`0 < τ ≤ 1`) admits fingerprint and container maps `f, g` with
`f I ⊆ I`, `#(f I) ≤ C * τ * |V|`, `I ⊆ g (f I)`, and `#(H.induce (g (f I))).edges ≤ ε * #H.edges`
for every weak independent set `I`. -/
theorem exists_hypergraph_container.{u} {r : ℕ} (hr : 1 ≤ r)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : UniformHypergraph r V) {τ : ℝ},
        0 < τ → τ ≤ 1 →
        (∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ r → ∀ T : Finset V, #T = ℓ →
          (H.codegree T : ℝ) * (Fintype.card V : ℝ) ≤ K * τ ^ (ℓ - 1) * (#H.edges : ℝ)) →
        ∃ (f g : Finset V → Finset V),
          ∀ I : Finset V, H.IsWeakIndep I →
            f I ⊆ I ∧
            (#(f I) : ℝ) ≤ C * τ * (Fintype.card V : ℝ) ∧
            I ⊆ g (f I) ∧
            (#(H.induce (g (f I))).edges : ℝ) ≤ ε * (#H.edges : ℝ) := by
  obtain ⟨C, hC, hcont⟩ := exists_weighted_container.{u} r hr hK hε
  refine ⟨C, hC, fun {V} _ _ H {τ} hτ0 hτ1 hbdd ↦ ?_⟩
  have hwbdd : (WeightedHypergraph.ofUniform H).IsCodegreeBounded K τ := by
    intro ℓ h1 h2 T hT
    rw [WeightedHypergraph.codegree_ofUniform, WeightedHypergraph.totalWeight_ofUniform]
    exact hbdd ℓ h1 h2 T hT
  obtain ⟨f, g, hfg⟩ := hcont (WeightedHypergraph.ofUniform H) hτ0 hτ1 hwbdd
  refine ⟨f, g, fun I hI ↦ ?_⟩
  obtain ⟨hfsub, hfcard, hIg, hgwt, hrep⟩ :=
    hfg I ((WeightedHypergraph.isStrongIndep_ofUniform_iff H I).mpr hI)
  have hgEq : g (f I) = g I := (hrep (f I) Subset.rfl hfsub).2
  rw [hgEq]
  refine ⟨hfsub, hfcard, hIg, ?_⟩
  rwa [WeightedHypergraph.totalWeight_induce_ofUniform,
    WeightedHypergraph.totalWeight_ofUniform] at hgwt

end TauCeti.UniformHypergraph
