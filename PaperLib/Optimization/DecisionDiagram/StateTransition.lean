module

public import PaperLib.Optimization.DecisionDiagram.BinaryDiagram

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dynamic-Programming State-Transition Compilation and State Merging

Top-down dynamic-programming compilation and state-merging theory for layered binary decision
diagrams over `{0, 1}^n ⊆ ℝ^n`: deterministic stagewise recursive formulations, trajectory states
and suffix feasibility, exact top-down decision diagram compilation, completion-relaxing and
completion-restricting state-merging operators with preorder antitone criteria, width-bounded
merging and discarding compilations (including exactness when layer widths do not exceed `W`), and
distance-partitioned compilation under maximal `Q`-bounded partitions.

## Main declarations

- **Deterministic recursive formulations and exact compilation**:
  `Optimization.bitsToRealVec`, `Optimization.isBinaryVec_bitsToRealVec`,
  `Optimization.bitsToRealVec_injective`, `Optimization.RecursiveFormulation`,
  `Optimization.RecursiveFormulation.stateAt`,
  `Optimization.RecursiveFormulation.IsSuffixFeasibleFrom`,
  `Optimization.RecursiveFormulation.IsFeasibleBits`,
  `Optimization.RecursiveFormulation.isFeasibleBits_iff_forall`,
  `Optimization.RecursiveFormulation.solutionSet`,
  `Optimization.RecursiveFormulation.reachableStates`,
  `Optimization.RecursiveFormulation.card_reachableStates_le`,
  `Optimization.RecursiveFormulation.toExactBDD`,
  `Optimization.RecursiveFormulation.solutionSet_toExactBDD`,
  `Optimization.RecursiveFormulation.isExactFor_toExactBDD`,
  `Optimization.RecursiveFormulation.isExactFor_reduce_toExactBDD`.
- **State-merging operators and approximate top-down compilations**:
  `Optimization.IsCompletionRelaxingMerge`, `Optimization.IsCompletionRestrictingMerge`,
  `Optimization.RecursiveFormulation.isSuffixFeasibleFrom_of_le`,
  `Optimization.isCompletionRelaxingMerge_of_antitone`,
  `Optimization.isCompletionRestrictingMerge_of_antitone`,
  `Optimization.IsMaximalBoundedPartition`, `Optimization.RecursiveFormulation.compileWithLayerMap`,
  `Optimization.RecursiveFormulation.compileWidthMerged`,
  `Optimization.RecursiveFormulation.width_compileWidthMerged_le`,
  `Optimization.RecursiveFormulation.isRelaxedFor_compileWidthMerged`,
  `Optimization.RecursiveFormulation.isRestrictedFor_compileWidthMerged`,
  `Optimization.RecursiveFormulation.isExactFor_compileWidthMerged_of_card_le`,
  `Optimization.RecursiveFormulation.isExactFor_compileWidthMerged_of_width_le`,
  `Optimization.RecursiveFormulation.compileWidthDiscarded`,
  `Optimization.RecursiveFormulation.width_compileWidthDiscarded_le`,
  `Optimization.RecursiveFormulation.isRestrictedFor_compileWidthDiscarded`,
  `Optimization.RecursiveFormulation.compileDistanceMerged`,
  `Optimization.RecursiveFormulation.isRelaxedFor_compileDistanceMerged`,
  `Optimization.RecursiveFormulation.isRestrictedFor_compileDistanceMerged`.
-/

universe u

@[expose] public section

namespace Optimization

/-! ### Boolean-to-real binary encodings and deterministic recursive formulations -/

section BooleanEncodingAndFormulation
variable {n : ℕ}

/-- Embeds a Boolean action vector `b : Fin n → Bool` (`false` = `0`, `true` = `1`) as a real
binary vector in `{0, 1}^n ⊆ ℝ^n`. -/
def bitsToRealVec (b : Fin n → Bool) : Fin n → ℝ := fun i ↦ if b i then 1 else 0

lemma bitsToRealVec_def (b : Fin n → Bool) :
    bitsToRealVec b = fun i ↦ if b i then 1 else 0 := rfl

@[simp, grind =] lemma bitsToRealVec_apply (b : Fin n → Bool) (i : Fin n) :
    bitsToRealVec b i = if b i then 1 else 0 := rfl

/-- Every vector `bitsToRealVec b` is a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_bitsToRealVec (b : Fin n → Bool) : IsBinaryVec (bitsToRealVec b) :=
  fun i ↦ isBinary_ite (b i = true)

/-- The Boolean-to-real encoding `bitsToRealVec` is injective. -/
theorem bitsToRealVec_injective : Function.Injective (bitsToRealVec (n := n)) := by
  intro b₁ b₂ h; funext i
  have hi : (if b₁ i then (1 : ℝ) else 0) = if b₂ i then 1 else 0 := congrFun h i
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i <;>
    [rfl; (rw [hb₁, hb₂] at hi; norm_num at hi); (rw [hb₁, hb₂] at hi; norm_num at hi); rfl]

@[simp, grind =] lemma bitsToRealVec_inj {b₁ b₂ : Fin n → Bool} :
    bitsToRealVec b₁ = bitsToRealVec b₂ ↔ b₁ = b₂ := bitsToRealVec_injective.eq_iff

/-- Every real binary vector `y : Fin n → ℝ` arises as `bitsToRealVec b` for some `b`. -/
theorem exists_bitsToRealVec_of_isBinaryVec {y : Fin n → ℝ} (hy : IsBinaryVec y) :
    ∃ b : Fin n → Bool, bitsToRealVec b = y := by
  refine ⟨fun i ↦ decide (y i = 1), funext fun i ↦ ?_⟩
  rcases (isBinary_iff (y i)).mp (hy i) with h | h <;> simp [h]

/-- For any decision diagram path `p`, its binary encoding coincides with `bitsToRealVec` of its
stagewise arc labels. -/
theorem DecisionDiagram.Path.toBinaryVec_eq_bitsToRealVec {D : DecisionDiagram.{u} n} (p : D.Path) :
    p.toBinaryVec = bitsToRealVec (fun i ↦ D.arcLabel (p.arc i)) := by
  funext i; simp only [DecisionDiagram.Path.toBinaryVec_apply, bitsToRealVec_apply]

/-- A deterministic dynamic-programming recursive formulation of depth `n` over state space `σ`,
consisting of an initial root state `initState`, stagewise feasible binary action sets
`feasibleActions i s`, and deterministic stagewise state transitions `transition i s b`. -/
@[ext]
structure RecursiveFormulation (n : ℕ) (σ : Type u) : Type u where
  /-- Initial system state at the root node. -/
  initState : σ
  /-- Finite set of feasible binary actions (`false` = 0, `true` = 1) at stage `i` in state `s`. -/
  feasibleActions : Fin n → σ → Finset Bool
  /-- Next-stage state transition after taking binary action `b` at stage `i` from state `s`. -/
  transition : Fin n → σ → Bool → σ

end BooleanEncodingAndFormulation
end Optimization
end

public section

namespace Optimization

namespace RecursiveFormulation
section TrajectoriesAndFeasibility
variable {n : ℕ} {σ : Type u}

private def stateAtAux (R : RecursiveFormulation n σ) (b : Fin n → Bool) :
    ∀ (m : ℕ), m ≤ n → σ
  | 0, _ => R.initState
  | m + 1, hm =>
    R.transition ⟨m, hm⟩ (stateAtAux R b m (Nat.le_of_succ_le hm)) (b ⟨m, hm⟩)

/-- State `σ_k` visited at layer `k : Fin (n + 1)` along the deterministic trajectory driven by
binary action sequence `b : Fin n → Bool` starting from `R.initState` at layer `0`. -/
def stateAt (R : RecursiveFormulation n σ) (b : Fin n → Bool) (k : Fin (n + 1)) : σ :=
  stateAtAux R b k.1 (Nat.le_of_lt_succ k.isLt)

/-- At layer `0`, the trajectory starts in `R.initState`. -/
@[simp, grind =] theorem stateAt_zero (R : RecursiveFormulation n σ) (b : Fin n → Bool) :
    R.stateAt b 0 = R.initState := by
  rfl

/-- At layer `i.succ`, the trajectory advances via `R.transition i` along `b i`. -/
@[simp, grind =] theorem stateAt_succ (R : RecursiveFormulation n σ) (b : Fin n → Bool)
    (i : Fin n) :
    R.stateAt b i.succ = R.transition i (R.stateAt b i.castSucc) (b i) := by
  rfl

private def isSuffixFeasibleAux (R : RecursiveFormulation n σ) (b : Fin n → Bool) :
    ∀ (k : ℕ), k ≤ n → σ → Prop
  | k, _, s =>
    if hlt : k < n then
      b ⟨k, hlt⟩ ∈ R.feasibleActions ⟨k, hlt⟩ s ∧
        isSuffixFeasibleAux R b (k + 1) hlt (R.transition ⟨k, hlt⟩ s (b ⟨k, hlt⟩))
    else True
termination_by k => n - k

/-- Suffix feasibility of binary action sequence `b : Fin n → Bool` from layer `k : Fin (n + 1)`
and state `s : σ`: every remaining stage `j` from `k` through `n - 1` selects a feasible action
in the state reached along the suffix trajectory starting from `(k, s)`. -/
def IsSuffixFeasibleFrom (R : RecursiveFormulation n σ) (k : Fin (n + 1)) (s : σ)
    (b : Fin n → Bool) : Prop :=
  isSuffixFeasibleAux R b k.1 (Nat.le_of_lt_succ k.isLt) s

/-- Every action sequence is suffix-feasible from the terminal layer `Fin.last n`. -/
@[simp] theorem isSuffixFeasibleFrom_last (R : RecursiveFormulation n σ) (s : σ)
    (b : Fin n → Bool) :
    R.IsSuffixFeasibleFrom (Fin.last n) s b := by
  dsimp [IsSuffixFeasibleFrom]
  rw [isSuffixFeasibleAux, dite_eq_right (Nat.lt_irrefl n)]
  trivial

/-- Suffix feasibility from `(i.castSucc, s)` splits into feasibility of `b i` at `(i, s)` and
suffix feasibility from `(i.succ, R.transition i s (b i))`. -/
@[simp, grind =] theorem isSuffixFeasibleFrom_castSucc (R : RecursiveFormulation n σ) (i : Fin n)
    (s : σ) (b : Fin n → Bool) :
    R.IsSuffixFeasibleFrom i.castSucc s b ↔
      b i ∈ R.feasibleActions i s ∧
        R.IsSuffixFeasibleFrom i.succ (R.transition i s (b i)) b := by
  dsimp [IsSuffixFeasibleFrom]
  conv_lhs => rw [isSuffixFeasibleAux, dite_eq_left i.isLt]

/-- Suffix feasibility from `(k, R.stateAt b k)` holds if and only if `b i` is feasible at
`R.stateAt b i.castSucc` for every stage `i` with `k ≤ i.castSucc`. -/
theorem isSuffixFeasibleFrom_stateAt_iff (R : RecursiveFormulation n σ) (k : Fin (n + 1))
    (b : Fin n → Bool) :
    R.IsSuffixFeasibleFrom k (R.stateAt b k) b ↔
      ∀ i : Fin n, k ≤ i.castSucc → b i ∈ R.feasibleActions i (R.stateAt b i.castSucc) := by
  suffices ∀ (d : ℕ) (k : Fin (n + 1)), n - k.1 = d →
      (R.IsSuffixFeasibleFrom k (R.stateAt b k) b ↔
        ∀ i : Fin n, k ≤ i.castSucc → b i ∈ R.feasibleActions i (R.stateAt b i.castSucc)) from
    this (n - k.1) k rfl
  intro d
  induction d with
  | zero =>
    intro k hk
    have hLast : k = Fin.last n := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    subst hLast
    simp only [isSuffixFeasibleFrom_last, true_iff]
    exact fun i hi ↦ absurd (lt_of_lt_of_le i.castSucc_lt_last hi) (lt_irrefl _)
  | succ d ih =>
    intro k hk
    have hlt : k.1 < n := by omega
    let i₀ : Fin n := ⟨k.1, hlt⟩
    have hkEq : k = i₀.castSucc := rfl
    rw [hkEq, isSuffixFeasibleFrom_castSucc, ← stateAt_succ,
      ih i₀.succ (by simp only [Fin.val_succ, i₀]; omega)]
    refine ⟨fun ⟨hHead, hTail⟩ i hi ↦ ?_, fun hAll ↦
      ⟨hAll i₀ le_rfl, fun i hi ↦ hAll i (le_trans (le_of_lt i₀.castSucc_lt_succ) hi)⟩⟩
    rcases eq_or_lt_of_le hi with hEq | hStrict
    · exact Fin.castSucc_inj.mp hEq.symm ▸ hHead
    · exact hTail i (Fin.succ_le_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mp hStrict))

/-- Full trajectory feasibility of `b : Fin n → Bool` from `(0, R.initState)`. -/
@[expose] def IsFeasibleBits (R : RecursiveFormulation n σ) (b : Fin n → Bool) : Prop :=
  R.IsSuffixFeasibleFrom 0 R.initState b

lemma isFeasibleBits_def (R : RecursiveFormulation n σ) (b : Fin n → Bool) :
    R.IsFeasibleBits b = R.IsSuffixFeasibleFrom 0 R.initState b := rfl

@[grind =] lemma isFeasibleBits_iff (R : RecursiveFormulation n σ) (b : Fin n → Bool) :
    R.IsFeasibleBits b ↔ R.IsSuffixFeasibleFrom 0 R.initState b := Iff.rfl

/-- `b` is feasible for `R` if and only if at every stage `i : Fin n`, `b i` belongs to
`R.feasibleActions i (R.stateAt b i.castSucc)`. -/
theorem isFeasibleBits_iff_forall (R : RecursiveFormulation n σ) (b : Fin n → Bool) :
    R.IsFeasibleBits b ↔ ∀ i : Fin n, b i ∈ R.feasibleActions i (R.stateAt b i.castSucc) := by
  rw [isFeasibleBits_iff, ← R.stateAt_zero b, isSuffixFeasibleFrom_stateAt_iff]
  simp only [Fin.zero_le, forall_const]

/-- Binary solution set `Sol(R) ⊆ {0, 1}^n ⊆ ℝ^n` encoded by feasible trajectories of `R`. -/
@[expose] def solutionSet (R : RecursiveFormulation n σ) : Set (Fin n → ℝ) :=
  {y | ∃ b : Fin n → Bool, R.IsFeasibleBits b ∧ y = bitsToRealVec b}

lemma solutionSet_def (R : RecursiveFormulation n σ) :
    R.solutionSet = {y | ∃ b : Fin n → Bool, R.IsFeasibleBits b ∧ y = bitsToRealVec b} := rfl

@[simp, grind =] lemma mem_solutionSet_iff {R : RecursiveFormulation n σ} {y : Fin n → ℝ} :
    y ∈ R.solutionSet ↔ ∃ b : Fin n → Bool, R.IsFeasibleBits b ∧ y = bitsToRealVec b := Iff.rfl

@[grind =] lemma bitsToRealVec_mem_solutionSet_iff {R : RecursiveFormulation n σ}
    {b : Fin n → Bool} : bitsToRealVec b ∈ R.solutionSet ↔ R.IsFeasibleBits b := by
  simp only [mem_solutionSet_iff, bitsToRealVec_inj, exists_eq_right']

/-- Every vector in `R.solutionSet` is a binary vector in `{0, 1}^n`. -/
theorem isBinaryVec_of_mem_solutionSet {R : RecursiveFormulation n σ} {y : Fin n → ℝ}
    (hy : y ∈ R.solutionSet) : IsBinaryVec y := by
  rcases hy with ⟨b, _, rfl⟩; exact isBinaryVec_bitsToRealVec b

/-- The solution set `R.solutionSet` of any recursive formulation of depth `n` is finite. -/
theorem finite_solutionSet (R : RecursiveFormulation n σ) : R.solutionSet.Finite :=
  (Set.finite_range (bitsToRealVec (n := n))).subset fun _ ⟨b, _, hy⟩ ↦ ⟨b, hy.symm⟩

/-- Antitonicity of suffix feasibility with respect to a preorder on states: if `s' ≤ s` enlarges
feasible action sets and preserves state ordering under transitions, then every suffix feasible
from `(k, s)` is also feasible from `(k, s')`. -/
theorem isSuffixFeasibleFrom_of_le [Preorder σ] (R : RecursiveFormulation n σ)
    (hAnti : ∀ (i : Fin n) ⦃s' s : σ⦄, s' ≤ s →
      R.feasibleActions i s ⊆ R.feasibleActions i s' ∧
        ∀ b : Bool, R.transition i s' b ≤ R.transition i s b)
    {k : Fin (n + 1)} {s' s : σ} (hle : s' ≤ s) {b : Fin n → Bool}
    (hFeas : R.IsSuffixFeasibleFrom k s b) :
    R.IsSuffixFeasibleFrom k s' b := by
  suffices ∀ (d : ℕ) (k : Fin (n + 1)), n - k.1 = d →
      ∀ {s' s : σ}, s' ≤ s → R.IsSuffixFeasibleFrom k s b → R.IsSuffixFeasibleFrom k s' b from
    this (n - k.1) k rfl hle hFeas
  intro d
  induction d with
  | zero =>
    intro k hk _ _ _ _
    have hLast : k = Fin.last n := Fin.ext (by have := k.isLt; simp only [Fin.val_last]; omega)
    subst hLast
    exact R.isSuffixFeasibleFrom_last _ b
  | succ d ih =>
    intro k hk s' s hle' hFeas'
    have hlt : k.1 < n := by omega
    let i : Fin n := ⟨k.1, hlt⟩
    have hkEq : k = i.castSucc := rfl
    rw [hkEq, isSuffixFeasibleFrom_castSucc] at hFeas' ⊢
    obtain ⟨hActSub, hTransLe⟩ := hAnti i hle'
    exact ⟨hActSub hFeas'.1,
      ih i.succ (by simp only [Fin.val_succ, i]; omega) (hTransLe (b i)) hFeas'.2⟩

end TrajectoriesAndFeasibility
end RecursiveFormulation

/-! ### State-merging operators, preorder criteria, and maximal bounded partitions -/

section MergingAndPartitions
variable {n : ℕ} {σ : Type u}

/-- A state-merging operator `merge : Finset σ → σ` is *completion-relaxing* for `R` if for every
layer `k`, every nonempty finite set `M ⊆ σ`, and every `s ∈ M`, any binary action sequence
suffix-feasible from `(k, s)` remains suffix-feasible from `(k, merge M)`. -/
@[expose] def IsCompletionRelaxingMerge (R : RecursiveFormulation n σ)
    (merge : Finset σ → σ) : Prop :=
  ∀ (k : Fin (n + 1)) (M : Finset σ), M.Nonempty →
    ∀ s ∈ M, ∀ b : Fin n → Bool,
      R.IsSuffixFeasibleFrom k s b → R.IsSuffixFeasibleFrom k (merge M) b

lemma isCompletionRelaxingMerge_def (R : RecursiveFormulation n σ) (merge : Finset σ → σ) :
    IsCompletionRelaxingMerge R merge = (∀ (k : Fin (n + 1)) (M : Finset σ), M.Nonempty →
      ∀ s ∈ M, ∀ b : Fin n → Bool,
        R.IsSuffixFeasibleFrom k s b → R.IsSuffixFeasibleFrom k (merge M) b) := rfl

lemma isCompletionRelaxingMerge_iff {R : RecursiveFormulation n σ}
    {merge : Finset σ → σ} : IsCompletionRelaxingMerge R merge ↔
      ∀ (k : Fin (n + 1)) (M : Finset σ), M.Nonempty → ∀ s ∈ M, ∀ b : Fin n → Bool,
        R.IsSuffixFeasibleFrom k s b → R.IsSuffixFeasibleFrom k (merge M) b := Iff.rfl

/-- A state-merging operator `merge : Finset σ → σ` is *completion-restricting* for `R` if for
every layer `k` and every nonempty finite set `M ⊆ σ`, every binary action sequence
suffix-feasible from `(k, merge M)` is suffix-feasible from every `s ∈ M`. -/
@[expose] def IsCompletionRestrictingMerge (R : RecursiveFormulation n σ)
    (merge : Finset σ → σ) : Prop :=
  ∀ (k : Fin (n + 1)) (M : Finset σ), M.Nonempty → ∀ b : Fin n → Bool,
    R.IsSuffixFeasibleFrom k (merge M) b → ∀ s ∈ M, R.IsSuffixFeasibleFrom k s b

lemma isCompletionRestrictingMerge_def (R : RecursiveFormulation n σ) (merge : Finset σ → σ) :
    IsCompletionRestrictingMerge R merge = (∀ (k : Fin (n + 1)) (M : Finset σ), M.Nonempty →
      ∀ b : Fin n → Bool,
        R.IsSuffixFeasibleFrom k (merge M) b → ∀ s ∈ M, R.IsSuffixFeasibleFrom k s b) := rfl

lemma isCompletionRestrictingMerge_iff {R : RecursiveFormulation n σ}
    {merge : Finset σ → σ} : IsCompletionRestrictingMerge R merge ↔
      ∀ (k : Fin (n + 1)) (M : Finset σ), M.Nonempty → ∀ b : Fin n → Bool,
        R.IsSuffixFeasibleFrom k (merge M) b → ∀ s ∈ M, R.IsSuffixFeasibleFrom k s b := Iff.rfl

/-- Preorder criterion for completion-relaxing merges: if `R` is antitone in the state preorder
and `merge M` lower-bounds every `s ∈ M`, then `merge` is completion-relaxing for `R`. -/
theorem isCompletionRelaxingMerge_of_antitone [Preorder σ] (R : RecursiveFormulation n σ)
    {merge : Finset σ → σ}
    (hAnti : ∀ (i : Fin n) ⦃s' s : σ⦄, s' ≤ s → R.feasibleActions i s ⊆ R.feasibleActions i s' ∧
      ∀ b : Bool, R.transition i s' b ≤ R.transition i s b)
    (hMergeLe : ∀ (M : Finset σ), M.Nonempty → ∀ s ∈ M, merge M ≤ s) :
    IsCompletionRelaxingMerge R merge :=
  fun _ M hM s hs _ hFeas ↦ R.isSuffixFeasibleFrom_of_le hAnti (hMergeLe M hM s hs) hFeas

/-- Preorder criterion for completion-restricting merges: if `R` is antitone in the state preorder
and `merge M` upper-bounds every `s ∈ M`, then `merge` is completion-restricting for `R`. -/
theorem isCompletionRestrictingMerge_of_antitone [Preorder σ] (R : RecursiveFormulation n σ)
    {merge : Finset σ → σ}
    (hAnti : ∀ (i : Fin n) ⦃s' s : σ⦄, s' ≤ s → R.feasibleActions i s ⊆ R.feasibleActions i s' ∧
      ∀ b : Bool, R.transition i s' b ≤ R.transition i s b)
    (hLeMerge : ∀ (M : Finset σ), M.Nonempty → ∀ s ∈ M, s ≤ merge M) :
    IsCompletionRestrictingMerge R merge :=
  fun _ M hM _ hFeas s hs ↦ R.isSuffixFeasibleFrom_of_le hAnti (hLeMerge M hM s hs) hFeas

/-- `parts` is a *maximal `Q`-bounded partition* of `S` with respect to `distFn` if its cells are
nonempty and pairwise disjoint with union `S`, intra-cell distances never exceed `Q`, and any two
distinct cells admit a pair of elements at distance strictly greater than `Q`. -/
@[expose] def IsMaximalBoundedPartition {α : Type*} [DecidableEq α] (distFn : α → α → ℝ) (Q : ℝ)
    (S : Finset α) (parts : Finset (Finset α)) : Prop :=
  (∀ C ∈ parts, C.Nonempty) ∧ (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
    parts.biUnion id = S ∧ (∀ C ∈ parts, ∀ u ∈ C, ∀ v ∈ C, distFn u v ≤ Q) ∧
    (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → ∃ u ∈ C₁, ∃ v ∈ C₂, Q < distFn u v)

lemma isMaximalBoundedPartition_def {α : Type*} [DecidableEq α] (distFn : α → α → ℝ) (Q : ℝ)
    (S : Finset α) (parts : Finset (Finset α)) :
    IsMaximalBoundedPartition distFn Q S parts =
      ((∀ C ∈ parts, C.Nonempty) ∧ (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
        parts.biUnion id = S ∧ (∀ C ∈ parts, ∀ u ∈ C, ∀ v ∈ C, distFn u v ≤ Q) ∧
        (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → ∃ u ∈ C₁, ∃ v ∈ C₂, Q < distFn u v)) := rfl

lemma isMaximalBoundedPartition_iff {α : Type*} [DecidableEq α]
    {distFn : α → α → ℝ} {Q : ℝ} {S : Finset α} {parts : Finset (Finset α)} :
    IsMaximalBoundedPartition distFn Q S parts ↔
      (∀ C ∈ parts, C.Nonempty) ∧ (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
        parts.biUnion id = S ∧ (∀ C ∈ parts, ∀ u ∈ C, ∀ v ∈ C, distFn u v ≤ Q) ∧
        (∀ C₁ ∈ parts, ∀ C₂ ∈ parts, C₁ ≠ C₂ → ∃ u ∈ C₁, ∃ v ∈ C₂, Q < distFn u v) := Iff.rfl

/-- Every cell of a maximal `Q`-bounded partition is nonempty. -/
theorem IsMaximalBoundedPartition.nonempty_of_mem {α : Type*} [DecidableEq α]
    {distFn : α → α → ℝ} {Q : ℝ} {S : Finset α} {parts : Finset (Finset α)}
    (h : IsMaximalBoundedPartition distFn Q S parts) {C : Finset α} (hC : C ∈ parts) :
    C.Nonempty := h.1 C hC

/-- Distinct cells of a maximal `Q`-bounded partition are disjoint. -/
theorem IsMaximalBoundedPartition.disjoint_of_ne {α : Type*} [DecidableEq α]
    {distFn : α → α → ℝ} {Q : ℝ} {S : Finset α} {parts : Finset (Finset α)}
    (h : IsMaximalBoundedPartition distFn Q S parts) {C₁ C₂ : Finset α}
    (h₁ : C₁ ∈ parts) (h₂ : C₂ ∈ parts) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := h.2.1 C₁ h₁ C₂ h₂ hne

/-- The union of all cells of a maximal `Q`-bounded partition equals `S`. -/
theorem IsMaximalBoundedPartition.biUnion_eq {α : Type*} [DecidableEq α]
    {distFn : α → α → ℝ} {Q : ℝ} {S : Finset α} {parts : Finset (Finset α)}
    (h : IsMaximalBoundedPartition distFn Q S parts) : parts.biUnion id = S := h.2.2.1

end MergingAndPartitions

/-! ### Top-down compilation engine and exact, width-bounded, and distance-merged diagrams -/

namespace RecursiveFormulation
section TopDownCompilation
variable {n : ℕ} {σ : Type u} [DecidableEq σ]

/-- Raw next-stage reachable state set `{R.transition i s b | s ∈ S, b ∈ R.feasibleActions i s}`
generated at stage `i : Fin n` from active layer states `S : Finset σ`. -/
@[expose] def rawNextStates (R : RecursiveFormulation n σ) (i : Fin n) (S : Finset σ) : Finset σ :=
  S.biUnion fun s ↦ (R.feasibleActions i s).image (R.transition i s)

lemma rawNextStates_def (R : RecursiveFormulation n σ) (i : Fin n) (S : Finset σ) :
    R.rawNextStates i S = S.biUnion fun s ↦ (R.feasibleActions i s).image (R.transition i s) := rfl

@[simp, grind =] lemma mem_rawNextStates_iff {R : RecursiveFormulation n σ} {i : Fin n}
    {S : Finset σ} {t : σ} : t ∈ R.rawNextStates i S ↔
      ∃ s ∈ S, ∃ b ∈ R.feasibleActions i s, R.transition i s b = t := by
  simp only [rawNextStates, Finset.mem_biUnion, Finset.mem_image]

private def exactReachableStatesAux (R : RecursiveFormulation n σ) :
    ∀ (k : ℕ), k ≤ n → Finset σ
  | 0, _ => {R.initState}
  | k + 1, hk =>
    R.rawNextStates ⟨k, hk⟩ (exactReachableStatesAux R k (Nat.le_of_succ_le hk))

/-- Exact reachable state set `S_k` at layer `k : Fin (n + 1)` generated by forward
dynamic-programming propagation from `S_0 = {R.initState}` via
`S_{i+1} = R.rawNextStates i S_i`. -/
def reachableStates (R : RecursiveFormulation n σ) (k : Fin (n + 1)) : Finset σ :=
  exactReachableStatesAux R k.1 (Nat.le_of_lt_succ k.isLt)

/-- At layer `0`, the exact reachable state set is `{R.initState}`. -/
@[simp, grind =] theorem reachableStates_zero (R : RecursiveFormulation n σ) :
    R.reachableStates 0 = {R.initState} := by
  rfl

/-- At layer `i.succ`, the exact reachable state set is
`R.rawNextStates i (R.reachableStates i.castSucc)`. -/
@[simp, grind =] theorem reachableStates_succ (R : RecursiveFormulation n σ) (i : Fin n) :
    R.reachableStates i.succ = R.rawNextStates i (R.reachableStates i.castSucc) := by
  rfl

/-- Each stage at most doubles the number of reachable states because binary actions lie in
`Bool`. -/
theorem card_rawNextStates_le (R : RecursiveFormulation n σ) (i : Fin n) (S : Finset σ) :
    (R.rawNextStates i S).card ≤ 2 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [rawNextStates]
  | insert s S hs ih =>
    rw [rawNextStates_def, Finset.biUnion_insert, Finset.card_insert_of_notMem hs]
    have hOne : ((R.feasibleActions i s).image (R.transition i s)).card ≤ 2 :=
      Finset.card_image_le.trans
        ((Finset.card_le_univ (R.feasibleActions i s)).trans (by simp))
    have hUnion := Finset.card_union_le ((R.feasibleActions i s).image (R.transition i s))
      (R.rawNextStates i S)
    change (((R.feasibleActions i s).image (R.transition i s)) ∪ R.rawNextStates i S).card ≤ _
    omega

/-- At layer `k`, the exact reachable state set has cardinality at most `2 ^ (k : ℕ)`. -/
theorem card_reachableStates_le (R : RecursiveFormulation n σ) (k : Fin (n + 1)) :
    (R.reachableStates k).card ≤ 2 ^ (k : ℕ) := by
  refine Fin.induction (by simp) (fun i ih ↦ ?_) k
  rw [reachableStates_succ, Fin.val_succ, pow_succ']
  exact (R.card_rawNextStates_le i _).trans (Nat.mul_le_mul_left 2 ih)

private def padStateSet (S : Finset σ) : Finset (Option σ) :=
  if S.Nonempty then S.image some else {none}

private lemma padStateSet_nonempty (S : Finset σ) : (padStateSet S).Nonempty := by
  dsimp [padStateSet]; split_ifs with hS
  · exact hS.image some
  · exact Finset.singleton_nonempty none

private lemma some_mem_padStateSet_iff {S : Finset σ} {s : σ} :
    some s ∈ padStateSet S ↔ s ∈ S := by
  dsimp [padStateSet]; split_ifs with hS
  · simp only [Finset.mem_image, Option.some.injEq, exists_eq_right]
  · simp only [Finset.mem_singleton, reduceCtorEq, false_iff]; exact fun hs ↦ hS ⟨s, hs⟩

private lemma card_padStateSet_le {S : Finset σ} {W : ℕ} (hW : 1 ≤ W) (hCard : S.card ≤ W) :
    (padStateSet S).card ≤ W := by
  dsimp [padStateSet]; split_ifs with hS
  · rw [Finset.card_image_of_injective S (Option.some_injective σ)]; exact hCard
  · rw [Finset.card_singleton]; exact hW

private lemma card_le_card_padStateSet (S : Finset σ) : S.card ≤ (padStateSet S).card := by
  dsimp [padStateSet]; split_ifs with hS
  · rw [Finset.card_image_of_injective S (Option.some_injective σ)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

private def reachableStatesAux (R : RecursiveFormulation n σ) (nodesFn : Finset σ → Finset σ) :
    ∀ (k : ℕ), k ≤ n → Finset σ
  | 0, _ => {R.initState}
  | k + 1, hk =>
    if hlt : k + 1 < n then
      nodesFn (R.rawNextStates ⟨k, Nat.lt_of_succ_lt hlt⟩
        (reachableStatesAux R nodesFn k (Nat.le_of_succ_le hk)))
    else ∅

private def compiledStates (R : RecursiveFormulation n σ) (nodesFn : Finset σ → Finset σ)
    (k : Fin (n + 1)) : Finset σ :=
  reachableStatesAux R nodesFn k.1 (Nat.le_of_lt_succ k.isLt)

private lemma compiledStates_zero (R : RecursiveFormulation n σ) (nodesFn : Finset σ → Finset σ) :
    compiledStates R nodesFn 0 = {R.initState} := by
  rfl

private lemma compiledStates_succ_of_lt (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (i : Fin n) (hlt : i.1 + 1 < n) :
    compiledStates R nodesFn i.succ =
      nodesFn (R.rawNextStates i (compiledStates R nodesFn i.castSucc)) := by
  dsimp [compiledStates]
  change (if h : i.1 + 1 < n then
      nodesFn (R.rawNextStates ⟨i.1, Nat.lt_of_succ_lt h⟩
        (reachableStatesAux R nodesFn i.1 _))
    else ∅) = _
  rw [dite_eq_left hlt]

private lemma compiledStates_id_eq_reachableStates (R : RecursiveFormulation n σ)
    (k : Fin (n + 1)) (hk : (k : ℕ) < n) :
    compiledStates R id k = R.reachableStates k := by
  suffices ∀ (m : ℕ) (hm : m < n),
      compiledStates R id ⟨m, Nat.lt_succ_of_lt hm⟩ =
        R.reachableStates ⟨m, Nat.lt_succ_of_lt hm⟩ from
    this k.1 hk
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    let i : Fin n := ⟨m, Nat.lt_of_succ_lt hm⟩
    have hSucc : (⟨m + 1, Nat.lt_succ_of_lt hm⟩ : Fin (n + 1)) = i.succ := rfl
    have hCast : (⟨m, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hm)⟩ : Fin (n + 1)) = i.castSucc := rfl
    rw [hSucc, compiledStates_succ_of_lt R id i hm, id_eq, ← hCast,
      ih (Nat.lt_of_succ_lt hm), hCast, reachableStates_succ]

private def compiledLayerSet (R : RecursiveFormulation n σ) (nodesFn : Finset σ → Finset σ)
    (k : Fin (n + 1)) : Finset (Option σ) :=
  if (k : ℕ) = 0 then {some R.initState}
  else if (k : ℕ) = n then {none}
  else padStateSet (compiledStates R nodesFn k)

private lemma compiledLayerSet_nonempty (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (k : Fin (n + 1)) :
    (compiledLayerSet R nodesFn k).Nonempty := by
  dsimp [compiledLayerSet]
  split_ifs
  · exact Finset.singleton_nonempty _
  · exact Finset.singleton_nonempty _
  · exact padStateSet_nonempty _

@[instance_reducible]
private def uniqueSubtypeOfEqSingleton {α : Type*} {S : Finset α} {a : α} (h : S = {a}) :
    Unique { x : α // x ∈ S } where
  default := ⟨a, h ▸ Finset.mem_singleton_self a⟩
  uniq u := Subtype.ext (Finset.mem_singleton.mp (h ▸ u.2))

private lemma some_mem_compiledLayerSet_mid_iff {R : RecursiveFormulation n σ}
    {nodesFn : Finset σ → Finset σ} {k : Fin (n + 1)} (hk0 : (k : ℕ) ≠ 0) (hkn : (k : ℕ) ≠ n)
    {s : σ} :
    some s ∈ compiledLayerSet R nodesFn k ↔ s ∈ compiledStates R nodesFn k := by
  dsimp [compiledLayerSet]
  rw [ite_eq_right hk0, ite_eq_right hkn, some_mem_padStateSet_iff]

private def compiledArcAllowed (R : RecursiveFormulation n σ) (nodesFn : Finset σ → Finset σ)
    (targetsFn : Finset σ → σ → Finset σ) (i : Fin n)
    (u : { o : Option σ // o ∈ compiledLayerSet R nodesFn i.castSucc }) (b : Bool)
    (v : { o : Option σ // o ∈ compiledLayerSet R nodesFn i.succ }) : Bool :=
  match u.1 with
  | none => false
  | some s =>
    decide (b ∈ R.feasibleActions i s) &&
      if (i.succ : ℕ) = n then true
      else
        match v.1 with
        | none => false
        | some w =>
          decide (w ∈ targetsFn (R.rawNextStates i (compiledStates R nodesFn i.castSucc))
            (R.transition i s b))

/-- General top-down decision diagram compilation from a deterministic recursive formulation `R`,
parameterized by an intermediate layer state-set operator `nodesFn : Finset σ → Finset σ` and an
incoming-transition redirection map `targetsFn : Finset σ → σ → Finset σ`. -/
noncomputable def compileWithLayerMap (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (targetsFn : Finset σ → σ → Finset σ) :
    DecisionDiagram n where
  Layer k := { o : Option σ // o ∈ compiledLayerSet R nodesFn k }
  fintypeLayer _ := inferInstance
  decidableEqLayer _ := inferInstance
  layerWitness k := ⟨(compiledLayerSet_nonempty R nodesFn k).choose,
    (compiledLayerSet_nonempty R nodesFn k).choose_spec⟩
  uniqueRoot := uniqueSubtypeOfEqSingleton rfl
  uniqueTerminal := by
    by_cases hn0 : n = 0
    · refine uniqueSubtypeOfEqSingleton (a := some R.initState) ?_
      dsimp [compiledLayerSet]; rw [ite_eq_left hn0]
    · refine uniqueSubtypeOfEqSingleton (a := none) ?_
      dsimp [compiledLayerSet]; rw [ite_eq_right hn0, ite_eq_left rfl]
  ArcAt i :=
    { ubv : { o : Option σ // o ∈ compiledLayerSet R nodesFn i.castSucc } × Bool ×
        { o : Option σ // o ∈ compiledLayerSet R nodesFn i.succ } //
      compiledArcAllowed R nodesFn targetsFn i ubv.1 ubv.2.1 ubv.2.2 = true }
  fintypeArcAt _ := inferInstance
  decidableEqArcAt _ := inferInstance
  src e := e.1.1
  dst e := e.1.2.2
  arcLabel e := e.1.2.1

private lemma mem_compiledStates_of_step {R : RecursiveFormulation n σ}
    {nodesFn : Finset σ → Finset σ} (hn : 0 < n) {st : Fin n → σ}
    (hst0 : st ⟨0, hn⟩ = R.initState)
    (hNodes : ∀ (i : Fin n) (hlt : i.1 + 1 < n),
      st ⟨i.1 + 1, hlt⟩ ∈ nodesFn (R.rawNextStates i (compiledStates R nodesFn i.castSucc)))
    (i : Fin n) :
    st i ∈ compiledStates R nodesFn i.castSucc := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hiPos
  · have hiEq : i = ⟨0, hn⟩ := Fin.ext hi0
    subst hiEq
    have hCast0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
    rw [hCast0, hst0, compiledStates_zero]
    exact Finset.mem_singleton_self R.initState
  · let i₀ : Fin n := ⟨i.1 - 1, by omega⟩
    have hlt₀ : i₀.1 + 1 < n := by simp only [i₀]; omega
    have hiEq : (⟨i₀.1 + 1, hlt₀⟩ : Fin n) = i := Fin.ext (by simp only [i₀]; omega)
    have hSuccEq : i₀.succ = i.castSucc :=
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, i₀]; omega)
    rw [← hSuccEq, compiledStates_succ_of_lt R nodesFn i₀ hlt₀, ← hiEq]
    exact hNodes i₀ hlt₀

private lemma bitsToRealVec_mem_solutionSet_compileWithLayerMap_iff
    (R : RecursiveFormulation n σ) (nodesFn : Finset σ → Finset σ)
    (targetsFn : Finset σ → σ → Finset σ) (hn : 0 < n) (b : Fin n → Bool) :
    bitsToRealVec b ∈ (R.compileWithLayerMap nodesFn targetsFn).solutionSet ↔
      ∃ st : Fin n → σ, st ⟨0, hn⟩ = R.initState ∧
        (∀ i : Fin n, b i ∈ R.feasibleActions i (st i)) ∧
        ∀ (i : Fin n) (hlt : i.1 + 1 < n),
          st ⟨i.1 + 1, hlt⟩ ∈
              nodesFn (R.rawNextStates i (compiledStates R nodesFn i.castSucc)) ∧
            st ⟨i.1 + 1, hlt⟩ ∈
              targetsFn (R.rawNextStates i (compiledStates R nodesFn i.castSucc))
                (R.transition i (st i) (b i)) := by
  let D := R.compileWithLayerMap nodesFn targetsFn
  rw [DecisionDiagram.mem_solutionSet_iff]
  constructor
  · rintro ⟨p, hp⟩
    have hLbl : ∀ i : Fin n, D.arcLabel (p.arc i) = b i := fun i ↦ by
      have hi := congrFun hp i
      rw [DecisionDiagram.Path.toBinaryVec_apply, bitsToRealVec_apply] at hi
      cases ha : D.arcLabel (p.arc i) <;> cases hb : b i <;>
        [rfl; (rw [ha, hb] at hi; norm_num at hi); (rw [ha, hb] at hi; norm_num at hi); rfl]
    have hAllow : ∀ i : Fin n,
        compiledArcAllowed R nodesFn targetsFn i (p.node i.castSucc) (b i) (p.node i.succ) = true :=
      fun i ↦ by
        have hArc := (p.arc i).2
        have hSrc : (p.arc i).1.1 = p.node i.castSucc := p.src_arc i
        have hDst : (p.arc i).1.2.2 = p.node i.succ := p.dst_arc i
        have hLb : (p.arc i).1.2.1 = b i := hLbl i
        rwa [hSrc, hLb, hDst] at hArc
    have hExState : ∀ i : Fin n, ∃ s : σ, (p.node i.castSucc).1 = some s := fun i ↦ by
      have hA := hAllow i; dsimp [compiledArcAllowed] at hA
      cases hOpt : (p.node i.castSucc).1 with
      | none => rw [hOpt] at hA; cases hA
      | some s => exact ⟨s, rfl⟩
    let st : Fin n → σ := fun i ↦ (hExState i).choose
    have hstSpec : ∀ i : Fin n, (p.node i.castSucc).1 = some (st i) :=
      fun i ↦ (hExState i).choose_spec
    refine ⟨st, ?_, ?_, ?_⟩
    · have hMem0 : (p.node (⟨0, hn⟩ : Fin n).castSucc).1 ∈
          ({some R.initState} : Finset (Option σ)) := (p.node (⟨0, hn⟩ : Fin n).castSucc).2
      rw [hstSpec ⟨0, hn⟩, Finset.mem_singleton, Option.some.injEq] at hMem0; exact hMem0
    · intro i
      have hA := hAllow i
      unfold compiledArcAllowed at hA
      rw [hstSpec i, Bool.and_eq_true, decide_eq_true_eq] at hA
      exact hA.1
    · intro i hlt
      let i' : Fin n := ⟨i.1 + 1, hlt⟩
      have hSuccEq : i.succ = i'.castSucc := rfl
      have hNextSome : (p.node i.succ).1 = some (st i') := by rw [hSuccEq]; exact hstSpec i'
      have hMemSucc : (p.node i.succ).1 ∈ compiledLayerSet R nodesFn i.succ := (p.node i.succ).2
      rw [hNextSome, some_mem_compiledLayerSet_mid_iff (by simp) (by simp; omega),
        compiledStates_succ_of_lt R nodesFn i hlt] at hMemSucc
      have hA := hAllow i
      have hNeN : (i.succ : ℕ) ≠ n := by simp only [Fin.val_succ]; omega
      unfold compiledArcAllowed at hA
      rw [hstSpec i] at hA
      dsimp only at hA
      rw [ite_eq_right hNeN, hNextSome] at hA
      dsimp only at hA
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hA
      exact ⟨hMemSucc, hA.2⟩
  · rintro ⟨st, hst0, hFeas, hStep⟩
    have hstMem := mem_compiledStates_of_step hn hst0 (fun i hlt ↦ (hStep i hlt).1)
    let nodeFn : ∀ k : Fin (n + 1), { o : Option σ // o ∈ compiledLayerSet R nodesFn k } :=
      fun k ↦
        if hk0 : (k : ℕ) = 0 then
          ⟨some R.initState, by dsimp [compiledLayerSet]; rw [ite_eq_left hk0]; simp⟩
        else if hkn : (k : ℕ) = n then
          ⟨none, by dsimp [compiledLayerSet]; rw [ite_eq_right hk0, ite_eq_left hkn]; simp⟩
        else
          have hltK : k.1 < n := by have := k.isLt; omega
          ⟨some (st ⟨k.1, hltK⟩),
            (some_mem_compiledLayerSet_mid_iff hk0 hkn).mpr (hstMem ⟨k.1, hltK⟩)⟩
    have hNodeVal : ∀ i : Fin n, (nodeFn i.castSucc).1 = some (st i) := fun i ↦ by
      rcases Nat.eq_zero_or_pos i.1 with hi0 | hiPos
      · have hiEq : i = ⟨0, hn⟩ := Fin.ext hi0
        subst hiEq
        exact congrArg some hst0.symm
      · have hk0 : (i.castSucc : ℕ) ≠ 0 := by simp only [Fin.val_castSucc]; omega
        have hkn : (i.castSucc : ℕ) ≠ n := by simp only [Fin.val_castSucc]; exact i.isLt.ne
        simp only [nodeFn, hk0, hkn, ↓reduceDIte]
        rfl
    have hAllow : ∀ i : Fin n,
        compiledArcAllowed R nodesFn targetsFn i (nodeFn i.castSucc) (b i) (nodeFn i.succ) = true :=
      fun i ↦ by
        unfold compiledArcAllowed
        rw [hNodeVal i, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨hFeas i, ?_⟩
        split_ifs with hSuccN
        · rfl
        · have hlt : i.1 + 1 < n := by rw [Fin.val_succ] at hSuccN; have := i.isLt; omega
          let i' : Fin n := ⟨i.1 + 1, hlt⟩
          have hSuccEq : i.succ = i'.castSucc := rfl
          rw [hSuccEq, hNodeVal i', decide_eq_true_eq]
          exact (hStep i hlt).2
    refine ⟨{
      node := nodeFn
      arc := fun i ↦ ⟨(nodeFn i.castSucc, b i, nodeFn i.succ), hAllow i⟩
      src_arc := fun _ ↦ rfl
      dst_arc := fun _ ↦ rfl
    }, funext fun i ↦ rfl⟩

private lemma solutionSet_compileWithLayerMap_zero (R : RecursiveFormulation 0 σ)
    (nodesFn : Finset σ → Finset σ) (targetsFn : Finset σ → σ → Finset σ) :
    (R.compileWithLayerMap nodesFn targetsFn).solutionSet = R.solutionSet := by
  let D := R.compileWithLayerMap nodesFn targetsFn
  ext y
  have hy : y = bitsToRealVec Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst hy
  rw [DecisionDiagram.mem_solutionSet_iff, bitsToRealVec_mem_solutionSet_iff]
  refine ⟨fun _ ↦ (R.isFeasibleBits_iff_forall _).mpr fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
  refine ⟨{
    node := D.layerWitness
    arc := fun i ↦ Fin.elim0 i
    src_arc := fun i ↦ Fin.elim0 i
    dst_arc := fun i ↦ Fin.elim0 i
  }, funext fun i ↦ Fin.elim0 i⟩

/-- Width bound for `compileWithLayerMap`: if `1 ≤ W` and `nodesFn S` has cardinality at most `W`
for every `S`, then `(R.compileWithLayerMap nodesFn targetsFn).width ≤ W`. -/
theorem width_compileWithLayerMap_le (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (targetsFn : Finset σ → σ → Finset σ) {W : ℕ}
    (hW : 1 ≤ W) (hCard : ∀ S : Finset σ, (nodesFn S).card ≤ W) :
    (R.compileWithLayerMap nodesFn targetsFn).width ≤ W := by
  rw [DecisionDiagram.width_le_iff]
  intro k
  rw [DecisionDiagram.layerWidth_apply]
  change Fintype.card { o : Option σ // o ∈ compiledLayerSet R nodesFn k } ≤ W
  rw [Fintype.card_coe]
  dsimp [compiledLayerSet]
  split_ifs with hk0 hkn
  · rw [Finset.card_singleton]; exact hW
  · rw [Finset.card_singleton]; exact hW
  · refine card_padStateSet_le hW ?_
    let i : Fin n := ⟨k.1 - 1, by have := k.isLt; omega⟩
    have hltI : i.1 + 1 < n := by simp only [i]; have := k.isLt; omega
    have hkSucc : k = i.succ := Fin.ext (by simp only [Fin.val_succ, i]; omega)
    rw [hkSucc, compiledStates_succ_of_lt R nodesFn i hltI]
    exact hCard _

private noncomputable def relaxTrajAux (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (targetsFn : Finset σ → σ → Finset σ)
    (hRelaxStep : ∀ (k : Fin (n + 1)) (T : Finset σ) (t : σ), t ∈ T →
      ∃ w ∈ nodesFn T, w ∈ targetsFn T t ∧
        ∀ b : Fin n → Bool, R.IsSuffixFeasibleFrom k t b → R.IsSuffixFeasibleFrom k w b)
    {b : Fin n → Bool} (hbFeas : R.IsFeasibleBits b) :
    ∀ (j : ℕ) (hj : j < n),
      { s : σ // s ∈ compiledStates R nodesFn ⟨j, Nat.lt_succ_of_lt hj⟩ ∧
        R.IsSuffixFeasibleFrom ⟨j, Nat.lt_succ_of_lt hj⟩ s b }
  | 0, hj =>
    ⟨R.initState, by
      have h0 : (⟨0, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)) = 0 := rfl
      rw [h0, compiledStates_zero]
      exact Finset.mem_singleton_self R.initState, hbFeas⟩
  | j + 1, hj =>
    let prev := relaxTrajAux R nodesFn targetsFn hRelaxStep hbFeas j (Nat.lt_of_succ_lt hj)
    let i_j : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
    have hSufStep := (R.isSuffixFeasibleFrom_castSucc i_j prev.1 b).mp prev.2.2
    have hRaw : R.transition i_j prev.1 (b i_j) ∈
        R.rawNextStates i_j (compiledStates R nodesFn i_j.castSucc) :=
      mem_rawNextStates_iff.mpr ⟨prev.1, prev.2.1, b i_j, hSufStep.1, rfl⟩
    let ex := hRelaxStep i_j.succ _ _ hRaw
    ⟨ex.choose, by
      have hSucc : (⟨j + 1, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)) = i_j.succ := rfl
      rw [hSucc, compiledStates_succ_of_lt R nodesFn i_j hj]
      exact ex.choose_spec.1, ex.choose_spec.2.2 b hSufStep.2⟩

/-- Relaxation criterion for `compileWithLayerMap`: if every raw reachable transition target
`t ∈ T` maps to at least one state `w ∈ nodesFn T ∩ targetsFn T t` preserving suffix feasibility,
then `R.compileWithLayerMap nodesFn targetsFn` is relaxed for `R.solutionSet`. -/
theorem isRelaxedFor_compileWithLayerMap (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (targetsFn : Finset σ → σ → Finset σ)
    (hRelaxStep : ∀ (k : Fin (n + 1)) (T : Finset σ) (t : σ), t ∈ T →
      ∃ w ∈ nodesFn T, w ∈ targetsFn T t ∧
        ∀ b : Fin n → Bool, R.IsSuffixFeasibleFrom k t b → R.IsSuffixFeasibleFrom k w b) :
    (R.compileWithLayerMap nodesFn targetsFn).IsRelaxedFor R.solutionSet := by
  rw [DecisionDiagram.isRelaxedFor_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (solutionSet_compileWithLayerMap_zero R nodesFn targetsFn).symm.subset
  · rintro y ⟨b, hbFeas, rfl⟩
    rw [bitsToRealVec_mem_solutionSet_compileWithLayerMap_iff R nodesFn targetsFn hn b]
    let tr := fun i : Fin n ↦ (relaxTrajAux R nodesFn targetsFn hRelaxStep hbFeas i.1 i.isLt).1
    refine ⟨tr, rfl, fun i ↦ ?_, fun i hlt ↦ ?_⟩
    · exact ((R.isSuffixFeasibleFrom_castSucc i (tr i) b).mp
        (relaxTrajAux R nodesFn targetsFn hRelaxStep hbFeas i.1 i.isLt).2.2).1
    · let prev := relaxTrajAux R nodesFn targetsFn hRelaxStep hbFeas i.1 i.isLt
      have hSufStep := (R.isSuffixFeasibleFrom_castSucc i prev.1 b).mp prev.2.2
      have hRaw : R.transition i prev.1 (b i) ∈
          R.rawNextStates i (compiledStates R nodesFn i.castSucc) :=
        mem_rawNextStates_iff.mpr ⟨prev.1, prev.2.1, b i, hSufStep.1, rfl⟩
      have hSpec := (hRelaxStep i.succ _ _ hRaw).choose_spec
      exact ⟨hSpec.1, hSpec.2.1⟩

/-- Restriction criterion for `compileWithLayerMap`: if every target `w ∈ targetsFn T t` reflects
suffix feasibility back to `t ∈ T`, then `R.compileWithLayerMap nodesFn targetsFn` is restricted
for `R.solutionSet`. -/
theorem isRestrictedFor_compileWithLayerMap (R : RecursiveFormulation n σ)
    (nodesFn : Finset σ → Finset σ) (targetsFn : Finset σ → σ → Finset σ)
    (hRestrStep : ∀ (k : Fin (n + 1)) (T : Finset σ) (t : σ), t ∈ T →
      ∀ w ∈ targetsFn T t, ∀ b : Fin n → Bool,
        R.IsSuffixFeasibleFrom k w b → R.IsSuffixFeasibleFrom k t b) :
    (R.compileWithLayerMap nodesFn targetsFn).IsRestrictedFor R.solutionSet := by
  rw [DecisionDiagram.isRestrictedFor_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (solutionSet_compileWithLayerMap_zero R nodesFn targetsFn).subset
  · intro y hy
    obtain ⟨b, rfl⟩ := exists_bitsToRealVec_of_isBinaryVec
      (DecisionDiagram.isBinaryVec_of_mem_solutionSet hy)
    rw [bitsToRealVec_mem_solutionSet_compileWithLayerMap_iff R nodesFn targetsFn hn b] at hy
    rcases hy with ⟨st, hst0, hAct, hStep⟩
    rw [bitsToRealVec_mem_solutionSet_iff, isFeasibleBits_iff]
    have hstMem := mem_compiledStates_of_step hn hst0 (fun i hlt ↦ (hStep i hlt).1)
    have hRev : ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d →
        R.IsSuffixFeasibleFrom i.castSucc (st i) b := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hLastSucc : i.succ = Fin.last n := Fin.ext (by
          simp only [Fin.val_succ, Fin.val_last]; have := i.isLt; omega)
        rw [isSuffixFeasibleFrom_castSucc, hLastSucc]
        exact ⟨hAct i, R.isSuffixFeasibleFrom_last _ b⟩
      | succ d ih =>
        intro i hi
        have hlt : i.1 + 1 < n := by have := i.isLt; omega
        let i' : Fin n := ⟨i.1 + 1, hlt⟩
        have hRaw : R.transition i (st i) (b i) ∈
            R.rawNextStates i (compiledStates R nodesFn i.castSucc) :=
          mem_rawNextStates_iff.mpr ⟨st i, hstMem i, b i, hAct i, rfl⟩
        rw [isSuffixFeasibleFrom_castSucc]
        exact ⟨hAct i, hRestrStep i.succ _ _ hRaw (st i') (hStep i hlt).2 b
          (ih i' (by simp only [i']; omega))⟩
    have h0 := hRev (n - 1) ⟨0, hn⟩ (by simp)
    have hCast0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
    rwa [hCast0, hst0] at h0

/-! #### Exact top-down decision diagram compilation -/

/-- Exact top-down decision diagram `D_exact(R)` compiled from a deterministic recursive
formulation `R` by propagating exact reachable state sets `S_{i+1} = R.rawNextStates i S_i` across
intermediate layers `1, ..., n - 1` (padding empty intermediate layers with an isolated dummy node)
and routing feasible stage-`(n - 1)` actions directly to the terminal node. -/
noncomputable def toExactBDD (R : RecursiveFormulation n σ) : DecisionDiagram n :=
  R.compileWithLayerMap id (fun S t ↦ if t ∈ S then {t} else ∅)

/-- Exact top-down compilation preserves the solution set:
`R.toExactBDD.solutionSet = R.solutionSet`. -/
@[simp, grind =] theorem solutionSet_toExactBDD (R : RecursiveFormulation n σ) :
    R.toExactBDD.solutionSet = R.solutionSet := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← DecisionDiagram.isRestrictedFor_iff]
    exact R.isRestrictedFor_compileWithLayerMap _ _ fun _ T t ht w hw _ hSuf ↦ by
      rw [ite_eq_left ht, Finset.mem_singleton] at hw
      rwa [← hw]
  · rw [← DecisionDiagram.isRelaxedFor_iff]
    exact R.isRelaxedFor_compileWithLayerMap _ _ fun _ T t ht ↦
      ⟨t, ht, by rw [ite_eq_left ht]; exact Finset.mem_singleton_self t, fun _ h ↦ h⟩

/-- `R.toExactBDD` is an exact decision diagram for `R.solutionSet`. -/
theorem isExactFor_toExactBDD (R : RecursiveFormulation n σ) :
    R.toExactBDD.IsExactFor R.solutionSet :=
  DecisionDiagram.isExactFor_iff.mpr R.solutionSet_toExactBDD

/-- Bottom-up reduction of `R.toExactBDD` preserves the exact solution set `R.solutionSet`. -/
@[grind =] theorem solutionSet_reduce_toExactBDD (R : RecursiveFormulation n σ) :
    R.toExactBDD.reduce.solutionSet = R.solutionSet := by
  rw [DecisionDiagram.solutionSet_reduce, R.solutionSet_toExactBDD]

/-- Bottom-up reduction of `R.toExactBDD` remains exact for `R.solutionSet`. -/
theorem isExactFor_reduce_toExactBDD (R : RecursiveFormulation n σ) :
    R.toExactBDD.reduce.IsExactFor R.solutionSet :=
  R.toExactBDD.isExactFor_reduce_iff.mpr R.isExactFor_toExactBDD

/-- Every exact reachable state set at a non-terminal layer `k` (`k < n`) has cardinality at most
`R.toExactBDD.width`. -/
theorem card_reachableStates_le_width_toExactBDD (R : RecursiveFormulation n σ)
    {k : Fin (n + 1)} (hk : (k : ℕ) < n) :
    (R.reachableStates k).card ≤ R.toExactBDD.width := by
  refine le_trans ?_ (R.toExactBDD.layerWidth_le_width k)
  rw [DecisionDiagram.layerWidth_apply]
  change (R.reachableStates k).card ≤
    Fintype.card { o : Option σ // o ∈ compiledLayerSet R id k }
  rw [Fintype.card_coe]
  dsimp [compiledLayerSet]
  split_ifs with hk0 hkn
  · have h0 : k = 0 := Fin.ext hk0
    subst h0
    simp
  · omega
  · rw [← compiledStates_id_eq_reachableStates R k hk]
    exact card_le_card_padStateSet _

/-! #### Width-bounded merged compilation -/

private def widthMergedNodes (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) (S : Finset σ) : Finset σ :=
  if h : W < S.card then insert (merge (selectExcess S h).1) (S \ (selectExcess S h).1) else S

private def widthMergedTargets (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) (S : Finset σ) (t : σ) : Finset σ :=
  if h : W < S.card then
    if t ∈ (selectExcess S h).1 then {merge (selectExcess S h).1}
    else if t ∈ S then {t} else ∅
  else if t ∈ S then {t} else ∅

/-- Width-bounded merged compilation: whenever an intermediate raw reachable state set `S` exceeds
width `W`, replaces the selected subset `M = (selectExcess S h).1` of size `|S| - W + 1` by the
single merged state `merge M` and redirects incoming transitions into `M` to `merge M`. -/
noncomputable def compileWidthMerged (R : RecursiveFormulation n σ) (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) : DecisionDiagram n :=
  R.compileWithLayerMap (widthMergedNodes W selectExcess merge)
    (widthMergedTargets W selectExcess merge)

/-- Whenever `1 ≤ W`, `R.compileWidthMerged W selectExcess merge` has diagram width at most `W`. -/
theorem width_compileWidthMerged_le (R : RecursiveFormulation n σ) {W : ℕ}
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) (hW : 1 ≤ W) :
    (R.compileWidthMerged W selectExcess merge).width ≤ W := by
  refine R.width_compileWithLayerMap_le _ _ hW fun S ↦ ?_
  dsimp [widthMergedNodes]
  split_ifs with h
  · obtain ⟨hSub, hCardM⟩ := (selectExcess S h).2
    have hDiff : (S \ (selectExcess S h).1).card = S.card - ((selectExcess S h).1).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSub]
    have hIns := Finset.card_insert_le (merge (selectExcess S h).1) (S \ (selectExcess S h).1)
    omega
  · omega

/-- Bottom-up reduction of `compileWidthMerged` also satisfies the width bound `≤ W` when
`1 ≤ W`. -/
theorem width_reduce_compileWidthMerged_le (R : RecursiveFormulation n σ) {W : ℕ}
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) (hW : 1 ≤ W) :
    (R.compileWidthMerged W selectExcess merge).reduce.width ≤ W :=
  (R.compileWidthMerged W selectExcess merge).width_reduce_le.trans
    (R.width_compileWidthMerged_le selectExcess merge hW)

/-- Under a completion-relaxing merge operator, `compileWidthMerged` produces a relaxed decision
diagram for `R.solutionSet`. -/
theorem isRelaxedFor_compileWidthMerged (R : RecursiveFormulation n σ) (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    {merge : Finset σ → σ} (hRelax : IsCompletionRelaxingMerge R merge) :
    (R.compileWidthMerged W selectExcess merge).IsRelaxedFor R.solutionSet := by
  refine R.isRelaxedFor_compileWithLayerMap _ _ fun k T t ht ↦ ?_
  dsimp [widthMergedNodes, widthMergedTargets]
  by_cases h : W < T.card
  · rw [dite_eq_left h, dite_eq_left h]
    by_cases htM : t ∈ (selectExcess T h).1
    · rw [ite_eq_left htM]
      exact ⟨merge (selectExcess T h).1, Finset.mem_insert_self _ _, Finset.mem_singleton_self _,
        fun b hSuf ↦ hRelax k (selectExcess T h).1 ⟨t, htM⟩ t htM b hSuf⟩
    · rw [ite_eq_right htM, ite_eq_left ht]
      exact ⟨t, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨ht, htM⟩),
        Finset.mem_singleton_self _, fun _ hSuf ↦ hSuf⟩
  · rw [dite_eq_right h, dite_eq_right h, ite_eq_left ht]
    exact ⟨t, ht, Finset.mem_singleton_self _, fun _ hSuf ↦ hSuf⟩

/-- Bottom-up reduction of `compileWidthMerged` remains relaxed for `R.solutionSet` under a
completion-relaxing merge operator. -/
theorem isRelaxedFor_reduce_compileWidthMerged (R : RecursiveFormulation n σ) (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    {merge : Finset σ → σ} (hRelax : IsCompletionRelaxingMerge R merge) :
    (R.compileWidthMerged W selectExcess merge).reduce.IsRelaxedFor R.solutionSet :=
  (R.compileWidthMerged W selectExcess merge).isRelaxedFor_reduce_iff.mpr
    (R.isRelaxedFor_compileWidthMerged W selectExcess hRelax)

/-- Under a completion-restricting merge operator, `compileWidthMerged` produces a restricted
decision diagram for `R.solutionSet`. -/
theorem isRestrictedFor_compileWidthMerged (R : RecursiveFormulation n σ) (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    {merge : Finset σ → σ} (hRestr : IsCompletionRestrictingMerge R merge) :
    (R.compileWidthMerged W selectExcess merge).IsRestrictedFor R.solutionSet := by
  refine R.isRestrictedFor_compileWithLayerMap _ _ fun k T t ht w hw b hSuf ↦ ?_
  dsimp [widthMergedTargets] at hw
  by_cases h : W < T.card
  · rw [dite_eq_left h] at hw
    by_cases htM : t ∈ (selectExcess T h).1
    · rw [ite_eq_left htM, Finset.mem_singleton] at hw
      rw [hw] at hSuf
      exact hRestr k (selectExcess T h).1 ⟨t, htM⟩ b hSuf t htM
    · rw [ite_eq_right htM, ite_eq_left ht, Finset.mem_singleton] at hw
      rwa [← hw]
  · rw [dite_eq_right h, ite_eq_left ht, Finset.mem_singleton] at hw
    rwa [← hw]

/-- Bottom-up reduction of `compileWidthMerged` remains restricted for `R.solutionSet` under a
completion-restricting merge operator. -/
theorem isRestrictedFor_reduce_compileWidthMerged (R : RecursiveFormulation n σ) (W : ℕ)
    (selectExcess : ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    {merge : Finset σ → σ} (hRestr : IsCompletionRestrictingMerge R merge) :
    (R.compileWidthMerged W selectExcess merge).reduce.IsRestrictedFor R.solutionSet :=
  (R.compileWidthMerged W selectExcess merge).isRestrictedFor_reduce_iff.mpr
    (R.isRestrictedFor_compileWidthMerged W selectExcess hRestr)

/-- When no intermediate exact reachable state set `R.reachableStates i.succ` (`i.1 + 1 < n`)
exceeds the width bound `W`, `compileWidthMerged` produces an exact decision diagram for
`R.solutionSet`. In particular, choosing `W ≥ R.toExactBDD.width` (or `W ≥ 2 ^ n`) models an
inactive width threshold (`W = ∞`) on any state space `σ`, including infinite ones. -/
theorem isExactFor_compileWidthMerged_of_card_le (R : RecursiveFormulation n σ) (W : ℕ)
    (selectExcess :
      ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ)
    (hWide : ∀ i : Fin n, i.1 + 1 < n → (R.reachableStates i.succ).card ≤ W) :
    (R.compileWidthMerged W selectExcess merge).IsExactFor R.solutionSet := by
  rw [DecisionDiagram.isExactFor_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact solutionSet_compileWithLayerMap_zero R _ _
  · have hCompiledEq : ∀ (k : ℕ) (hk : k < n),
        compiledStates R (widthMergedNodes W selectExcess merge) ⟨k, Nat.lt_succ_of_lt hk⟩ =
          R.reachableStates ⟨k, Nat.lt_succ_of_lt hk⟩ := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        let j : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
        have hSucc : (⟨k + 1, Nat.lt_succ_of_lt hk⟩ : Fin (n + 1)) = j.succ := rfl
        have hCast : (⟨k, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hk)⟩ : Fin (n + 1)) =
            j.castSucc := rfl
        rw [hSucc, compiledStates_succ_of_lt R _ j hk, ← hCast, ih (Nat.lt_of_succ_lt hk),
          hCast, ← R.reachableStates_succ j]
        dsimp [widthMergedNodes]
        rw [dite_eq_right (not_lt.mpr (hWide j hk))]
    have hBits : ∀ b : Fin n → Bool,
        bitsToRealVec b ∈ (R.compileWidthMerged W selectExcess merge).solutionSet ↔
          bitsToRealVec b ∈ R.toExactBDD.solutionSet := by
      intro b
      dsimp only [compileWidthMerged, toExactBDD]
      rw [bitsToRealVec_mem_solutionSet_compileWithLayerMap_iff R _ _ hn b,
        bitsToRealVec_mem_solutionSet_compileWithLayerMap_iff R _ _ hn b]
      refine exists_congr fun st ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall_congr' fun i ↦ forall_congr' fun hlt ↦ ?_
      have hCast : i.castSucc = ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩ := rfl
      have hId := compiledStates_id_eq_reachableStates R i.castSucc i.isLt
      have hW := hCompiledEq i.1 i.isLt
      rw [hCast] at hId ⊢
      rw [hW, hId]
      have hRawEq : R.rawNextStates i (R.reachableStates ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) =
          R.reachableStates i.succ := rfl
      rw [hRawEq]
      have hNotLt : ¬ W < (R.reachableStates i.succ).card := not_lt.mpr (hWide i hlt)
      dsimp only [widthMergedNodes, widthMergedTargets, id]
      rw [dite_eq_right hNotLt, dite_eq_right hNotLt]
    rw [← R.solutionSet_toExactBDD]
    ext y
    constructor <;> intro hy
    · obtain ⟨b, rfl⟩ := exists_bitsToRealVec_of_isBinaryVec
        (DecisionDiagram.isBinaryVec_of_mem_solutionSet hy)
      exact (hBits b).mp hy
    · obtain ⟨b, rfl⟩ := exists_bitsToRealVec_of_isBinaryVec
        (DecisionDiagram.isBinaryVec_of_mem_solutionSet hy)
      exact (hBits b).mpr hy

/-- Whenever `W` is at least the exact diagram width `R.toExactBDD.width`, `compileWidthMerged`
never triggers width-merging on any reachable layer and produces an exact decision diagram for
`R.solutionSet`. -/
theorem isExactFor_compileWidthMerged_of_width_le (R : RecursiveFormulation n σ) {W : ℕ}
    (selectExcess :
      ∀ S : Finset σ, W < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - W + 1})
    (merge : Finset σ → σ) (hW : R.toExactBDD.width ≤ W) :
    (R.compileWidthMerged W selectExcess merge).IsExactFor R.solutionSet :=
  R.isExactFor_compileWidthMerged_of_card_le W selectExcess merge fun _ hlt ↦
    (R.card_reachableStates_le_width_toExactBDD hlt).trans hW

/-- Explicit depth-`2`, width-`1` characterization of `compileWidthMerged` when the layer-`1`
raw reachable set `S₁ = R.rawNextStates 0 {R.initState}` has `1 < S₁.card` and the selector picks
the full set `S₁`: `bitsToRealVec b` is encoded iff `b 0 ∈ R.feasibleActions 0 R.initState` and
`b 1 ∈ R.feasibleActions 1 (merge S₁)`. -/
theorem bitsToRealVec_mem_solutionSet_compileWidthMerged_one_two_iff
    (R : RecursiveFormulation 2 σ)
    (selectAll : ∀ S : Finset σ, 1 < S.card → {M : Finset σ // M ⊆ S ∧ M.card = S.card - 1 + 1})
    (hSelectAll : ∀ (S : Finset σ) (hS : 1 < S.card), (selectAll S hS).1 = S)
    (merge : Finset σ → σ)
    (hCard : 1 < (R.rawNextStates 0 {R.initState}).card) (b : Fin 2 → Bool) :
    bitsToRealVec b ∈ (R.compileWidthMerged 1 selectAll merge).solutionSet ↔
      b 0 ∈ R.feasibleActions 0 R.initState ∧
        b 1 ∈ R.feasibleActions 1 (merge (R.rawNextStates 0 {R.initState})) := by
  dsimp only [compileWidthMerged]
  rw [bitsToRealVec_mem_solutionSet_compileWithLayerMap_iff R _ _ Nat.zero_lt_two b]
  have h0Eq : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := rfl
  constructor
  · rintro ⟨st, hst0, hAct, hStep⟩
    rw [h0Eq] at hst0
    have hStep0 := (hStep 0 Nat.one_lt_two).2
    have hIdx1 : (⟨(0 : Fin 2).1 + 1, Nat.one_lt_two⟩ : Fin 2) = 1 := rfl
    have hCast0 : (0 : Fin 2).castSucc = 0 := rfl
    rw [hIdx1, hCast0, compiledStates_zero] at hStep0
    have hTransMem : R.transition 0 (st 0) (b 0) ∈ R.rawNextStates 0 {R.initState} :=
      mem_rawNextStates_iff.mpr ⟨st 0, hst0 ▸ Finset.mem_singleton_self _, b 0, hAct 0, rfl⟩
    dsimp [widthMergedTargets] at hStep0
    rw [dite_eq_left hCard, hSelectAll _ hCard, ite_eq_left hTransMem,
      Finset.mem_singleton] at hStep0
    exact ⟨hst0 ▸ hAct 0, hStep0 ▸ hAct 1⟩
  · rintro ⟨hb0, hb1⟩
    let mState := merge (R.rawNextStates 0 {R.initState})
    refine ⟨fun i ↦ if (i : ℕ) = 0 then R.initState else mState, rfl, fun i ↦ ?_, fun i hlt ↦ ?_⟩
    · fin_cases i
      · exact hb0
      · exact hb1
    · have hi0 : i = 0 := by fin_cases i <;> [rfl; contradiction]
      subst hi0
      have hIdx1 : (⟨(0 : Fin 2).1 + 1, hlt⟩ : Fin 2) = 1 := rfl
      have hCast0 : (0 : Fin 2).castSucc = 0 := rfl
      rw [hIdx1, hCast0, compiledStates_zero]
      have hTransMem : R.transition 0 R.initState (b 0) ∈ R.rawNextStates 0 {R.initState} :=
        mem_rawNextStates_iff.mpr ⟨R.initState, Finset.mem_singleton_self _, b 0, hb0, rfl⟩
      dsimp [widthMergedNodes, widthMergedTargets]
      rw [dite_eq_left hCard, dite_eq_left hCard, hSelectAll _ hCard, ite_eq_left hTransMem]
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩

/-! #### Width-bounded discarding compilation -/

private def widthDiscardedNodes (W : ℕ)
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W})
    (S : Finset σ) : Finset σ :=
  if h : W < S.card then (retain S h).1 else S

/-- Width-bounded discarding compilation: whenever an intermediate raw reachable state set `S`
exceeds width `W`, retains the selected subset `K = (retain S h).1` of size `W` and deletes the
remaining `|S| - W` states together with their incoming arcs. -/
noncomputable def compileWidthDiscarded (R : RecursiveFormulation n σ) (W : ℕ)
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W}) :
    DecisionDiagram.{u} n :=
  R.compileWithLayerMap (widthDiscardedNodes W retain)
    (fun S t ↦ if t ∈ widthDiscardedNodes W retain S then {t} else ∅)

/-- Whenever `1 ≤ W`, `R.compileWidthDiscarded W retain` has diagram width at most `W`. -/
theorem width_compileWidthDiscarded_le (R : RecursiveFormulation n σ) {W : ℕ}
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W}) (hW : 1 ≤ W) :
    (R.compileWidthDiscarded W retain).width ≤ W := by
  refine R.width_compileWithLayerMap_le _ _ hW fun S ↦ ?_
  dsimp [widthDiscardedNodes]
  split_ifs with h
  · exact (retain S h).2.2.le
  · omega

/-- Bottom-up reduction of `compileWidthDiscarded` also has diagram width at most `W` when
`1 ≤ W`. -/
theorem width_reduce_compileWidthDiscarded_le (R : RecursiveFormulation n σ) {W : ℕ}
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W}) (hW : 1 ≤ W) :
    (R.compileWidthDiscarded W retain).reduce.width ≤ W :=
  (R.compileWidthDiscarded W retain).width_reduce_le.trans
    (R.width_compileWidthDiscarded_le retain hW)

/-- Width-bounded discarding compilation unconditionally produces a restricted decision diagram
for `R.solutionSet`. -/
theorem isRestrictedFor_compileWidthDiscarded (R : RecursiveFormulation n σ) (W : ℕ)
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W}) :
    (R.compileWidthDiscarded W retain).IsRestrictedFor R.solutionSet := by
  refine R.isRestrictedFor_compileWithLayerMap _ _ fun _ T t _ w hw _ hSuf ↦ ?_
  split_ifs at hw with hKeep
  · rw [Finset.mem_singleton] at hw
    rwa [← hw]
  · simp only [Finset.notMem_empty] at hw

/-- Bottom-up reduction of `compileWidthDiscarded` remains restricted for `R.solutionSet`. -/
theorem isRestrictedFor_reduce_compileWidthDiscarded (R : RecursiveFormulation n σ) (W : ℕ)
    (retain : ∀ S : Finset σ, W < S.card → {K : Finset σ // K ⊆ S ∧ K.card = W}) :
    (R.compileWidthDiscarded W retain).reduce.IsRestrictedFor R.solutionSet :=
  (R.compileWidthDiscarded W retain).isRestrictedFor_reduce_iff.mpr
    (R.isRestrictedFor_compileWidthDiscarded W retain)

/-! #### Distance-partition merged compilation -/

/-- Distance-partition merged compilation: partitions each intermediate raw reachable state set `S`
into nonempty cells `C ∈ partFn S`, replaces each cell by its merged representative `merge C`, and
redirects each incoming transition into `t` to `merge C` for cells `C ∈ partFn S` containing `t`. -/
noncomputable def compileDistanceMerged (R : RecursiveFormulation n σ)
    (partFn : Finset σ → Finset (Finset σ)) (merge : Finset σ → σ) : DecisionDiagram.{u} n :=
  R.compileWithLayerMap
    (fun S ↦ ((partFn S).filter Finset.Nonempty).image merge)
    (fun S t ↦ ((partFn S).filter (fun C ↦ t ∈ C)).image merge)

/-- Whenever `partFn S` covers `S` for every `S` (`S ⊆ (partFn S).biUnion id`) and `merge` is
completion-relaxing for `R`, `compileDistanceMerged` is relaxed for `R.solutionSet`. -/
theorem isRelaxedFor_compileDistanceMerged (R : RecursiveFormulation n σ)
    {partFn : Finset σ → Finset (Finset σ)} (hCover : ∀ S : Finset σ, S ⊆ (partFn S).biUnion id)
    {merge : Finset σ → σ} (hRelax : IsCompletionRelaxingMerge R merge) :
    (R.compileDistanceMerged partFn merge).IsRelaxedFor R.solutionSet := by
  refine R.isRelaxedFor_compileWithLayerMap _ _ fun k T t ht ↦ ?_
  rcases Finset.mem_biUnion.mp (hCover T ht) with ⟨C, hCPart, htC⟩
  exact ⟨merge C, Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCPart, ⟨t, htC⟩⟩, rfl⟩,
    Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hCPart, htC⟩, rfl⟩,
    fun b hSuf ↦ hRelax k C ⟨t, htC⟩ t htC b hSuf⟩

/-- Bottom-up reduction of `compileDistanceMerged` remains relaxed for `R.solutionSet` under a
covering cell operator `partFn` and a completion-relaxing merge. -/
theorem isRelaxedFor_reduce_compileDistanceMerged (R : RecursiveFormulation n σ)
    {partFn : Finset σ → Finset (Finset σ)} (hCover : ∀ S : Finset σ, S ⊆ (partFn S).biUnion id)
    {merge : Finset σ → σ} (hRelax : IsCompletionRelaxingMerge R merge) :
    (R.compileDistanceMerged partFn merge).reduce.IsRelaxedFor R.solutionSet :=
  (R.compileDistanceMerged partFn merge).isRelaxedFor_reduce_iff.mpr
    (R.isRelaxedFor_compileDistanceMerged hCover hRelax)

/-- Whenever `partFn S` forms a maximal `Q`-bounded partition of `S` for every `S` and `merge` is
completion-relaxing for `R`, `compileDistanceMerged` is relaxed for `R.solutionSet`. -/
theorem isRelaxedFor_compileDistanceMerged_of_isMaximalBoundedPartition
    (R : RecursiveFormulation n σ) {distFn : σ → σ → ℝ} {Q : ℝ}
    {partFn : Finset σ → Finset (Finset σ)}
    (hPart : ∀ S : Finset σ, IsMaximalBoundedPartition distFn Q S (partFn S))
    {merge : Finset σ → σ} (hRelax : IsCompletionRelaxingMerge R merge) :
    (R.compileDistanceMerged partFn merge).IsRelaxedFor R.solutionSet :=
  R.isRelaxedFor_compileDistanceMerged (fun S ↦ (hPart S).biUnion_eq.symm.subset) hRelax

/-- Under a completion-restricting merge operator, `compileDistanceMerged` produces a restricted
decision diagram for `R.solutionSet`. -/
theorem isRestrictedFor_compileDistanceMerged (R : RecursiveFormulation n σ)
    (partFn : Finset σ → Finset (Finset σ))
    {merge : Finset σ → σ} (hRestr : IsCompletionRestrictingMerge R merge) :
    (R.compileDistanceMerged partFn merge).IsRestrictedFor R.solutionSet := by
  refine R.isRestrictedFor_compileWithLayerMap _ _ fun k T t _ w hw b hSuf ↦ ?_
  rcases Finset.mem_image.mp hw with ⟨C, hCFilt, rfl⟩
  exact hRestr k C ⟨t, (Finset.mem_filter.mp hCFilt).2⟩ b hSuf t (Finset.mem_filter.mp hCFilt).2

/-- Bottom-up reduction of `compileDistanceMerged` remains restricted for `R.solutionSet` under a
completion-restricting merge operator. -/
theorem isRestrictedFor_reduce_compileDistanceMerged (R : RecursiveFormulation n σ)
    (partFn : Finset σ → Finset (Finset σ))
    {merge : Finset σ → σ} (hRestr : IsCompletionRestrictingMerge R merge) :
    (R.compileDistanceMerged partFn merge).reduce.IsRestrictedFor R.solutionSet :=
  (R.compileDistanceMerged partFn merge).isRestrictedFor_reduce_iff.mpr
    (R.isRestrictedFor_compileDistanceMerged partFn hRestr)

end TopDownCompilation
end RecursiveFormulation

end Optimization
