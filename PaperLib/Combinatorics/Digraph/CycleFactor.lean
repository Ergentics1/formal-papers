module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import PaperLib.Probability.Combinatorics.RandomPermutation.Cycles
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

import TauCeti.GroupTheory.Perm.SigmaCongr
import TauCeti.GroupTheory.Perm.SumCongr
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Cycle-Factors, Double-Cover Matchings, Random Cycle Expectations, and Extremal Conjectures

This module develops the combinatorics and discrete probability of cycle-factors (directed
1-factors) in finite directed graphs (`Digraph V`, permitting self-loops and bidirectional
2-cycles), connecting permutation orbit counts to bipartite perfect matchings, matrix permanents,
harmonic expectations, disjoint-union product splitting, and extremal cycle-factor conjectures:

1. **Permutation orbit counts and the fixed-point bound**: identification of
   `Equiv.Perm.totalCycleCount` and `Digraph.permCycleCount` with `TauCeti.orbitCount`, agreement
   of `Nat.card (Function.fixedPoints σ)` with `Equiv.Perm.fixedPointCount`, and the sharp
   pointwise inequality `2 * TauCeti.orbitCount σ ≤ Fintype.card V + Nat.card (Function.fixedPoints
   σ)` with equality if and only if `σ ^ 2 = 1`.
2. **Disjoint unions, complete looped clique unions, and loop counts**: regularity preservation for
   binary sums `Digraph.sum`, indexed dependent disjoint unions `Digraph.sigma`, the extremal model
   `Digraph.disjointCompleteDigraph` (`k K_d^\circ`) with binary splitting isomorphism
   `Digraph.disjointCompleteDigraphAddIso`, and the self-loop count `Digraph.loopCount` with
   reflexivity characterization and additivity across disjoint unions.
3. **Directed bipartite double-cover, cycle-factors, permanent, and Hall nonemptiness**:
   `Digraph.bipartiteDoubleCover` on `V ⊕ V`, `Digraph.cycleFactors`, the bijection
   `Digraph.cycleFactorsEquivPerfectMatchings` onto perfect matchings of `D.bipartiteDoubleCover`,
   the permanent identity `Digraph.permanent_adjMatrix_eq_card_cycleFactors`, and Hall's theorem
   `Digraph.IsRegularOfDegree.cycleFactors_nonempty` for `d`-regular digraphs with `1 ≤ d`.
4. **Uniform cycle-factor measure, expectations, splitting, and extremal conjectures**:
   `Digraph.cycleFactorMeasure`, `Digraph.expectedCycleCount`, `Digraph.expectedFixedPointCount`,
   Bochner integral identities, harmonic evaluation `(⊤ : Digraph V).expectedCycleCount =
   harmonic (Fintype.card V)`, additivity of `expectedCycleCount` across `Digraph.sum` and
   `Digraph.sigma`, `Digraph.regularDigraphs`, `Digraph.maxExpectedCycleCount`, the
   Christoph–Draganić–Girão–Hurley–Michel–Müyesser extremal predicate `Digraph.CDGHMMConjectureAt`
   with unconditional proofs for `n = 0`, `n = d`, and `d = 1`, Gajjala's asymptotic conjecture
   `Digraph.AsymptoticCliqueCycleFactorConjecture`, and concrete `Fin 3` witnesses.

## Main declarations

- `Equiv.Perm.totalCycleCount_eq_orbitCount`, `Digraph.permCycleCount_eq_orbitCount`,
  `Equiv.Perm.natCard_fixedPoints_eq_fixedPointCount`,
  `Equiv.Perm.two_mul_orbitCount_le_card_add_fixedPoints`,
  `Equiv.Perm.orbitCount_real_le_card_add_fixedPoints_div_two`,
  `Equiv.Perm.two_mul_orbitCount_eq_card_add_fixedPoints_iff`
- `Digraph.isRegularOfDegree_sum_iff`, `Digraph.sigma`, `Digraph.disjointCompleteDigraph`,
  `Digraph.card_disjointCompleteDigraph`, `Digraph.isRegularOfDegree_disjointCompleteDigraph`,
  `Digraph.disjointCompleteDigraphAddIso`, `Digraph.loopCount`, `Digraph.loopCount_le_card`,
  `Digraph.loopCount_eq_card_iff`, `Digraph.loopCount_sum`, `Digraph.loopCount_sigma`
- `Digraph.bipartiteDoubleCover`, `Digraph.isBipartiteWith_bipartiteDoubleCover`,
  `Digraph.isRegularOfDegree_bipartiteDoubleCover_iff`, `Digraph.cycleFactors`,
  `Digraph.Iso.cycleFactorsEquiv`, `Digraph.cycleFactorsEquivPerfectMatchings`,
  `Digraph.card_cycleFactors_eq_perfectMatchingCount`,
  `Digraph.permanent_adjMatrix_eq_card_cycleFactors`,
  `Digraph.IsRegularOfDegree.cycleFactors_nonempty`
- `Digraph.cycleFactorMeasure`, `Digraph.isProbabilityMeasure_cycleFactorMeasure`,
  `Digraph.expectedCycleCount`, `Digraph.expectedFixedPointCount`,
  `Digraph.integral_orbitCount_cycleFactorMeasure`, `Digraph.expectedCycleCount_top`,
  `Digraph.cycleFactorsEquivSum`, `Digraph.expectedCycleCount_sum`,
  `Digraph.cycleFactorsEquivSigma`, `Digraph.expectedCycleCount_sigma`,
  `Digraph.expectedCycleCount_disjointCompleteDigraph`
- `Digraph.regularDigraphs`, `Digraph.regularDigraphs_nonempty_of_le`,
  `Digraph.maxExpectedCycleCount`, `Digraph.le_maxExpectedCycleCount`,
  `Digraph.exists_isRegularOfDegree_expectedCycleCount_eq_maxExpectedCycleCount`,
  `Digraph.CDGHMMConjectureAt`, `Digraph.cdghmmConjectureAt_iff_forall_fintype`,
  `Digraph.cdghmmConjectureAt_zero_right`, `Digraph.cdghmmConjectureAt_self`,
  `Digraph.cdghmmConjectureAt_one`, `Digraph.AsymptoticCliqueCycleFactorConjecture`
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

/-! ### Section 1: Orbit Counts and the Fixed-Point Bound -/

namespace Equiv.Perm

section OrbitAndFixedBounds
variable {V : Type*} [Fintype V]

/-- `Equiv.Perm.totalCycleCount` agrees with `TauCeti.orbitCount` on any finite decidable type. -/
theorem totalCycleCount_eq_orbitCount [DecidableEq V] (σ : Equiv.Perm V) :
    σ.totalCycleCount = TauCeti.orbitCount σ :=
  σ.natCard_quotient_sameCycle.symm.trans (TauCeti.orbitCount_def σ).symm

/-- `Nat.card (Function.fixedPoints σ)` agrees with `σ.fixedPointCount` on any finite decidable
type. -/
theorem natCard_fixedPoints_eq_fixedPointCount [DecidableEq V] (σ : Equiv.Perm V) :
    Nat.card (Function.fixedPoints σ) = σ.fixedPointCount := by
  rw [← σ.coe_fixedPointFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, σ.fixedPointCount_def]

private lemma two_mul_card_le_sum_of_two_le {M : Multiset ℕ} (hM : ∀ k ∈ M, 2 ≤ k) :
    2 * M.card ≤ M.sum := by simpa [mul_comm] using Multiset.card_nsmul_le_sum hM

private lemma two_mul_card_eq_sum_iff_forall_eq_two {M : Multiset ℕ} (hM : ∀ k ∈ M, 2 ≤ k) :
    2 * M.card = M.sum ↔ ∀ k ∈ M, k = 2 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 2 ≤ a := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ k ∈ s, 2 ≤ k := fun k hk ↦ hM k (Multiset.mem_cons_of_mem hk)
    have hle : 2 * s.card ≤ s.sum := two_mul_card_le_sum_of_two_le hs
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.mem_cons, forall_eq_or_imp]
    refine ⟨fun heq ↦ ⟨by omega, (ih hs).mp (by omega)⟩, fun ⟨ha2, hall⟩ ↦ ?_⟩
    have hseq := (ih hs).mpr hall; omega

/-- For any permutation `σ` of a finite type `V`, twice the number of cycle orbits is at most
`Fintype.card V + Nat.card (Function.fixedPoints σ)`. -/
theorem two_mul_orbitCount_le_card_add_fixedPoints (σ : Equiv.Perm V) :
    2 * TauCeti.orbitCount σ ≤ Fintype.card V + Nat.card (Function.fixedPoints σ) := by
  classical
  rw [σ.orbitCount_eq_card_parts_partition, σ.card_parts_partition,
    σ.natCard_fixedPoints_eq_fixedPointCount, σ.fixedPointCount_eq_card_sub_card_support]
  have hsupp : σ.support.card ≤ Fintype.card V := σ.support.card_le_univ
  have hcyc : 2 * σ.cycleType.card ≤ σ.support.card := by
    rw [← σ.sum_cycleType]
    exact two_mul_card_le_sum_of_two_le fun _ hk ↦ σ.two_le_of_mem_cycleType hk
  omega

/-- Real-valued orbit-count bound `orbitCount σ ≤ (|V| + fix(σ)) / 2` for a permutation of a
finite type `V`. -/
theorem orbitCount_real_le_card_add_fixedPoints_div_two (σ : Equiv.Perm V) :
    (TauCeti.orbitCount σ : ℝ) ≤
      ((Fintype.card V : ℝ) + (Nat.card (Function.fixedPoints σ) : ℝ)) / 2 := by
  have h : (2 : ℝ) * (TauCeti.orbitCount σ : ℝ) ≤
      (Fintype.card V : ℝ) + (Nat.card (Function.fixedPoints σ) : ℝ) := by
    exact_mod_cast σ.two_mul_orbitCount_le_card_add_fixedPoints
  linarith

/-- Equality `2 * orbitCount σ = |V| + fix(σ)` holds if and only if `σ` is an involution
(`σ ^ 2 = 1`). -/
theorem two_mul_orbitCount_eq_card_add_fixedPoints_iff (σ : Equiv.Perm V) :
    2 * TauCeti.orbitCount σ = Fintype.card V + Nat.card (Function.fixedPoints σ) ↔
      σ ^ 2 = 1 := by
  classical
  rw [σ.orbitCount_eq_card_parts_partition, σ.card_parts_partition,
    σ.natCard_fixedPoints_eq_fixedPointCount, σ.fixedPointCount_eq_card_sub_card_support]
  have hsupp : σ.support.card ≤ Fintype.card V := σ.support.card_le_univ
  have hiff_sum :
      2 * (σ.cycleType.card + (Fintype.card V - σ.support.card)) =
        Fintype.card V + (Fintype.card V - σ.support.card) ↔
        2 * σ.cycleType.card = σ.cycleType.sum := by rw [σ.sum_cycleType]; omega
  rw [hiff_sum, two_mul_card_eq_sum_iff_forall_eq_two fun _ hk ↦ σ.two_le_of_mem_cycleType hk]
  refine ⟨fun hall ↦ ?_, fun hsq k hk ↦ ?_⟩
  · rw [← orderOf_dvd_iff_pow_eq_one, ← σ.lcm_cycleType]
    exact Multiset.lcm_dvd.mpr fun k hk ↦ by rw [hall k hk]
  · have hdvd : k ∣ 2 :=
      (Multiset.dvd_lcm hk).trans (σ.lcm_cycleType.symm ▸ orderOf_dvd_iff_pow_eq_one.mpr hsq)
    have h2 : 2 ≤ k := σ.two_le_of_mem_cycleType hk
    have hle : k ≤ 2 := Nat.le_of_dvd (by omega) hdvd; omega

end OrbitAndFixedBounds
end Equiv.Perm

namespace Digraph

/-- `Digraph.permCycleCount` agrees with `TauCeti.orbitCount` on any finite type `V`. -/
theorem permCycleCount_eq_orbitCount {V : Type*} [Fintype V] (σ : Equiv.Perm V) :
    permCycleCount σ = TauCeti.orbitCount σ := by
  classical
  rw [permCycleCount_eq_card_image, ← σ.totalCycleCount_eq_orbitCount, σ.totalCycleCount_def]
  have horb : (fun v : V ↦ (permCycleList σ v).toFinset) = σ.cycleOrbit := by
    funext v; ext w; simp [mem_permCycleList_iff_sameCycle]
  rw [horb]

/-! ### Section 2: Disjoint Unions, Looped Clique Unions, and Loop Counts -/

section DisjointUnionsAndLoops
variable {V W : Type*}

@[grind =] theorem sum_adj_inl (D₁ : Digraph V) (D₂ : Digraph W) (u₁ u₂ : V) :
    (D₁.sum D₂).Adj (.inl u₁) (.inl u₂) ↔ D₁.Adj u₁ u₂ := sum_adj_inl_inl D₁ D₂ u₁ u₂

@[grind =] theorem sum_adj_inr (D₁ : Digraph V) (D₂ : Digraph W) (w₁ w₂ : W) :
    (D₁.sum D₂).Adj (.inr w₁) (.inr w₂) ↔ D₂.Adj w₁ w₂ := sum_adj_inr_inr D₁ D₂ w₁ w₂

/-- Absence of left-to-right arcs in `D₁.sum D₂`. -/
theorem not_sum_adj_inl_inr (D₁ : Digraph V) (D₂ : Digraph W) (u : V) (w : W) :
    ¬ (D₁.sum D₂).Adj (.inl u) (.inr w) := sum_adj_inl_inr D₁ D₂ u w

/-- Absence of right-to-left arcs in `D₁.sum D₂`. -/
theorem not_sum_adj_inr_inl (D₁ : Digraph V) (D₂ : Digraph W) (w : W) (u : V) :
    ¬ (D₁.sum D₂).Adj (.inr w) (.inl u) := sum_adj_inr_inl D₁ D₂ w u

/-- A binary disjoint union `D₁.sum D₂` is `d`-regular if and only if both `D₁` and `D₂` are
`d`-regular. -/
@[simp, grind =] theorem isRegularOfDegree_sum_iff [Fintype V] [Fintype W] {D₁ : Digraph V}
    {D₂ : Digraph W} {d : ℕ} :
    (D₁.sum D₂).IsRegularOfDegree d ↔ D₁.IsRegularOfDegree d ∧ D₂.IsRegularOfDegree d := by
  simp only [isRegularOfDegree_iff, Sum.forall, outDegree_sum_inl, inDegree_sum_inl,
    outDegree_sum_inr, inDegree_sum_inr]

/-- The indexed disjoint union of a family of digraphs `D : ∀ i, Digraph (β i)` on the dependent
sum `Σ i, β i`, with directed arcs occurring only within individual fibers. -/
def sigma {ι : Type*} {β : ι → Type*} (D : ∀ i, Digraph (β i)) : Digraph (Σ i, β i) where
  Adj x y := ∃ h : x.1 = y.1, (D y.1).Adj (h ▸ x.2) y.2

/-- Definitional unfolding of `Digraph.sigma`. -/
lemma sigma_def {ι : Type*} {β : ι → Type*} (D : ∀ i, Digraph (β i)) :
    Digraph.sigma D = ⟨fun x y ↦ ∃ h : x.1 = y.1, (D y.1).Adj (h ▸ x.2) y.2⟩ := rfl

@[simp, grind =] theorem sigma_adj_mk_mk {ι : Type*} {β : ι → Type*} (D : ∀ i, Digraph (β i))
    (i : ι) (u v : β i) : (Digraph.sigma D).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (D i).Adj u v :=
  ⟨fun ⟨heq, h⟩ ↦ by rw [Subsingleton.elim heq rfl] at h; exact h, fun h ↦ ⟨rfl, h⟩⟩

@[simp] theorem not_sigma_adj_of_ne {ι : Type*} {β : ι → Type*} (D : ∀ i, Digraph (β i))
    {i j : ι} (h : i ≠ j) (u : β i) (v : β j) : ¬ (Digraph.sigma D).Adj ⟨i, u⟩ ⟨j, v⟩ :=
  fun ⟨hij, _⟩ ↦ h hij

@[simp, grind =] theorem outDegree_sigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (D : ∀ i, Digraph (β i)) (i : ι) (v : β i) :
    (Digraph.sigma D).outDegree ⟨i, v⟩ = (D i).outDegree v := by
  rw [outDegree_def, outDegree_def,
    ← Set.ncard_image_of_injective ((D i).outNeighborSet v) sigma_mk_injective]
  apply congrArg Set.ncard; ext ⟨j, w⟩
  simp only [Set.mem_image, mem_outNeighborSet_iff]
  refine ⟨fun ⟨hij, hw⟩ ↦ ?_, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · dsimp only at hij hw; subst hij; exact ⟨w, hw, rfl⟩
  · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hwx⟩; cases hwx; exact ⟨rfl, hx⟩

@[simp, grind =] theorem inDegree_sigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (D : ∀ i, Digraph (β i)) (i : ι) (v : β i) :
    (Digraph.sigma D).inDegree ⟨i, v⟩ = (D i).inDegree v := by
  rw [inDegree_def, inDegree_def,
    ← Set.ncard_image_of_injective ((D i).inNeighborSet v) sigma_mk_injective]
  apply congrArg Set.ncard; ext ⟨j, w⟩
  simp only [Set.mem_image, mem_inNeighborSet_iff]
  refine ⟨fun ⟨hij, hw⟩ ↦ ?_, fun ⟨x, hx, heq⟩ ↦ ?_⟩
  · dsimp only at hij hw; subst hij; exact ⟨w, hw, rfl⟩
  · rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hwx⟩; cases hwx; exact ⟨rfl, hx⟩

/-- If every fiber digraph `D i` is `d`-regular, then `Digraph.sigma D` is `d`-regular. -/
theorem isRegularOfDegree_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    {D : ∀ i, Digraph (β i)} {d : ℕ} (h : ∀ i, (D i).IsRegularOfDegree d) :
    (Digraph.sigma D).IsRegularOfDegree d := by
  rintro ⟨i, v⟩; rw [outDegree_sigma, inDegree_sigma]; exact h i v

@[simp, grind =] theorem isRegularOfDegree_sigma_iff {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] {D : ∀ i, Digraph (β i)} {d : ℕ} :
    (Digraph.sigma D).IsRegularOfDegree d ↔ ∀ i, (D i).IsRegularOfDegree d :=
  ⟨fun h i v ↦ by simpa using h ⟨i, v⟩, isRegularOfDegree_sigma⟩

/-- The disjoint union `k K_d^\circ` of `k` copies of the complete looped digraph on `Fin d`. -/
def disjointCompleteDigraph (k d : ℕ) : Digraph (Σ _ : Fin k, Fin d) :=
  Digraph.sigma fun _ : Fin k ↦ (⊤ : Digraph (Fin d))

/-- Definitional unfolding of `Digraph.disjointCompleteDigraph`. -/
lemma disjointCompleteDigraph_def (k d : ℕ) :
    disjointCompleteDigraph k d = Digraph.sigma fun _ : Fin k ↦ (⊤ : Digraph (Fin d)) := rfl

@[simp, grind =] theorem disjointCompleteDigraph_adj_iff (k d : ℕ) (x y : Σ _ : Fin k, Fin d) :
    (disjointCompleteDigraph k d).Adj x y ↔ x.1 = y.1 :=
  ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, trivial⟩⟩

/-- The vertex set of `disjointCompleteDigraph k d` has cardinality `k * d`. -/
theorem card_disjointCompleteDigraph (k d : ℕ) : Fintype.card (Σ _ : Fin k, Fin d) = k * d := by
  simp

/-- `disjointCompleteDigraph k d` (`k K_d^\circ`) is `d`-regular. -/
theorem isRegularOfDegree_disjointCompleteDigraph (k d : ℕ) :
    (disjointCompleteDigraph k d).IsRegularOfDegree d :=
  isRegularOfDegree_sigma fun _ ↦ by simpa using isRegularOfDegree_top (V := Fin d)

/-- Canonical binary splitting isomorphism `(k₁ + k₂) K_d^\circ ≅ k₁ K_d^\circ ⊔ k₂ K_d^\circ`. -/
def disjointCompleteDigraphAddIso (k₁ k₂ d : ℕ) :
    (disjointCompleteDigraph (k₁ + k₂) d).Iso
      ((disjointCompleteDigraph k₁ d).sum (disjointCompleteDigraph k₂ d)) where
  toFun x := match finSumFinEquiv.symm x.1 with
    | .inl i => .inl ⟨i, x.2⟩ | .inr j => .inr ⟨j, x.2⟩
  invFun | .inl ⟨i, v⟩ => ⟨Fin.castAdd k₂ i, v⟩ | .inr ⟨j, v⟩ => ⟨Fin.natAdd k₁ j, v⟩
  left_inv := by rintro ⟨m, v⟩; induction m using Fin.addCases <;> simp
  right_inv := by rintro (⟨i, v⟩ | ⟨j, v⟩) <;> simp
  map_rel_iff' := by
    rintro ⟨m₁, v₁⟩ ⟨m₂, v₂⟩
    induction m₁ using Fin.addCases <;> induction m₂ using Fin.addCases
    · simp [(Fin.castAdd_injective k₁ k₂).eq_iff]
    · change ((disjointCompleteDigraph k₁ d).sum (disjointCompleteDigraph k₂ d)).Adj
          (match finSumFinEquiv.symm (Fin.castAdd k₂ _) with
           | .inl i => .inl ⟨i, v₁⟩ | .inr j => .inr ⟨j, v₁⟩)
          (match finSumFinEquiv.symm (Fin.natAdd k₁ _) with
           | .inl i => .inl ⟨i, v₂⟩ | .inr j => .inr ⟨j, v₂⟩) ↔ _
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      simp only [sum_adj_inl_inr, disjointCompleteDigraph_adj_iff, false_iff]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · change ((disjointCompleteDigraph k₁ d).sum (disjointCompleteDigraph k₂ d)).Adj
          (match finSumFinEquiv.symm (Fin.natAdd k₁ _) with
           | .inl i => .inl ⟨i, v₁⟩ | .inr j => .inr ⟨j, v₁⟩)
          (match finSumFinEquiv.symm (Fin.castAdd k₂ _) with
           | .inl i => .inl ⟨i, v₂⟩ | .inr j => .inr ⟨j, v₂⟩) ↔ _
      rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      simp only [sum_adj_inr_inl, disjointCompleteDigraph_adj_iff, false_iff]
      intro h; have := congrArg Fin.val h; simp at this; omega
    · simp [(Fin.natAdd_injective k₂ k₁).eq_iff]

/-- The number `λ(D)` of self-loops `{v : V | D.Adj v v}` in a digraph `D` (`0` if infinite). -/
noncomputable def loopCount (D : Digraph V) : ℕ := {v : V | D.Adj v v}.ncard

/-- Definitional unfolding of `Digraph.loopCount`. -/
lemma loopCount_def (D : Digraph V) : D.loopCount = {v : V | D.Adj v v}.ncard := rfl

/-- Filter cardinality formula for `Digraph.loopCount` under `[DecidableRel D.Adj]`. -/
theorem loopCount_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    D.loopCount = #(Finset.univ.filter fun v : V ↦ D.Adj v v) := by
  rw [loopCount_def, ← Set.ncard_coe_finset]; apply congrArg Set.ncard; ext v; simp

/-- Every finite digraph on `V` has at most `Fintype.card V` self-loops. -/
theorem loopCount_le_card [Fintype V] (D : Digraph V) : D.loopCount ≤ Fintype.card V := by
  classical rw [D.loopCount_eq_card_filter]; exact Finset.card_le_univ _

/-- A finite digraph on `V` has `Fintype.card V` self-loops if and only if every vertex has a
self-loop. -/
theorem loopCount_eq_card_iff [Fintype V] {D : Digraph V} :
    D.loopCount = Fintype.card V ↔ ∀ v : V, D.Adj v v := by
  classical rw [D.loopCount_eq_card_filter, Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
  simp

/-- Digraph isomorphisms preserve `Digraph.loopCount`. -/
theorem Iso.loopCount_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.loopCount = E.loopCount := by
  rw [loopCount_def, loopCount_def, ← Set.ncard_image_of_injective _ φ.injective]
  apply congrArg Set.ncard; ext w
  refine ⟨by rintro ⟨v, hv, rfl⟩; exact φ.map_rel_iff.mpr hv, fun hw ↦ ?_⟩
  obtain ⟨v, rfl⟩ := φ.surjective w; exact ⟨v, φ.map_rel_iff.mp hw, rfl⟩

@[simp] theorem loopCount_top [Fintype V] : (⊤ : Digraph V).loopCount = Fintype.card V :=
  loopCount_eq_card_iff.mpr fun _ ↦ trivial

@[simp] theorem loopCount_bot : (⊥ : Digraph V).loopCount = 0 := by
  simp [loopCount_def]

@[simp] theorem loopCount_sum [Finite V] [Finite W] (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.sum D₂).loopCount = D₁.loopCount + D₂.loopCount := by
  cases nonempty_fintype V; cases nonempty_fintype W; classical
  simp_rw [loopCount_eq_card_filter]; rw [← Finset.card_disjSum]
  refine Finset.card_bij (fun x _ ↦ x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, ?_, rfl⟩)
  · rcases x with u | w <;> simpa using hx
  · rcases x with u | w <;> simpa using hx

@[simp] theorem loopCount_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Finite (β i)]
    (D : ∀ i, Digraph (β i)) : (Digraph.sigma D).loopCount = ∑ i, (D i).loopCount := by
  classical
  let _ (i : ι) : Fintype (β i) := Fintype.ofFinite (β i)
  simp_rw [loopCount_eq_card_filter, ← Finset.card_sigma]
  refine Finset.card_bij (fun x _ ↦ x) (fun ⟨i, v⟩ hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ h) (fun ⟨i, v⟩ hx ↦ ⟨⟨i, v⟩, by simpa using hx, rfl⟩)

end DisjointUnionsAndLoops

/-! ### Section 3: Bipartite Double-Cover, Cycle-Factors, Permanents, and Hall Nonemptiness -/

section BipartiteDoubleCoverAndCycleFactors
variable {V W : Type*}

/-- The directed bipartite double-cover `B_D` of a digraph `D` on `V`: an undirected simple graph
on `V ⊕ V` in which `Sum.inl u` and `Sum.inr v` are adjacent if and only if `D.Adj u v`. -/
def bipartiteDoubleCover (D : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v | _, _ => False
  symm := ⟨by rintro (u | u) (v | v) h <;> exact h⟩
  loopless := ⟨by rintro (u | u) h <;> exact h⟩

/-- Definitional characterization of adjacency in `D.bipartiteDoubleCover`. -/
lemma bipartiteDoubleCover_def (D : Digraph V) (x y : V ⊕ V) :
    D.bipartiteDoubleCover.Adj x y ↔
      match x, y with
      | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v | _, _ => False := .rfl

/-- Decidable adjacency instance on `D.bipartiteDoubleCover` induced by `[DecidableRel D.Adj]`. -/
instance instDecidableRelBipartiteDoubleCoverAdj (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel D.bipartiteDoubleCover.Adj
  | .inl u, .inr v => inferInstanceAs (Decidable (D.Adj u v))
  | .inr v, .inl u => inferInstanceAs (Decidable (D.Adj u v))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

@[simp, grind =] theorem bipartiteDoubleCover_adj_inl_inr (D : Digraph V) (u v : V) :
    D.bipartiteDoubleCover.Adj (.inl u) (.inr v) ↔ D.Adj u v := .rfl

@[simp, grind =] theorem bipartiteDoubleCover_adj_inr_inl (D : Digraph V) (v u : V) :
    D.bipartiteDoubleCover.Adj (.inr v) (.inl u) ↔ D.Adj u v := .rfl

@[simp] theorem not_bipartiteDoubleCover_adj_inl_inl (D : Digraph V) (u v : V) :
    ¬ D.bipartiteDoubleCover.Adj (.inl u) (.inl v) := id

@[simp] theorem not_bipartiteDoubleCover_adj_inr_inr (D : Digraph V) (u v : V) :
    ¬ D.bipartiteDoubleCover.Adj (.inr u) (.inr v) := id

/-- `D.bipartiteDoubleCover` is bipartite with parts `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_bipartiteDoubleCover (D : Digraph V) :
    D.bipartiteDoubleCover.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  ⟨by rw [Set.disjoint_iff_inter_eq_empty]; ext x; cases x <;> simp,
   by rintro (u | u) (v | v) h
      exacts [h.elim, .inl ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, .inr ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, h.elim]⟩

@[simp] theorem degree_bipartiteDoubleCover_inl [Fintype V] (D : Digraph V)
    [DecidableRel D.bipartiteDoubleCover.Adj] (u : V) :
    D.bipartiteDoubleCover.degree (.inl u) = D.outDegree u := by
  rw [← D.bipartiteDoubleCover.ncard_neighborSet, outDegree_def,
    ← Set.ncard_image_of_injective (D.outNeighborSet u) (Sum.inr_injective (α := V))]
  apply congrArg Set.ncard; ext x; cases x <;> simp

@[simp] theorem degree_bipartiteDoubleCover_inr [Fintype V] (D : Digraph V)
    [DecidableRel D.bipartiteDoubleCover.Adj] (v : V) :
    D.bipartiteDoubleCover.degree (.inr v) = D.inDegree v := by
  rw [← D.bipartiteDoubleCover.ncard_neighborSet, inDegree_def,
    ← Set.ncard_image_of_injective (D.inNeighborSet v) (Sum.inl_injective (β := V))]
  apply congrArg Set.ncard; ext x; cases x <;> simp

/-- `D.bipartiteDoubleCover` is `d`-regular as an undirected simple graph if and only if `D` is
`d`-regular as a digraph. -/
@[simp] theorem isRegularOfDegree_bipartiteDoubleCover_iff [Fintype V] (D : Digraph V)
    [DecidableRel D.bipartiteDoubleCover.Adj] {d : ℕ} :
    D.bipartiteDoubleCover.IsRegularOfDegree d ↔ D.IsRegularOfDegree d := by
  simp only [SimpleGraph.IsRegularOfDegree, isRegularOfDegree_iff, Sum.forall,
    degree_bipartiteDoubleCover_inl, degree_bipartiteDoubleCover_inr]
  exact ⟨fun ⟨h₁, h₂⟩ v ↦ ⟨h₁ v, h₂ v⟩, fun h ↦ ⟨fun v ↦ (h v).1, fun v ↦ (h v).2⟩⟩

/-- The `Finset` of all cycle-factors (`Digraph.IsOneFactor`) of a finite digraph `D`. -/
noncomputable def cycleFactors [Fintype V] (D : Digraph V) : Finset (Equiv.Perm V) := by
  classical exact Finset.univ.filter D.IsOneFactor

/-- Definitional characterization of `Digraph.cycleFactors` under decidability. -/
lemma cycleFactors_def [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidablePred D.IsOneFactor] : D.cycleFactors = Finset.univ.filter D.IsOneFactor := by
  ext σ; simp [cycleFactors]

@[simp, grind =] theorem mem_cycleFactors_iff [Fintype V] {D : Digraph V} {σ : Equiv.Perm V} :
    σ ∈ D.cycleFactors ↔ D.IsOneFactor σ := by classical simp [cycleFactors]

@[simp] theorem cycleFactors_top [Fintype V] [DecidableEq V] :
    (⊤ : Digraph V).cycleFactors = Finset.univ := by ext σ; simp [isOneFactor_iff]

@[simp] theorem coe_cycleFactors [Fintype V] (D : Digraph V) :
    (D.cycleFactors : Set (Equiv.Perm V)) = {σ : Equiv.Perm V | D.IsOneFactor σ} := by ext σ; simp

/-- A digraph isomorphism `φ : D.Iso E` transports `D.cycleFactors` bijectively onto
`E.cycleFactors` via `φ.toEquiv.permCongr`. -/
noncomputable def Iso.cycleFactorsEquiv [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.cycleFactors ≃ E.cycleFactors where
  toFun σ := ⟨φ.toEquiv.permCongr σ.1, mem_cycleFactors_iff.mpr fun w ↦ by
    have hadj := φ.map_rel_iff.mpr ((mem_cycleFactors_iff.mp σ.2) (φ.toEquiv.symm w))
    change E.Adj (φ.toEquiv (φ.toEquiv.symm w)) (φ.toEquiv (σ.1 (φ.toEquiv.symm w))) at hadj
    rwa [φ.toEquiv.apply_symm_apply] at hadj⟩
  invFun τ := ⟨φ.toEquiv.symm.permCongr τ.1, mem_cycleFactors_iff.mpr fun v ↦ by
    have hadj := φ.symm.map_rel_iff.mpr ((mem_cycleFactors_iff.mp τ.2) (φ.toEquiv v))
    change D.Adj (φ.toEquiv.symm (φ.toEquiv v)) (φ.toEquiv.symm (τ.1 (φ.toEquiv v))) at hadj
    rwa [φ.toEquiv.symm_apply_apply] at hadj⟩
  left_inv σ := Subtype.ext (Equiv.ext fun v ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, φ.toEquiv.symm_apply_apply])
  right_inv τ := Subtype.ext (Equiv.ext fun w ↦ by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, φ.toEquiv.apply_symm_apply])

@[simp] theorem Iso.coe_cycleFactorsEquiv_apply [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (σ : D.cycleFactors) :
    (φ.cycleFactorsEquiv σ : Equiv.Perm W) = φ.toEquiv.permCongr σ.1 := rfl

@[simp] theorem Iso.coe_cycleFactorsEquiv_symm_apply [Fintype V] [Fintype W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (τ : E.cycleFactors) :
    (φ.cycleFactorsEquiv.symm τ : Equiv.Perm V) = φ.toEquiv.symm.permCongr τ.1 := rfl

/-- Digraph isomorphisms preserve the number of cycle-factors. -/
theorem Iso.card_cycleFactors_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : #D.cycleFactors = #E.cycleFactors := by
  simpa only [Fintype.card_coe] using Fintype.card_congr φ.cycleFactorsEquiv

/-- Canonical bijection between cycle-factors of `D` and `(Fintype.card V)`-edge matchings (perfect
matchings) of `D.bipartiteDoubleCover`. -/
noncomputable def cycleFactorsEquivPerfectMatchings [Fintype V] [DecidableEq V] (D : Digraph V) :
    {σ : Equiv.Perm V // D.IsOneFactor σ} ≃
      D.bipartiteDoubleCover.edgeMatchings (Fintype.card V) := by
  let X : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inl
  let Y : Finset (V ⊕ V) := Finset.univ.map Function.Embedding.inr
  have hXcard : #X = Fintype.card V := by simp [X]
  have hbip : D.bipartiteDoubleCover.IsBipartiteWith (X : Set (V ⊕ V)) (Y : Set (V ⊕ V)) := by
    rw [show (X : Set (V ⊕ V)) = Set.range Sum.inl by ext; simp [X],
      show (Y : Set (V ⊕ V)) = Set.range Sum.inr by ext; simp [Y]]
    exact D.isBipartiteWith_bipartiteDoubleCover
  let eX : V ≃ X :=
    { toFun := fun u ↦ ⟨.inl u, Finset.mem_map_of_mem _ (Finset.mem_univ u)⟩
      invFun := fun x ↦ (Finset.mem_map.mp x.2).choose
      left_inv := fun u ↦ Sum.inl.inj (Finset.mem_map.mp
        (Finset.mem_map_of_mem Function.Embedding.inl (Finset.mem_univ u))).choose_spec.2
      right_inv := fun x ↦ Subtype.ext (Finset.mem_map.mp x.2).choose_spec.2 }
  let eY : V ≃ Y :=
    { toFun := fun v ↦ ⟨.inr v, Finset.mem_map_of_mem _ (Finset.mem_univ v)⟩
      invFun := fun y ↦ (Finset.mem_map.mp y.2).choose
      left_inv := fun v ↦ Sum.inr.inj (Finset.mem_map.mp
        (Finset.mem_map_of_mem Function.Embedding.inr (Finset.mem_univ v))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2 }
  have heX : ∀ u : V, (eX u).1 = .inl u := fun _ ↦ rfl
  have heY : ∀ v : V, (eY v).1 = .inr v := fun _ ↦ rfl
  let ePermInj : {σ : Equiv.Perm V // D.IsOneFactor σ} ≃
      {f : X → Y // Function.Injective f ∧ ∀ x : X, D.bipartiteDoubleCover.Adj x.1 (f x).1} :=
    { toFun := fun σ ↦
        ⟨fun x ↦ eY (σ.1 (eX.symm x)), eY.injective.comp (σ.1.injective.comp eX.symm.injective),
         fun x ↦ by obtain ⟨u, rfl⟩ := eX.surjective x; simpa [heX, heY] using σ.2 u⟩
      invFun := fun f ↦
        let g : V → V := fun u ↦ eY.symm (f.1 (eX u))
        have hg := Finite.injective_iff_bijective.mp
          (eY.symm.injective.comp (f.2.1.comp eX.injective))
        ⟨Equiv.ofBijective g hg, fun u ↦ by
          have hadj := f.2.2 (eX u)
          have hfy : (f.1 (eX u)).1 = .inr (g u) :=
            congrArg Subtype.val (eY.apply_symm_apply (f.1 (eX u))).symm
          rw [heX, hfy, bipartiteDoubleCover_adj_inl_inr] at hadj; simpa [g] using hadj⟩
      left_inv := fun σ ↦ Subtype.ext (Equiv.ext fun u ↦ by simp)
      right_inv := fun f ↦ Subtype.ext (funext fun x ↦ by simp) }
  let eCard : D.bipartiteDoubleCover.edgeMatchings #X ≃
      D.bipartiteDoubleCover.edgeMatchings (Fintype.card V) :=
    ⟨fun M ↦ ⟨M.1, hXcard ▸ M.2⟩, fun M ↦ ⟨M.1, hXcard.symm ▸ M.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ePermInj.trans (hbip.edgeMatchingsEquivInjections.symm.trans eCard)

/-- The number of cycle-factors of `D` equals the perfect matching count of
`D.bipartiteDoubleCover`. -/
theorem card_cycleFactors_eq_perfectMatchingCount [Fintype V] (D : Digraph V) :
    #D.cycleFactors = D.bipartiteDoubleCover.perfectMatchingCount := by
  classical
  have heven : Even (Fintype.card (V ⊕ V)) := ⟨Fintype.card V, by simp [Fintype.card_sum]⟩
  have hdiv : Fintype.card (V ⊕ V) / 2 = Fintype.card V := by simp only [Fintype.card_sum]; omega
  rw [D.bipartiteDoubleCover.perfectMatchingCount_of_even heven, hdiv,
    D.bipartiteDoubleCover.edgeMatchingCount_eq_card_edgeMatchings,
    ← Fintype.card_coe D.cycleFactors, ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ mem_cycleFactors_iff).trans
    D.cycleFactorsEquivPerfectMatchings)

/-- The permanent of the `(0, 1)`-adjacency matrix `D.adjMatrix ℕ` equals `#D.cycleFactors`. -/
theorem permanent_adjMatrix_eq_card_cycleFactors [Fintype V] [DecidableEq V] (D : Digraph V) :
    (adjMatrix D ℕ).permanent = #D.cycleFactors := by
  classical
  rw [← Matrix.permanent_transpose, Matrix.permanent, D.cycleFactors_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : D.IsOneFactor σ
  · rw [ite_eq_left hσ]
    exact Finset.prod_eq_one fun v _ ↦ by rw [Matrix.transpose_apply, adjMatrix_apply_of_adj (hσ v)]
  · rw [ite_eq_right hσ]; rw [isOneFactor_iff] at hσ; push Not at hσ; obtain ⟨v, hv⟩ := hσ
    exact Finset.prod_eq_zero (Finset.mem_univ v)
      (by rw [Matrix.transpose_apply, adjMatrix_apply_of_not_adj hv])

/-- **Hall nonemptiness for regular digraphs**: every finite `d`-regular digraph `D` with `1 ≤ d`
admits at least one cycle-factor. -/
theorem IsRegularOfDegree.cycleFactors_nonempty [Fintype V] {D : Digraph V} {d : ℕ}
    (hreg : D.IsRegularOfDegree d) (hd : 1 ≤ d) : D.cycleFactors.Nonempty := by
  classical
  suffices ∃ σ : Equiv.Perm V, D.IsOneFactor σ by
    obtain ⟨σ, hσ⟩ := this; exact ⟨σ, mem_cycleFactors_iff.mpr hσ⟩
  rw [exists_isOneFactor_iff_hall]; intro S
  set T : Finset V := (Set.toFinite {w : V | ∃ v ∈ S, D.Adj v w}).toFinset
  have hmemT : ∀ {u w : V}, u ∈ S → D.Adj u w → w ∈ T := fun hu hadj ↦ by
    simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨_, hu, hadj⟩
  have hrow_all : ∀ u : V, ∑ w : V, adjMatrix D ℕ u w = d := fun u ↦ by
    simpa using hreg.sum_adjMatrix_row ℕ u
  have hcol_all : ∀ w : V, ∑ u : V, adjMatrix D ℕ u w = d := fun w ↦ by
    simpa using hreg.sum_adjMatrix_col ℕ w
  have hout : #(D.interedges S T) = #S * d := by
    rw [D.card_interedges_eq_sum]
    have hrow : ∀ u ∈ S, ∑ w ∈ T, adjMatrix D ℕ u w = d := fun u hu ↦ by
      rw [← hrow_all u]; refine Finset.sum_subset (Finset.subset_univ T) fun w _ hwT ↦ ?_
      exact adjMatrix_apply_of_not_adj fun hadj ↦ hwT (hmemT hu hadj)
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
  have hin : #(D.interedges S T) ≤ #T * d :=
    calc #(D.interedges S T) ≤ #(D.interedges Finset.univ T) :=
          Finset.card_le_card (D.interedges_mono le_rfl (Finset.subset_univ S) Subset.rfl)
      _ = ∑ u : V, ∑ w ∈ T, adjMatrix D ℕ u w := D.card_interedges_eq_sum Finset.univ T
      _ = ∑ w ∈ T, ∑ u : V, adjMatrix D ℕ u w := Finset.sum_comm
      _ = ∑ _w ∈ T, d := Finset.sum_congr rfl fun w _ ↦ hcol_all w
      _ = #T * d := by rw [Finset.sum_const, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right (hout ▸ hin) (by omega)

end BipartiteDoubleCoverAndCycleFactors

/-! ### Section 4: Uniform Cycle-Factor Measure, Expectations, and Product Splitting -/

section MeasureAndExpectations
variable {V W : Type*}

/-- The uniform probability measure on the set of cycle-factors `{σ : Perm V | D.IsOneFactor σ}`
of a digraph `D`. -/
noncomputable def cycleFactorMeasure (D : Digraph V) [MeasurableSpace (Equiv.Perm V)] :
    Measure (Equiv.Perm V) :=
  ProbabilityTheory.uniformOn {σ : Equiv.Perm V | D.IsOneFactor σ}

/-- Definitional unfolding of `Digraph.cycleFactorMeasure`. -/
lemma cycleFactorMeasure_def (D : Digraph V) [MeasurableSpace (Equiv.Perm V)] :
    D.cycleFactorMeasure = ProbabilityTheory.uniformOn {σ : Equiv.Perm V | D.IsOneFactor σ} := rfl

/-- When `D.cycleFactors` is nonempty and singletons in `Perm V` are measurable,
`D.cycleFactorMeasure` is a probability measure. -/
theorem isProbabilityMeasure_cycleFactorMeasure [Fintype V] {D : Digraph V}
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (hne : D.cycleFactors.Nonempty) : IsProbabilityMeasure D.cycleFactorMeasure := by
  obtain ⟨σ, hσ⟩ := hne
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _)
    ⟨σ, mem_cycleFactors_iff.mp hσ⟩

/-- For any finite `d`-regular digraph `D` with `1 ≤ d`, `D.cycleFactorMeasure` is a probability
measure under discrete measurability on `Perm V`. -/
theorem IsRegularOfDegree.isProbabilityMeasure_cycleFactorMeasure [Fintype V] {D : Digraph V}
    {d : ℕ} (hreg : D.IsRegularOfDegree d) (hd : 1 ≤ d)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    IsProbabilityMeasure D.cycleFactorMeasure :=
  Digraph.isProbabilityMeasure_cycleFactorMeasure (hreg.cycleFactors_nonempty hd)

/-- Under `D.cycleFactorMeasure`, the real probability of `{σ | P σ}` equals the proportion of
cycle-factors satisfying `P`. -/
theorem cycleFactorMeasure_real_setOf [Fintype V] (D : Digraph V)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)]
    (P : Equiv.Perm V → Prop) [DecidablePred P] :
    D.cycleFactorMeasure.real {σ : Equiv.Perm V | P σ} =
      (#(D.cycleFactors.filter P) : ℝ) / (#D.cycleFactors : ℝ) := by
  classical
  have hset : {σ : Equiv.Perm V | P σ} =
      ((Finset.univ.filter P : Finset (Equiv.Perm V)) : Set (Equiv.Perm V)) := by ext σ; simp
  have hinter : D.cycleFactors ∩ Finset.univ.filter P = D.cycleFactors.filter P := by ext σ; simp
  rw [cycleFactorMeasure_def, ← D.coe_cycleFactors, hset, measureReal_def,
    ProbabilityTheory.uniformOn_apply_finset, hinter, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- The expected number of cycles `𝔼_{σ ∈ C(D)}[c(σ)]` in a uniformly random cycle-factor of a
finite digraph `D` (evaluating to `0` if `D.cycleFactors` is empty). -/
noncomputable def expectedCycleCount [Fintype V] (D : Digraph V) : ℝ :=
  (∑ σ ∈ D.cycleFactors, (TauCeti.orbitCount σ : ℝ)) / (#D.cycleFactors : ℝ)

/-- Definitional unfolding of `Digraph.expectedCycleCount`. -/
lemma expectedCycleCount_def [Fintype V] (D : Digraph V) :
    D.expectedCycleCount =
      (∑ σ ∈ D.cycleFactors, (TauCeti.orbitCount σ : ℝ)) / (#D.cycleFactors : ℝ) := rfl

/-- The expected number of fixed points `𝔼_{σ ∈ C(D)}[fix(σ)]` in a uniformly random cycle-factor
of a finite digraph `D` (evaluating to `0` if `D.cycleFactors` is empty). -/
noncomputable def expectedFixedPointCount [Fintype V] (D : Digraph V) : ℝ :=
  (∑ σ ∈ D.cycleFactors, (Nat.card (Function.fixedPoints σ) : ℝ)) / (#D.cycleFactors : ℝ)

/-- Definitional unfolding of `Digraph.expectedFixedPointCount`. -/
lemma expectedFixedPointCount_def [Fintype V] (D : Digraph V) :
    D.expectedFixedPointCount =
      (∑ σ ∈ D.cycleFactors, (Nat.card (Function.fixedPoints σ) : ℝ)) / (#D.cycleFactors : ℝ) :=
  rfl

/-- Bochner integral of `TauCeti.orbitCount` against `D.cycleFactorMeasure` equals
`D.expectedCycleCount`. -/
theorem integral_orbitCount_cycleFactorMeasure [Fintype V] (D : Digraph V)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    ∫ σ, (TauCeti.orbitCount σ : ℝ) ∂D.cycleFactorMeasure = D.expectedCycleCount := by
  rw [cycleFactorMeasure_def, ← D.coe_cycleFactors, Finset.integral_uniformOn_finset,
    expectedCycleCount_def, smul_eq_mul, inv_mul_eq_div]

/-- Bochner integral of `Equiv.Perm.totalCycleCount` against `D.cycleFactorMeasure` equals
`D.expectedCycleCount`. -/
theorem integral_totalCycleCount_cycleFactorMeasure [Fintype V] [DecidableEq V] (D : Digraph V)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    ∫ σ, (σ.totalCycleCount : ℝ) ∂D.cycleFactorMeasure = D.expectedCycleCount := by
  simp_rw [Equiv.Perm.totalCycleCount_eq_orbitCount]; exact D.integral_orbitCount_cycleFactorMeasure

/-- Bochner integral of `Equiv.Perm.fixedPointCount` against `D.cycleFactorMeasure` equals
`D.expectedFixedPointCount`. -/
theorem integral_fixedPointCount_cycleFactorMeasure [Fintype V] [DecidableEq V] (D : Digraph V)
    [MeasurableSpace (Equiv.Perm V)] [MeasurableSingletonClass (Equiv.Perm V)] :
    ∫ σ, (σ.fixedPointCount : ℝ) ∂D.cycleFactorMeasure = D.expectedFixedPointCount := by
  simp_rw [← Equiv.Perm.natCard_fixedPoints_eq_fixedPointCount]
  rw [cycleFactorMeasure_def, ← D.coe_cycleFactors, Finset.integral_uniformOn_finset,
    expectedFixedPointCount_def, smul_eq_mul, inv_mul_eq_div]

/-- Digraph isomorphisms preserve `Digraph.expectedCycleCount`. -/
theorem Iso.expectedCycleCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.expectedCycleCount = E.expectedCycleCount := by
  rw [expectedCycleCount_def, expectedCycleCount_def, φ.card_cycleFactors_eq]; congr 1
  rw [← Finset.sum_coe_sort D.cycleFactors, ← Finset.sum_coe_sort E.cycleFactors]
  exact Fintype.sum_equiv φ.cycleFactorsEquiv _ _ fun σ ↦ by simp

/-- Digraph isomorphisms preserve `Digraph.expectedFixedPointCount`. -/
theorem Iso.expectedFixedPointCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.expectedFixedPointCount = E.expectedFixedPointCount := by
  classical
  rw [expectedFixedPointCount_def, expectedFixedPointCount_def, φ.card_cycleFactors_eq]; congr 1
  rw [← Finset.sum_coe_sort D.cycleFactors, ← Finset.sum_coe_sort E.cycleFactors]
  refine Fintype.sum_equiv φ.cycleFactorsEquiv _ _ fun σ ↦ ?_
  have hfix : Nat.card (Function.fixedPoints (φ.toEquiv.permCongr σ.1)) =
      Nat.card (Function.fixedPoints σ.1) :=
    Nat.card_congr
      { toFun := fun w ↦ ⟨φ.toEquiv.symm w.1, φ.toEquiv.injective (by
          have hw : (φ.toEquiv.permCongr σ.1) w.1 = w.1 := w.2
          simpa [Equiv.permCongr_apply] using hw)⟩
        invFun := fun v ↦ ⟨φ.toEquiv v.1, by
          change (φ.toEquiv.permCongr σ.1) (φ.toEquiv v.1) = φ.toEquiv v.1
          rw [Equiv.permCongr_apply, φ.toEquiv.symm_apply_apply, v.2]⟩
        left_inv := fun w ↦ Subtype.ext (φ.toEquiv.apply_symm_apply w.1)
        right_inv := fun v ↦ Subtype.ext (φ.toEquiv.symm_apply_apply v.1) }
  rw [Iso.coe_cycleFactorsEquiv_apply, hfix]

/-- On the complete looped digraph `⊤`, the expected cycle count equals `harmonic (Fintype.card V)`.
-/
@[simp] theorem expectedCycleCount_top [Fintype V] :
    (⊤ : Digraph V).expectedCycleCount = (harmonic (Fintype.card V) : ℝ) := by
  classical
  let _ : MeasurableSpace (Equiv.Perm V) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm V) := ⟨fun _ ↦ trivial⟩
  have hmeas : (⊤ : Digraph V).cycleFactorMeasure = Equiv.Perm.uniformMeasure V := by
    rw [cycleFactorMeasure_def, Equiv.Perm.uniformMeasure_def]; congr 1; ext σ
    simp [isOneFactor_iff]
  rw [← (⊤ : Digraph V).integral_totalCycleCount_cycleFactorMeasure, hmeas,
    Equiv.Perm.integral_totalCycleCount_uniformMeasure]

/-- Canonical bijection between pairs of cycle-factors of `D₁` and `D₂` and cycle-factors of the
binary disjoint union `D₁.sum D₂`, acting via `Equiv.Perm.sumCongr`. -/
noncomputable def cycleFactorsEquivSum [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W) :
    D₁.cycleFactors × D₂.cycleFactors ≃ (D₁.sum D₂).cycleFactors where
  toFun p := ⟨Equiv.Perm.sumCongr p.1.1 p.2.1, mem_cycleFactors_iff.mpr (by
    rintro (u | w); exacts [mem_cycleFactors_iff.mp p.1.2 u, mem_cycleFactors_iff.mp p.2.2 w])⟩
  invFun σ := by
    have hσ := mem_cycleFactors_iff.mp σ.2
    have hL : ∀ u : V, ∃ u', σ.1 (.inl u) = .inl u' := fun u ↦ by
      rcases h : σ.1 (.inl u) with u' | w'
      exacts [⟨u', rfl⟩, (not_sum_adj_inl_inr D₁ D₂ u w' (h ▸ hσ (.inl u))).elim]
    have hR : ∀ w : W, ∃ w', σ.1 (.inr w) = .inr w' := fun w ↦ by
      rcases h : σ.1 (.inr w) with u' | w'
      exacts [(not_sum_adj_inr_inl D₁ D₂ w u' (h ▸ hσ (.inr w))).elim, ⟨w', rfl⟩]
    have hinl : ∀ x : V ⊕ W, (σ.1 x).isLeft = true ↔ x.isLeft = true := by
      rintro (u | w); · obtain ⟨u', h⟩ := hL u; simp [h]
      · obtain ⟨w', h⟩ := hR w; simp [h]
    have hinr : ∀ x : V ⊕ W, (σ.1 x).isRight = true ↔ x.isRight = true := by
      rintro (u | w); · obtain ⟨u', h⟩ := hL u; simp [h]
      · obtain ⟨w', h⟩ := hR w; simp [h]
    let σ₁ : Equiv.Perm V := Equiv.sumIsLeft.permCongr (σ.1.subtypePerm hinl)
    let σ₂ : Equiv.Perm W := Equiv.sumIsRight.permCongr (σ.1.subtypePerm hinr)
    refine (⟨σ₁, mem_cycleFactors_iff.mpr fun u ↦ ?_⟩, ⟨σ₂, mem_cycleFactors_iff.mpr fun w ↦ ?_⟩)
    · obtain ⟨u', h⟩ := hL u
      have happ : σ₁ u = u' := by simp [σ₁, Equiv.permCongr_apply, Equiv.sumIsLeft, h]
      rw [happ]; exact (sum_adj_inl D₁ D₂ u u').mp (h ▸ hσ (.inl u))
    · obtain ⟨w', h⟩ := hR w
      have happ : σ₂ w = w' := by simp [σ₂, Equiv.permCongr_apply, Equiv.sumIsRight, h]
      rw [happ]; exact (sum_adj_inr D₁ D₂ w w').mp (h ▸ hσ (.inr w))
  left_inv p := by ext x <;> simp [Equiv.permCongr_apply, Equiv.sumIsLeft, Equiv.sumIsRight]
  right_inv σ := by
    apply Subtype.ext; ext x; have hσ := mem_cycleFactors_iff.mp σ.2
    rcases x with u | w
    · rcases h : σ.1 (.inl u) with u' | w'
      exacts [by simp [Equiv.permCongr_apply, Equiv.sumIsLeft, h],
        (not_sum_adj_inl_inr D₁ D₂ u w' (h ▸ hσ (.inl u))).elim]
    · rcases h : σ.1 (.inr w) with u' | w'
      exacts [(not_sum_adj_inr_inl D₁ D₂ w u' (h ▸ hσ (.inr w))).elim,
        by simp [Equiv.permCongr_apply, Equiv.sumIsRight, h]]

@[simp] theorem coe_cycleFactorsEquivSum_apply [Fintype V] [Fintype W] (D₁ : Digraph V)
    (D₂ : Digraph W) (p : D₁.cycleFactors × D₂.cycleFactors) :
    (cycleFactorsEquivSum D₁ D₂ p : Equiv.Perm (V ⊕ W)) = Equiv.Perm.sumCongr p.1.1 p.2.1 := rfl

/-- The number of cycle-factors of `D₁.sum D₂` is `#D₁.cycleFactors * #D₂.cycleFactors`. -/
@[simp] theorem card_cycleFactors_sum [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W) :
    #(D₁.sum D₂).cycleFactors = #D₁.cycleFactors * #D₂.cycleFactors := by
  simpa only [Fintype.card_coe, Fintype.card_prod] using
    (Fintype.card_congr (cycleFactorsEquivSum D₁ D₂)).symm

/-- When both `D₁.cycleFactors` and `D₂.cycleFactors` are nonempty, expected cycle counts add across
binary disjoint unions: `(D₁.sum D₂).expectedCycleCount = D₁.expectedCycleCount +
D₂.expectedCycleCount`. -/
theorem expectedCycleCount_sum [Fintype V] [Fintype W] {D₁ : Digraph V} {D₂ : Digraph W}
    (h₁ : D₁.cycleFactors.Nonempty) (h₂ : D₂.cycleFactors.Nonempty) :
    (D₁.sum D₂).expectedCycleCount = D₁.expectedCycleCount + D₂.expectedCycleCount := by
  have hc₁ : (#D₁.cycleFactors : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₁.card_pos.ne'
  have hc₂ : (#D₂.cycleFactors : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h₂.card_pos.ne'
  rw [expectedCycleCount_def, expectedCycleCount_def, expectedCycleCount_def,
    card_cycleFactors_sum, Nat.cast_mul]
  have hsum : ∑ σ ∈ (D₁.sum D₂).cycleFactors, (TauCeti.orbitCount σ : ℝ) =
      (#D₂.cycleFactors : ℝ) * (∑ σ₁ ∈ D₁.cycleFactors, (TauCeti.orbitCount σ₁ : ℝ)) +
        (#D₁.cycleFactors : ℝ) * (∑ σ₂ ∈ D₂.cycleFactors, (TauCeti.orbitCount σ₂ : ℝ)) := by
    rw [← Finset.sum_coe_sort (D₁.sum D₂).cycleFactors,
      ← Fintype.sum_equiv (cycleFactorsEquivSum D₁ D₂) _
        (fun σ ↦ (TauCeti.orbitCount σ.1 : ℝ)) (fun _ ↦ rfl)]
    simp only [coe_cycleFactorsEquivSum_apply, Equiv.Perm.orbitCount_sumCongr, Nat.cast_add,
      Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    rw [← Finset.mul_sum,
      Finset.sum_coe_sort D₁.cycleFactors (fun σ ↦ (TauCeti.orbitCount σ : ℝ)),
      Finset.sum_coe_sort D₂.cycleFactors (fun σ ↦ (TauCeti.orbitCount σ : ℝ))]
  rw [hsum]; field_simp

/-- Canonical bijection between fiberwise cycle-factor families and cycle-factors of the indexed
disjoint union `Digraph.sigma D`, acting via `Equiv.Perm.sigmaCongrRight`. -/
noncomputable def cycleFactorsEquivSigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (D : ∀ i, Digraph (β i)) :
    (∀ i, (D i).cycleFactors) ≃ (Digraph.sigma D).cycleFactors where
  toFun f := ⟨Equiv.Perm.sigmaCongrRight (fun i ↦ (f i).1), mem_cycleFactors_iff.mpr (by
    rintro ⟨i, u⟩
    exact (sigma_adj_mk_mk D i u ((f i).1 u)).mpr (mem_cycleFactors_iff.mp (f i).2 u))⟩
  invFun σ := fun i ↦ by
    have hσ := mem_cycleFactors_iff.mp σ.2
    have hfst : ∀ x : Σ j, β j, (σ.1 x).1 = x.1 := fun x ↦ (hσ x).1.symm
    let τ : Equiv.Perm (β i) :=
      (Equiv.sigmaSubtype i).permCongr
        (σ.1.subtypePerm (p := fun x ↦ x.1 = i) fun x ↦ by rw [hfst])
    refine ⟨τ, mem_cycleFactors_iff.mpr fun u ↦ ?_⟩
    have haux : ∀ (y : Σ j, β j) (hy : y.1 = i),
        (⟨i, Equiv.sigmaSubtype i ⟨y, hy⟩⟩ : Σ j, β j) = y := by
      rintro ⟨j, v⟩ hy; dsimp only at hy; subst hy; rfl
    exact (sigma_adj_mk_mk D i u (τ u)).mp ((haux (σ.1 ⟨i, u⟩) (hfst ⟨i, u⟩)).symm ▸ hσ ⟨i, u⟩)
  left_inv f := by funext i; apply Subtype.ext; ext u; rfl
  right_inv σ := by
    apply Subtype.ext; apply Equiv.ext; rintro ⟨i, u⟩
    have hσ := mem_cycleFactors_iff.mp σ.2
    have haux : ∀ (y : Σ j, β j) (hy : y.1 = i),
        (⟨i, Equiv.sigmaSubtype i ⟨y, hy⟩⟩ : Σ j, β j) = y := by
      rintro ⟨j, v⟩ hy; dsimp only at hy; subst hy; rfl
    exact haux (σ.1 ⟨i, u⟩) (hσ ⟨i, u⟩).1.symm

@[simp] theorem coe_cycleFactorsEquivSigma_apply {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (D : ∀ i, Digraph (β i)) (f : ∀ i, (D i).cycleFactors) :
    (cycleFactorsEquivSigma D f : Equiv.Perm (Σ i, β i)) =
      Equiv.Perm.sigmaCongrRight (fun i ↦ (f i).1) := rfl

/-- The number of cycle-factors of `Digraph.sigma D` equals `∏ i, #(D i).cycleFactors`. -/
@[simp] theorem card_cycleFactors_sigma {ι : Type*} [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (D : ∀ i, Digraph (β i)) :
    #(Digraph.sigma D).cycleFactors = ∏ i, #(D i).cycleFactors := by
  classical
  simpa only [Fintype.card_coe, Fintype.card_pi] using
    (Fintype.card_congr (cycleFactorsEquivSigma D)).symm

/-- When `(D i).cycleFactors` is nonempty for every `i`, expected cycle counts sum across
`Digraph.sigma D`. -/
theorem expectedCycleCount_sigma {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    {D : ∀ i, Digraph (β i)} (hne : ∀ i, (D i).cycleFactors.Nonempty) :
    (Digraph.sigma D).expectedCycleCount = ∑ i, (D i).expectedCycleCount := by
  classical
  have hne_i : ∀ i, (#(D i).cycleFactors : ℝ) ≠ 0 :=
    fun i ↦ Nat.cast_ne_zero.mpr (hne i).card_pos.ne'
  rw [expectedCycleCount_def, card_cycleFactors_sigma, Nat.cast_prod,
    ← Finset.sum_coe_sort (Digraph.sigma D).cycleFactors,
    ← Fintype.sum_equiv (cycleFactorsEquivSigma D) _
      (fun σ ↦ (TauCeti.orbitCount σ.1 : ℝ)) (fun _ ↦ rfl)]
  have horb : ∀ f : ∀ j, (D j).cycleFactors,
      (TauCeti.orbitCount (cycleFactorsEquivSigma D f).1 : ℝ) =
        ∑ i, (TauCeti.orbitCount (f i).1 : ℝ) := fun f ↦ by
    rw [coe_cycleFactorsEquivSigma_apply, Equiv.Perm.orbitCount_sigmaCongrRight, Nat.cast_sum]
  simp_rw [horb]; rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfib : (∑ f : ∀ j, (D j).cycleFactors, (TauCeti.orbitCount (f i).1 : ℝ)) =
      (∏ j ∈ Finset.univ.erase i, (#(D j).cycleFactors : ℝ)) *
        ∑ σ ∈ (D i).cycleFactors, (TauCeti.orbitCount σ : ℝ) := by
    rw [← Fintype.sum_equiv (Equiv.piSplitAt i fun j ↦ (D j).cycleFactors).symm
      (fun p ↦ (TauCeti.orbitCount p.1.1 : ℝ)) (fun f ↦ (TauCeti.orbitCount (f i).1 : ℝ))
      (fun p ↦ by simp), Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_compl : (Fintype.card (∀ j : {j : ι // j ≠ i}, (D j.1).cycleFactors) : ℝ) =
        ∏ j ∈ Finset.univ.erase i, (#(D j).cycleFactors : ℝ) := by
      rw [Fintype.card_pi, Nat.cast_prod]; simp only [Fintype.card_coe]
      exact (Finset.prod_subtype (Finset.univ.erase i) (fun j ↦ by simp)
        (fun j ↦ (#(D j).cycleFactors : ℝ))).symm
    rw [← Finset.mul_sum, hcard_compl,
      Finset.sum_coe_sort (D i).cycleFactors (fun σ ↦ (TauCeti.orbitCount σ : ℝ))]
  have hprod_split : (∏ j : ι, (#(D j).cycleFactors : ℝ)) =
      (#(D i).cycleFactors : ℝ) * ∏ j ∈ Finset.univ.erase i, (#(D j).cycleFactors : ℝ) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (#(D j).cycleFactors : ℝ)) (Finset.mem_univ i)).symm
  have herase_ne : (∏ j ∈ Finset.univ.erase i, (#(D j).cycleFactors : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne_i j
  rw [hfib, hprod_split, expectedCycleCount_def]; field_simp [hne_i i, herase_ne]

/-- The expected cycle count of a uniformly random cycle-factor of `disjointCompleteDigraph k d`
(`k K_d^\circ`) equals `k * harmonic d`. -/
@[simp] theorem expectedCycleCount_disjointCompleteDigraph (k d : ℕ) :
    (disjointCompleteDigraph k d).expectedCycleCount = (k : ℝ) * (harmonic d : ℝ) := by
  rw [disjointCompleteDigraph_def, expectedCycleCount_sigma fun _ ↦ ⟨1, by simp⟩]; simp

end MeasureAndExpectations

/-! ### Section 5: Extremal Expected Cycle Counts and Conjectures -/

section ExtremalConjectures

/-- The finite set of all `d`-regular digraphs on `Fin n`. -/
noncomputable def regularDigraphs (n d : ℕ) : Finset (Digraph (Fin n)) := by
  classical exact Finset.univ.filter fun G : Digraph (Fin n) ↦ G.IsRegularOfDegree d

/-- Definitional characterization of `Digraph.regularDigraphs` under decidability. -/
lemma regularDigraphs_def (n d : ℕ)
    [DecidablePred fun G : Digraph (Fin n) ↦ G.IsRegularOfDegree d] :
    regularDigraphs n d = Finset.univ.filter fun G : Digraph (Fin n) ↦ G.IsRegularOfDegree d := by
  classical ext G; simp [regularDigraphs]

@[simp, grind =] theorem mem_regularDigraphs_iff {n d : ℕ} {G : Digraph (Fin n)} :
    G ∈ regularDigraphs n d ↔ G.IsRegularOfDegree d := by classical simp [regularDigraphs]

/-- Whenever `d ≤ n`, there exists at least one `d`-regular digraph on `Fin n`. -/
theorem regularDigraphs_nonempty_of_le {n d : ℕ} (hd : d ≤ n) :
    (regularDigraphs n d).Nonempty := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : d = 0 := by omega
    exact ⟨⊥, mem_regularDigraphs_iff.mpr isRegularOfDegree_bot_zero⟩
  · have _ : NeZero n := ⟨hn.ne'⟩
    let e : Fin n ≃ ZMod n := (ZMod.finEquiv n).toEquiv
    let s : Fin d → ZMod n := fun i ↦ e (Fin.castLE hd i)
    have hs : Function.Injective s := e.injective.comp (Fin.castLE_injective hd)
    let G : Digraph (Fin n) := ⟨fun u v ↦ ∃ i : Fin d, e v = e u + s i⟩
    refine ⟨G, mem_regularDigraphs_iff.mpr fun v ↦ ⟨?_, ?_⟩⟩
    · rw [outDegree_def]
      let f : Fin d → Fin n := fun i ↦ e.symm (e v + s i)
      have hf : Function.Injective f := fun _ _ h ↦ hs (add_left_cancel (e.symm.injective h))
      have hset : G.outNeighborSet v = Set.range f := by
        ext w; simp only [mem_outNeighborSet_iff, Set.mem_range, G, f]
        exact exists_congr fun i ↦ ⟨fun h ↦ e.symm_apply_eq.mpr h.symm,
          fun h ↦ by rw [← h, e.apply_symm_apply]⟩
      rw [hset, Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_fin]
    · rw [inDegree_def]
      let g : Fin d → Fin n := fun i ↦ e.symm (e v - s i)
      have hg : Function.Injective g := fun _ _ h ↦ hs (sub_right_injective (e.symm.injective h))
      have hset : G.inNeighborSet v = Set.range g := by
        ext u; simp only [mem_inNeighborSet_iff, Set.mem_range, G, g]
        exact exists_congr fun i ↦ ⟨fun h ↦ e.symm_apply_eq.mpr (eq_sub_iff_add_eq.mpr h.symm).symm,
          fun h ↦ eq_add_of_sub_eq (by rw [← e.apply_symm_apply (e v - s i), h])⟩
      rw [hset, Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The maximum expected cycle count `M_d(n)` of a uniformly random cycle-factor over all
`d`-regular digraphs on `n` vertices (evaluating to `0` if `regularDigraphs n d` is empty). -/
noncomputable def maxExpectedCycleCount (d n : ℕ) : ℝ :=
  if h : (regularDigraphs n d).Nonempty then
    ((regularDigraphs n d).image expectedCycleCount).max' (h.image _)
  else 0

/-- Definitional unfolding of `Digraph.maxExpectedCycleCount`. -/
lemma maxExpectedCycleCount_def (d n : ℕ) :
    maxExpectedCycleCount d n =
      if h : (regularDigraphs n d).Nonempty then
        ((regularDigraphs n d).image expectedCycleCount).max' (h.image _)
      else 0 := rfl

/-- Every `d`-regular digraph `G` on any finite vertex type `V` of cardinality `n` satisfies
`G.expectedCycleCount ≤ maxExpectedCycleCount d n`. -/
theorem le_maxExpectedCycleCount {V : Type*} [Fintype V] {G : Digraph V} {d n : ℕ}
    (hcard : Fintype.card V = n) (hreg : G.IsRegularOfDegree d) :
    G.expectedCycleCount ≤ maxExpectedCycleCount d n := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let G' : Digraph (Fin n) := ⟨fun i j ↦ G.Adj (e.symm i) (e.symm j)⟩
  let φ : G.Iso G' := ⟨e, fun {u v} ↦ by simp [G']⟩
  have hmem : G' ∈ regularDigraphs n d :=
    mem_regularDigraphs_iff.mpr (φ.isRegularOfDegree_iff.mp hreg)
  have hne : (regularDigraphs n d).Nonempty := ⟨G', hmem⟩
  rw [φ.expectedCycleCount_eq, maxExpectedCycleCount_def, dite_eq_left hne]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem expectedCycleCount hmem)

/-- Whenever `regularDigraphs n d` is nonempty, some `d`-regular digraph on `Fin n` attains
`maxExpectedCycleCount d n`. -/
theorem exists_isRegularOfDegree_expectedCycleCount_eq_maxExpectedCycleCount {d n : ℕ}
    (hne : (regularDigraphs n d).Nonempty) :
    ∃ G : Digraph (Fin n),
      G.IsRegularOfDegree d ∧ G.expectedCycleCount = maxExpectedCycleCount d n := by
  obtain ⟨G, hG, heq⟩ := Finset.mem_image.mp
    (Finset.max'_mem ((regularDigraphs n d).image expectedCycleCount) (hne.image _))
  exact ⟨G, mem_regularDigraphs_iff.mp hG, by rw [maxExpectedCycleCount_def, dite_eq_left hne, heq]⟩

/-- The **Christoph–Draganić–Girão–Hurley–Michel–Müyesser (CDGHMM) extremal cycle-factor predicate**
at degree `d` and vertex count `n` (Christoph, Draganić, Girão, Hurley, Michel, and Müyesser,
"Cycle-factors of regular graphs via entropy", *Proc. 66th IEEE Symp. Foundations of Computer
Science (FOCS 2025)*, pp. 615–619, extended version `arXiv:2507.19417v2`, Conjecture 4.1): when
`d ∣ n`, every `d`-regular digraph `G` on `Fin n` has expected cycle count at most that of
`disjointCompleteDigraph (n / d) d` (`(n / d) K_d^\circ`), with equality if and only if `G` is
isomorphic to `disjointCompleteDigraph (n / d) d`. -/
def CDGHMMConjectureAt (d n : ℕ) : Prop :=
  d ∣ n → ∀ G : Digraph (Fin n), G.IsRegularOfDegree d →
    G.expectedCycleCount ≤ (disjointCompleteDigraph (n / d) d).expectedCycleCount ∧
      (G.expectedCycleCount = (disjointCompleteDigraph (n / d) d).expectedCycleCount ↔
        Nonempty (G.Iso (disjointCompleteDigraph (n / d) d)))

/-- Definitional unfolding of `Digraph.CDGHMMConjectureAt`. -/
lemma cdghmmConjectureAt_def (d n : ℕ) :
    CDGHMMConjectureAt d n =
      (d ∣ n → ∀ G : Digraph (Fin n), G.IsRegularOfDegree d →
        G.expectedCycleCount ≤ (disjointCompleteDigraph (n / d) d).expectedCycleCount ∧
          (G.expectedCycleCount = (disjointCompleteDigraph (n / d) d).expectedCycleCount ↔
            Nonempty (G.Iso (disjointCompleteDigraph (n / d) d)))) := rfl

@[grind =] theorem cdghmmConjectureAt_iff {d n : ℕ} :
    CDGHMMConjectureAt d n ↔
      (d ∣ n → ∀ G : Digraph (Fin n), G.IsRegularOfDegree d →
        G.expectedCycleCount ≤ (disjointCompleteDigraph (n / d) d).expectedCycleCount ∧
          (G.expectedCycleCount = (disjointCompleteDigraph (n / d) d).expectedCycleCount ↔
            Nonempty (G.Iso (disjointCompleteDigraph (n / d) d)))) := .rfl

/-- `CDGHMMConjectureAt d n` is equivalent to the same extremal statement quantified over all
finite vertex types `V : Type u` of cardinality `n` in any universe `u`. -/
theorem cdghmmConjectureAt_iff_forall_fintype.{u} (d n : ℕ) :
    CDGHMMConjectureAt d n ↔
      (d ∣ n → ∀ (V : Type u) [Fintype V], Fintype.card V = n →
        ∀ G : Digraph V, G.IsRegularOfDegree d →
          G.expectedCycleCount ≤ (disjointCompleteDigraph (n / d) d).expectedCycleCount ∧
            (G.expectedCycleCount = (disjointCompleteDigraph (n / d) d).expectedCycleCount ↔
              Nonempty (G.Iso (disjointCompleteDigraph (n / d) d)))) := by
  constructor
  · intro h hd V _ hcard G hreg
    let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
    let G' : Digraph (Fin n) := ⟨fun i j ↦ G.Adj (e.symm i) (e.symm j)⟩
    let φ : G.Iso G' := ⟨e, fun {u v} ↦ by simp [G']⟩
    obtain ⟨hle, heq_iff⟩ := h hd G' (φ.isRegularOfDegree_iff.mp hreg)
    rw [φ.expectedCycleCount_eq]
    exact ⟨hle, heq_iff.trans ⟨fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩⟩⟩
  · intro h hd G hreg
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let G' : Digraph (ULift.{u} (Fin n)) := ⟨fun i j ↦ G.Adj (e i) (e j)⟩
    let φ : G'.Iso G := ⟨e, fun {_ _} ↦ Iff.rfl⟩
    obtain ⟨hle, heq_iff⟩ :=
      h hd (ULift.{u} (Fin n)) (by simp) G' (φ.isRegularOfDegree_iff.mpr hreg)
    rw [← φ.expectedCycleCount_eq]
    exact ⟨hle, heq_iff.trans ⟨fun ⟨ψ⟩ ↦ ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩⟩

/-- **Unconditional base case `n = 0`**: `CDGHMMConjectureAt d 0` holds for every `d : ℕ`. -/
theorem cdghmmConjectureAt_zero_right (d : ℕ) : CDGHMMConjectureAt d 0 := by
  intro _ G _; rw [Nat.zero_div]
  let φ : G.Iso (disjointCompleteDigraph 0 d) :=
    ⟨Equiv.equivOfIsEmpty (Fin 0) (Σ _ : Fin 0, Fin d), fun {u} ↦ isEmptyElim u⟩
  rw [φ.expectedCycleCount_eq]; exact ⟨le_rfl, ⟨fun _ ↦ ⟨φ⟩, fun _ ↦ rfl⟩⟩

/-- **Unconditional base case `n = d`**: `CDGHMMConjectureAt d d` holds for every `d : ℕ`, since
any `d`-regular digraph on `d` vertices is the complete looped digraph `K_d^\circ`. -/
theorem cdghmmConjectureAt_self (d : ℕ) : CDGHMMConjectureAt d d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact cdghmmConjectureAt_zero_right 0
  intro _ G hreg; rw [Nat.div_self hd]; classical
  have hall : ∀ u v : Fin d, G.Adj u v := fun u v ↦ by
    have hcard : #(Finset.univ.filter fun w : Fin d ↦ G.Adj u w) = Fintype.card (Fin d) := by
      rw [← G.outDegree_eq_card_filter u, hreg.outDegree_eq u, Fintype.card_fin]
    exact (Finset.mem_filter.mp (Finset.eq_univ_of_card _ hcard ▸ Finset.mem_univ v)).2
  let φ : G.Iso (disjointCompleteDigraph 1 d) :=
    ⟨⟨fun u ↦ ⟨0, u⟩, fun x ↦ x.2, fun _ ↦ rfl, fun ⟨i, _⟩ ↦ by rw [Subsingleton.elim i 0]⟩,
      fun {u v} ↦ by simp [hall u v]⟩
  rw [φ.expectedCycleCount_eq]; exact ⟨le_rfl, ⟨fun _ ↦ ⟨φ⟩, fun _ ↦ rfl⟩⟩

/-- **Unconditional base case `d = 1`**: `CDGHMMConjectureAt 1 n` holds for every `n : ℕ`. -/
theorem cdghmmConjectureAt_one (n : ℕ) : CDGHMMConjectureAt 1 n := by
  classical
  intro _ G hreg; rw [Nat.div_one]
  obtain ⟨σ₀, hσ₀_mem⟩ := hreg.cycleFactors_nonempty le_rfl
  have hσ₀ : G.IsOneFactor σ₀ := mem_cycleFactors_iff.mp hσ₀_mem
  have hadj_iff : ∀ u v : Fin n, G.Adj u v ↔ v = σ₀ u := fun u v ↦ by
    refine ⟨fun huv ↦ ?_, fun h ↦ h ▸ hσ₀ u⟩
    have hcard : #(Finset.univ.filter fun w : Fin n ↦ G.Adj u w) ≤ 1 := by
      rw [← G.outDegree_eq_card_filter u, hreg.outDegree_eq u]
    exact Finset.card_le_one.mp hcard v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩)
      (σ₀ u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀ u⟩)
  have hsingleton : G.cycleFactors = {σ₀} := by
    ext σ; simp only [mem_cycleFactors_iff, Finset.mem_singleton]
    exact ⟨fun hσ ↦ Equiv.ext fun u ↦ (hadj_iff u (σ u)).mp (hσ u), fun h ↦ h ▸ hσ₀⟩
  have hexpG : G.expectedCycleCount = (TauCeti.orbitCount σ₀ : ℝ) := by
    rw [expectedCycleCount_def, hsingleton, Finset.sum_singleton, Finset.card_singleton,
      Nat.cast_one, div_one]
  have hexpK : (disjointCompleteDigraph n 1).expectedCycleCount = (n : ℝ) := by
    rw [expectedCycleCount_disjointCompleteDigraph]; norm_num [harmonic_succ]
  have horb_le : TauCeti.orbitCount σ₀ ≤ n := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using σ₀.orbitCount_le_card
  rw [hexpG, hexpK]; refine ⟨by exact_mod_cast horb_le, ?_⟩
  rw [(Nat.cast_inj : ((TauCeti.orbitCount σ₀ : ℝ) = (n : ℝ)) ↔ TauCeti.orbitCount σ₀ = n)]
  refine ⟨fun horb_eq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · have hσ₀_one : σ₀ = 1 := by
      by_contra hne
      have hlt : TauCeti.orbitCount σ₀ < n := by
        simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using
          TauCeti.orbitCount_lt_card_of_ne_one hne
      omega
    refine ⟨⟨⟨fun u ↦ ⟨u, 0⟩, fun x ↦ x.1, fun _ ↦ rfl,
      fun ⟨_, j⟩ ↦ by rw [Subsingleton.elim j 0]⟩, fun {u v} ↦ ?_⟩⟩
    change (disjointCompleteDigraph n 1).Adj ⟨u, 0⟩ ⟨v, 0⟩ ↔ G.Adj u v
    rw [disjointCompleteDigraph_adj_iff, hadj_iff, hσ₀_one, Equiv.Perm.one_apply, eq_comm]
  · have hσ₀_one : σ₀ = 1 := by
      apply Equiv.ext; intro u
      have hfst : (φ u).1 = (φ (σ₀ u)).1 :=
        (disjointCompleteDigraph_adj_iff n 1 _ _).mp (φ.map_rel_iff.mpr (hσ₀ u))
      exact (φ.injective (Sigma.ext hfst (heq_of_eq (Subsingleton.elim _ _)))).symm
    rw [hσ₀_one, TauCeti.orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Gajjala's asymptotic clique-extremality conjecture for random cycle-factors** (Rishikesh
Gajjala, "Counterexamples to an Extremal Conjecture for Random Cycle-Factors",
`arXiv:2604.26101`, Section 5, 2026): as `d → ∞`, `maxExpectedCycleCount d (k * d) =
k * harmonic d * (1 + o(1))` uniformly over all integers `k ≥ 2`. -/
def AsymptoticCliqueCycleFactorConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ∀ k : ℕ, 2 ≤ k →
    |maxExpectedCycleCount d (k * d) / ((k : ℝ) * (harmonic d : ℝ)) - 1| ≤ ε

/-- Definitional unfolding of `Digraph.AsymptoticCliqueCycleFactorConjecture`. -/
lemma asymptoticCliqueCycleFactorConjecture_def :
    AsymptoticCliqueCycleFactorConjecture =
      (∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ∀ k : ℕ, 2 ≤ k →
        |maxExpectedCycleCount d (k * d) / ((k : ℝ) * (harmonic d : ℝ)) - 1| ≤ ε) := rfl

@[grind =] theorem asymptoticCliqueCycleFactorConjecture_iff :
    AsymptoticCliqueCycleFactorConjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, ∀ d : ℕ, D₀ ≤ d → ∀ k : ℕ, 2 ≤ k →
        |maxExpectedCycleCount d (k * d) / ((k : ℝ) * (harmonic d : ℝ)) - 1| ≤ ε := .rfl

end ExtremalConjectures

/-! ### Section 6: Non-Vacuity Benchmark Witnesses on `Fin 3` -/

section Fin3Witnesses

/-- Positive benchmark on `Fin 3`: `(⊤ : Digraph (Fin 3))` has `6` cycle-factors, `3` self-loops,
and expected cycle count `11 / 6`. -/
theorem cycleFactors_and_expectedCycleCount_top_fin3 :
    #(⊤ : Digraph (Fin 3)).cycleFactors = 6 ∧
      (⊤ : Digraph (Fin 3)).loopCount = 3 ∧
      (⊤ : Digraph (Fin 3)).expectedCycleCount = 11 / 6 := by
  refine ⟨by rw [cycleFactors_top, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; decide,
    by simp, ?_⟩
  rw [expectedCycleCount_top, Fintype.card_fin]; norm_num [harmonic_succ]

/-- `directedCycle 3` on `Fin 3` is `1`-regular, loopless (`loopCount = 0`), has `1` cycle-factor
(`finRotate 3`), expected cycle count `1 < 3`, and is not isomorphic to
`disjointCompleteDigraph 3 1`. -/
theorem cycleFactors_and_expectedCycleCount_directedCycle_fin3 :
    (directedCycle 3).IsRegularOfDegree 1 ∧
      (directedCycle 3).loopCount = 0 ∧
      #(directedCycle 3).cycleFactors = 1 ∧
      (directedCycle 3).expectedCycleCount = 1 ∧
      ¬ Nonempty ((directedCycle 3).Iso (disjointCompleteDigraph 3 1)) := by
  let _ : DecidableRel (directedCycle 3).Adj :=
    fun u v ↦ decidable_of_iff' _ (directedCycle_adj u v)
  have hreg : (directedCycle 3).IsRegularOfDegree 1 := fun v ↦ by
    rw [outDegree_eq_card_filter, inDegree_eq_card_filter]; fin_cases v <;> decide
  have hloop : (directedCycle 3).loopCount = 0 := by rw [loopCount_eq_card_filter]; decide
  have hsing : (directedCycle 3).cycleFactors = {finRotate 3} := by
    ext σ; simp only [mem_cycleFactors_iff, isOneFactor_iff, Finset.mem_singleton]
    refine ⟨fun hσ ↦ Equiv.ext fun i ↦ ?_, fun h i ↦ ?_⟩
    · have hi := (directedCycle_adj i (σ i)).mp (hσ i)
      fin_cases i <;> revert hi <;> generalize σ _ = j <;> fin_cases j <;> decide
    · subst h; rw [directedCycle_adj]; fin_cases i <;> decide
  have hexp : (directedCycle 3).expectedCycleCount = 1 := by
    rw [expectedCycleCount_def, hsing, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
      div_one, ← Equiv.Perm.totalCycleCount_eq_orbitCount,
      Equiv.Perm.totalCycleCount_finRotate_three, Nat.cast_one]
  have hnotiso : ¬ Nonempty ((directedCycle 3).Iso (disjointCompleteDigraph 3 1)) := fun h_iso ↦ by
    have h1 := ((cdghmmConjectureAt_one 3 ⟨3, rfl⟩ (directedCycle 3) hreg).2).mpr h_iso
    rw [Nat.div_one, expectedCycleCount_disjointCompleteDigraph, hexp] at h1
    norm_num [harmonic_succ] at h1
  exact ⟨hreg, hloop, by rw [hsing, Finset.card_singleton], hexp, hnotiso⟩

/-- Negative benchmark on `Fin 3`: `(⊥ : Digraph (Fin 3))` has no cycle-factors. -/
theorem cycleFactors_bot_fin3 : (⊥ : Digraph (Fin 3)).cycleFactors = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun σ hσ ↦ not_exists_isOneFactor_bot_fin3 ⟨σ, mem_cycleFactors_iff.mp hσ⟩

end Fin3Witnesses
end Digraph
