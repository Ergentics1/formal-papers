module

public import PaperLib.Combinatorics.Domination.Independent
public import PaperLib.Combinatorics.Domination.Join
public import Mathlib.Algebra.Polynomial.Degree.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Independent Domination Polynomials, Disjoint Sums, and Complete Joins

Reusable theory of cardinality-filtered independent dominating families, independent domination
counts, and the independent domination polynomial $D_i(G, x) \in \mathbb{Z}[x]$ on canonical
Mathlib `SimpleGraph` carriers, together with isomorphism invariance, disjoint-sum and
connected-component multiplicativity, complete-join additivity and minimum formulas, empty-factor
boundary sharpness, and closed-form evaluations on canonical graph families.

## Main declarations

- **Cardinality-filtered independent dominating families and counts**:
  `SimpleGraph.indepDominatingSetsOfCard`, `SimpleGraph.indepDominatingSetsOfCard_def`,
  `SimpleGraph.mem_indepDominatingSetsOfCard`,
  `SimpleGraph.indepDominatingSetsOfCard_subset_dominatingSetsOfCard`,
  `SimpleGraph.indepDominationCount`, `SimpleGraph.indepDominationCount_def`,
  `SimpleGraph.indepDominationCount_eq_zero_of_lt_indepDominationNumber`,
  `SimpleGraph.indepDominationCount_eq_zero_of_indepNum_lt`,
  `SimpleGraph.indepDominationCount_eq_zero_of_card_lt`,
  `SimpleGraph.indepDominationCount_indepDominationNumber_pos`,
  `SimpleGraph.indepDominationCount_indepNum_pos`,
  `SimpleGraph.indepDominationCount_zero_of_nonempty`,
  `SimpleGraph.indepDominationCount_zero_of_isEmpty`,
  `SimpleGraph.indepDominationCount_le_dominationCount`,
  `SimpleGraph.sum_range_indepDominationCount`,
  `SimpleGraph.sum_Icc_indepDominationCount`.
- **Independent domination polynomial (`Polynomial ℤ`)**:
  `SimpleGraph.indepDominationPolynomial`, `SimpleGraph.indepDominationPolynomial_def`,
  `SimpleGraph.indepDominationPolynomial_eq_sum_range`,
  `SimpleGraph.indepDominationPolynomial_eq_sum_indepDominatingFinsets`,
  `SimpleGraph.coeff_indepDominationPolynomial`,
  `SimpleGraph.coeff_indepDominationPolynomial_nonneg`,
  `SimpleGraph.coeff_indepDominationPolynomial_eq_zero_of_lt_indepDominationNumber`,
  `SimpleGraph.coeff_indepDominationPolynomial_eq_zero_of_indepNum_lt`,
  `SimpleGraph.indepDominationPolynomial_ne_zero`,
  `SimpleGraph.natDegree_indepDominationPolynomial`,
  `SimpleGraph.degree_indepDominationPolynomial`,
  `SimpleGraph.leadingCoeff_indepDominationPolynomial`,
  `SimpleGraph.eval_one_indepDominationPolynomial`,
  `SimpleGraph.eval_zero_indepDominationPolynomial`,
  `SimpleGraph.eval_zero_indepDominationPolynomial_of_nonempty`,
  `SimpleGraph.isRoot_zero_indepDominationPolynomial_iff`,
  `SimpleGraph.eval_indepDominationPolynomial_pos_of_pos`,
  `SimpleGraph.not_isRoot_indepDominationPolynomial_of_pos`,
  `SimpleGraph.le_neg_one_of_ne_zero_of_isRoot_indepDominationPolynomial`.
- **Isomorphism invariance, disjoint sums, and connected components**:
  `SimpleGraph.Iso.indepDominatingSetsOfCardEquiv`,
  `SimpleGraph.Iso.indepDominationCount_eq`,
  `SimpleGraph.Iso.indepDominationPolynomial_eq`,
  `SimpleGraph.indepDominationPolynomial_sum`,
  `SimpleGraph.indepDominationCount_sum`,
  `SimpleGraph.isIndepDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.indepDominatingFinsetsSigmaEquiv`,
  `SimpleGraph.indepDominationNumber_sigmaGraph`,
  `SimpleGraph.indepDominationPolynomial_sigmaGraph`,
  `SimpleGraph.indepDominationNumber_eq_sum_connectedComponents`,
  `SimpleGraph.indepDominationPolynomial_eq_prod_connectedComponents`,
  `SimpleGraph.indepDominationPolynomial_eq_prod_toSimpleGraph`.
- **Complete joins and empty-factor sharpness**:
  `SimpleGraph.isIndepSet_join_iff`,
  `SimpleGraph.isIndepDominatingSet_join_iff_of_nonempty`,
  `SimpleGraph.isIndepDominatingSet_join_disjSum_iff_of_nonempty`,
  `SimpleGraph.indepDominationNumber_join`,
  `SimpleGraph.indepDominationNumber_join_of_isEmpty_left`,
  `SimpleGraph.indepDominationNumber_join_of_isEmpty_right`,
  `SimpleGraph.indepDominationPolynomial_join`,
  `SimpleGraph.indepDominationCount_join`,
  `SimpleGraph.indepNum_join`,
  `SimpleGraph.indepDominationPolynomial_join_of_isEmpty_left`,
  `SimpleGraph.indepDominationPolynomial_join_of_isEmpty_right`,
  `SimpleGraph.indepDominationPolynomial_join_bot_empty_top_fin_two`,
  `SimpleGraph.indepDominationPolynomial_join_bot_empty_top_fin_two_ne`,
  `SimpleGraph.indepDominationNumber_join_bot_empty_top_fin_two_ne`.
- **Closed forms and path-graph benchmarks**:
  `SimpleGraph.indepDominationPolynomial_of_isEmpty`,
  `SimpleGraph.indepDominationPolynomial_of_unique`,
  `SimpleGraph.indepDominationPolynomial_bot`,
  `SimpleGraph.indepDominationPolynomial_top`,
  `SimpleGraph.indepDominationNumber_completeBipartiteGraph`,
  `SimpleGraph.indepDominationPolynomial_completeBipartiteGraph`,
  `SimpleGraph.indepDominationPolynomial_pathGraph_three`,
  `SimpleGraph.indepDominationPolynomial_pathGraph_four`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Cardinality-Filtered Independent Dominating Finsets and Counts -/

section Counts

variable {V : Type*}

/-- The family $\mathcal{ID}(G, k)$ of independent dominating finsets of cardinality `k` in a
finite graph `G`. -/
noncomputable def indepDominatingSetsOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    Finset (Finset V) :=
  G.indepDominatingFinsets.filter fun S ↦ S.card = k

/-- Definitional characterization of `SimpleGraph.indepDominatingSetsOfCard`. -/
lemma indepDominatingSetsOfCard_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.indepDominatingSetsOfCard k =
      G.indepDominatingFinsets.filter fun S ↦ S.card = k := rfl

/-- Membership in `G.indepDominatingSetsOfCard k` characterizes independent dominating finsets of
cardinality `k`. -/
@[simp, grind =]
lemma mem_indepDominatingSetsOfCard [Fintype V] (G : SimpleGraph V) (k : ℕ) (S : Finset V) :
    S ∈ G.indepDominatingSetsOfCard k ↔ G.IsIndepDominatingSet (S : Set V) ∧ S.card = k := by
  simp [indepDominatingSetsOfCard_def]

/-- Every cardinality-`k` independent dominating finset is a cardinality-`k` dominating finset. -/
lemma indepDominatingSetsOfCard_subset_dominatingSetsOfCard [Fintype V] (G : SimpleGraph V)
    (k : ℕ) :
    G.indepDominatingSetsOfCard k ⊆ G.dominatingSetsOfCard k := fun S hS ↦ by
  obtain ⟨hIndDom, hc⟩ := (G.mem_indepDominatingSetsOfCard k S).mp hS
  exact (G.mem_dominatingSetsOfCard k S).mpr ⟨hIndDom.isDominatingSet, hc⟩

/-- The number $d_i(G, k) = |\mathcal{ID}(G, k)|$ of independent dominating sets of cardinality `k`
in a finite graph `G`. -/
noncomputable def indepDominationCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  (G.indepDominatingSetsOfCard k).card

/-- Definitional characterization of `SimpleGraph.indepDominationCount`. -/
lemma indepDominationCount_def [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.indepDominationCount k = (G.indepDominatingSetsOfCard k).card := rfl

/-- No independent dominating set of `G` has cardinality strictly below `G.indepDominationNumber`.
-/
theorem indepDominationCount_eq_zero_of_lt_indepDominationNumber [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : k < G.indepDominationNumber) : G.indepDominationCount k = 0 := by
  rw [indepDominationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ let ⟨hdom, hc⟩ := (G.mem_indepDominatingSetsOfCard k S).mp hS
    Nat.not_lt_of_ge (indepDominationNumber_le_of_isIndepDominatingSet hdom) (hc ▸ hk)

/-- No independent dominating set of `G` has cardinality strictly exceeding `G.indepNum`. -/
theorem indepDominationCount_eq_zero_of_indepNum_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : G.indepNum < k) : G.indepDominationCount k = 0 := by
  rw [indepDominationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ let ⟨hdom, hc⟩ := (G.mem_indepDominatingSetsOfCard k S).mp hS
    Nat.not_lt_of_ge hdom.isIndepSet.card_le_indepNum (hc ▸ hk)

/-- No independent dominating set of `G` has cardinality strictly exceeding `Fintype.card V`. -/
theorem indepDominationCount_eq_zero_of_card_lt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.indepDominationCount k = 0 := by
  rw [indepDominationCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun S hS ↦ let ⟨_, hc⟩ := (G.mem_indepDominatingSetsOfCard k S).mp hS
    Nat.not_lt_of_ge S.card_le_univ (hc ▸ hk)

/-- The independent domination count at `G.indepDominationNumber` is strictly positive. -/
theorem indepDominationCount_indepDominationNumber_pos [Fintype V] (G : SimpleGraph V) :
    0 < G.indepDominationCount G.indepDominationNumber := by
  rw [indepDominationCount_def, Finset.card_pos]
  obtain ⟨S, hS, hc⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  exact ⟨S, (G.mem_indepDominatingSetsOfCard _ S).mpr ⟨hS, hc⟩⟩

/-- The independent domination count at `G.indepNum` is strictly positive. -/
theorem indepDominationCount_indepNum_pos [Fintype V] (G : SimpleGraph V) :
    0 < G.indepDominationCount G.indepNum := by
  rw [indepDominationCount_def, Finset.card_pos]
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨S, (G.mem_indepDominatingSetsOfCard _ S).mpr
    ⟨hS.isIndepDominatingSet_of_indepNum, hS.card_eq⟩⟩

/-- On a nonempty finite vertex type, `G.indepDominationCount 0 = 0`. -/
theorem indepDominationCount_zero_of_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    G.indepDominationCount 0 = 0 :=
  G.indepDominationCount_eq_zero_of_lt_indepDominationNumber
    G.one_le_indepDominationNumber_of_nonempty

/-- On an empty vertex type, `G.indepDominationCount 0 = 1`. -/
@[simp]
theorem indepDominationCount_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.indepDominationCount 0 = 1 := by
  rw [indepDominationCount_def, Finset.card_eq_one]
  refine ⟨∅, Finset.ext fun S ↦ ?_⟩
  rw [mem_indepDominatingSetsOfCard, Finset.mem_singleton, Finset.eq_empty_of_isEmpty S]
  simp [‹IsEmpty V›]

/-- The number of independent dominating sets of cardinality `k` never exceeds the total number of
dominating sets of cardinality `k`. -/
theorem indepDominationCount_le_dominationCount [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.indepDominationCount k ≤ G.dominationCount k :=
  Finset.card_le_card (G.indepDominatingSetsOfCard_subset_dominatingSetsOfCard k)

/-- Summing `G.indepDominationCount k` over `0 ≤ k ≤ |V|` recovers `G.indepDominatingFinsets.card`.
-/
theorem sum_range_indepDominationCount [Fintype V] (G : SimpleGraph V) :
    ∑ k ∈ Finset.range (Fintype.card V + 1), G.indepDominationCount k =
      G.indepDominatingFinsets.card := by
  simp only [indepDominationCount_def, indepDominatingSetsOfCard_def]
  exact Finset.card_eq_sum_card_fiberwise (fun S _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)) |>.symm

/-- Summing `G.indepDominationCount k` over `Icc G.indepDominationNumber G.indepNum` recovers
`G.indepDominatingFinsets.card`. -/
theorem sum_Icc_indepDominationCount [Fintype V] (G : SimpleGraph V) :
    ∑ k ∈ Finset.Icc G.indepDominationNumber G.indepNum, G.indepDominationCount k =
      G.indepDominatingFinsets.card := by
  rw [← G.sum_range_indepDominationCount]
  have hα : G.indepNum ≤ Fintype.card V := by
    rw [← G.sup_card_indepDominatingFinsets_eq_indepNum]
    exact Finset.sup'_le G.indepDominatingFinsets_nonempty Finset.card fun S _ ↦ S.card_le_univ
  refine Finset.sum_subset (fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans hα))) fun k _ hnot ↦ ?_
  rw [Finset.mem_Icc, not_and] at hnot
  rcases lt_or_ge k G.indepDominationNumber with hlt | hge
  · exact G.indepDominationCount_eq_zero_of_lt_indepDominationNumber hlt
  · exact G.indepDominationCount_eq_zero_of_indepNum_lt (Nat.lt_of_not_ge (hnot hge))

end Counts

/-! ### 2. Independent Domination Polynomial -/

section Polynomial

variable {V : Type*}

private lemma indepNum_le_card [Fintype V] (G : SimpleGraph V) :
    G.indepNum ≤ Fintype.card V := by
  rw [← G.sup_card_indepDominatingFinsets_eq_indepNum]
  exact Finset.sup'_le G.indepDominatingFinsets_nonempty Finset.card fun S _ ↦ S.card_le_univ

private lemma sum_X_pow_card_eq_sum_range_filter {α : Type*} [Fintype α] (ℱ : Finset (Finset α)) :
    ∑ S ∈ ℱ, (Polynomial.X : Polynomial ℤ) ^ S.card = ∑ k ∈ Finset.range (Fintype.card α + 1),
        Polynomial.C ((ℱ.filter fun S ↦ S.card = k).card : ℤ) * Polynomial.X ^ k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to fun S (_ : S ∈ ℱ) ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2],
    Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

/-- The **independent domination polynomial**
$D_i(G, x) = \sum_{k = i_{\mathrm{dom}}(G)}^{\alpha(G)} d_i(G, k) x^k \in \mathbb{Z}[x]$ of a
finite simple graph `G`. -/
noncomputable def indepDominationPolynomial [Fintype V] (G : SimpleGraph V) : Polynomial ℤ :=
  ∑ k ∈ Finset.Icc G.indepDominationNumber G.indepNum,
    Polynomial.C (G.indepDominationCount k : ℤ) * Polynomial.X ^ k

/-- Definitional expansion of `SimpleGraph.indepDominationPolynomial`. -/
lemma indepDominationPolynomial_def [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial =
      ∑ k ∈ Finset.Icc G.indepDominationNumber G.indepNum,
        Polynomial.C (G.indepDominationCount k : ℤ) * Polynomial.X ^ k := rfl

/-- Expanding the independent domination polynomial over all cardinalities `0 .. |V|`. -/
theorem indepDominationPolynomial_eq_sum_range [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (G.indepDominationCount k : ℤ) * Polynomial.X ^ k := by
  refine Finset.sum_subset (fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.mem_Icc.mp hk).2.trans G.indepNum_le_card)))
    fun k _ hnot ↦ ?_
  rw [Finset.mem_Icc, not_and] at hnot
  rcases lt_or_ge k G.indepDominationNumber with hlt | hge
  · simp [G.indepDominationCount_eq_zero_of_lt_indepDominationNumber hlt]
  · simp [G.indepDominationCount_eq_zero_of_indepNum_lt (Nat.lt_of_not_ge (hnot hge))]

/-- Summing `X ^ S.card` over all independent dominating finsets yields the independent domination
polynomial. -/
theorem indepDominationPolynomial_eq_sum_indepDominatingFinsets [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial =
      ∑ S ∈ G.indepDominatingFinsets, (Polynomial.X : Polynomial ℤ) ^ S.card := by
  rw [indepDominationPolynomial_eq_sum_range, sum_X_pow_card_eq_sum_range_filter]; rfl

/-- The `k`-th coefficient of `G.indepDominationPolynomial` equals `(G.indepDominationCount k : ℤ)`.
-/
@[simp]
theorem coeff_indepDominationPolynomial [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.indepDominationPolynomial.coeff k = (G.indepDominationCount k : ℤ) := by
  rw [indepDominationPolynomial_eq_sum_range, Polynomial.finsetSum_coeff]
  by_cases hk : k < Fintype.card V + 1
  · simp [Finset.mem_range.mpr hk]
  · rw [G.indepDominationCount_eq_zero_of_card_lt (by omega), Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right]
      exact fun hjk ↦ absurd (hjk ▸ Finset.mem_range.mp hj) (by omega)

/-- Every coefficient of `G.indepDominationPolynomial` is nonnegative. -/
theorem coeff_indepDominationPolynomial_nonneg [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    0 ≤ G.indepDominationPolynomial.coeff k := by
  rw [coeff_indepDominationPolynomial]
  exact Nat.cast_nonneg _

/-- Coefficients of `G.indepDominationPolynomial` vanish below `G.indepDominationNumber`. -/
theorem coeff_indepDominationPolynomial_eq_zero_of_lt_indepDominationNumber [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : k < G.indepDominationNumber) :
    G.indepDominationPolynomial.coeff k = 0 := by
  rw [coeff_indepDominationPolynomial,
    G.indepDominationCount_eq_zero_of_lt_indepDominationNumber hk, Nat.cast_zero]

/-- Coefficients of `G.indepDominationPolynomial` vanish strictly above `G.indepNum`. -/
theorem coeff_indepDominationPolynomial_eq_zero_of_indepNum_lt [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : G.indepNum < k) :
    G.indepDominationPolynomial.coeff k = 0 := by
  rw [coeff_indepDominationPolynomial, G.indepDominationCount_eq_zero_of_indepNum_lt hk,
    Nat.cast_zero]

/-- The independent domination polynomial of a finite graph is never the zero polynomial. -/
theorem indepDominationPolynomial_ne_zero [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial ≠ 0 := by
  intro h0
  have hpos : (0 : ℤ) < (G.indepDominationCount G.indepNum : ℤ) :=
    Nat.cast_pos.mpr G.indepDominationCount_indepNum_pos
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff G.indepNum) h0
  rw [coeff_indepDominationPolynomial, Polynomial.coeff_zero] at hc
  exact hpos.ne' hc

/-- The natural degree of `G.indepDominationPolynomial` equals the independence number
`G.indepNum`. -/
@[simp]
theorem natDegree_indepDominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial.natDegree = G.indepNum := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun k hk ↦ G.coeff_indepDominationPolynomial_eq_zero_of_indepNum_lt hk
  · rw [coeff_indepDominationPolynomial]
    exact (Nat.cast_pos.mpr G.indepDominationCount_indepNum_pos).ne'

/-- The polynomial degree of `G.indepDominationPolynomial` equals `(G.indepNum : WithBot ℕ)`. -/
@[simp]
theorem degree_indepDominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial.degree = (G.indepNum : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree G.indepDominationPolynomial_ne_zero,
    natDegree_indepDominationPolynomial]

/-- The leading coefficient of `G.indepDominationPolynomial` counts maximum independent sets of `G`.
-/
@[simp]
theorem leadingCoeff_indepDominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial.leadingCoeff = (G.indepDominationCount G.indepNum : ℤ) := by
  rw [Polynomial.leadingCoeff, natDegree_indepDominationPolynomial,
    coeff_indepDominationPolynomial]

/-- Evaluating the independent domination polynomial at `1` counts all independent dominating
finsets of `G`. -/
theorem eval_one_indepDominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial.eval 1 = (G.indepDominatingFinsets.card : ℤ) := by
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets, Polynomial.eval_finsetSum]; simp

/-- Evaluating `G.indepDominationPolynomial` at `0` recovers `(G.indepDominationCount 0 : ℤ)`. -/
theorem eval_zero_indepDominationPolynomial [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial.eval 0 = (G.indepDominationCount 0 : ℤ) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_indepDominationPolynomial]

/-- On a nonempty finite graph, `G.indepDominationPolynomial.eval 0 = 0`. -/
theorem eval_zero_indepDominationPolynomial_of_nonempty [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    G.indepDominationPolynomial.eval 0 = 0 := by
  rw [eval_zero_indepDominationPolynomial, G.indepDominationCount_zero_of_nonempty, Nat.cast_zero]

/-- `0` is a root of `G.indepDominationPolynomial` if and only if `V` is nonempty. -/
theorem isRoot_zero_indepDominationPolynomial_iff [Fintype V] (G : SimpleGraph V) :
    G.indepDominationPolynomial.IsRoot 0 ↔ Nonempty V := by
  rw [Polynomial.IsRoot.def, eval_zero_indepDominationPolynomial, Nat.cast_eq_zero]
  by_cases hV : Nonempty V
  · exact iff_of_true G.indepDominationCount_zero_of_nonempty hV
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact iff_of_false (by simp [G.indepDominationCount_zero_of_isEmpty]) hV

/-- At every positive integer `m > 0`, `G.indepDominationPolynomial.eval m` is strictly positive.
-/
theorem eval_indepDominationPolynomial_pos_of_pos [Fintype V] (G : SimpleGraph V) {m : ℤ}
    (hm : 0 < m) : 0 < G.indepDominationPolynomial.eval m := by
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets, Polynomial.eval_finsetSum]
  obtain ⟨S, hS⟩ := G.indepDominatingFinsets_nonempty
  exact Finset.sum_pos' (fun T _ ↦ by simp [pow_nonneg hm.le]) ⟨S, hS, by simp [pow_pos hm]⟩

/-- No positive integer `m > 0` is a root of `G.indepDominationPolynomial`. -/
theorem not_isRoot_indepDominationPolynomial_of_pos [Fintype V] (G : SimpleGraph V) {m : ℤ}
    (hm : 0 < m) : ¬ G.indepDominationPolynomial.IsRoot m :=
  (G.eval_indepDominationPolynomial_pos_of_pos hm).ne'

/-- Every nonzero integer root of `G.indepDominationPolynomial` satisfies `m ≤ -1`. -/
theorem le_neg_one_of_ne_zero_of_isRoot_indepDominationPolynomial [Fintype V] (G : SimpleGraph V)
    {m : ℤ} (hm : m ≠ 0) (hroot : G.indepDominationPolynomial.IsRoot m) : m ≤ -1 := by
  by_contra hlt
  exact G.not_isRoot_indepDominationPolynomial_of_pos (by omega) hroot

/-- On an empty vertex type, `G.indepDominationPolynomial = 1`. -/
@[simp]
theorem indepDominationPolynomial_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.indepDominationPolynomial = 1 := by
  have hα : G.indepNum = 0 := Nat.eq_zero_of_le_zero
    (G.indepNum_le_card.trans_eq Fintype.card_eq_zero)
  simp [indepDominationPolynomial_def, hα]

end Polynomial

/-! ### 3. Isomorphism Invariance, Disjoint Sums, and Connected Components -/

section SumAndComponents

variable {V W : Type*}

/-- Graph isomorphism induces an equivalence of cardinality-`k` independent dominating finsets. -/
@[simps!]
def Iso.indepDominatingSetsOfCardEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.indepDominatingSetsOfCard k ≃ H.indepDominatingSetsOfCard k where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    have hS := (G.mem_indepDominatingSetsOfCard k S.1).mp S.2
    simpa [Finset.coe_map, hS.2] using (e.isIndepDominatingSet_image_iff (S.1 : Set V)).mpr hS.1⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    have hT := (H.mem_indepDominatingSetsOfCard k T.1).mp T.2
    simpa [Finset.coe_map, hT.2] using
      (e.symm.isIndepDominatingSet_image_iff (T.1 : Set W)).mpr hT.1⟩
  left_inv S := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by dsimp only; rw [Finset.map_map]; ext y; simp

/-- Graph isomorphisms preserve independent domination counts at every cardinality `k`. -/
theorem Iso.indepDominationCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.indepDominationCount k = H.indepDominationCount k := by
  rw [indepDominationCount_def, indepDominationCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (e.indepDominatingSetsOfCardEquiv k)

/-- Graph isomorphisms preserve the independent domination polynomial. -/
theorem Iso.indepDominationPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.indepDominationPolynomial = H.indepDominationPolynomial := by
  rw [indepDominationPolynomial_eq_sum_range, indepDominationPolynomial_eq_sum_range, e.card_eq]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [e.indepDominationCount_eq k]

/-- The independent domination polynomial is multiplicative over binary disjoint sums:
$D_i(G \oplus H, x) = D_i(G, x)\,D_i(H, x)$. -/
theorem indepDominationPolynomial_sum [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).indepDominationPolynomial =
      G.indepDominationPolynomial * H.indepDominationPolynomial := by
  rw [(G ⊕g H).indepDominationPolynomial_eq_sum_indepDominatingFinsets,
    G.indepDominationPolynomial_eq_sum_indepDominatingFinsets,
    H.indepDominationPolynomial_eq_sum_indepDominatingFinsets,
    ← Finset.sum_coe_sort (G ⊕g H).indepDominatingFinsets,
    ← Finset.sum_coe_sort G.indepDominatingFinsets,
    ← Finset.sum_coe_sort H.indepDominatingFinsets,
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (G.indepDominatingFinsetsSumEquiv H) _ _ fun S ↦ by
    simp [← pow_add, Finset.card_toLeft_add_card_toRight]

/-- The cardinality-`k` independent domination count of a binary disjoint sum is the Cauchy
convolution of the component independent domination counts. -/
theorem indepDominationCount_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) :
    (G ⊕g H).indepDominationCount k =
      ∑ p ∈ Finset.antidiagonal k, G.indepDominationCount p.1 * H.indepDominationCount p.2 := by
  refine Int.natCast_inj.mp ?_
  simpa [coeff_indepDominationPolynomial, Polynomial.coeff_mul] using
    congrArg (fun q : Polynomial ℤ ↦ q.coeff k) (G.indepDominationPolynomial_sum H)

private lemma isIndepSet_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (S : Set (Σ i, U i)) :
    (sigmaGraph G).IsIndepSet S ↔ ∀ i, (G i).IsIndepSet (Sigma.mk i ⁻¹' S) := by
  refine ⟨fun h i u hu v hv huv hadj ↦
    h hu hv (sigma_mk_injective.ne huv) ((sigmaGraph_adj_mk_mk G u v).mpr hadj),
    fun h ⟨i, u⟩ hu ⟨j, v⟩ hv hne ⟨hEq, hadj⟩ ↦ ?_⟩
  dsimp only at hEq hadj
  subst hEq
  exact h i hu hv (fun huv ↦ hne (congrArg (Sigma.mk i) huv)) hadj

private lemma preimage_sigmaMk_coe_finset {ι : Type*} {U : ι → Type*}
    (S : Finset (Σ i, U i)) (i : ι) :
    Sigma.mk i ⁻¹' (S : Set (Σ i, U i)) =
      ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (U i)) : Set (U i)) := by
  ext; simp

private lemma preimage_sigmaMk_coe_sigma {ι : Type*} [Fintype ι] {U : ι → Type*}
    (f : ∀ i, Finset (U i)) (i : ι) :
    Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) =
      (f i : Set (U i)) := by
  ext; simp

/-- A subset `S` is an independent dominating set of `sigmaGraph G` if and only if for every index
`i`, the fiber preimage `Sigma.mk i ⁻¹' S` is an independent dominating set of `G i`. -/
@[simp]
theorem isIndepDominatingSet_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (S : Set (Σ i, U i)) :
    (sigmaGraph G).IsIndepDominatingSet S ↔
      ∀ i, (G i).IsIndepDominatingSet (Sigma.mk i ⁻¹' S) := by
  simp only [isIndepDominatingSet_iff, isIndepSet_sigmaGraph_iff, isDominatingSet_sigmaGraph_iff,
    forall_and]

/-- Independent dominating finsets of a finite indexed disjoint union `sigmaGraph G` correspond
bijectively to dependent tuples of independent dominating finsets across the summands. -/
@[simps!]
noncomputable def indepDominatingFinsetsSigmaEquiv {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) :
    (sigmaGraph G).indepDominatingFinsets ≃ ∀ i : ι, (G i).indepDominatingFinsets where
  toFun S i :=
    ⟨S.1.preimage (Sigma.mk i) sigma_mk_injective.injOn,
      ((G i).mem_indepDominatingFinsets _).mpr <| by
        have hdom := ((isIndepDominatingSet_sigmaGraph_iff G (S.1 : Set (Σ i, U i))).mp
          (((sigmaGraph G).mem_indepDominatingFinsets _).mp S.2)) i
        rwa [preimage_sigmaMk_coe_finset] at hdom⟩
  invFun f :=
    ⟨Finset.univ.sigma fun i ↦ (f i).1, ((sigmaGraph G).mem_indepDominatingFinsets _).mpr <|
      (isIndepDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact ((G i).mem_indepDominatingFinsets _).mp (f i).2⟩
  left_inv S := Subtype.ext <| Finset.coe_injective <| by
    rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
  right_inv f := funext fun i ↦ Subtype.ext <| Finset.ext fun u ↦ by simp

/-- The independent domination number is additive over finite indexed disjoint unions:
$i_{\mathrm{dom}}(\bigsqcup_i G_i) = \sum_i i_{\mathrm{dom}}(G_i)$. -/
theorem indepDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Finite (U i)] (G : ∀ i, SimpleGraph (U i)) :
    (sigmaGraph G).indepDominationNumber = ∑ i : ι, (G i).indepDominationNumber := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using fun i ↦ (G i).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have hdom : (sigmaGraph G).IsIndepDominatingSet
        ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) :=
      (isIndepDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]
        exact hf i
    exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq <| by
      simp [Finset.card_sigma, hcard]
  · obtain ⟨S, hS, hcard⟩ :=
      (sigmaGraph G).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have hfib := (isIndepDominatingSet_sigmaGraph_iff G (S : Set (Σ i, U i))).mp hS
    have hle : ∀ i, (G i).indepDominationNumber ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      rw [preimage_sigmaMk_coe_finset] at hi
      exact indepDominationNumber_le_of_isIndepDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, (G i).indepDominationNumber
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = (sigmaGraph G).indepDominationNumber := hcard

/-- The independent domination polynomial is multiplicative over finite indexed disjoint unions:
$D_i(\bigsqcup_i G_i, x) = \prod_i D_i(G_i, x)$. -/
theorem indepDominationPolynomial_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) :
    (sigmaGraph G).indepDominationPolynomial = ∏ i : ι, (G i).indepDominationPolynomial := by
  refine Fintype.induction_empty_option
    (P := fun (α : Type _) [Fintype α] ↦
      ∀ (X : α → Type _) [∀ i, Fintype (X i)] (H : ∀ i, SimpleGraph (X i)),
        (sigmaGraph H).indepDominationPolynomial = ∏ i : α, (H i).indepDominationPolynomial)
    ?_ ?_ ?_ ι U G
  · intro α β _ e ih X _ H
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    have heq := (sigmaGraphCongrIso e fun i ↦
      (Iso.refl : H (e i) ≃g H (e i))).indepDominationPolynomial_eq
    rw [← heq, ih (fun i ↦ X (e i)) (fun i ↦ H (e i))]
    exact Fintype.prod_equiv e _ _ fun _ ↦ rfl
  · intro X _ H
    simp
  · intro α _ ih X _ H
    rw [(sigmaGraphOptionIso H).indepDominationPolynomial_eq, indepDominationPolynomial_sum,
      ih (fun i ↦ X (some i)) (fun i ↦ H (some i)), Fintype.prod_option]

/-- The independent domination number of a finite graph equals the sum of the independent
domination numbers of its connected components. -/
theorem indepDominationNumber_eq_sum_connectedComponents [Finite V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] :
    G.indepDominationNumber =
      ∑ c : G.ConnectedComponent, (G.induce c.supp).indepDominationNumber := by
  rw [G.connectedComponentSigmaIso.indepDominationNumber_eq, indepDominationNumber_sigmaGraph]
  rfl

/-- The independent domination polynomial of a finite graph equals the product of the independent
domination polynomials of its connected components:
$D_i(G, x) = \prod_{C \in \pi_0(G)} D_i(G[C], x)$. -/
theorem indepDominationPolynomial_eq_prod_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c.supp] :
    G.indepDominationPolynomial =
      ∏ c : G.ConnectedComponent, (G.induce c.supp).indepDominationPolynomial := by
  rw [G.connectedComponentSigmaIso.indepDominationPolynomial_eq,
    indepDominationPolynomial_sigmaGraph]
  rfl

/-- Connected-component factorization of the independent domination polynomial stated via
`ConnectedComponent.toSimpleGraph`. -/
theorem indepDominationPolynomial_eq_prod_toSimpleGraph [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c] :
    G.indepDominationPolynomial =
      ∏ c : G.ConnectedComponent, c.toSimpleGraph.indepDominationPolynomial := by
  rw [G.connectedComponentSigmaIso.indepDominationPolynomial_eq,
    indepDominationPolynomial_sigmaGraph]

end SumAndComponents

/-! ### 4. Complete Joins and Empty-Factor Sharpness -/

section Join

variable {V W : Type*}

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

/-- A vertex set `S : Set (V ⊕ W)` is independent in `G.join H` if and only if its left slice is
independent in `G`, its right slice is independent in `H`, and at least one of the two slices is
empty. -/
theorem isIndepSet_join_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G.join H).IsIndepSet S ↔
      G.IsIndepSet (Sum.inl ⁻¹' S) ∧ H.IsIndepSet (Sum.inr ⁻¹' S) ∧
        (Sum.inl ⁻¹' S = ∅ ∨ Sum.inr ⁻¹' S = ∅) := by
  refine ⟨fun h ↦ ⟨fun a ha b hb hab hadj ↦
      h ha hb (Sum.inl_injective.ne hab) (join_adj_inl.mpr hadj),
    fun a ha b hb hab hadj ↦
      h ha hb (Sum.inr_injective.ne hab) (join_adj_inr.mpr hadj), ?_⟩, ?_⟩
  · by_contra! hboth
    obtain ⟨u, hu⟩ := hboth.1
    obtain ⟨w, hw⟩ := hboth.2
    exact h (x := Sum.inl u) hu (y := Sum.inr w) hw Sum.inl_ne_inr (join_adj_inl_inr u w)
  · rintro ⟨hG, hH, hL | hR⟩ (a | a) ha (b | b) hb hab hadj
    · exact hG ha hb (fun h ↦ hab (congrArg Sum.inl h)) (join_adj_inl.mp hadj)
    · exact absurd (show a ∈ Sum.inl ⁻¹' S from ha) (by simp [hL])
    · exact absurd (show b ∈ Sum.inl ⁻¹' S from hb) (by simp [hL])
    · exact hH ha hb (fun h ↦ hab (congrArg Sum.inr h)) (join_adj_inr.mp hadj)
    · exact hG ha hb (fun h ↦ hab (congrArg Sum.inl h)) (join_adj_inl.mp hadj)
    · exact absurd (show b ∈ Sum.inr ⁻¹' S from hb) (by simp [hR])
    · exact absurd (show a ∈ Sum.inr ⁻¹' S from ha) (by simp [hR])
    · exact hH ha hb (fun h ↦ hab (congrArg Sum.inr h)) (join_adj_inr.mp hadj)

/-- When both vertex types `V` and `W` are nonempty, `S` is an independent dominating set of
`G.join H` if and only if either `Sum.inr ⁻¹' S = ∅` and `Sum.inl ⁻¹' S` is an independent
dominating set of `G`, or `Sum.inl ⁻¹' S = ∅` and `Sum.inr ⁻¹' S` is an independent dominating set
of `H`. -/
theorem isIndepDominatingSet_join_iff_of_nonempty [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    (G.join H).IsIndepDominatingSet S ↔
      (Sum.inr ⁻¹' S = ∅ ∧ G.IsIndepDominatingSet (Sum.inl ⁻¹' S)) ∨
        (Sum.inl ⁻¹' S = ∅ ∧ H.IsIndepDominatingSet (Sum.inr ⁻¹' S)) := by
  rw [isIndepDominatingSet_iff, isIndepSet_join_iff, isDominatingSet_join_iff_of_nonempty]
  set S₁ : Set V := Sum.inl ⁻¹' S
  set S₂ : Set W := Sum.inr ⁻¹' S
  by_cases h1 : S₁.Nonempty <;> by_cases h2 : S₂.Nonempty
  · have h10 : S₁ ≠ ∅ := h1.ne_empty
    have h20 : S₂ ≠ ∅ := h2.ne_empty
    simp [h10, h20]
  · have h10 : S₁ ≠ ∅ := h1.ne_empty
    rw [Set.not_nonempty_iff_eq_empty] at h2
    simp [h1, h10, h2, isIndepDominatingSet_iff]
  · have h20 : S₂ ≠ ∅ := h2.ne_empty
    rw [Set.not_nonempty_iff_eq_empty] at h1
    simp [h1, h2, h20, isIndepDominatingSet_iff]
  · rw [Set.not_nonempty_iff_eq_empty] at h1 h2
    simp [h1, h2, isDominatingSet_empty_iff, isIndepDominatingSet_empty_iff,
      not_isEmpty_of_nonempty]

/-- Finset `disjSum` form of `SimpleGraph.isIndepDominatingSet_join_iff_of_nonempty`. -/
lemma isIndepDominatingSet_join_disjSum_iff_of_nonempty [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : Finset V) (t : Finset W) :
    (G.join H).IsIndepDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      (t = ∅ ∧ G.IsIndepDominatingSet (s : Set V)) ∨
        (s = ∅ ∧ H.IsIndepDominatingSet (t : Set W)) := by
  rw [isIndepDominatingSet_join_iff_of_nonempty, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum,
    Finset.coe_eq_empty, Finset.coe_eq_empty]

/-- **Independent domination number of a complete join**: for nonempty finite graphs `G` and `H`,
$i_{\mathrm{dom}}(G \vee H) = \min\bigl(i_{\mathrm{dom}}(G), i_{\mathrm{dom}}(H)\bigr)$. -/
theorem indepDominationNumber_join [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepDominationNumber = min G.indepDominationNumber H.indepDominationNumber := by
  refine le_antisymm ?_ ?_
  · rcases le_total G.indepDominationNumber H.indepDominationNumber with hGH | hHG
    · rw [min_eq_left hGH]
      obtain ⟨s, hs, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
      have hdom : (G.join H).IsIndepDominatingSet
          ((s.disjSum (∅ : Finset W) : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
        (G.isIndepDominatingSet_join_disjSum_iff_of_nonempty H s ∅).mpr (Or.inl ⟨rfl, hs⟩)
      exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq (by simp [hcard])
    · rw [min_eq_right hHG]
      obtain ⟨t, ht, hcard⟩ := H.exists_isIndepDominatingSet_card_eq_indepDominationNumber
      have hdom : (G.join H).IsIndepDominatingSet
          (((∅ : Finset V).disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
        (G.isIndepDominatingSet_join_disjSum_iff_of_nonempty H ∅ t).mpr (Or.inr ⟨rfl, ht⟩)
      exact (indepDominationNumber_le_of_isIndepDominatingSet hdom).trans_eq (by simp [hcard])
  · obtain ⟨S, hS, hcard⟩ := (G.join H).exists_isIndepDominatingSet_card_eq_indepDominationNumber
    have hsplit := (G.isIndepDominatingSet_join_iff_of_nonempty H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset, Finset.coe_eq_empty,
      Finset.coe_eq_empty] at hsplit
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    rcases hsplit with ⟨hR, hG⟩ | ⟨hL, hH⟩
    · rw [hR, Finset.card_empty, add_zero]
      exact (min_le_left _ _).trans (indepDominationNumber_le_of_isIndepDominatingSet hG)
    · rw [hL, Finset.card_empty, zero_add]
      exact (min_le_right _ _).trans (indepDominationNumber_le_of_isIndepDominatingSet hH)

/-- When `V` is empty, `(G.join H).indepDominationNumber = H.indepDominationNumber`. -/
@[simp]
lemma indepDominationNumber_join_of_isEmpty_left [IsEmpty V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepDominationNumber = H.indepDominationNumber :=
  (Iso.joinOfIsEmptyLeft G H).indepDominationNumber_eq

/-- When `W` is empty, `(G.join H).indepDominationNumber = G.indepDominationNumber`. -/
@[simp]
lemma indepDominationNumber_join_of_isEmpty_right [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepDominationNumber = G.indepDominationNumber :=
  (Iso.joinOfIsEmptyRight G H).indepDominationNumber_eq

private lemma indepDominationPolynomial_eq_sum_univ_ite [Fintype V] (G : SimpleGraph V)
    [DecidablePred fun S : Finset V ↦ G.IsIndepDominatingSet (S : Set V)] :
    G.indepDominationPolynomial =
      ∑ S : Finset V,
        if G.IsIndepDominatingSet (S : Set V) then Polynomial.X ^ S.card else 0 := by
  rw [G.indepDominationPolynomial_eq_sum_indepDominatingFinsets, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp

private lemma sum_finset_sum_equiv [Fintype V] [Fintype W] (f : Finset (V ⊕ W) → Polynomial ℤ) :
    ∑ S : Finset (V ⊕ W), f S = ∑ s : Finset V, ∑ t : Finset W, f (s.disjSum t) := by
  let e : Finset V × Finset W ≃ Finset (V ⊕ W) :=
    { toFun := fun p ↦ p.1.disjSum p.2
      invFun := fun S ↦ (S.toLeft, S.toRight)
      left_inv := fun _ ↦ Prod.ext Finset.toLeft_disjSum Finset.toRight_disjSum
      right_inv := fun _ ↦ Finset.toLeft_disjSum_toRight }
  calc ∑ S : Finset (V ⊕ W), f S
      = ∑ p : Finset V × Finset W, f (p.1.disjSum p.2) :=
        Fintype.sum_equiv e.symm f _ fun S ↦ by simp [e, Finset.toLeft_disjSum_toRight]
    _ = ∑ s : Finset V, ∑ t : Finset W, f (s.disjSum t) := Fintype.sum_prod_type _

/-- **Independent domination polynomial of a complete join**: for nonempty finite graphs `G` and
`H`, $D_i(G \vee H, x) = D_i(G, x) + D_i(H, x)$. -/
theorem indepDominationPolynomial_join [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepDominationPolynomial =
      G.indepDominationPolynomial + H.indepDominationPolynomial := by
  classical
  rw [indepDominationPolynomial_eq_sum_univ_ite, sum_finset_sum_equiv]
  have hterm (s : Finset V) (t : Finset W) :
      (if (G.join H).IsIndepDominatingSet ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W))
        then (Polynomial.X : Polynomial ℤ) ^ (s.disjSum t).card else 0) =
      (if t = ∅ ∧ G.IsIndepDominatingSet (s : Set V) then Polynomial.X ^ s.card else 0) +
      (if s = ∅ ∧ H.IsIndepDominatingSet (t : Set W) then Polynomial.X ^ t.card else 0) := by
    simp only [isIndepDominatingSet_join_disjSum_iff_of_nonempty]
    by_cases hs : s = ∅ <;> by_cases ht : t = ∅
    · subst hs; subst ht
      simp [isIndepDominatingSet_empty_iff, not_isEmpty_of_nonempty]
    · subst hs
      simp [ht, isIndepDominatingSet_empty_iff, not_isEmpty_of_nonempty]
    · subst ht
      simp [hs, isIndepDominatingSet_empty_iff, not_isEmpty_of_nonempty]
    · simp [hs, ht]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hsum1 :
      ∑ s : Finset V, ∑ t : Finset W,
        (if t = ∅ ∧ G.IsIndepDominatingSet (s : Set V)
          then (Polynomial.X : Polynomial ℤ) ^ s.card else 0) =
      G.indepDominationPolynomial := by
    rw [indepDominationPolynomial_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [ite_and]
  have hsum2 :
      ∑ s : Finset V, ∑ t : Finset W,
        (if s = ∅ ∧ H.IsIndepDominatingSet (t : Set W)
          then (Polynomial.X : Polynomial ℤ) ^ t.card else 0) =
      H.indepDominationPolynomial := by
    rw [Finset.sum_comm, indepDominationPolynomial_eq_sum_univ_ite]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp [ite_and]
  rw [hsum1, hsum2]

/-- Additivity of independent domination counts across complete joins of nonempty finite graphs. -/
theorem indepDominationCount_join [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (G.join H).indepDominationCount k =
      G.indepDominationCount k + H.indepDominationCount k := by
  refine Int.natCast_inj.mp ?_
  simpa [coeff_indepDominationPolynomial, Polynomial.coeff_add] using
    congrArg (fun p : Polynomial ℤ ↦ p.coeff k) (G.indepDominationPolynomial_join H)

/-- The independence number of a complete join of finite graphs is `max G.indepNum H.indepNum`. -/
theorem indepNum_join [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepNum = max G.indepNum H.indepNum := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  by_cases hV : Nonempty V
  · by_cases hW : Nonempty W
    · rw [← natDegree_indepDominationPolynomial, indepDominationPolynomial_join]
      set n := max G.indepNum H.indepNum
      refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le (G.natDegree_indepDominationPolynomial.le.trans (le_max_left _ _))
            (H.natDegree_indepDominationPolynomial.le.trans (le_max_right _ _)))
      · rw [Polynomial.coeff_add, coeff_indepDominationPolynomial,
          coeff_indepDominationPolynomial]
        rcases le_total G.indepNum H.indepNum with hle | hle
        · have hn : n = H.indepNum := max_eq_right hle
          rw [hn]
          have hpos : (0 : ℤ) < (H.indepDominationCount H.indepNum : ℤ) :=
            Nat.cast_pos.mpr H.indepDominationCount_indepNum_pos
          have hnonneg : (0 : ℤ) ≤ (G.indepDominationCount H.indepNum : ℤ) := Nat.cast_nonneg _
          omega
        · have hn : n = G.indepNum := max_eq_left hle
          rw [hn]
          have hpos : (0 : ℤ) < (G.indepDominationCount G.indepNum : ℤ) :=
            Nat.cast_pos.mpr G.indepDominationCount_indepNum_pos
          have hnonneg : (0 : ℤ) ≤ (H.indepDominationCount G.indepNum : ℤ) := Nat.cast_nonneg _
          omega
    · have hWEmp : IsEmpty W := not_nonempty_iff.mp hW
      have hH0 : H.indepNum = 0 := Nat.eq_zero_of_le_zero
        (H.indepNum_le_card.trans_eq Fintype.card_eq_zero)
      rw [← natDegree_indepDominationPolynomial,
        (Iso.joinOfIsEmptyRight G H).indepDominationPolynomial_eq,
        natDegree_indepDominationPolynomial, hH0, Nat.max_zero]
  · have hVEmp : IsEmpty V := not_nonempty_iff.mp hV
    have hG0 : G.indepNum = 0 := Nat.eq_zero_of_le_zero
      (G.indepNum_le_card.trans_eq Fintype.card_eq_zero)
    rw [← natDegree_indepDominationPolynomial,
      (Iso.joinOfIsEmptyLeft G H).indepDominationPolynomial_eq,
      natDegree_indepDominationPolynomial, hG0, Nat.zero_max]

/-- When `V` is empty, `(G.join H).indepDominationPolynomial = H.indepDominationPolynomial`. -/
@[simp]
lemma indepDominationPolynomial_join_of_isEmpty_left [Fintype V] [IsEmpty V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepDominationPolynomial = H.indepDominationPolynomial :=
  (Iso.joinOfIsEmptyLeft G H).indepDominationPolynomial_eq

/-- When `W` is empty, `(G.join H).indepDominationPolynomial = G.indepDominationPolynomial`. -/
@[simp]
lemma indepDominationPolynomial_join_of_isEmpty_right [Fintype V] [Fintype W] [IsEmpty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).indepDominationPolynomial = G.indepDominationPolynomial :=
  (Iso.joinOfIsEmptyRight G H).indepDominationPolynomial_eq

end Join

/-! ### 5. Closed Forms, Sharpness Witnesses, and Path-Graph Benchmarks -/

section ClosedForms

variable {V W : Type*}

/-- Every graph on a `Unique` vertex type has independent domination polynomial `X`. -/
@[simp]
theorem indepDominationPolynomial_of_unique [Unique V] (G : SimpleGraph V) :
    G.indepDominationPolynomial = Polynomial.X := by
  have huniv : G.indepDominatingFinsets = {Finset.univ} := by
    ext S
    rw [mem_indepDominatingFinsets, Finset.mem_singleton]
    refine ⟨fun hS ↦ Finset.eq_univ_iff_forall.mpr fun u ↦ ?_, fun hS ↦ ?_⟩
    · obtain rfl := Subsingleton.elim u default
      by_contra hu
      have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hu (Subsingleton.elim x default ▸ hx)
      rw [hempty, Finset.coe_empty, isIndepDominatingSet_empty_iff] at hS
      exact not_isEmpty_of_nonempty V hS
    · subst hS
      rw [Finset.coe_univ, isIndepDominatingSet_iff]
      exact ⟨fun a _ b _ hab _ ↦ hab (Subsingleton.elim a b), G.isDominatingSet_univ⟩
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets, huniv, Finset.sum_singleton,
    Finset.card_univ, Fintype.card_unique, pow_one]

/-- The independent domination polynomial of an edgeless finite graph `(⊥ : SimpleGraph V)` is
`X ^ Fintype.card V`. -/
@[simp]
theorem indepDominationPolynomial_bot [Fintype V] :
    (⊥ : SimpleGraph V).indepDominationPolynomial = Polynomial.X ^ Fintype.card V := by
  have hbot : (⊥ : SimpleGraph V).indepDominatingFinsets = {Finset.univ} := by
    ext S
    rw [mem_indepDominatingFinsets, Finset.mem_singleton, Finset.eq_univ_iff_forall]
    refine ⟨fun hS u ↦ by_contra fun hu ↦ ?_, fun hS ↦ ?_⟩
    · obtain ⟨v, _, hadj⟩ :=
        ((⊥ : SimpleGraph V).isDominatingSet_iff.mp hS.isDominatingSet u).resolve_left hu
      exact (bot_adj u v).mp hadj
    · have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hS
      rw [huniv, Finset.coe_univ, isIndepDominatingSet_univ_iff]
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets, hbot, Finset.sum_singleton,
    Finset.card_univ]

/-- The independent domination polynomial of a nonempty finite complete graph
`(⊤ : SimpleGraph V)` is `(|V| : ℤ) * X`. -/
@[simp]
theorem indepDominationPolynomial_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).indepDominationPolynomial =
      Polynomial.C (Fintype.card V : ℤ) * Polynomial.X := by
  classical
  let emb : V ↪ Finset V := ⟨fun v ↦ {v}, Finset.singleton_injective⟩
  have htop : (⊤ : SimpleGraph V).indepDominatingFinsets = (Finset.univ : Finset V).map emb := by
    ext S
    simp only [mem_indepDominatingFinsets, Finset.mem_map, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hS
      have hle : S.card ≤ 1 := by
        by_contra! hgt
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
        exact hS.isIndepSet ha hb hab ((top_adj a b).mpr hab)
      have hpos : 0 < S.card := Finset.card_pos.mpr <| by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.coe_empty, isIndepDominatingSet_empty_iff] at hS
        exact not_isEmpty_of_nonempty V hS
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (le_antisymm hle hpos)
      exact ⟨v, hv.symm⟩
    · rintro ⟨v, rfl⟩
      rw [Finset.coe_singleton, isIndepDominatingSet_singleton_iff]
      exact closedNeighborSet_top v
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets, htop, Finset.sum_map]
  simp only [emb, Function.Embedding.coeFn_mk, Finset.card_singleton, pow_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Polynomial.C_eq_natCast]

private lemma bot_join_bot_eq_completeBipartiteGraph :
    (⊥ : SimpleGraph V).join (⊥ : SimpleGraph W) = completeBipartiteGraph V W := by
  ext (u | w) (u' | w') <;> simp

/-- For nonempty finite parts `V` and `W`, the independent domination number of
`completeBipartiteGraph V W` is `min (Nat.card V) (Nat.card W)`. -/
theorem indepDominationNumber_completeBipartiteGraph [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).indepDominationNumber = min (Nat.card V) (Nat.card W) := by
  rw [← bot_join_bot_eq_completeBipartiteGraph, indepDominationNumber_join,
    indepDominationNumber_bot, indepDominationNumber_bot]

/-- **Independent domination polynomial of a complete bipartite graph**: for nonempty finite parts
`V` and `W`, $D_i(K_{V, W}, x) = x^{|V|} + x^{|W|}$. -/
theorem indepDominationPolynomial_completeBipartiteGraph [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).indepDominationPolynomial =
      Polynomial.X ^ Fintype.card V + Polynomial.X ^ Fintype.card W := by
  rw [← bot_join_bot_eq_completeBipartiteGraph, indepDominationPolynomial_join,
    indepDominationPolynomial_bot, indepDominationPolynomial_bot]

/-- Boundary evaluation on an empty left factor:
`((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).indepDominationPolynomial = 2 * X`. -/
theorem indepDominationPolynomial_join_bot_empty_top_fin_two :
    ((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).indepDominationPolynomial =
      2 * Polynomial.X := by
  rw [indepDominationPolynomial_join_of_isEmpty_left, indepDominationPolynomial_top,
    Fintype.card_fin]
  simp

/-- Sharpness witness for `[Nonempty V]` in `SimpleGraph.indepDominationPolynomial_join`:
on `(⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))`, the join has independent domination
polynomial `2 * X`, whereas `D_i(⊥, X) + D_i(K_2, X) = 1 + 2 * X`. -/
theorem indepDominationPolynomial_join_bot_empty_top_fin_two_ne :
    ((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).indepDominationPolynomial ≠
      (⊥ : SimpleGraph Empty).indepDominationPolynomial +
        (⊤ : SimpleGraph (Fin 2)).indepDominationPolynomial := by
  rw [indepDominationPolynomial_join_bot_empty_top_fin_two, indepDominationPolynomial_of_isEmpty,
    indepDominationPolynomial_top, Fintype.card_fin]
  intro heq
  have h0 := congrArg (Polynomial.eval 0) heq
  simp at h0

/-- Sharpness witness for `[Nonempty V]` in `SimpleGraph.indepDominationNumber_join`:
on `(⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))`, the independent domination number is
`1`, whereas `min 0 1 = 0`. -/
theorem indepDominationNumber_join_bot_empty_top_fin_two_ne :
    ((⊥ : SimpleGraph Empty).join (⊤ : SimpleGraph (Fin 2))).indepDominationNumber ≠
      min (⊥ : SimpleGraph Empty).indepDominationNumber
        (⊤ : SimpleGraph (Fin 2)).indepDominationNumber := by
  rw [indepDominationNumber_join_of_isEmpty_left,
    (⊥ : SimpleGraph Empty).indepDominationNumber_of_isEmpty,
    indepDominationNumber_top (V := Fin 2)]
  decide

/-- Concrete benchmark on the $3$-vertex path $P_3$:
$D_i(P_3, x) = x + x^2$, reflecting $i_{\mathrm{dom}}(P_3) = 1 < 2 = \alpha(P_3)$. -/
theorem indepDominationPolynomial_pathGraph_three :
    (pathGraph 3).indepDominationPolynomial = Polynomial.X + Polynomial.X ^ 2 := by
  have hset : (pathGraph 3).indepDominatingFinsets = {{1}, {0, 2}} := by
    ext S
    rw [mem_indepDominatingFinsets]
    revert S
    decide
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets, hset,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc1 : ({1} : Finset (Fin 3)).card = 1 := by decide
  have hc2 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [hc1, hc2, pow_one]

/-- Concrete benchmark on the $4$-vertex path $P_4$:
$D_i(P_4, x) = 3 x^2$, reflecting the three maximal independent sets $\{0, 2\}$, $\{0, 3\}$, and
$\{1, 3\}$. -/
theorem indepDominationPolynomial_pathGraph_four :
    (pathGraph 4).indepDominationPolynomial = 3 * Polynomial.X ^ 2 := by
  rw [indepDominationPolynomial_eq_sum_indepDominatingFinsets,
    indepDominatingFinsets_pathGraph_four, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc02 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
  have hc03 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  have hc13 : ({1, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [hc02, hc03, hc13]
  ring

end ClosedForms

end SimpleGraph
