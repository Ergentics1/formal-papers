module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Lattice

/-!
# Sorted Vectors, Ordered Weighted Averaging (OWA) Operators, and Orness

Reusable optimization infrastructure for nondecreasing rearrangements of real vectors,
Ordered Weighted Averaging (OWA) operators with simplex and fair (nonincreasing) weights,
their variational min–max characterization, concavity, continuity, monotonicity, orness index,
and canonical fair OWA weight families (average, minimum, $k$-average, $\theta$-min-average,
Gini, and harmonic).

## Main definitions

- `PaperLib.Optimization.sortedVec`: nondecreasing rearrangement of `W : Fin p → ℝ`.
- `PaperLib.Optimization.IsSimplexWeights`: nonnegative simplex weight predicate (`0 ≤ lam j`,
  `∑ j, lam j = 1`).
- `PaperLib.Optimization.IsFairOwaWeights`: simplex and nonincreasing (`Antitone lam`) weight
  predicate.
- `PaperLib.Optimization.owaOp`: ordered weighted averaging operator `∑ j, lam j * sortedVec W j`.
- `PaperLib.Optimization.orness`: Yager's orness index of a weight vector.
- `PaperLib.Optimization.avgOwaWeights`, `PaperLib.Optimization.minOwaWeights`,
  `PaperLib.Optimization.kAvgOwaWeights`, `PaperLib.Optimization.minAvgOwaWeights`,
  `PaperLib.Optimization.giniOwaWeights`, `PaperLib.Optimization.harmonicNumber`,
  `PaperLib.Optimization.harmonicOwaWeights`: canonical fair OWA weight families.

## Main results

- **Sorted vectors**: `PaperLib.Optimization.monotone_sortedVec`,
  `PaperLib.Optimization.sortedVec_comp_perm`, `PaperLib.Optimization.sortedVec_mono`,
  `PaperLib.Optimization.sum_sortedVec`.
- **OWA operator**: `PaperLib.Optimization.owaOp_comp_perm`,
  `PaperLib.Optimization.owaOp_eq_inf_perm`, `PaperLib.Optimization.concaveOn_owaOp`,
  `PaperLib.Optimization.continuous_owaOp`, `PaperLib.Optimization.min_le_owaOp`,
  `PaperLib.Optimization.owaOp_le_max`.
- **Orness and canonical families**: `PaperLib.Optimization.orness_nonneg`,
  `PaperLib.Optimization.orness_le_one`, and fairness, operator, and exact orness theorems for
  each canonical weight family.

## References

- Ronald R. Yager, *On ordered weighted averaging aggregation operators in multicriteria
  decisionmaking*, IEEE Trans. Systems, Man, and Cybernetics 18 (1988), 183–190.
- Włodzimierz Ogryczak, Hanan Luss, Michał Pióro, Dritan Nace, Artur Tomaszewski,
  *Fair Optimization and Networks: A Survey*, Journal of Applied Mathematics (2014), 612018.
-/

public section

namespace PaperLib.Optimization

/-! ### Sorted vectors (order statistics) -/

section SortedVec

/-- The nondecreasing rearrangement `W ∘ Tuple.sort W` of a real vector `W : Fin p → ℝ`. -/
noncomputable def sortedVec {p : ℕ} (W : Fin p → ℝ) : Fin p → ℝ :=
  W ∘ Tuple.sort W

/-- Definitional equality for `PaperLib.Optimization.sortedVec`. -/
lemma sortedVec_def {p : ℕ} (W : Fin p → ℝ) :
    sortedVec W = W ∘ Tuple.sort W := by
  rw [sortedVec]

/-- The nondecreasing rearrangement `sortedVec W` is monotone nondecreasing. -/
theorem monotone_sortedVec {p : ℕ} (W : Fin p → ℝ) : Monotone (sortedVec W) :=
  Tuple.monotone_sort W

/-- Applying a coordinate permutation does not change `sortedVec W`. -/
@[simp, grind =] theorem sortedVec_comp_perm {p : ℕ} (W : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    sortedVec (W ∘ σ) = sortedVec W :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

/-- If `W` is already nondecreasing, then `sortedVec W = W`. -/
theorem sortedVec_eq_self_of_monotone {p : ℕ} {W : Fin p → ℝ} (hW : Monotone W) :
    sortedVec W = W := by
  have h := Tuple.comp_sort_eq_comp_iff_monotone (f := W) (σ := Equiv.refl (Fin p))
  exact (h.mpr hW).symm

/-- The sorted rearrangement of a constant vector is the same constant vector. -/
@[simp] theorem sortedVec_const {p : ℕ} (c : ℝ) :
    sortedVec (fun _ : Fin p ↦ c) = fun _ : Fin p ↦ c :=
  sortedVec_eq_self_of_monotone monotone_const

/-- Nonnegative scalar multiplication commutes with `sortedVec`. -/
theorem sortedVec_smul {p : ℕ} {t : ℝ} (ht : 0 ≤ t) (W : Fin p → ℝ) :
    sortedVec (t • W) = t • sortedVec W := by
  have hmono : Monotone ((t • W) ∘ Tuple.sort W) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left (monotone_sortedVec W hij) ht
  exact ((Tuple.comp_sort_eq_comp_iff_monotone (f := t • W) (σ := Tuple.sort W)).mpr hmono).symm

private lemma card_filter_sortedVec_le {p : ℕ} (W : Fin p → ℝ) (a : ℝ) :
    (Finset.univ.filter fun i : Fin p ↦ sortedVec W i ≤ a).card =
      (Finset.univ.filter fun i : Fin p ↦ W i ≤ a).card := by
  classical
  refine Finset.card_bij (fun i _ ↦ Tuple.sort W i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, hi.2⟩
  · intro i₁ _ i₂ _ heq
    exact (Tuple.sort W).injective heq
  · intro k hk
    rw [Finset.mem_filter] at hk
    refine ⟨(Tuple.sort W).symm k, ?_, (Tuple.sort W).apply_symm_apply k⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [sortedVec, Function.comp_apply, Equiv.apply_symm_apply] using hk.2

/-- Coordinatewise order on vectors is preserved by `sortedVec`. -/
theorem sortedVec_mono {p : ℕ} {W W' : Fin p → ℝ} (h : ∀ j, W j ≤ W' j) :
    ∀ j, sortedVec W j ≤ sortedVec W' j := by
  classical
  intro j
  have hcard_le :
      (Finset.univ.filter fun i : Fin p ↦ sortedVec W' i ≤ sortedVec W' j).card ≤
      (Finset.univ.filter fun i : Fin p ↦ sortedVec W i ≤ sortedVec W' j).card := by
    rw [card_filter_sortedVec_le W', card_filter_sortedVec_le W]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (h i).trans hi
  have hj_lt :
      (j : ℕ) < (Finset.univ.filter fun i : Fin p ↦ sortedVec W' i ≤ sortedVec W' j).card :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_sortedVec W')).mpr le_rfl
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (monotone_sortedVec W)).mp
    (hj_lt.trans_le hcard_le)

/-- Composing with a strictly increasing function on a set containing the range of `W`
commutes with `sortedVec`. -/
theorem sortedVec_comp_strictMonoOn {p : ℕ} {g : ℝ → ℝ} {s : Set ℝ}
    (hg : StrictMonoOn g s) {W : Fin p → ℝ} (hW : ∀ j, W j ∈ s) :
    sortedVec (g ∘ W) = g ∘ sortedVec W := by
  have hmono : Monotone ((g ∘ W) ∘ Tuple.sort W) := by
    intro i j hij
    exact hg.monotoneOn (hW (Tuple.sort W i)) (hW (Tuple.sort W j)) (monotone_sortedVec W hij)
  exact ((Tuple.comp_sort_eq_comp_iff_monotone (f := g ∘ W) (σ := Tuple.sort W)).mpr hmono).symm

/-- Summing the entries of `sortedVec W` equals summing the entries of `W`. -/
@[simp, grind =] theorem sum_sortedVec {p : ℕ} (W : Fin p → ℝ) :
    ∑ j, sortedVec W j = ∑ j, W j :=
  Equiv.sum_comp (Tuple.sort W) W

/-- The first coordinate of `sortedVec W` equals the minimum entry of `W`. -/
theorem sortedVec_zero_eq_inf' {p : ℕ} [NeZero p] (W : Fin p → ℝ) :
    sortedVec W 0 = Finset.univ.inf' Finset.univ_nonempty W := by
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty W fun j _ ↦ ?_
    have h0 : (0 : Fin p) ≤ (Tuple.sort W).symm j := Fin.zero_le _
    simpa only [sortedVec, Function.comp_apply, Equiv.apply_symm_apply] using
      monotone_sortedVec W h0
  · exact Finset.inf'_le W (Finset.mem_univ (Tuple.sort W 0))

/-- Every coordinate of `sortedVec W` is bounded below by the minimum entry of `W`. -/
theorem inf'_le_sortedVec {p : ℕ} [NeZero p] (W : Fin p → ℝ) (j : Fin p) :
    Finset.univ.inf' Finset.univ_nonempty W ≤ sortedVec W j :=
  Finset.inf'_le W (Finset.mem_univ (Tuple.sort W j))

/-- Every coordinate of `sortedVec W` is bounded above by the maximum entry of `W`. -/
theorem sortedVec_le_sup' {p : ℕ} [NeZero p] (W : Fin p → ℝ) (j : Fin p) :
    sortedVec W j ≤ Finset.univ.sup' Finset.univ_nonempty W :=
  Finset.le_sup' W (Finset.mem_univ (Tuple.sort W j))

end SortedVec

/-! ### Simplex and fair OWA weight vectors -/

section WeightPredicates

/-- A weight vector `lam : Fin p → ℝ` is a simplex weight vector if every coordinate is
nonnegative and the coordinates sum to `1`. -/
@[expose] def IsSimplexWeights {p : ℕ} (lam : Fin p → ℝ) : Prop :=
  (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1

/-- Definitional equality for `PaperLib.Optimization.IsSimplexWeights`. -/
lemma isSimplexWeights_def {p : ℕ} (lam : Fin p → ℝ) :
    IsSimplexWeights lam = ((∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1) := rfl

/-- Characterization of `PaperLib.Optimization.IsSimplexWeights`. -/
@[grind =] lemma isSimplexWeights_iff {p : ℕ} (lam : Fin p → ℝ) :
    IsSimplexWeights lam ↔ (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j = 1 := Iff.rfl

namespace IsSimplexWeights

/-- Every coordinate of a simplex weight vector is nonnegative. -/
theorem nonneg {p : ℕ} {lam : Fin p → ℝ} (h : IsSimplexWeights lam) (j : Fin p) :
    0 ≤ lam j :=
  h.1 j

/-- The coordinates of a simplex weight vector sum to `1`. -/
theorem sum_eq {p : ℕ} {lam : Fin p → ℝ} (h : IsSimplexWeights lam) :
    ∑ j, lam j = 1 :=
  h.2

/-- Every coordinate of a simplex weight vector is at most `1`. -/
theorem le_one {p : ℕ} {lam : Fin p → ℝ} (h : IsSimplexWeights lam) (j : Fin p) :
    lam j ≤ 1 := by
  calc lam j ≤ ∑ k : Fin p, lam k :=
        Finset.single_le_sum (fun k _ ↦ h.nonneg k) (Finset.mem_univ j)
    _ = 1 := h.sum_eq

/-- Any dimension carrying simplex weights is strictly positive (`0 < p`). -/
theorem pos_card {p : ℕ} {lam : Fin p → ℝ} (h : IsSimplexWeights lam) : 0 < p := by
  by_contra hp
  have hp0 : p = 0 := Nat.eq_zero_of_not_pos hp
  subst hp0
  have hsum := h.sum_eq
  simp at hsum

end IsSimplexWeights

/-- A weight vector `lam : Fin p → ℝ` is a fair OWA weight vector if it is a simplex weight
vector and nonincreasing (`Antitone lam`). -/
@[expose] def IsFairOwaWeights {p : ℕ} (lam : Fin p → ℝ) : Prop :=
  IsSimplexWeights lam ∧ Antitone lam

/-- Definitional equality for `PaperLib.Optimization.IsFairOwaWeights`. -/
lemma isFairOwaWeights_def {p : ℕ} (lam : Fin p → ℝ) :
    IsFairOwaWeights lam = (IsSimplexWeights lam ∧ Antitone lam) := rfl

/-- Characterization of `PaperLib.Optimization.IsFairOwaWeights`. -/
@[grind =] lemma isFairOwaWeights_iff {p : ℕ} (lam : Fin p → ℝ) :
    IsFairOwaWeights lam ↔ IsSimplexWeights lam ∧ Antitone lam := Iff.rfl

/-- Nonnegativity of every coordinate of a fair OWA weight vector. -/
lemma IsFairOwaWeights.nonneg {p : ℕ} {lam : Fin p → ℝ} (h : IsFairOwaWeights lam) (j : Fin p) :
    0 ≤ lam j :=
  h.1.1 j

/-- Normalization of a fair OWA weight vector: its coordinates sum to `1`. -/
lemma IsFairOwaWeights.sum_eq_one {p : ℕ} {lam : Fin p → ℝ} (h : IsFairOwaWeights lam) :
    ∑ j, lam j = 1 :=
  h.1.2

/-- Nonincreasing monotonicity of a fair OWA weight vector. -/
lemma IsFairOwaWeights.antitone {p : ℕ} {lam : Fin p → ℝ} (h : IsFairOwaWeights lam) :
    Antitone lam :=
  h.2

end WeightPredicates

/-! ### Ordered Weighted Averaging (OWA) operator -/

section OwaOp

/-- The Ordered Weighted Averaging (OWA) operator `∑ j, lam j * sortedVec W j` with weight
vector `lam` applied to `W : Fin p → ℝ`. -/
noncomputable def owaOp {p : ℕ} (lam W : Fin p → ℝ) : ℝ :=
  ∑ j, lam j * sortedVec W j

/-- Definitional equality for `PaperLib.Optimization.owaOp`. -/
lemma owaOp_def {p : ℕ} (lam W : Fin p → ℝ) :
    owaOp lam W = ∑ j, lam j * sortedVec W j := by
  rw [owaOp]

/-- Symmetry of `owaOp`: permuting coordinates of `W` leaves `owaOp lam W` unchanged. -/
@[simp, grind =] theorem owaOp_comp_perm {p : ℕ} (lam W : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    owaOp lam (W ∘ σ) = owaOp lam W := by
  simp only [owaOp_def, sortedVec_comp_perm]

/-- For a nondecreasing vector `W`, `owaOp lam W` equals the direct inner product
`∑ j, lam j * W j`. -/
theorem owaOp_eq_sum_of_monotone {p : ℕ} (lam : Fin p → ℝ) {W : Fin p → ℝ} (hW : Monotone W) :
    owaOp lam W = ∑ j, lam j * W j := by
  simp only [owaOp_def, sortedVec_eq_self_of_monotone hW]

/-- Constant preservation: if `∑ j, lam j = 1`, then `owaOp lam (fun _ ↦ c) = c`. -/
theorem owaOp_const {p : ℕ} {lam : Fin p → ℝ} (hsum : ∑ j, lam j = 1) (c : ℝ) :
    owaOp lam (fun _ ↦ c) = c := by
  simp only [owaOp_def, sortedVec_const, ← Finset.sum_mul, hsum, one_mul]

/-- Positive homogeneity of `owaOp` for nonnegative scalars `t ≥ 0`. -/
theorem owaOp_smul {p : ℕ} (lam : Fin p → ℝ) {t : ℝ} (ht : 0 ≤ t) (W : Fin p → ℝ) :
    owaOp lam (t • W) = t * owaOp lam W := by
  simp only [owaOp_def, sortedVec_smul ht, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Pareto monotonicity of `owaOp`: nonnegative weights preserve coordinatewise inequalities. -/
theorem owaOp_mono {p : ℕ} {lam W W' : Fin p → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hW : ∀ j, W j ≤ W' j) :
    owaOp lam W ≤ owaOp lam W' := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (sortedVec_mono hW j) (hlam j)

/-- Rearrangement lower bound: for nonincreasing weights `lam`, `owaOp lam W` is at most
`∑ j, lam j * W (σ j)` for every permutation `σ`. -/
theorem owaOp_le_sum_comp_perm {p : ℕ} {lam : Fin p → ℝ} (hanti : Antitone lam)
    (W : Fin p → ℝ) (σ : Equiv.Perm (Fin p)) :
    owaOp lam W ≤ ∑ j, lam j * W (σ j) := by
  have hav : Antivary lam (sortedVec W) := hanti.antivary (monotone_sortedVec W)
  have hrearr := hav.sum_mul_le_sum_mul_comp_perm (σ := σ.trans (Tuple.sort W).symm)
  simpa only [owaOp_def, sortedVec, Function.comp_apply, Equiv.trans_apply,
    Equiv.apply_symm_apply] using hrearr

/-- Min–max variational characterization of `owaOp` for nonincreasing weights: `owaOp lam W`
is the minimum over all permutations `σ : Equiv.Perm (Fin p)` of `∑ j, lam j * W (σ j)`. -/
theorem owaOp_eq_inf_perm {p : ℕ} {lam : Fin p → ℝ} (hanti : Antitone lam)
    (W : Fin p → ℝ) :
    owaOp lam W =
      Finset.univ.inf' Finset.univ_nonempty
        (fun σ : Equiv.Perm (Fin p) ↦ ∑ j, lam j * W (σ j)) := by
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun σ _ ↦ owaOp_le_sum_comp_perm hanti W σ
  · exact Finset.inf'_le (fun σ : Equiv.Perm (Fin p) ↦ ∑ j, lam j * W (σ j))
      (Finset.mem_univ (Tuple.sort W))

private lemma concaveOn_finset_inf' {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} (ht : t.Nonempty) {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConcaveOn ℝ s (f i)) :
    ConcaveOn ℝ s (fun x ↦ t.inf' ht (fun i ↦ f i x)) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine Finset.le_inf' ht (fun i ↦ f i (a • x + b • y)) fun i hi ↦ ?_
  calc
    a • t.inf' ht (fun j ↦ f j x) + b • t.inf' ht (fun j ↦ f j y)
      ≤ a • f i x + b • f i y :=
        add_le_add
          (smul_le_smul_of_nonneg_left (Finset.inf'_le (fun j ↦ f j x) hi) ha)
          (smul_le_smul_of_nonneg_left (Finset.inf'_le (fun j ↦ f j y) hi) hb)
    _ ≤ f i (a • x + b • y) := (hf i hi).2 hx hy ha hb hab

/-- Concavity of `owaOp lam` on `Set.univ` for any nonincreasing weight vector `lam`. -/
theorem concaveOn_owaOp {p : ℕ} {lam : Fin p → ℝ} (hanti : Antitone lam) :
    ConcaveOn ℝ Set.univ (owaOp lam) := by
  have heq :
      owaOp lam = fun W : Fin p → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun σ : Equiv.Perm (Fin p) ↦ ∑ j, lam j * W (σ j)) :=
    funext (owaOp_eq_inf_perm hanti)
  rw [heq]
  refine concaveOn_finset_inf' convex_univ Finset.univ_nonempty fun σ _ ↦ ?_
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun j _ ↦ by ring).le

/-- Continuity of `owaOp lam` on `Fin p → ℝ` for any nonincreasing weight vector `lam`. -/
theorem continuous_owaOp {p : ℕ} {lam : Fin p → ℝ} (hanti : Antitone lam) :
    Continuous (owaOp lam) := by
  have heq :
      owaOp lam = fun W : Fin p → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty
          (fun σ : Equiv.Perm (Fin p) ↦ ∑ j, lam j * W (σ j)) :=
    funext (owaOp_eq_inf_perm hanti)
  rw [heq]
  refine Continuous.finset_inf'_apply Finset.univ_nonempty fun σ _ ↦ ?_
  fun_prop

/-- Lower bound: for simplex weights, `min_j W j ≤ owaOp lam W`. -/
theorem min_le_owaOp {p : ℕ} [NeZero p] {lam : Fin p → ℝ}
    (hlam : IsSimplexWeights lam) (W : Fin p → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty W ≤ owaOp lam W := by
  calc
    Finset.univ.inf' Finset.univ_nonempty W
      = (∑ j, lam j) * Finset.univ.inf' Finset.univ_nonempty W := by rw [hlam.2, one_mul]
    _ = ∑ j, lam j * Finset.univ.inf' Finset.univ_nonempty W := Finset.sum_mul ..
    _ ≤ ∑ j, lam j * sortedVec W j :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (inf'_le_sortedVec W j) (hlam.1 j)
    _ = owaOp lam W := rfl

/-- Upper bound: for simplex weights, `owaOp lam W ≤ max_j W j`. -/
theorem owaOp_le_max {p : ℕ} [NeZero p] {lam : Fin p → ℝ}
    (hlam : IsSimplexWeights lam) (W : Fin p → ℝ) :
    owaOp lam W ≤ Finset.univ.sup' Finset.univ_nonempty W := by
  calc
    owaOp lam W = ∑ j, lam j * sortedVec W j := rfl
    _ ≤ ∑ j, lam j * Finset.univ.sup' Finset.univ_nonempty W :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (sortedVec_le_sup' W j) (hlam.1 j)
    _ = (∑ j, lam j) * Finset.univ.sup' Finset.univ_nonempty W := (Finset.sum_mul ..).symm
    _ = Finset.univ.sup' Finset.univ_nonempty W := by rw [hlam.2, one_mul]

end OwaOp

/-! ### Orness index -/

section Orness

/-- Yager's orness degree `∑ j, (j / (p - 1)) * lam j` of a weight vector `lam : Fin p → ℝ`
under 0-based nondecreasing sorting (`j = 0` corresponds to `min` with coefficient `0`, and
`j = p - 1` corresponds to `max` with coefficient `1`). -/
noncomputable def orness {p : ℕ} (lam : Fin p → ℝ) : ℝ :=
  ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * lam j

/-- Definitional equality for `PaperLib.Optimization.orness`. -/
lemma orness_def {p : ℕ} (lam : Fin p → ℝ) :
    orness lam = ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * lam j := by
  rw [orness]

/-- Nonnegativity of `orness lam` for `2 ≤ p` and simplex weights `lam`. -/
theorem orness_nonneg {p : ℕ} (hp : 2 ≤ p) {lam : Fin p → ℝ} (hlam : IsSimplexWeights lam) :
    0 ≤ orness lam := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ (hlam.1 j)
  exact div_nonneg (Nat.cast_nonneg _) hp1.le

/-- Upper bound `orness lam ≤ 1` for `2 ≤ p` and simplex weights `lam`. -/
theorem orness_le_one {p : ℕ} (hp : 2 ≤ p) {lam : Fin p → ℝ} (hlam : IsSimplexWeights lam) :
    orness lam ≤ 1 := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  calc
    orness lam
      = ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * lam j := rfl
    _ ≤ ∑ j : Fin p, 1 * lam j := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hlam.1 j)
        rw [div_le_one hp1]
        have hj : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
        linarith
    _ = 1 := by simp [hlam.2]

end Orness

/-! ### Canonical fair OWA weight families -/

section CanonicalFamilies

private lemma sum_fin_cast (p : ℕ) :
    ∑ j : Fin p, (j : ℝ) = (p : ℝ) * ((p : ℝ) - 1) / 2 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    push_cast
    ring

private lemma sum_fin_sq_cast (p : ℕ) :
    ∑ j : Fin p, ((j : ℝ) ^ 2) = (p : ℝ) * ((p : ℝ) - 1) * (2 * (p : ℝ) - 1) / 6 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [ih]
    push_cast
    ring

private lemma sum_range_cast (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The uniform (average) OWA weight vector `fun _ ↦ p⁻¹`. -/
noncomputable def avgOwaWeights (p : ℕ) : Fin p → ℝ :=
  fun _ ↦ (p : ℝ)⁻¹

/-- Definitional equality for `PaperLib.Optimization.avgOwaWeights`. -/
lemma avgOwaWeights_def (p : ℕ) :
    avgOwaWeights p = fun _ : Fin p ↦ (p : ℝ)⁻¹ := by
  unfold avgOwaWeights; rfl

@[simp, grind =] lemma avgOwaWeights_apply (p : ℕ) (j : Fin p) :
    avgOwaWeights p j = (p : ℝ)⁻¹ := by
  rw [avgOwaWeights_def]

/-- For `1 ≤ p`, `avgOwaWeights p` is a fair OWA weight vector. -/
theorem isFairOwaWeights_avgOwaWeights {p : ℕ} (hp : 1 ≤ p) :
    IsFairOwaWeights (avgOwaWeights p) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩, antitone_const⟩
  simp [avgOwaWeights, hp0]

/-- The average OWA operator equals `p⁻¹ * ∑ j, W j`. -/
theorem owaOp_avgOwaWeights {p : ℕ} (W : Fin p → ℝ) :
    owaOp (avgOwaWeights p) W = (p : ℝ)⁻¹ * ∑ j, W j := by
  rw [owaOp_def, ← sum_sortedVec W, Finset.mul_sum]
  rfl

/-- For `2 ≤ p`, the orness of `avgOwaWeights p` is `1 / 2`. -/
theorem orness_avgOwaWeights {p : ℕ} (hp : 2 ≤ p) :
    orness (avgOwaWeights p) = 1 / 2 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  rw [orness_def]
  simp only [avgOwaWeights_apply]
  have hsum :
      ∑ j : Fin p, (j : ℝ) / ((p : ℝ) - 1) * (p : ℝ)⁻¹ =
      (∑ j : Fin p, (j : ℝ)) / (((p : ℝ) - 1) * (p : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  rw [hsum, sum_fin_cast]
  field_simp

/-- The Rawlsian (minimum) OWA weight vector putting weight `1` on index `0` and `0` elsewhere. -/
def minOwaWeights (p : ℕ) : Fin p → ℝ :=
  fun j ↦ if (j : ℕ) = 0 then 1 else 0

/-- Definitional equality for `PaperLib.Optimization.minOwaWeights`. -/
lemma minOwaWeights_def (p : ℕ) :
    minOwaWeights p = fun j : Fin p ↦ if (j : ℕ) = 0 then 1 else 0 := by
  unfold minOwaWeights; rfl

@[simp, grind =] lemma minOwaWeights_apply (p : ℕ) (j : Fin p) :
    minOwaWeights p j = if (j : ℕ) = 0 then 1 else 0 := by
  rw [minOwaWeights_def]

/-- For `1 ≤ p`, `minOwaWeights p` is a fair OWA weight vector. -/
theorem isFairOwaWeights_minOwaWeights {p : ℕ} (hp : 1 ≤ p) :
    IsFairOwaWeights (minOwaWeights p) := by
  have : NeZero p := ⟨by omega⟩
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [minOwaWeights_apply]
    split_ifs <;> norm_num
  · have hsum :
        ∑ j : Fin p, minOwaWeights p j =
        ∑ j : Fin p, (if j = 0 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [minOwaWeights_apply, Fin.ext_iff, Fin.val_zero]
    rw [hsum]
    simp
  · intro i j hij
    simp only [minOwaWeights_apply]
    split_ifs with hj hi
    · exact le_rfl
    · exfalso
      have : (i : ℕ) ≤ (j : ℕ) := hij
      omega
    · exact zero_le_one
    · exact le_rfl

/-- The minimum OWA operator equals `min_j W j`. -/
theorem owaOp_minOwaWeights {p : ℕ} [NeZero p] (W : Fin p → ℝ) :
    owaOp (minOwaWeights p) W = Finset.univ.inf' Finset.univ_nonempty W := by
  rw [owaOp_def, ← sortedVec_zero_eq_inf']
  have hsum :
      ∑ j : Fin p, minOwaWeights p j * sortedVec W j =
      ∑ j : Fin p, (if j = 0 then sortedVec W j else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [minOwaWeights_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp
  rw [hsum]
  simp

/-- For `2 ≤ p`, the orness of `minOwaWeights p` is `0`. -/
theorem orness_minOwaWeights {p : ℕ} (hp : 2 ≤ p) :
    orness (minOwaWeights p) = 0 := by
  have : NeZero p := ⟨by omega⟩
  rw [orness_def]
  have hsum :
      ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * minOwaWeights p j =
      ∑ j : Fin p, if j = 0 then ((j : ℝ) / ((p : ℝ) - 1)) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [minOwaWeights_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> simp
  rw [hsum]
  simp

/-- The $k$-average OWA weight vector placing weight `k⁻¹` on the `k` smallest coordinates
(`(j : ℕ) < k`) and `0` on the remaining coordinates. -/
noncomputable def kAvgOwaWeights (p k : ℕ) : Fin p → ℝ :=
  fun j ↦ if (j : ℕ) < k then (k : ℝ)⁻¹ else 0

/-- Definitional equality for `PaperLib.Optimization.kAvgOwaWeights`. -/
lemma kAvgOwaWeights_def (p k : ℕ) :
    kAvgOwaWeights p k = fun j : Fin p ↦ if (j : ℕ) < k then (k : ℝ)⁻¹ else 0 := by
  unfold kAvgOwaWeights; rfl

@[simp, grind =] lemma kAvgOwaWeights_apply (p k : ℕ) (j : Fin p) :
    kAvgOwaWeights p k j = if (j : ℕ) < k then (k : ℝ)⁻¹ else 0 := by
  rw [kAvgOwaWeights_def]

private lemma card_filter_lt_fin {p k : ℕ} (hkp : k ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k).card = k := by
  have hbij :
      (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k).card = (Finset.range k).card := by
    refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_range.mpr hj
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
    · intro n hn
      have hnk : n < k := Finset.mem_range.mp hn
      refine ⟨⟨n, hnk.trans_le hkp⟩, ?_, rfl⟩
      simp [hnk]
  rw [hbij, Finset.card_range]

private lemma sum_filter_lt_fin {p k : ℕ} (hkp : k ≤ p) (f : ℕ → ℝ) :
    ∑ j : Fin p, (if (j : ℕ) < k then f (j : ℕ) else 0) =
      ∑ n ∈ Finset.range k, f n := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_range.mpr hj
  · intro j₁ _ j₂ _ heq
    exact Fin.ext heq
  · intro n hn
    have hnk : n < k := Finset.mem_range.mp hn
    refine ⟨⟨n, hnk.trans_le hkp⟩, ?_, rfl⟩
    simp [hnk]
  · intro j _
    rfl

/-- For `1 ≤ k` and `k ≤ p`, `kAvgOwaWeights p k` is a fair OWA weight vector. -/
theorem isFairOwaWeights_kAvgOwaWeights {p k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) :
    IsFairOwaWeights (kAvgOwaWeights p k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨fun j ↦ by simp only [kAvgOwaWeights_apply]; split_ifs <;> positivity, ?_⟩, ?_⟩
  · simp only [kAvgOwaWeights_apply, ← Finset.sum_filter, Finset.sum_const,
      card_filter_lt_fin hkp, nsmul_eq_mul]
    exact mul_inv_cancel₀ hk0
  · intro i j hij
    simp only [kAvgOwaWeights_apply]
    split_ifs with hj hi
    · exact le_rfl
    · exfalso
      have : (i : ℕ) ≤ (j : ℕ) := hij
      omega
    · positivity
    · exact le_rfl

/-- Operator formula for `kAvgOwaWeights p k`: the average of the `k` smallest entries of `W`. -/
theorem owaOp_kAvgOwaWeights {p k : ℕ} (W : Fin p → ℝ) :
    owaOp (kAvgOwaWeights p k) W =
      (k : ℝ)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < k), sortedVec W j := by
  rw [owaOp_def, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [kAvgOwaWeights_apply]
  split_ifs <;> simp

/-- For `2 ≤ p`, `1 ≤ k`, and `k ≤ p`, the orness of `kAvgOwaWeights p k` is
`(k - 1) / (2 * (p - 1))`. -/
theorem orness_kAvgOwaWeights {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    orness (kAvgOwaWeights p k) = ((k : ℝ) - 1) / (2 * ((p : ℝ) - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  rw [orness_def]
  have hite :
      ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * kAvgOwaWeights p k j =
      ∑ j : Fin p,
        if (j : ℕ) < k then ((j : ℝ) / ((p : ℝ) - 1)) * (k : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [kAvgOwaWeights_apply]
    split_ifs <;> simp
  rw [hite, sum_filter_lt_fin hkp (fun n ↦ ((n : ℝ) / ((p : ℝ) - 1)) * (k : ℝ)⁻¹)]
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_range_cast]
  field_simp

/-- The $\theta$-min-average OWA weight vector with parameter `θ`: weight
`1 / (1 + (p - 1) * θ)` on the minimum coordinate and `θ / (1 + (p - 1) * θ)` on each other
coordinate. -/
noncomputable def minAvgOwaWeights (p : ℕ) (θ : ℝ) : Fin p → ℝ :=
  fun j ↦ if (j : ℕ) = 0 then 1 / (1 + ((p : ℝ) - 1) * θ) else θ / (1 + ((p : ℝ) - 1) * θ)

/-- Definitional equality for `PaperLib.Optimization.minAvgOwaWeights`. -/
lemma minAvgOwaWeights_def (p : ℕ) (θ : ℝ) :
    minAvgOwaWeights p θ =
      fun j : Fin p ↦
        if (j : ℕ) = 0 then 1 / (1 + ((p : ℝ) - 1) * θ) else θ / (1 + ((p : ℝ) - 1) * θ) := by
  unfold minAvgOwaWeights; rfl

@[simp, grind =] lemma minAvgOwaWeights_apply (p : ℕ) (θ : ℝ) (j : Fin p) :
    minAvgOwaWeights p θ j =
      if (j : ℕ) = 0 then 1 / (1 + ((p : ℝ) - 1) * θ) else θ / (1 + ((p : ℝ) - 1) * θ) := by
  rw [minAvgOwaWeights_def]

/-- For `1 ≤ p` and `θ ∈ [0, 1]`, `minAvgOwaWeights p θ` is a fair OWA weight vector. -/
theorem isFairOwaWeights_minAvgOwaWeights {p : ℕ} {θ : ℝ}
    (hp : 1 ≤ p) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsFairOwaWeights (minAvgOwaWeights p θ) := by
  have : NeZero p := ⟨by omega⟩
  have hp1_nonneg : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hden_pos : 0 < 1 + ((p : ℝ) - 1) * θ := by nlinarith
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [minAvgOwaWeights_apply]
    split_ifs <;> positivity
  · have hsplit :
        ∀ j : Fin p,
          minAvgOwaWeights p θ j =
            (if j = 0 then (1 - θ) / (1 + ((p : ℝ) - 1) * θ) else 0) +
              θ / (1 + ((p : ℝ) - 1) * θ) := by
      intro j
      simp only [minAvgOwaWeights_apply, Fin.ext_iff, Fin.val_zero]
      split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hden_pos.ne']
    ring
  · intro i j hij
    simp only [minAvgOwaWeights_apply]
    split_ifs with hj hi
    · exact le_rfl
    · exfalso
      have : (i : ℕ) ≤ (j : ℕ) := hij
      omega
    · exact div_le_div_of_nonneg_right hθ1 hden_pos.le
    · exact le_rfl

/-- Operator formula for `minAvgOwaWeights p θ`, expressing it as a linear combination of
`min_j W j` and `∑ j, W j` (equivalently, for `θ ∈ [0, 1]`, a convex combination of
`min_j W j` and the average `p⁻¹ * ∑ j, W j`). -/
theorem owaOp_minAvgOwaWeights {p : ℕ} [NeZero p] {θ : ℝ} (W : Fin p → ℝ) :
    owaOp (minAvgOwaWeights p θ) W =
      ((1 - θ) / (1 + ((p : ℝ) - 1) * θ)) * Finset.univ.inf' Finset.univ_nonempty W +
        (θ / (1 + ((p : ℝ) - 1) * θ)) * ∑ j, W j := by
  rw [owaOp_def, ← sortedVec_zero_eq_inf', ← sum_sortedVec W]
  have hsplit :
      ∀ j : Fin p,
        minAvgOwaWeights p θ j * sortedVec W j =
          (if j = 0 then ((1 - θ) / (1 + ((p : ℝ) - 1) * θ)) * sortedVec W j else 0) +
            (θ / (1 + ((p : ℝ) - 1) * θ)) * sortedVec W j := by
    intro j
    simp only [minAvgOwaWeights_apply, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    ← Finset.mul_sum]

/-- For `2 ≤ p` and `0 ≤ θ`, the orness of `minAvgOwaWeights p θ` equals
`(p * θ) / (2 * (1 + (p - 1) * θ))`. -/
theorem orness_minAvgOwaWeights {p : ℕ} {θ : ℝ} (hp : 2 ≤ p) (hθ0 : 0 ≤ θ) :
    orness (minAvgOwaWeights p θ) =
      ((p : ℝ) * θ) / (2 * (1 + ((p : ℝ) - 1) * θ)) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  have hden_ne : 1 + ((p : ℝ) - 1) * θ ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    nlinarith
  rw [orness_def]
  have hterm :
      ∀ j : Fin p,
        ((j : ℝ) / ((p : ℝ) - 1)) * minAvgOwaWeights p θ j =
          ((j : ℝ) / ((p : ℝ) - 1)) * (θ / (1 + ((p : ℝ) - 1) * θ)) := by
    intro j
    simp only [minAvgOwaWeights_apply]
    split_ifs with hj
    · simp [hj]
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_fin_cast]
  field_simp

/-- The Gini OWA weight vector `fun j ↦ (2 * (p - 1 - j) + 1) / p ^ 2`. -/
noncomputable def giniOwaWeights (p : ℕ) : Fin p → ℝ :=
  fun j ↦ (2 * ((p : ℝ) - 1 - (j : ℝ)) + 1) / ((p : ℝ) ^ 2)

/-- Definitional equality for `PaperLib.Optimization.giniOwaWeights`. -/
lemma giniOwaWeights_def (p : ℕ) :
    giniOwaWeights p = fun j : Fin p ↦ (2 * ((p : ℝ) - 1 - (j : ℝ)) + 1) / ((p : ℝ) ^ 2) := by
  unfold giniOwaWeights; rfl

@[simp, grind =] lemma giniOwaWeights_apply (p : ℕ) (j : Fin p) :
    giniOwaWeights p j = (2 * ((p : ℝ) - 1 - (j : ℝ)) + 1) / ((p : ℝ) ^ 2) := by
  rw [giniOwaWeights_def]

/-- For `1 ≤ p`, `giniOwaWeights p` is a fair OWA weight vector. -/
theorem isFairOwaWeights_giniOwaWeights {p : ℕ} (hp : 1 ≤ p) :
    IsFairOwaWeights (giniOwaWeights p) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [giniOwaWeights_apply]
    refine div_nonneg ?_ (sq_nonneg _)
    have hj : (j : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast j.isLt
    linarith
  · simp only [giniOwaWeights_apply, ← Finset.sum_div]
    have hnum :
        ∑ j : Fin p, (2 * ((p : ℝ) - 1 - (j : ℝ)) + 1) = (p : ℝ) ^ 2 := by
      have hre :
          ∑ j : Fin p, (2 * ((p : ℝ) - 1 - (j : ℝ)) + 1) =
          ∑ j : Fin p, ((2 * (p : ℝ) - 1) - 2 * (j : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, sum_fin_cast]
      ring
    rw [hnum, div_self (pow_ne_zero 2 hp0)]
  · intro i j hij
    simp only [giniOwaWeights_apply]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    linarith

/-- Operator formula for `giniOwaWeights p`. -/
theorem owaOp_giniOwaWeights {p : ℕ} (W : Fin p → ℝ) :
    owaOp (giniOwaWeights p) W =
      (1 / ((p : ℝ) ^ 2)) * ∑ j, W j +
        (2 / ((p : ℝ) ^ 2)) * ∑ j : Fin p, ((p : ℝ) - 1 - (j : ℝ)) * sortedVec W j := by
  rw [owaOp_def, ← sum_sortedVec W, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [giniOwaWeights_apply]
  ring

/-- For `2 ≤ p`, the orness of `giniOwaWeights p` equals `(2 * p - 1) / (6 * p)`. -/
theorem orness_giniOwaWeights {p : ℕ} (hp : 2 ≤ p) :
    orness (giniOwaWeights p) = (2 * (p : ℝ) - 1) / (6 * (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  rw [orness_def]
  have hsum :
      ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * giniOwaWeights p j =
      (∑ j : Fin p, ((2 * (p : ℝ) - 1) * (j : ℝ) - 2 * (j : ℝ) ^ 2)) /
        (((p : ℝ) - 1) * (p : ℝ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [giniOwaWeights_apply]
    field_simp
    ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_fin_cast,
    sum_fin_sq_cast]
  field_simp
  ring

/-- The $k$-th harmonic number `H_k = ∑ l ∈ Finset.range k, ((l + 1 : ℕ) : ℝ)⁻¹`. -/
noncomputable def harmonicNumber (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range k, ((l + 1 : ℕ) : ℝ)⁻¹

/-- Definitional equality for `PaperLib.Optimization.harmonicNumber`. -/
lemma harmonicNumber_def (k : ℕ) :
    harmonicNumber k = ∑ l ∈ Finset.range k, ((l + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonicNumber]

@[simp, grind =] lemma harmonicNumber_zero : harmonicNumber 0 = 0 := by
  simp [harmonicNumber_def]

@[simp, grind =] lemma harmonicNumber_succ (k : ℕ) :
    harmonicNumber (k + 1) = harmonicNumber k + ((k + 1 : ℕ) : ℝ)⁻¹ := by
  simp [harmonicNumber_def, Finset.sum_range_succ]

/-- `harmonicNumber` is monotone nondecreasing in `k`. -/
theorem monotone_harmonicNumber : Monotone harmonicNumber := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [harmonicNumber_succ]
  have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
  linarith

/-- The harmonic OWA weight vector `fun j ↦ (harmonicNumber p - harmonicNumber j) / p`. -/
noncomputable def harmonicOwaWeights (p : ℕ) : Fin p → ℝ :=
  fun j ↦ (harmonicNumber p - harmonicNumber (j : ℕ)) / (p : ℝ)

/-- Definitional equality for `PaperLib.Optimization.harmonicOwaWeights`. -/
lemma harmonicOwaWeights_def (p : ℕ) :
    harmonicOwaWeights p =
      fun j : Fin p ↦ (harmonicNumber p - harmonicNumber (j : ℕ)) / (p : ℝ) := by
  unfold harmonicOwaWeights; rfl

@[simp, grind =] lemma harmonicOwaWeights_apply (p : ℕ) (j : Fin p) :
    harmonicOwaWeights p j = (harmonicNumber p - harmonicNumber (j : ℕ)) / (p : ℝ) := by
  rw [harmonicOwaWeights_def]

private lemma sum_harmonicNumber_range (p : ℕ) :
    ∑ j ∈ Finset.range p, (harmonicNumber p - harmonicNumber j) = (p : ℝ) := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlast : harmonicNumber (n + 1) - harmonicNumber n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonicNumber_succ]
      ring
    have hstep :
        ∑ j ∈ Finset.range n, (harmonicNumber (n + 1) - harmonicNumber j) =
        ∑ j ∈ Finset.range n,
          ((harmonicNumber n - harmonicNumber j) + ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [harmonicNumber_succ]
      ring
    rw [hlast, hstep, Finset.sum_add_distrib, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hn1 ⊢
    field_simp
    ring

private lemma sum_mul_harmonicNumber_range (p : ℕ) :
    ∑ j ∈ Finset.range p, (j : ℝ) * (harmonicNumber p - harmonicNumber j) =
      (p : ℝ) * ((p : ℝ) - 1) / 4 := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlast : (n : ℝ) * (harmonicNumber (n + 1) - harmonicNumber n) =
        (n : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      rw [harmonicNumber_succ]
      ring
    have hstep :
        ∑ j ∈ Finset.range n, (j : ℝ) * (harmonicNumber (n + 1) - harmonicNumber j) =
        ∑ j ∈ Finset.range n,
          ((j : ℝ) * (harmonicNumber n - harmonicNumber j) +
            (j : ℝ) * ((n + 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [harmonicNumber_succ]
      ring
    rw [hlast, hstep, Finset.sum_add_distrib, ih, ← Finset.sum_mul, sum_range_cast]
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hn1 ⊢
    field_simp
    ring

/-- For `1 ≤ p`, `harmonicOwaWeights p` is a fair OWA weight vector. -/
theorem isFairOwaWeights_harmonicOwaWeights {p : ℕ} (hp : 1 ≤ p) :
    IsFairOwaWeights (harmonicOwaWeights p) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simp only [harmonicOwaWeights_apply]
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    exact sub_nonneg.mpr (monotone_harmonicNumber (le_of_lt j.isLt))
  · simp only [harmonicOwaWeights_apply, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ harmonicNumber p - harmonicNumber j),
      sum_harmonicNumber_range, div_self hp0]
  · intro i j hij
    simp only [harmonicOwaWeights_apply]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact sub_le_sub_left (monotone_harmonicNumber hij) _

/-- Operator formula for `harmonicOwaWeights p`:
`p⁻¹ * ∑ j, (harmonicNumber p - harmonicNumber j) * sortedVec W j`. -/
theorem owaOp_harmonicOwaWeights {p : ℕ} (W : Fin p → ℝ) :
    owaOp (harmonicOwaWeights p) W =
      (p : ℝ)⁻¹ * ∑ j : Fin p, (harmonicNumber p - harmonicNumber (j : ℕ)) * sortedVec W j := by
  rw [owaOp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [harmonicOwaWeights_apply, div_eq_inv_mul, mul_assoc]

/-- For `2 ≤ p`, the orness of `harmonicOwaWeights p` is `1 / 4`. -/
theorem orness_harmonicOwaWeights {p : ℕ} (hp : 2 ≤ p) :
    orness (harmonicOwaWeights p) = 1 / 4 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp
    linarith
  rw [orness_def]
  have hsum :
      ∑ j : Fin p, ((j : ℝ) / ((p : ℝ) - 1)) * harmonicOwaWeights p j =
      (∑ j : Fin p, (j : ℝ) * (harmonicNumber p - harmonicNumber (j : ℕ))) /
        (((p : ℝ) - 1) * (p : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [harmonicOwaWeights_apply]
    field_simp
  rw [hsum,
    Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) * (harmonicNumber p - harmonicNumber j)),
    sum_mul_harmonicNumber_range]
  field_simp

end CanonicalFamilies

end PaperLib.Optimization
