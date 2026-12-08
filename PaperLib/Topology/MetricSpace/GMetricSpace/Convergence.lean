module

public import PaperLib.Topology.MetricSpace.GMetricSpace.Basic

import Mathlib.Tactic

/-!
# Sequential Convergence, Cauchy Sequences, and Completeness in $g$-Metric Spaces

This module develops sequential convergence, Cauchy sequences, and completeness for
Choi–Kim–Yang order-$l$ $g$-metric spaces $(X, g)$, building on
`PaperLib.Topology.MetricSpace.GMetricSpace.Basic`:

1. **Core sequential definitions and positive-index equivalence**: `PaperLib.GMetric.ConvergesTo`,
   `PaperLib.GMetric.IsCauchySeq`, `PaperLib.GMetric.IsComplete`, together with their shifted
   positive-index characterizations `PaperLib.GMetric.convergesTo_iff_pos` and
   `PaperLib.GMetric.isCauchySeq_iff_pos`.
2. **Characterization and structural properties under `PaperLib.GMetric.IsGMetric`**: equivalence
   of $g$-convergence with convergence of two-point tuples and the induced metric
   (`PaperLib.GMetric.IsGMetric.convergesTo_iff_tendsto_pair`,
   `PaperLib.GMetric.IsGMetric.convergesTo_iff_tendsto_inducedDist`), two-point
   characterization of $g$-Cauchy sequences (`PaperLib.GMetric.IsGMetric.isCauchySeq_iff_pair`),
   constant sequences, uniqueness of limits (`PaperLib.GMetric.IsGMetric.convergesTo_unique`),
   subsequence permanence (`PaperLib.GMetric.IsGMetric.ConvergesTo.comp_tendsto`,
   `PaperLib.GMetric.IsGMetric.ConvergesTo.subseq`), Cauchyness of convergent sequences
   (`PaperLib.GMetric.IsGMetric.isCauchySeq_of_convergesTo`), and full equivalence with the
   canonical induced `MetricSpace` (`PaperLib.GMetric.IsGMetric.toMetricSpace`).
3. **Supremum $g$-metric bridges and completeness witnesses**: agreement of
   `PaperLib.GMetric.ConvergesTo`, `PaperLib.GMetric.IsCauchySeq`, and
   `PaperLib.GMetric.IsComplete` for `PaperLib.GMetric.supDist l` ($1 \le l$) with standard
   metric convergence, `CauchySeq`, and `CompleteSpace`, completeness of `ℝ` under
   `PaperLib.GMetric.supDist l`, and incompleteness of `(0, ∞)` under
   `PaperLib.GMetric.supDist l`.

## Main definitions

- `PaperLib.GMetric.ConvergesTo`, `PaperLib.GMetric.IsCauchySeq`,
  `PaperLib.GMetric.IsComplete`: sequential convergence, Cauchy sequences, and completeness in
  order-$l$ $g$-metric spaces.

## Main results

- `PaperLib.GMetric.convergesTo_iff_pos`, `PaperLib.GMetric.isCauchySeq_iff_pos`: positive-index
  threshold characterizations.
- `PaperLib.GMetric.IsGMetric.convergesTo_iff_tendsto_pair`,
  `PaperLib.GMetric.IsGMetric.convergesTo_iff_tendsto_inducedDist`,
  `PaperLib.GMetric.IsGMetric.isCauchySeq_iff_pair`,
  `PaperLib.GMetric.IsGMetric.convergesTo_const`, `PaperLib.GMetric.IsGMetric.convergesTo_unique`,
  `PaperLib.GMetric.IsGMetric.ConvergesTo.comp_tendsto`,
  `PaperLib.GMetric.IsGMetric.ConvergesTo.subseq`,
  `PaperLib.GMetric.IsGMetric.isCauchySeq_of_convergesTo`,
  `PaperLib.GMetric.IsGMetric.isCauchySeq_const`,
  `PaperLib.GMetric.IsGMetric.convergesTo_iff_tendsto_toMetricSpace`,
  `PaperLib.GMetric.IsGMetric.isCauchySeq_iff_cauchySeq_toMetricSpace`,
  `PaperLib.GMetric.IsGMetric.isComplete_iff_completeSpace_toMetricSpace`: two-point tuple limits,
  uniqueness, subsequence permanence, and metric-space equivalences.
- `PaperLib.GMetric.convergesTo_supDist_iff_tendsto`,
  `PaperLib.GMetric.isCauchySeq_supDist_iff_cauchySeq`,
  `PaperLib.GMetric.isComplete_supDist_iff_completeSpace`,
  `PaperLib.GMetric.isComplete_supDist_real`, `PaperLib.GMetric.not_isComplete_supDist_posReal`:
  supremum $g$-metric bridges and completeness witnesses on $\mathbb{R}$ and $(0, \infty)$.

## References

- H. Choi, S. Kim, and S. Y. Yang (2018), arXiv:1804.03651.
- Z. Mustafa and B. Sims, *A new approach to generalized metric spaces*, J. Nonlinear Convex
  Anal. (2006).
- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer, Cham (2014),
  doi:10.1007/978-3-319-10927-5.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin (1989),
  ISBN 3-88538-006-4.

## Tags

g-metric space, G-metric space, sequential convergence, Cauchy sequence, completeness, metric space
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.GMetric

/-! ### Sequential Convergence, Cauchy Sequences, and Completeness -/

section Definitions

variable {X : Type*} {l : ℕ}

/-- A sequence `xseq : ℕ → X` *converges* to `x ∈ X` with respect to
`g : (Fin (l + 1) → X) → ℝ` if for every `ε > 0` there exists `N : ℕ` such that
`g (consVec x (xseq ∘ f)) < ε` for every index choice `f : Fin l → ℕ` with `N ≤ f j` for all
`j`. -/
@[expose] def ConvergesTo (g : (Fin (l + 1) → X) → ℝ) (xseq : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ f : Fin l → ℕ, (∀ j, N ≤ f j) → g (consVec x (xseq ∘ f)) < ε

/-- Definitional unfolding of `PaperLib.GMetric.ConvergesTo`. -/
lemma convergesTo_def (g : (Fin (l + 1) → X) → ℝ) (xseq : ℕ → X) (x : X) :
    ConvergesTo g xseq x =
      (∀ ε > 0, ∃ N : ℕ, ∀ f : Fin l → ℕ, (∀ j, N ≤ f j) →
        g (consVec x (xseq ∘ f)) < ε) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.ConvergesTo`. -/
@[grind =]
lemma convergesTo_iff {g : (Fin (l + 1) → X) → ℝ} {xseq : ℕ → X} {x : X} :
    ConvergesTo g xseq x ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ f : Fin l → ℕ, (∀ j, N ≤ f j) →
        g (consVec x (xseq ∘ f)) < ε := Iff.rfl

/-- Equivalent formulation of `PaperLib.GMetric.ConvergesTo` requiring a strictly positive
threshold `1 ≤ N`. -/
theorem convergesTo_iff_pos {g : (Fin (l + 1) → X) → ℝ} {xseq : ℕ → X} {x : X} :
    ConvergesTo g xseq x ↔
      ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ f : Fin l → ℕ, (∀ j, N ≤ f j) →
        g (consVec x (xseq ∘ f)) < ε := by
  rw [convergesTo_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨max N 1, le_max_right _ _, fun f hf ↦ hN f fun j ↦ (le_max_left _ _).trans (hf j)⟩
  · rcases h ε hε with ⟨N, _, hN⟩
    exact ⟨N, hN⟩

/-- A sequence `xseq : ℕ → X` is *Cauchy* with respect to `g : (Fin (l + 1) → X) → ℝ` if for
every `ε > 0` there exists `N : ℕ` such that `g (xseq ∘ f) < ε` for every index choice
`f : Fin (l + 1) → ℕ` with `N ≤ f j` for all `j`. -/
@[expose] def IsCauchySeq (g : (Fin (l + 1) → X) → ℝ) (xseq : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ f : Fin (l + 1) → ℕ, (∀ j, N ≤ f j) → g (xseq ∘ f) < ε

/-- Definitional unfolding of `PaperLib.GMetric.IsCauchySeq`. -/
lemma isCauchySeq_def (g : (Fin (l + 1) → X) → ℝ) (xseq : ℕ → X) :
    IsCauchySeq g xseq =
      (∀ ε > 0, ∃ N : ℕ, ∀ f : Fin (l + 1) → ℕ, (∀ j, N ≤ f j) → g (xseq ∘ f) < ε) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsCauchySeq`. -/
@[grind =]
lemma isCauchySeq_iff {g : (Fin (l + 1) → X) → ℝ} {xseq : ℕ → X} :
    IsCauchySeq g xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ f : Fin (l + 1) → ℕ, (∀ j, N ≤ f j) → g (xseq ∘ f) < ε := Iff.rfl

/-- Equivalent formulation of `PaperLib.GMetric.IsCauchySeq` requiring a strictly positive
threshold `1 ≤ N`. -/
theorem isCauchySeq_iff_pos {g : (Fin (l + 1) → X) → ℝ} {xseq : ℕ → X} :
    IsCauchySeq g xseq ↔
      ∀ ε > 0, ∃ N : ℕ, 1 ≤ N ∧ ∀ f : Fin (l + 1) → ℕ, (∀ j, N ≤ f j) →
        g (xseq ∘ f) < ε := by
  rw [isCauchySeq_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · rcases h ε hε with ⟨N, hN⟩
    exact ⟨max N 1, le_max_right _ _, fun f hf ↦ hN f fun j ↦ (le_max_left _ _).trans (hf j)⟩
  · rcases h ε hε with ⟨N, _, hN⟩
    exact ⟨N, hN⟩

/-- A space `(X, g)` is *complete* if every `PaperLib.GMetric.IsCauchySeq g` sequence converges
to some limit in `X`. -/
@[expose] def IsComplete (g : (Fin (l + 1) → X) → ℝ) : Prop :=
  ∀ xseq : ℕ → X, IsCauchySeq g xseq → ∃ x : X, ConvergesTo g xseq x

/-- Definitional unfolding of `PaperLib.GMetric.IsComplete`. -/
lemma isComplete_def (g : (Fin (l + 1) → X) → ℝ) :
    IsComplete g = (∀ xseq : ℕ → X, IsCauchySeq g xseq → ∃ x : X, ConvergesTo g xseq x) := rfl

/-- Unfolding characterization of `PaperLib.GMetric.IsComplete`. -/
@[grind =]
lemma isComplete_iff {g : (Fin (l + 1) → X) → ℝ} :
    IsComplete g ↔ ∀ xseq : ℕ → X, IsCauchySeq g xseq → ∃ x : X, ConvergesTo g xseq x :=
  Iff.rfl

end Definitions

/-! ### Equivalences, Uniqueness, Subsequences, and Cauchy Properties -/

section Properties

variable {X : Type*} {l : ℕ}

private lemma consVec_comp_const (x y : X) :
    consVec (l := l) x (fun _ : Fin l ↦ y) = pairVec l x y := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · rw [consVec_zero, pairVec_zero]
  · rw [consVec_succ, pairVec_succ]

private lemma IsGMetric.consVec_le_mul_sum_pair {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    (x : X) (v : Fin l → X) :
    g (consVec x v) ≤ (l : ℝ) * ∑ j : Fin l, g (pairVec l x (v j)) := by
  have hsum := hg.le_sum_pair (consVec x v) x
  rw [Fin.sum_univ_succ, consVec_zero, hg.self x, zero_add] at hsum
  refine hsum.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [consVec_succ]
  exact hg.pair_swap_le_mul x (v j)

/-- In an order-$l$ $g$-metric space, sequential convergence to `x` is equivalent to
`g (pairVec l x (xseq n)) → 0`. -/
theorem IsGMetric.convergesTo_iff_tendsto_pair {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {xseq : ℕ → X} {x : X} :
    ConvergesTo g xseq x ↔ Tendsto (fun n ↦ g (pairVec l x (xseq n))) atTop (𝓝 0) := by
  rw [convergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg _), ← consVec_comp_const x (xseq n)]
    exact hN (fun _ ↦ n) fun _ ↦ hn
  · intro h ε hε
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hg.one_le
    have hδ : 0 < ε / ((l : ℝ) * (l : ℝ)) := div_pos hε (mul_pos hl_pos hl_pos)
    rcases h (ε / ((l : ℝ) * (l : ℝ))) hδ with ⟨N, hN⟩
    refine ⟨N, fun f hf ↦ ?_⟩
    have hle : g (consVec x (xseq ∘ f)) ≤
        (l : ℝ) * ∑ j : Fin l, g (pairVec l x (xseq (f j))) :=
      hg.consVec_le_mul_sum_pair x (xseq ∘ f)
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin l)),
        g (pairVec l x (xseq (f j))) < ε / ((l : ℝ) * (l : ℝ)) := by
      intro j _
      have hdist := hN (f j) (hf j)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg _)] at hdist
    have hne : (Finset.univ : Finset (Fin l)).Nonempty :=
      ⟨⟨0, hg.one_le⟩, Finset.mem_univ _⟩
    have hsum_lt : ∑ j : Fin l, g (pairVec l x (xseq (f j))) <
        ∑ _ : Fin l, ε / ((l : ℝ) * (l : ℝ)) := Finset.sum_lt_sum_of_nonempty hne hterm
    have hmul_lt : (l : ℝ) * ∑ j : Fin l, g (pairVec l x (xseq (f j))) <
        (l : ℝ) * ∑ _ : Fin l, ε / ((l : ℝ) * (l : ℝ)) :=
      mul_lt_mul_of_pos_left hsum_lt hl_pos
    have hsum_eq : (l : ℝ) * (∑ _ : Fin l, ε / ((l : ℝ) * (l : ℝ))) = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    exact hle.trans_lt (hmul_lt.trans_eq hsum_eq)

/-- In an order-$l$ $g$-metric space, sequential convergence to `x` is equivalent to
`inducedDist g x (xseq n) → 0`. -/
theorem IsGMetric.convergesTo_iff_tendsto_inducedDist {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) {xseq : ℕ → X} {x : X} :
    ConvergesTo g xseq x ↔ Tendsto (fun n ↦ inducedDist g x (xseq n)) atTop (𝓝 0) := by
  rw [hg.convergesTo_iff_tendsto_pair]
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h.const_mul (l : ℝ))
      (fun n ↦ hg.inducedDist_nonneg x (xseq n))
      (fun n ↦ hg.inducedDist_le_mul_pair x (xseq n))
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n ↦ hg.nonneg _) (fun n ↦ pair_le_inducedDist g x (xseq n))

/-- In an order-$l$ $g$-metric space, `IsCauchySeq g xseq` is equivalent to the two-point Cauchy
criterion for `g (pairVec l (xseq m) (xseq n))`. -/
theorem IsGMetric.isCauchySeq_iff_pair {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {xseq : ℕ → X} :
    IsCauchySeq g xseq ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → g (pairVec l (xseq m) (xseq n)) < ε := by
  rw [isCauchySeq_iff]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hf : ∀ j : Fin (l + 1), N ≤ pairVec l m n j := by
      intro j
      by_cases hj : j = 0
      · subst hj
        rw [pairVec_zero]
        exact hm
      · rw [pairVec_of_ne_zero m n hj]
        exact hn
    have hcomp : xseq ∘ pairVec l m n = pairVec l (xseq m) (xseq n) := by
      ext j
      by_cases hj : j = 0
      · subst hj
        simp only [Function.comp_apply, pairVec_zero]
      · simp only [Function.comp_apply, pairVec_of_ne_zero _ _ hj]
    rw [← hcomp]
    exact hN (pairVec l m n) hf
  · intro h ε hε
    have hl1_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by positivity
    have hδ : 0 < ε / ((l + 1 : ℕ) : ℝ) := div_pos hε hl1_pos
    rcases h (ε / ((l + 1 : ℕ) : ℝ)) hδ with ⟨N, hN⟩
    refine ⟨N, fun f hf ↦ ?_⟩
    have hle : g (xseq ∘ f) ≤ ∑ i : Fin (l + 1), g (pairVec l (xseq (f i)) (xseq (f 0))) :=
      hg.le_sum_pair (xseq ∘ f) (xseq (f 0))
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (l + 1))),
        g (pairVec l (xseq (f i)) (xseq (f 0))) < ε / ((l + 1 : ℕ) : ℝ) :=
      fun i _ ↦ hN (f i) (f 0) (hf i) (hf 0)
    have hne : (Finset.univ : Finset (Fin (l + 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    have hsum_lt : ∑ i : Fin (l + 1), g (pairVec l (xseq (f i)) (xseq (f 0))) <
        ∑ _ : Fin (l + 1), ε / ((l + 1 : ℕ) : ℝ) := Finset.sum_lt_sum_of_nonempty hne hterm
    have hsum_eq : (∑ _ : Fin (l + 1), ε / ((l + 1 : ℕ) : ℝ)) = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_div_cancel₀ ε hl1_pos.ne'
    exact hle.trans_lt (hsum_lt.trans_eq hsum_eq)

/-- Every constant sequence converges to its constant value in an order-$l$ $g$-metric space. -/
@[simp]
theorem IsGMetric.convergesTo_const {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g) (x : X) :
    ConvergesTo g (fun _ ↦ x) x := by
  rw [hg.convergesTo_iff_tendsto_pair]
  simp only [hg.self x, tendsto_const_nhds]

/-- Limits of convergent sequences are unique in every order-$l$ $g$-metric space. -/
theorem IsGMetric.convergesTo_unique {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {xseq : ℕ → X} {x y : X} (hx : ConvergesTo g xseq x) (hy : ConvergesTo g xseq y) :
    x = y := by
  have htx := hg.convergesTo_iff_tendsto_pair.mp hx
  have hty := hg.convergesTo_iff_tendsto_pair.mp hy
  have hadd : Tendsto (fun n ↦ g (pairVec l x (xseq n)) + (l : ℝ) * g (pairVec l y (xseq n)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using htx.add (hty.const_mul (l : ℝ))
  have hle : g (pairVec l x y) ≤ 0 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hadd (Eventually.of_forall fun n ↦ ?_)
    calc
      g (pairVec l x y) ≤ g (pairVec l x (xseq n)) + g (pairVec l (xseq n) y) :=
        hg.pair_triangle x y (xseq n)
      _ ≤ g (pairVec l x (xseq n)) + (l : ℝ) * g (pairVec l y (xseq n)) :=
        add_le_add_right (hg.pair_swap_le_mul y (xseq n)) _
  have hp0 : g (pairVec l x y) = 0 := le_antisymm hle (hg.nonneg _)
  have h01 := hg.eq_zero_iff.mp hp0 0 ⟨1, Nat.succ_le_succ hg.one_le⟩
  simpa [pairVec] using h01

/-- Reindexing a convergent sequence along any `φ : ℕ → ℕ` tending to `Filter.atTop` preserves
convergence in an order-$l$ $g$-metric space. -/
theorem IsGMetric.ConvergesTo.comp_tendsto {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hx : ConvergesTo g xseq x) : ConvergesTo g (xseq ∘ φ) x :=
  hg.convergesTo_iff_tendsto_pair.mpr ((hg.convergesTo_iff_tendsto_pair.mp hx).comp hφ)

/-- Every subsequence of a convergent sequence converges to the same limit in an order-$l$
$g$-metric space. -/
theorem IsGMetric.ConvergesTo.subseq {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {xseq : ℕ → X} {x : X} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : ConvergesTo g xseq x) :
    ConvergesTo g (xseq ∘ φ) x :=
  IsGMetric.ConvergesTo.comp_tendsto hg hφ.tendsto_atTop hx

/-- Every convergent sequence in an order-$l$ $g$-metric space is Cauchy. -/
theorem IsGMetric.isCauchySeq_of_convergesTo {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g)
    {xseq : ℕ → X} {x : X} (hx : ConvergesTo g xseq x) : IsCauchySeq g xseq := by
  rw [hg.isCauchySeq_iff_pair]
  have htx := Metric.tendsto_atTop.mp (hg.convergesTo_iff_tendsto_pair.mp hx)
  intro ε hε
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hg.one_le
  have hδ : 0 < ε / (2 * (l : ℝ)) := div_pos hε (by positivity)
  rcases htx (ε / (2 * (l : ℝ))) hδ with ⟨N₁, hN₁⟩
  rcases htx (ε / 2) (half_pos hε) with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
  have hm_lt : g (pairVec l x (xseq m)) < ε / (2 * (l : ℝ)) := by
    have hd := hN₁ m ((le_max_left _ _).trans hm)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg _)] at hd
  have hn_lt : g (pairVec l x (xseq n)) < ε / 2 := by
    have hd := hN₂ n ((le_max_right _ _).trans hn)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hg.nonneg _)] at hd
  have hm_mul : (l : ℝ) * g (pairVec l x (xseq m)) < ε / 2 := by
    have hlt := mul_lt_mul_of_pos_left hm_lt hl_pos
    have heq : (l : ℝ) * (ε / (2 * (l : ℝ))) = ε / 2 := by field_simp
    rwa [heq] at hlt
  calc
    g (pairVec l (xseq m) (xseq n))
        ≤ g (pairVec l (xseq m) x) + g (pairVec l x (xseq n)) :=
          hg.pair_triangle (xseq m) (xseq n) x
    _ ≤ (l : ℝ) * g (pairVec l x (xseq m)) + g (pairVec l x (xseq n)) :=
          add_le_add_left (hg.pair_swap_le_mul x (xseq m)) _
    _ < ε / 2 + ε / 2 := add_lt_add hm_mul hn_lt
    _ = ε := add_halves ε

/-- Every constant sequence in an order-$l$ $g$-metric space is Cauchy. -/
@[simp]
theorem IsGMetric.isCauchySeq_const {g : (Fin (l + 1) → X) → ℝ} (hg : IsGMetric l g) (x : X) :
    IsCauchySeq g (fun _ ↦ x) :=
  hg.isCauchySeq_of_convergesTo (hg.convergesTo_const x)

/-- Sequential convergence in an order-$l$ $g$-metric space coincides with topological convergence
in its induced `MetricSpace` (`PaperLib.GMetric.IsGMetric.toMetricSpace`). -/
theorem IsGMetric.convergesTo_iff_tendsto_toMetricSpace {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) {xseq : ℕ → X} {x : X} :
    ConvergesTo g xseq x ↔
      @Tendsto ℕ X xseq atTop
        (@nhds X hg.toMetricSpace.toUniformSpace.toTopologicalSpace x) := by
  let inst : MetricSpace X := hg.toMetricSpace
  rw [hg.convergesTo_iff_tendsto_inducedDist]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  refine iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (𝓝 0)) ?_)
  ext n
  rw [hg.toMetricSpace_dist, hg.inducedDist_comm x (xseq n)]

/-- Cauchy sequences in an order-$l$ $g$-metric space coincide with Cauchy sequences in its
induced `MetricSpace` (`PaperLib.GMetric.IsGMetric.toMetricSpace`). -/
theorem IsGMetric.isCauchySeq_iff_cauchySeq_toMetricSpace {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) {xseq : ℕ → X} :
    IsCauchySeq g xseq ↔
      @CauchySeq X ℕ hg.toMetricSpace.toUniformSpace _ xseq := by
  let inst : MetricSpace X := hg.toMetricSpace
  rw [hg.isCauchySeq_iff_pair, Metric.cauchySeq_iff]
  simp only [hg.toMetricSpace_dist]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [inducedDist_apply]
    exact max_lt (hN m n hm hn) (hN n m hn hm)
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun m n hm hn ↦ (pair_le_inducedDist g _ _).trans_lt (hN m hm n hn)⟩

/-- An order-$l$ $g$-metric space is complete if and only if its induced `MetricSpace`
(`PaperLib.GMetric.IsGMetric.toMetricSpace`) is complete. -/
theorem IsGMetric.isComplete_iff_completeSpace_toMetricSpace {g : (Fin (l + 1) → X) → ℝ}
    (hg : IsGMetric l g) :
    IsComplete g ↔ @CompleteSpace X hg.toMetricSpace.toUniformSpace := by
  let inst : MetricSpace X := hg.toMetricSpace
  rw [isComplete_iff]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hx ↦ ?_
    rcases h xseq (hg.isCauchySeq_iff_cauchySeq_toMetricSpace.mpr hx) with ⟨x, hconv⟩
    exact ⟨x, hg.convergesTo_iff_tendsto_toMetricSpace.mp hconv⟩
  · intro h xseq hx
    have hcomp : @CompleteSpace X inst.toUniformSpace := h
    rcases @cauchySeq_tendsto_of_complete X ℕ inst.toUniformSpace _ hcomp xseq
        (hg.isCauchySeq_iff_cauchySeq_toMetricSpace.mp hx) with ⟨x, hconv⟩
    exact ⟨x, hg.convergesTo_iff_tendsto_toMetricSpace.mpr hconv⟩

end Properties

/-! ### Supremum $g$-Metric Bridges and Completeness Witnesses -/

section SupDist

/-- For every metric space and $1 \le l$, convergence in `PaperLib.GMetric.supDist l` coincides
with metric convergence `Filter.Tendsto xseq Filter.atTop (𝓝 x)`. -/
theorem convergesTo_supDist_iff_tendsto {X : Type*} [MetricSpace X] {l : ℕ} (hl : 1 ≤ l)
    {xseq : ℕ → X} {x : X} :
    ConvergesTo (supDist (X := X) l) xseq x ↔ Tendsto xseq atTop (𝓝 x) := by
  have hg := isGMetric_supDist (X := X) hl
  rw [hg.convergesTo_iff_tendsto_pair]
  conv_rhs => rw [tendsto_iff_dist_tendsto_zero]
  refine iff_of_eq (congrArg (fun f ↦ Tendsto f atTop (𝓝 0)) ?_)
  ext n
  rw [supDist_pairVec hl, dist_comm]

/-- For every metric space and $1 \le l$,
`PaperLib.GMetric.IsCauchySeq (PaperLib.GMetric.supDist l)` coincides with `CauchySeq`. -/
theorem isCauchySeq_supDist_iff_cauchySeq {X : Type*} [MetricSpace X] {l : ℕ} (hl : 1 ≤ l)
    {xseq : ℕ → X} :
    IsCauchySeq (supDist (X := X) l) xseq ↔ CauchySeq xseq := by
  have hg := isGMetric_supDist (X := X) hl
  rw [hg.isCauchySeq_iff_pair, Metric.cauchySeq_iff]
  simp only [supDist_pairVec hl]
  exact ⟨fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m hm n hn ↦ hN m n hm hn⟩,
    fun h ε hε ↦ let ⟨N, hN⟩ := h ε hε; ⟨N, fun m n hm hn ↦ hN m hm n hn⟩⟩

/-- For every metric space and $1 \le l$, completeness under `PaperLib.GMetric.supDist l`
coincides with `CompleteSpace`. -/
theorem isComplete_supDist_iff_completeSpace {X : Type*} [MetricSpace X] {l : ℕ} (hl : 1 ≤ l) :
    IsComplete (supDist (X := X) l) ↔ CompleteSpace X := by
  rw [isComplete_iff]
  constructor
  · intro h
    refine Metric.complete_of_cauchySeq_tendsto fun xseq hx ↦ ?_
    rcases h xseq ((isCauchySeq_supDist_iff_cauchySeq hl).mpr hx) with ⟨x, hconv⟩
    exact ⟨x, (convergesTo_supDist_iff_tendsto hl).mp hconv⟩
  · intro h xseq hx
    have hcomp : CompleteSpace X := h
    rcases cauchySeq_tendsto_of_complete ((isCauchySeq_supDist_iff_cauchySeq hl).mp hx) with
      ⟨x, hconv⟩
    exact ⟨x, (convergesTo_supDist_iff_tendsto hl).mpr hconv⟩

/-- Positive witness: `ℝ` equipped with `PaperLib.GMetric.supDist l` is complete for every
$1 \le l$. -/
theorem isComplete_supDist_real {l : ℕ} (hl : 1 ≤ l) :
    IsComplete (supDist (X := ℝ) l) :=
  (isComplete_supDist_iff_completeSpace (X := ℝ) hl).mpr inferInstance

/-- Negative witness: the open positive ray `(0, ∞)` equipped with `PaperLib.GMetric.supDist l`
is not complete for any $1 \le l$, witnessed by `n ↦ ⟨1 / (n + 1 : ℝ), by positivity⟩`. -/
theorem not_isComplete_supDist_posReal {l : ℕ} (hl : 1 ≤ l) :
    ¬ IsComplete (supDist (X := {r : ℝ // 0 < r}) l) := by
  intro hcomp
  let xseq : ℕ → {r : ℝ // 0 < r} := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hval_tendsto : Tendsto (fun n : ℕ ↦ (xseq n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / ε < (n : ℝ) + 1 := by linarith
    have hmul := (div_lt_iff₀ hε).mp h1
    have hlt : 1 / ((n : ℝ) + 1) < ε := (div_lt_iff₀ hn_pos).mpr (by linarith)
    rw [Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hn_pos)]
    exact hlt
  have hcauchy : CauchySeq xseq := by
    rw [Metric.cauchySeq_iff]
    have hvc := Metric.cauchySeq_iff.mp hval_tendsto.cauchySeq
    intro ε hε
    rcases hvc ε hε with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ by simpa [Subtype.dist_eq] using hN m hm n hn⟩
  rcases hcomp xseq ((isCauchySeq_supDist_iff_cauchySeq hl).mpr hcauchy) with ⟨a, ha⟩
  have ha_tendsto : Tendsto xseq atTop (𝓝 a) :=
    (convergesTo_supDist_iff_tendsto hl).mp ha
  have ha_val : Tendsto (fun n ↦ (xseq n : ℝ)) atTop (𝓝 (a : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp ha_tendsto
  have ha0 : (a : ℝ) = 0 := tendsto_nhds_unique ha_val hval_tendsto
  exact a.2.ne' ha0

end SupDist

end PaperLib.GMetric
