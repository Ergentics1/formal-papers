module

public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import PaperLib.Computability.Circuit.BooleanDegreeClosure

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Polynomials and Probabilistic Degree of Boolean Functions

Formalizes finite-support probabilistic polynomials over arbitrary commutative rings, the
`ε`-error probabilistic degree `probDegree R ε f` of a Boolean function `f : {0, 1}^n → {0, 1}`,
and its basic closure, composition, and error-reduction laws.

## Main definitions

* `PaperLib.BooleanCube.ProbPoly`: finitely supported probability distribution over
  `MvPolynomial (Fin n) R`, with degree `ProbPoly.degree`, expectation `ProbPoly.expect`,
  event probability `ProbPoly.prob`, pointwise approximation error `ProbPoly.errorProb`, and
  approximation predicate `ProbPoly.Approximates`.
* `PaperLib.BooleanCube.probDegree`: the `ε`-error probabilistic degree `pdeg_ε^R(f)` of a Boolean
  function `f : BooleanFunction n` over `R`.

## Main results

* `PaperLib.BooleanCube.exists_majority_error_reduction`,
  `PaperLib.BooleanCube.probDegree_error_reduction`: Harsha–Srinivasan (2019) error reduction by
  composing independent copies with the exact multilinear Majority polynomial, valid even when the
  polynomial takes non-Boolean values on its error events.
* `PaperLib.BooleanCube.probDegree_comp_le`: composition bound
  `pdeg_{ε + k δ}(f(g₁, …, g_k)) ≤ pdeg_ε(f) · max_i pdeg_δ(g_i)`.
* `PaperLib.BooleanCube.probDegree_sum_disjoint_le`: mutually exclusive disjunction/sum bound
  `pdeg_{k δ}(∑_i g_i) ≤ max_i pdeg_δ(g_i)`.

## References

* P. Harsha and S. Srinivasan, *On polynomial approximations to `AC⁰`*, Random Structures &
  Algorithms 54 (2019), no. 2, 289–303 (`doi:10.1002/rsa.20786`).
-/

public section

open Finset Real MvPolynomial Cslib Cslib.BitString
open scoped BigOperators

namespace PaperLib

namespace BooleanCube

/-! ### Finite-support probabilistic polynomials -/

/-- A **probabilistic polynomial** on `n` Boolean variables over a commutative ring `R`: a finitely
supported probability distribution `dist : MvPolynomial (Fin n) R →₀ ℝ`. -/
@[ext]
structure ProbPoly (R : Type*) [CommRing R] (n : ℕ) where
  /-- Finitely supported probability mass function on `MvPolynomial (Fin n) R`. -/
  dist : MvPolynomial (Fin n) R →₀ ℝ
  /-- Every probability weight is nonnegative. -/
  weight_nonneg : ∀ Q, 0 ≤ dist Q
  /-- Total probability mass equals `1`. -/
  sum_eq_one : ∑ Q ∈ dist.support, dist Q = 1

namespace ProbPoly

section Basic

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Deterministic polynomial viewed as a point-mass probabilistic polynomial. -/
noncomputable def pure (Q : MvPolynomial (Fin n) R) : ProbPoly R n where
  dist := Finsupp.single Q 1
  weight_nonneg P := by
    classical
    by_cases h : P = Q <;> simp [h]
  sum_eq_one := by
    classical
    simp

noncomputable instance instInhabited : Inhabited (ProbPoly R n) :=
  ⟨pure 0⟩

theorem support_nonempty (P : ProbPoly R n) : P.dist.support.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have h := P.sum_eq_one
  rw [hemp, sum_empty] at h
  norm_num at h

theorem weight_pos_of_mem_support (P : ProbPoly R n) {Q : MvPolynomial (Fin n) R}
    (hQ : Q ∈ P.dist.support) : 0 < P.dist Q :=
  lt_of_le_of_ne (P.weight_nonneg Q) (Finsupp.mem_support_iff.mp hQ).symm

/-- The degree of a probabilistic polynomial: the maximum total degree over its finite support. -/
noncomputable def degree (P : ProbPoly R n) : ℕ :=
  P.dist.support.sup MvPolynomial.totalDegree

theorem degree_le_iff {P : ProbPoly R n} {d : ℕ} :
    P.degree ≤ d ↔ ∀ Q ∈ P.dist.support, Q.totalDegree ≤ d :=
  Finset.sup_le_iff

theorem totalDegree_le_degree (P : ProbPoly R n) {Q : MvPolynomial (Fin n) R}
    (hQ : Q ∈ P.dist.support) : Q.totalDegree ≤ P.degree :=
  Finset.le_sup hQ

@[simp]
theorem degree_pure (Q : MvPolynomial (Fin n) R) : (pure Q).degree = Q.totalDegree := by
  classical
  simp [degree, pure]

/-- Expectation of a real-valued functional `g` with respect to a probabilistic polynomial `P`. -/
@[expose] noncomputable def expect (P : ProbPoly R n) (g : MvPolynomial (Fin n) R → ℝ) : ℝ :=
  ∑ Q ∈ P.dist.support, P.dist Q * g Q

/-- Probability that a random draw `Q ~ P` satisfies predicate `ev`. -/
noncomputable def prob (P : ProbPoly R n) (ev : MvPolynomial (Fin n) R → Prop) : ℝ := by
  classical
  exact ∑ Q ∈ P.dist.support.filter ev, P.dist Q

theorem prob_eq_expect (P : ProbPoly R n) (ev : MvPolynomial (Fin n) R → Prop)
    [DecidablePred ev] :
    P.prob ev = P.expect (fun Q ↦ if ev Q then 1 else 0) := by
  rw [prob, expect, sum_filter]
  refine sum_congr rfl fun Q _ ↦ ?_
  by_cases h : ev Q <;> simp [h]

theorem prob_nonneg (P : ProbPoly R n) (ev : MvPolynomial (Fin n) R → Prop) :
    0 ≤ P.prob ev := by
  classical
  exact sum_nonneg fun Q _ ↦ P.weight_nonneg Q

theorem prob_le_one (P : ProbPoly R n) (ev : MvPolynomial (Fin n) R → Prop) :
    P.prob ev ≤ 1 := by
  classical
  calc ∑ Q ∈ P.dist.support.filter ev, P.dist Q
      ≤ ∑ Q ∈ P.dist.support, P.dist Q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Q _ _ ↦ P.weight_nonneg Q
    _ = 1 := P.sum_eq_one

theorem prob_mono (P : ProbPoly R n) {ev₁ ev₂ : MvPolynomial (Fin n) R → Prop}
    (h : ∀ Q ∈ P.dist.support, ev₁ Q → ev₂ Q) : P.prob ev₁ ≤ P.prob ev₂ := by
  classical
  refine sum_le_sum_of_subset_of_nonneg ?_ fun Q _ _ ↦ P.weight_nonneg Q
  intro Q hQ
  simp only [mem_filter] at hQ ⊢
  exact ⟨hQ.1, h Q hQ.1 hQ.2⟩

@[simp]
theorem expect_const (P : ProbPoly R n) (c : ℝ) : P.expect (fun _ ↦ c) = c := by
  rw [expect, ← sum_mul, P.sum_eq_one, one_mul]

theorem expect_add (P : ProbPoly R n) (g₁ g₂ : MvPolynomial (Fin n) R → ℝ) :
    P.expect (fun Q ↦ g₁ Q + g₂ Q) = P.expect g₁ + P.expect g₂ := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_sum {α : Type*} (P : ProbPoly R n) (s : Finset α)
    (g : α → MvPolynomial (Fin n) R → ℝ) :
    P.expect (fun Q ↦ ∑ a ∈ s, g a Q) = ∑ a ∈ s, P.expect (g a) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_mono (P : ProbPoly R n) {g₁ g₂ : MvPolynomial (Fin n) R → ℝ}
    (h : ∀ Q ∈ P.dist.support, g₁ Q ≤ g₂ Q) : P.expect g₁ ≤ P.expect g₂ :=
  sum_le_sum fun Q hQ ↦ mul_le_mul_of_nonneg_left (h Q hQ) (P.weight_nonneg Q)

theorem expect_nonneg (P : ProbPoly R n) {g : MvPolynomial (Fin n) R → ℝ}
    (h : ∀ Q ∈ P.dist.support, 0 ≤ g Q) : 0 ≤ P.expect g :=
  sum_nonneg fun Q hQ ↦ mul_nonneg (P.weight_nonneg Q) (h Q hQ)

theorem prob_not (P : ProbPoly R n) (ev : MvPolynomial (Fin n) R → Prop) :
    P.prob (fun Q ↦ ¬ev Q) = 1 - P.prob ev := by
  classical
  have h1 : P.prob ev + P.prob (fun Q ↦ ¬ev Q) = 1 := by
    rw [prob_eq_expect, prob_eq_expect, ← P.expect_add]
    refine (sum_congr rfl fun Q _ ↦ ?_).trans (P.expect_const 1)
    by_cases h : ev Q <;> simp [h]
  linarith

theorem prob_or_le (P : ProbPoly R n) (ev₁ ev₂ : MvPolynomial (Fin n) R → Prop) :
    P.prob (fun Q ↦ ev₁ Q ∨ ev₂ Q) ≤ P.prob ev₁ + P.prob ev₂ := by
  classical
  rw [prob_eq_expect, prob_eq_expect, prob_eq_expect, ← P.expect_add]
  refine P.expect_mono fun Q _ ↦ ?_
  by_cases h1 : ev₁ Q <;> by_cases h2 : ev₂ Q <;> simp [h1, h2]

/-- **First-moment averaging (minimum)**: there exists `Q` in the support of `P` (hence of degree
at most `P.degree`) with `g Q ≤ P.expect g`. -/
theorem exists_le_expect (P : ProbPoly R n) (g : MvPolynomial (Fin n) R → ℝ) :
    ∃ Q ∈ P.dist.support, g Q ≤ P.expect g := by
  by_contra hall
  push Not at hall
  have hlt : ∑ Q ∈ P.dist.support, P.dist Q * P.expect g <
      ∑ Q ∈ P.dist.support, P.dist Q * g Q :=
    sum_lt_sum_of_nonempty P.support_nonempty fun Q hQ ↦
      mul_lt_mul_of_pos_left (hall Q hQ) (P.weight_pos_of_mem_support hQ)
  rw [← sum_mul, P.sum_eq_one, one_mul] at hlt
  exact lt_irrefl (P.expect g) hlt

/-- **Markov's inequality** for finite-support probabilistic polynomials. -/
theorem markov_prob_ge_le (P : ProbPoly R n) {g : MvPolynomial (Fin n) R → ℝ}
    (hg : ∀ Q ∈ P.dist.support, 0 ≤ g Q) {t : ℝ} (ht : 0 < t) :
    P.prob (fun Q ↦ t ≤ g Q) ≤ P.expect g / t := by
  classical
  rw [le_div_iff₀ ht, prob, sum_mul]
  calc ∑ Q ∈ P.dist.support.filter (fun Q ↦ t ≤ g Q), P.dist Q * t
      ≤ ∑ Q ∈ P.dist.support.filter (fun Q ↦ t ≤ g Q), P.dist Q * g Q :=
        sum_le_sum fun Q hQ ↦ mul_le_mul_of_nonneg_left (mem_filter.mp hQ).2 (P.weight_nonneg Q)
    _ ≤ ∑ Q ∈ P.dist.support, P.dist Q * g Q :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Q hQ _ ↦
          mul_nonneg (P.weight_nonneg Q) (hg Q hQ)

/-- **Reverse Markov inequality** for `[0, 1]`-bounded functionals: if `g ∈ [0, 1]` has
`P.expect g ≥ μ`, then `P.prob (fun Q ↦ g Q < μ / 2) ≤
  1 - μ / 2` (and strictly `< 1` if `μ > 0`). -/
theorem prob_gt_half_expect_ge (P : ProbPoly R n) {g : MvPolynomial (Fin n) R → ℝ}
    (hg1 : ∀ Q ∈ P.dist.support, g Q ≤ 1) :
    P.expect g / 2 ≤ P.prob (fun Q ↦ P.expect g / 2 < g Q) := by
  classical
  set c := P.expect g / 2
  by_cases hc : 0 ≤ c
  · have hbound : P.expect g ≤ P.prob (fun Q ↦ c < g Q) + c := by
      calc P.expect g
          = (∑ Q ∈ P.dist.support.filter (fun Q ↦ c < g Q), P.dist Q * g Q) +
            (∑ Q ∈ P.dist.support.filter (fun Q ↦ ¬c < g Q), P.dist Q * g Q) :=
            (sum_filter_add_sum_filter_not _ _ _).symm
        _ ≤ (∑ Q ∈ P.dist.support.filter (fun Q ↦ c < g Q), P.dist Q * 1) +
            (∑ Q ∈ P.dist.support, P.dist Q * c) :=
            add_le_add
              (sum_le_sum fun Q hQ ↦
                mul_le_mul_of_nonneg_left (hg1 Q (mem_filter.mp hQ).1) (P.weight_nonneg Q))
              ((sum_le_sum fun Q hQ ↦ mul_le_mul_of_nonneg_left
                  (not_lt.mp (mem_filter.mp hQ).2) (P.weight_nonneg Q)).trans
                (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                  fun Q _ _ ↦ mul_nonneg (P.weight_nonneg Q) hc))
        _ = P.prob (fun Q ↦ c < g Q) + c := by
            simp [prob, ← sum_mul, P.sum_eq_one]
    have h2 : P.expect g = 2 * c := by dsimp [c]; ring
    linarith
  · exact (lt_of_not_ge hc).le.trans (P.prob_nonneg _)

/-- **Pushforward probabilistic polynomial** from an arbitrary finite probability space `(Ω, w)` via
a polynomial family `Φ : Ω → MvPolynomial (Fin n) R`. -/
noncomputable def ofFinDist {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (Φ : Ω → MvPolynomial (Fin n) R) : ProbPoly R n := by
  classical
  have hsum_at : ∀ (s : Finset Ω) (Q : MvPolynomial (Fin n) R),
      (∑ ω ∈ s, Finsupp.single (Φ ω) (w ω)) Q =
        ∑ ω ∈ s, if Φ ω = Q then w ω else 0 := fun s Q ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [sum_insert ha, Finsupp.add_apply, ih, sum_insert ha, Finsupp.single_apply]
  refine
    { dist := ∑ ω : Ω, Finsupp.single (Φ ω) (w ω)
      weight_nonneg := fun Q ↦ by
        rw [hsum_at]
        exact sum_nonneg fun ω _ ↦ by split_ifs <;> [exact hw ω; exact le_rfl]
      sum_eq_one := ?_ }
  let d : MvPolynomial (Fin n) R →₀ ℝ := ∑ ω : Ω, Finsupp.single (Φ ω) (w ω)
  let img : Finset (MvPolynomial (Fin n) R) := univ.image Φ
  have hsub : d.support ⊆ img := fun Q hQ ↦ by
    have hne : d Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
    rw [show d Q = ∑ ω : Ω, if Φ ω = Q then w ω else 0 from hsum_at univ Q] at hne
    obtain ⟨ω, _, hω⟩ := exists_ne_zero_of_sum_ne_zero hne
    have hΦ : Φ ω = Q := by by_contra h; simp [h] at hω
    exact mem_image.mpr ⟨ω, mem_univ ω, hΦ⟩
  calc ∑ Q ∈ d.support, d Q
      = ∑ Q ∈ img, d Q := sum_subset hsub fun Q _ hnot ↦ Finsupp.notMem_support_iff.mp hnot
    _ = ∑ Q ∈ img, ∑ ω : Ω, if Φ ω = Q then w ω else 0 :=
        sum_congr rfl fun Q _ ↦ hsum_at univ Q
    _ = ∑ ω : Ω, ∑ Q ∈ img, if Φ ω = Q then w ω else 0 := sum_comm
    _ = ∑ ω : Ω, w ω := sum_congr rfl fun ω _ ↦ by
        rw [sum_eq_single (Φ ω)]
        · simp
        · intro Q _ hQ; simp [Ne.symm hQ]
        · intro h; exact absurd (mem_image_of_mem Φ (mem_univ ω)) h
    _ = 1 := hsum

theorem mem_support_ofFinDist {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {hw : ∀ ω, 0 ≤ w ω} {hsum : ∑ ω : Ω, w ω = 1}
    {Φ : Ω → MvPolynomial (Fin n) R} {Q : MvPolynomial (Fin n) R}
    (hQ : Q ∈ (ofFinDist w hw hsum Φ).dist.support) :
    ∃ ω : Ω, w ω ≠ 0 ∧ Φ ω = Q := by
  classical
  have hsum_at : ∀ s : Finset Ω,
      (∑ ω ∈ s, Finsupp.single (Φ ω) (w ω)) Q =
        ∑ ω ∈ s, if Φ ω = Q then w ω else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [sum_insert ha, Finsupp.add_apply, ih, sum_insert ha, Finsupp.single_apply]
  have hne : (ofFinDist w hw hsum Φ).dist Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
  change (∑ ω : Ω, Finsupp.single (Φ ω) (w ω)) Q ≠ 0 at hne
  rw [hsum_at] at hne
  obtain ⟨ω, _, hω⟩ := exists_ne_zero_of_sum_ne_zero hne
  by_cases h : Φ ω = Q
  · exact ⟨ω, by simpa [h] using hω, h⟩
  · simp [h] at hω

theorem degree_ofFinDist_le {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
    {hw : ∀ ω, 0 ≤ w ω} {hsum : ∑ ω : Ω, w ω = 1}
    {Φ : Ω → MvPolynomial (Fin n) R} {d : ℕ}
    (hd : ∀ ω : Ω, w ω ≠ 0 → (Φ ω).totalDegree ≤ d) :
    (ofFinDist w hw hsum Φ).degree ≤ d :=
  degree_le_iff.mpr fun _ hQ ↦ by
    rcases mem_support_ofFinDist hQ with ⟨ω, hwω, rfl⟩
    exact hd ω hwω

theorem expect_ofFinDist {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (Φ : Ω → MvPolynomial (Fin n) R) (g : MvPolynomial (Fin n) R → ℝ) :
    (ofFinDist w hw hsum Φ).expect g = ∑ ω : Ω, w ω * g (Φ ω) := by
  classical
  have hsum_at : ∀ (s : Finset Ω) (Q : MvPolynomial (Fin n) R),
      (∑ ω ∈ s, Finsupp.single (Φ ω) (w ω)) Q =
        ∑ ω ∈ s, if Φ ω = Q then w ω else 0 := fun s Q ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [sum_insert ha, Finsupp.add_apply, ih, sum_insert ha, Finsupp.single_apply]
  let P := ofFinDist w hw hsum Φ
  let img : Finset (MvPolynomial (Fin n) R) := univ.image Φ
  have hsub : P.dist.support ⊆ img := fun Q hQ ↦ by
    rcases mem_support_ofFinDist hQ with ⟨ω, _, rfl⟩
    exact mem_image_of_mem Φ (mem_univ ω)
  calc ∑ Q ∈ P.dist.support, P.dist Q * g Q
      = ∑ Q ∈ img, P.dist Q * g Q :=
        sum_subset hsub fun Q _ hnot ↦ by rw [Finsupp.notMem_support_iff.mp hnot, zero_mul]
    _ = ∑ Q ∈ img, ∑ ω : Ω, (if Φ ω = Q then w ω else 0) * g Q :=
        sum_congr rfl fun Q _ ↦ by
          change (∑ ω : Ω, Finsupp.single (Φ ω) (w ω)) Q * g Q = _
          rw [hsum_at, sum_mul]
    _ = ∑ ω : Ω, ∑ Q ∈ img, if Φ ω = Q then w ω * g Q else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun ω _ ↦ sum_congr rfl fun Q _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ ω : Ω, w ω * g (Φ ω) := sum_congr rfl fun ω _ ↦ by
        rw [sum_eq_single (Φ ω)]
        · simp
        · intro Q _ hQ; simp [Ne.symm hQ]
        · intro h; exact absurd (mem_image_of_mem Φ (mem_univ ω)) h

theorem prob_ofFinDist {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω : Ω, w ω = 1)
    (Φ : Ω → MvPolynomial (Fin n) R) (ev : MvPolynomial (Fin n) R → Prop)
    [DecidablePred fun ω ↦ ev (Φ ω)] :
    (ofFinDist w hw hsum Φ).prob ev =
      ∑ ω ∈ univ.filter (fun ω ↦ ev (Φ ω)), w ω := by
  let _ : DecidablePred ev := fun _ ↦ Classical.propDecidable _
  rw [prob_eq_expect, expect_ofFinDist, sum_filter]
  refine sum_congr rfl fun ω _ ↦ ?_
  by_cases h : ev (Φ ω) <;> simp [h]

/-- **Uniform finite-family probabilistic polynomial**: draws `ω` uniformly from a finite nonempty
type `Ω` and outputs `Φ ω`. -/
noncomputable def ofUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Φ : Ω → MvPolynomial (Fin n) R) : ProbPoly R n :=
  ofFinDist (fun _ ↦ 1 / (Fintype.card Ω : ℝ))
    (fun _ ↦ by positivity)
    (by
      have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp [hpos])
    Φ

theorem mem_support_ofUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {Φ : Ω → MvPolynomial (Fin n) R} {Q : MvPolynomial (Fin n) R}
    (hQ : Q ∈ (ofUniform Φ).dist.support) : ∃ ω : Ω, Φ ω = Q := by
  obtain ⟨ω, _, h⟩ := mem_support_ofFinDist hQ
  exact ⟨ω, h⟩

theorem degree_ofUniform_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Φ : Ω → MvPolynomial (Fin n) R) {d : ℕ} (hd : ∀ ω, (Φ ω).totalDegree ≤ d) :
    (ofUniform Φ).degree ≤ d :=
  degree_ofFinDist_le fun ω _ ↦ hd ω

theorem expect_ofUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Φ : Ω → MvPolynomial (Fin n) R) (g : MvPolynomial (Fin n) R → ℝ) :
    (ofUniform Φ).expect g = (∑ ω : Ω, g (Φ ω)) / (Fintype.card Ω : ℝ) := by
  rw [ofUniform, expect_ofFinDist, ← mul_sum, one_div_mul_eq_div]

theorem prob_ofUniform {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (Φ : Ω → MvPolynomial (Fin n) R) (ev : MvPolynomial (Fin n) R → Prop)
    [DecidablePred fun ω : Ω ↦ ev (Φ ω)] :
    (ofUniform Φ).prob ev =
      (#(univ.filter (fun ω : Ω ↦ ev (Φ ω))) : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [ofUniform, prob_ofFinDist, sum_const, nsmul_eq_mul, mul_one_div]

/-- **Independent tuple combination**: given probabilistic polynomials `Ps i : ProbPoly R (m i)` for
`i : Fin k`, draws `(Q₀, …, Q_{k-1})` independently and outputs `Φ Q`. -/
noncomputable def indepCombine {k : ℕ} {m : Fin k → ℕ}
    (Ps : ∀ i : Fin k, ProbPoly R (m i))
    (Φ : (∀ i : Fin k, MvPolynomial (Fin (m i)) R) → MvPolynomial (Fin n) R) :
    ProbPoly R n :=
  ofFinDist (Ω := ∀ i : Fin k, (Ps i).dist.support)
    (fun ω ↦ ∏ i : Fin k, (Ps i).dist (ω i).1)
    (fun ω ↦ prod_nonneg fun i _ ↦ (Ps i).weight_nonneg (ω i).1)
    (by
      rw [(Fintype.prod_sum (fun i (q : (Ps i).dist.support) ↦ (Ps i).dist q.1)).symm]
      refine prod_eq_one fun i _ ↦ ?_
      exact (sum_attach ((Ps i).dist.support) (fun Q ↦ (Ps i).dist Q)).trans (Ps i).sum_eq_one)
    (fun ω ↦ Φ (fun i ↦ (ω i).1))

theorem degree_indepCombine_le {k : ℕ} {m : Fin k → ℕ}
    (Ps : ∀ i : Fin k, ProbPoly R (m i))
    (Φ : (∀ i : Fin k, MvPolynomial (Fin (m i)) R) → MvPolynomial (Fin n) R)
    {d : ℕ}
    (hd : ∀ Q : (∀ i : Fin k, MvPolynomial (Fin (m i)) R),
      (∀ i, (Q i).totalDegree ≤ (Ps i).degree) → (Φ Q).totalDegree ≤ d) :
    (indepCombine Ps Φ).degree ≤ d := by
  rw [indepCombine]
  exact degree_ofFinDist_le fun ω _ ↦ hd (fun i ↦ (ω i).1)
    fun i ↦ (Ps i).totalDegree_le_degree (ω i).2

theorem prob_indepCombine {k : ℕ} {m : Fin k → ℕ}
    (Ps : ∀ i : Fin k, ProbPoly R (m i))
    (Φ : (∀ i : Fin k, MvPolynomial (Fin (m i)) R) → MvPolynomial (Fin n) R)
    (ev : MvPolynomial (Fin n) R → Prop)
    [DecidablePred fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦ ev (Φ (fun i ↦ (ω i).1))] :
    (indepCombine Ps Φ).prob ev =
      ∑ ω ∈ univ.filter
        (fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦ ev (Φ (fun i ↦ (ω i).1))),
        ∏ i : Fin k, (Ps i).dist (ω i).1 :=
  prob_ofFinDist _ _ _ _ ev

/-- Product rule for coordinatewise events under `indepCombine`. -/
theorem sum_prod_coord_event {k : ℕ} {m : Fin k → ℕ}
    (Ps : ∀ i : Fin k, ProbPoly R (m i))
    (ev : ∀ i : Fin k, MvPolynomial (Fin (m i)) R → Prop)
    [DecidablePred fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦ ∀ i, ev i (ω i).1] :
    (∑ ω ∈ univ.filter
      (fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦ ∀ i, ev i (ω i).1),
      ∏ i : Fin k, (Ps i).dist (ω i).1) =
    ∏ i : Fin k, (Ps i).prob (ev i) := by
  let dEv : ∀ i, DecidablePred (ev i) := fun _ _ ↦ Classical.propDecidable _
  let S : ∀ i : Fin k, Finset (Ps i).dist.support :=
    fun i ↦ @Finset.filter _ (fun q : (Ps i).dist.support ↦ ev i q.1) (fun q ↦ dEv i q.1) univ
  have hset : (∑ ω ∈ @Finset.filter _ (fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦
        ∀ i, ev i (ω i).1) ‹_› univ, ∏ i : Fin k, (Ps i).dist (ω i).1) =
      ∑ ω ∈ Fintype.piFinset S, ∏ i : Fin k, (Ps i).dist (ω i).1 := by
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext ω; simp [S, Fintype.mem_piFinset]
  rw [hset, ← prod_univ_sum S (fun i q ↦ (Ps i).dist q.1)]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [prob_eq_expect, expect]
  let fi : Finset (MvPolynomial (Fin (m i)) R) :=
    @Finset.filter _ (ev i) (dEv i) (Ps i).dist.support
  calc ∑ q ∈ S i, (Ps i).dist q.1
      = ∑ Q ∈ fi, (Ps i).dist Q :=
        sum_bij (fun q _ ↦ q.1)
          (fun q hq ↦ by simp only [S, fi, mem_filter] at hq ⊢; exact ⟨q.2, hq.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun Q hQ ↦ by
            simp only [S, fi, mem_filter] at hQ ⊢
            exact ⟨⟨Q, hQ.1⟩, ⟨mem_univ _, hQ.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
    _ = ∑ Q ∈ (Ps i).dist.support, (Ps i).dist Q * if ev i Q then 1 else 0 := by
        rw [show fi = @Finset.filter _ (ev i) (dEv i) (Ps i).dist.support from rfl, sum_filter]
        refine sum_congr rfl fun Q _ ↦ ?_
        by_cases h : ev i Q <;> simp [h]

/-- Union bound over independent coordinates under `indepCombine`. -/
theorem sum_exists_coord_event_le {k : ℕ} {m : Fin k → ℕ}
    (Ps : ∀ i : Fin k, ProbPoly R (m i))
    (ev : ∀ i : Fin k, MvPolynomial (Fin (m i)) R → Prop)
    [DecidablePred fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦ ∃ i, ev i (ω i).1] :
    (∑ ω ∈ univ.filter
      (fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦ ∃ i, ev i (ω i).1),
      ∏ i : Fin k, (Ps i).dist (ω i).1) ≤
    ∑ i : Fin k, (Ps i).prob (ev i) := by
  let decEv : ∀ i, DecidablePred (ev i) := fun _ _ ↦ Classical.propDecidable _
  let _ : ∀ i, DecidablePred (fun ω : (∀ j : Fin k, (Ps j).dist.support) ↦ ev i (ω i).1) :=
    fun i ω ↦ decEv i (ω i).1
  let Ω := ∀ i : Fin k, (Ps i).dist.support
  let _ : DecidableEq Ω := Classical.decEq Ω
  have hw : ∀ ω : Ω, 0 ≤ ∏ i : Fin k, (Ps i).dist (ω i).1 :=
    fun ω ↦ prod_nonneg fun i _ ↦ (Ps i).weight_nonneg (ω i).1
  have hbi : (∑ ω ∈ @Finset.filter Ω (fun ω ↦ ∃ i, ev i (ω i).1) ‹_› univ,
        ∏ i : Fin k, (Ps i).dist (ω i).1) =
      ∑ ω ∈ univ.biUnion (fun i : Fin k ↦ univ.filter (fun ω : Ω ↦ ev i (ω i).1)),
        ∏ i : Fin k, (Ps i).dist (ω i).1 := by
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext ω; simp
  have hbiu_le : ∀ s : Finset (Fin k),
      (∑ ω ∈ s.biUnion (fun i ↦ univ.filter (fun ω : Ω ↦ ev i (ω i).1)),
        ∏ i : Fin k, (Ps i).dist (ω i).1) ≤
      ∑ i ∈ s, ∑ ω ∈ univ.filter (fun ω : Ω ↦ ev i (ω i).1),
        ∏ j : Fin k, (Ps j).dist (ω j).1 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [biUnion_insert, sum_insert ha]
        have hun := sum_union_inter
          (s₁ := univ.filter (fun ω : Ω ↦ ev a (ω a).1))
          (s₂ := t.biUnion (fun i ↦ univ.filter (fun ω : Ω ↦ ev i (ω i).1)))
          (f := fun ω ↦ ∏ i : Fin k, (Ps i).dist (ω i).1)
        have hnn : 0 ≤ ∑ ω ∈ univ.filter (fun ω : Ω ↦ ev a (ω a).1) ∩
            t.biUnion (fun i ↦ univ.filter (fun ω : Ω ↦ ev i (ω i).1)),
            ∏ i : Fin k, (Ps i).dist (ω i).1 := sum_nonneg fun ω _ ↦ hw ω
        linarith
  rw [hbi]
  refine (hbiu_le univ).trans (le_of_eq (sum_congr rfl fun i₀ _ ↦ ?_))
  have hfilt : (∑ ω ∈ univ.filter (fun ω : Ω ↦ ev i₀ (ω i₀).1),
      ∏ j : Fin k, (Ps j).dist (ω j).1) =
      ∏ i : Fin k, (Ps i).prob (fun Q ↦ if i = i₀ then ev i Q else True) := by
    let _ : DecidablePred (fun ω : Ω ↦ ∀ i, if i = i₀ then ev i (ω i).1 else True) :=
      fun _ ↦ Classical.propDecidable _
    rw [← sum_prod_coord_event Ps (fun i Q ↦ if i = i₀ then ev i Q else True)]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h i ↦ ?_, fun h ↦ by simpa using h i₀⟩
    split_ifs with hi
    exact hi ▸ h
  rw [hfilt, prod_eq_single i₀]
  · simp
  · intro i _ hne
    let _ : DecidablePred (fun Q : MvPolynomial (Fin (m i)) R ↦
      if i = i₀ then ev i Q else True) := fun _ ↦ Classical.propDecidable _
    have htr : (Ps i).prob (fun Q ↦ if i = i₀ then ev i Q else True) =
        (Ps i).expect (fun _ ↦ 1) := by
      rw [prob_eq_expect]
      exact sum_congr rfl fun Q _ ↦ by simp [hne]
    exact htr.trans ((Ps i).expect_const 1)
  · intro h; exact absurd (mem_univ i₀) h

/-- Combined union-bound inequality for `indepCombine`: if `ev (Φ Q)` implies `∃ i, bad i (Q i)` on
the product support, then `(indepCombine Ps Φ).prob ev ≤ ∑ i, (Ps i).prob (bad i)`. -/
theorem prob_indepCombine_le_sum_of_imp {k : ℕ} {m : Fin k → ℕ}
    (Ps : ∀ i : Fin k, ProbPoly R (m i))
    (Φ : (∀ i : Fin k, MvPolynomial (Fin (m i)) R) → MvPolynomial (Fin n) R)
    (ev : MvPolynomial (Fin n) R → Prop)
    (bad : ∀ i : Fin k, MvPolynomial (Fin (m i)) R → Prop)
    (himp : ∀ Q : (∀ i : Fin k, MvPolynomial (Fin (m i)) R),
      (∀ i, Q i ∈ (Ps i).dist.support) → ev (Φ Q) → ∃ i, bad i (Q i)) :
    (indepCombine Ps Φ).prob ev ≤ ∑ i : Fin k, (Ps i).prob (bad i) := by
  let d1 : DecidablePred (fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦
    ev (Φ (fun i ↦ (ω i).1))) := fun _ ↦ Classical.propDecidable _
  let d2 : DecidablePred (fun ω : (∀ i : Fin k, (Ps i).dist.support) ↦
    ∃ i, bad i (ω i).1) := fun _ ↦ Classical.propDecidable _
  rw [@prob_indepCombine _ _ _ _ _ Ps Φ ev d1]
  refine (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ ↦
    prod_nonneg fun i _ ↦ (Ps i).weight_nonneg (ω i).1).trans
    (@sum_exists_coord_event_le _ _ _ _ Ps bad d2)
  intro ω hω
  exact (@mem_filter _ _ d2 _ _).mpr ⟨mem_univ ω,
    himp (fun i ↦ (ω i).1) (fun i ↦ (ω i).2) ((@mem_filter _ _ d1 _ _).mp hω).2⟩

/-- Pointwise approximation error `Pr_{Q ~ P}[Q(x) ≠ f(x)]`. -/
@[expose] noncomputable def errorProb (P : ProbPoly R n) (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  P.prob (fun Q ↦ evalBitString Q x ≠ bitVal R (f x))

/-- `P` is an **`ε`-error probabilistic polynomial** for `f` if for every `x ∈ {0, 1}^n`,
`Pr_{Q ~ P}[Q(x) ≠ f(x)] ≤ ε`. -/
@[expose] def Approximates (P : ProbPoly R n) (ε : ℝ) (f : BooleanFunction n) : Prop :=
  ∀ x : BitString n, P.errorProb f x ≤ ε

theorem Approximates.mono {P : ProbPoly R n} {ε δ : ℝ} {f : BooleanFunction n}
    (hP : P.Approximates ε f) (hεδ : ε ≤ δ) : P.Approximates δ f :=
  fun x ↦ (hP x).trans hεδ

theorem approximates_pure {Q : MvPolynomial (Fin n) R} {f : BooleanFunction n}
    (hQ : ∀ x : BitString n, evalBitString Q x = bitVal R (f x)) {ε : ℝ} (hε : 0 ≤ ε) :
    (pure Q).Approximates ε f := by
  classical
  intro x
  have hemp : (pure Q).dist.support.filter
      (fun P ↦ evalBitString P x ≠ bitVal R (f x)) = ∅ := by
    ext P
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro hP
    have hPQ : P = Q := by
      have hne : (Finsupp.single Q (1 : ℝ)) P ≠ 0 := Finsupp.mem_support_iff.mp hP
      by_contra h; simp [h] at hne
    subst hPQ
    exact not_not.mpr (hQ x)
  simp [errorProb, prob, hemp, hε]

/-- Pushforward of a probabilistic polynomial along any polynomial map `ψ` (e.g. negation, ring
homomorphism, or variable restriction). -/
noncomputable def mapPoly {S : Type*} [CommRing S] {m : ℕ} (P : ProbPoly R n)
    (ψ : MvPolynomial (Fin n) R → MvPolynomial (Fin m) S) : ProbPoly S m :=
  ofFinDist (Ω := P.dist.support) (fun q ↦ P.dist q.1)
    (fun q ↦ P.weight_nonneg q.1)
    ((sum_attach P.dist.support (fun Q ↦ P.dist Q)).trans P.sum_eq_one)
    (fun q ↦ ψ q.1)

theorem degree_mapPoly_le {S : Type*} [CommRing S] {m : ℕ} (P : ProbPoly R n)
    (ψ : MvPolynomial (Fin n) R → MvPolynomial (Fin m) S) {d : ℕ}
    (hψ : ∀ Q ∈ P.dist.support, (ψ Q).totalDegree ≤ d) :
    (P.mapPoly ψ).degree ≤ d := by
  rw [mapPoly]; exact degree_ofFinDist_le fun q _ ↦ hψ q.1 q.2

theorem prob_mapPoly {S : Type*} [CommRing S] {m : ℕ} (P : ProbPoly R n)
    (ψ : MvPolynomial (Fin n) R → MvPolynomial (Fin m) S)
    (ev : MvPolynomial (Fin m) S → Prop) :
    (P.mapPoly ψ).prob ev = P.prob (fun Q ↦ ev (ψ Q)) := by
  classical
  rw [prob_eq_expect, mapPoly]
  refine (expect_ofFinDist (Ω := P.dist.support) (fun q ↦ P.dist q.1) _ _
    (fun q ↦ ψ q.1) _).trans ?_
  rw [prob_eq_expect, expect,
    ← sum_attach P.dist.support (fun Q ↦ P.dist Q * if ev (ψ Q) then 1 else 0)]
  rfl

end Basic

end ProbPoly

/-! ### Probabilistic degree and basic properties -/

section ProbDegree

variable (R : Type*) [CommRing R]

/-- The **`ε`-error probabilistic degree** `pdeg_ε^R(f)` of a Boolean function
`f : BooleanFunction n` over `R`: the minimum `d : ℕ` such that `f` admits an `ε`-error
probabilistic polynomial of degree at most `d`. -/
noncomputable def probDegree {n : ℕ} (ε : ℝ) (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ P : ProbPoly R n, P.degree ≤ d ∧ P.Approximates ε f}

variable {R}

theorem exists_exact_probPoly {n : ℕ} (f : BooleanFunction n) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ P : ProbPoly R n, P.degree ≤ n ∧ P.Approximates ε f := by
  let Q : MvPolynomial (Fin n) R := multilinearExtension (fun x : BitString n ↦ bitVal R (f x))
  refine ⟨ProbPoly.pure Q, ?_, ProbPoly.approximates_pure (fun x ↦ ?_) hε⟩
  · rw [ProbPoly.degree_pure]
    simpa using totalDegree_multilinearExtension_le (R := R)
      (fun x : BitString n ↦ bitVal R (f x))
  · exact eval_multilinearExtension (fun y : BitString n ↦ bitVal R (f y)) x

theorem probDegree_le_of_approximates {n d : ℕ} {ε : ℝ} {f : BooleanFunction n}
    {P : ProbPoly R n} (hd : P.degree ≤ d) (hP : P.Approximates ε f) :
    probDegree R ε f ≤ d :=
  Nat.sInf_le ⟨P, hd, hP⟩

theorem exists_probPoly_probDegree {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    ∃ P : ProbPoly R n, P.degree ≤ probDegree R ε f ∧ P.Approximates ε f :=
  Nat.sInf_mem (s := {d : ℕ | ∃ P : ProbPoly R n, P.degree ≤ d ∧ P.Approximates ε f})
    ⟨n, exists_exact_probPoly f hε⟩

theorem probDegree_le_iff {n d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction n} :
    probDegree R ε f ≤ d ↔ ∃ P : ProbPoly R n, P.degree ≤ d ∧ P.Approximates ε f :=
  ⟨fun hle ↦ by
    rcases exists_probPoly_probDegree (R := R) hε f with ⟨P, hPd, hPf⟩
    exact ⟨P, hPd.trans hle, hPf⟩,
   fun ⟨P, hPd, hPf⟩ ↦ probDegree_le_of_approximates hPd hPf⟩

theorem probDegree_le_card {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    probDegree R ε f ≤ n := by
  rcases exists_exact_probPoly (R := R) f hε with ⟨P, hPn, hPf⟩
  exact probDegree_le_of_approximates hPn hPf

theorem probDegree_antitone {n : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ)
    (f : BooleanFunction n) :
    probDegree R δ f ≤ probDegree R ε f := by
  rcases exists_probPoly_probDegree (R := R) hε f with ⟨P, hPd, hPf⟩
  exact probDegree_le_of_approximates hPd (hPf.mono hεδ)

@[simp]
theorem probDegree_const {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (b : Bool) :
    probDegree R ε (fun _ : BitString n ↦ b) = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact probDegree_le_of_approximates (P := ProbPoly.pure (C (bitVal R b)))
    (by simp) (ProbPoly.approximates_pure (fun _ ↦ by simp) hε)

/-- For `ε ≥ 1 / 2`, the uniform coin-flip constant polynomial (`0` or `1` with probability `1/2`
each) achieves error at most `1 / 2 ≤ ε` with degree `0`. -/
theorem probDegree_eq_zero_of_half_le {n : ℕ} {ε : ℝ} (hε : 1 / 2 ≤ ε) (f : BooleanFunction n) :
    probDegree R ε f = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  let P : ProbPoly R n := ProbPoly.ofUniform (fun b : Bool ↦ C (bitVal R b))
  refine probDegree_le_of_approximates (P := P)
    (ProbPoly.degree_ofUniform_le _ fun b ↦ by simp) fun x ↦ ?_
  rw [ProbPoly.errorProb, ProbPoly.prob_ofUniform]
  have hsub : #(univ.filter (fun b : Bool ↦
      evalBitString (C (bitVal R b) : MvPolynomial (Fin n) R) x ≠ bitVal R (f x))) ≤ 1 := by
    have hs : univ.filter (fun b : Bool ↦
        evalBitString (C (bitVal R b) : MvPolynomial (Fin n) R) x ≠ bitVal R (f x)) ⊆
        {!(f x)} := by
      intro b hb
      simp only [mem_filter, mem_univ, true_and, evalBitString_C, mem_singleton] at hb ⊢
      cases b <;> cases hfx : f x <;> simp_all
    exact (card_le_card hs).trans (by simp)
  have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
  rw [hcard]
  have h1 : (#(univ.filter (fun ω : Bool ↦
      evalBitString (C (bitVal R ω) : MvPolynomial (Fin n) R) x ≠ bitVal R (f x))) : ℝ) ≤ 1 := by
    exact_mod_cast hsub
  linarith

/-- Any non-constant Boolean function has positive probabilistic degree over a nontrivial ring for
every `ε ∈ [0, 1 / 2)`. -/
theorem one_le_probDegree_of_ne [Nontrivial R] {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    {f : BooleanFunction n} {x y : BitString n} (hxy : f x ≠ f y) :
    1 ≤ probDegree R ε f := by
  classical
  by_contra hlt
  push Not at hlt
  have h0 : probDegree R ε f = 0 := by omega
  rcases exists_probPoly_probDegree (R := R) hε0 f with ⟨P, hPd, hPf⟩
  rw [h0] at hPd
  have hconst : ∀ Q ∈ P.dist.support, evalBitString Q x = evalBitString Q y := by
    intro Q hQ
    have hd0 : Q.totalDegree = 0 := Nat.eq_zero_of_le_zero (ProbPoly.degree_le_iff.mp hPd Q hQ)
    rw [totalDegree_eq_zero_iff_eq_C.mp hd0]
    simp
  have hbv_ne : bitVal R (f x) ≠ bitVal R (f y) := by
    cases hfx : f x <;> cases hfy : f y <;> simp_all [bitVal]
  have h1 : (1 : ℝ) ≤ P.errorProb f x + P.errorProb f y := by
    calc (1 : ℝ) = P.expect (fun _ ↦ 1) := (P.expect_const 1).symm
      _ ≤ P.prob (fun Q ↦
            evalBitString Q x ≠ bitVal R (f x) ∨ evalBitString Q y ≠ bitVal R (f y)) := by
          rw [ProbPoly.prob_eq_expect]
          refine P.expect_mono fun Q hQ ↦ ?_
          have hor : evalBitString Q x ≠ bitVal R (f x) ∨ evalBitString Q y ≠ bitVal R (f y) := by
            by_contra hboth; push Not at hboth
            exact hbv_ne (hboth.1.symm.trans ((hconst Q hQ).trans hboth.2))
          simp [hor]
      _ ≤ P.errorProb f x + P.errorProb f y := P.prob_or_le _ _
  linarith [hPf x, hPf y]

private lemma totalDegree_bind₁_le {ι κ : Type*} (g : ι → MvPolynomial κ R)
    (P : MvPolynomial ι R) {d : ℕ} (hg : ∀ i, (g i).totalDegree ≤ d) :
    (MvPolynomial.bind₁ g P).totalDegree ≤ P.totalDegree * d := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (g i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * d := sum_le_sum fun i _ ↦
        (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ = (s.sum fun _ e ↦ e) * d := by rw [Finsupp.sum, sum_mul]
    _ ≤ P.totalDegree * d := Nat.mul_le_mul_right d
        (Finset.le_sup (f := fun t : ι →₀ ℕ ↦ t.sum fun _ e ↦ e) hs)

/-- Negating the output (`x ↦ !f x`) preserves probabilistic degree (`Q ↦ 1 - Q`). -/
theorem probDegree_not {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    probDegree R ε (fun x ↦ !(f x)) = probDegree R ε f := by
  have hle : ∀ g : BooleanFunction n, probDegree R ε (fun x ↦ !(g x)) ≤ probDegree R ε g := by
    intro g
    rcases exists_probPoly_probDegree (R := R) hε g with ⟨P, hPd, hPg⟩
    let P' := P.mapPoly (fun Q ↦ 1 - Q)
    refine probDegree_le_of_approximates (P := P')
      (P.degree_mapPoly_le _ fun Q hQ ↦
        (totalDegree_sub _ _).trans (max_le (by simp) ((P.totalDegree_le_degree hQ).trans hPd)))
      fun x ↦ ?_
    rw [ProbPoly.errorProb, ProbPoly.prob_mapPoly]
    refine (P.prob_mono fun Q _ hne hQ ↦ hne ?_).trans (hPg x)
    simp only [evalBitString_sub, evalBitString_one, hQ]
    cases g x <;> simp [bitVal]
  apply le_antisymm (hle f)
  simpa using hle (fun x ↦ !(f x))

/-- Negating all input bits (`x ↦ f (fun i ↦ !x i)`) preserves probabilistic degree
(`X_i ↦ 1 - X_i`). -/
theorem probDegree_comp_not {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction n) :
    probDegree R ε (fun x ↦ f (fun i ↦ !(x i))) = probDegree R ε f := by
  have hle : ∀ g : BooleanFunction n,
      probDegree R ε (fun x ↦ g (fun i ↦ !(x i))) ≤ probDegree R ε g := by
    intro g
    rcases exists_probPoly_probDegree (R := R) hε g with ⟨P, hPd, hPg⟩
    let sub : Fin n → MvPolynomial (Fin n) R := fun i ↦ 1 - X i
    have hsub_deg : ∀ i, (sub i).totalDegree ≤ 1 := fun i ↦
      (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le i))
    let P' := P.mapPoly (MvPolynomial.bind₁ sub)
    refine probDegree_le_of_approximates (P := P')
      (P.degree_mapPoly_le _ fun Q hQ ↦ by
        simpa using (totalDegree_bind₁_le sub Q hsub_deg).trans
          (Nat.mul_le_mul_right 1 ((P.totalDegree_le_degree hQ).trans hPd))) fun x ↦ ?_
    rw [ProbPoly.errorProb, ProbPoly.prob_mapPoly]
    refine (P.prob_mono fun Q _ hne hQ ↦ hne ?_).trans (hPg (fun i ↦ !(x i)))
    have hev : evalBitString (MvPolynomial.bind₁ sub Q) x =
        evalBitString Q (fun i ↦ !(x i)) := by
      rw [evalBitString_bind₁]
      change MvPolynomial.eval (fun i ↦ evalBitString (sub i) x) Q =
        MvPolynomial.eval (bitPoint (fun i ↦ !(x i))) Q
      have hpt : (fun i ↦ evalBitString (sub i) x) = bitPoint (fun i ↦ !(x i)) := by
        ext i; dsimp [sub, bitPoint]; cases hx : x i <;> simp [hx, bitVal]
      rw [hpt]
    rw [hev, hQ]
  apply le_antisymm (hle f)
  simpa using hle (fun x ↦ f (fun i ↦ !(x i)))

/-- General affine/projection restriction monotonicity: if `g x = f (e x)` where each coordinate
`e x i` is either a variable `x (j i)` or a constant Boolean `b i`, then
`probDegree R ε g ≤ probDegree R ε f`. -/
theorem probDegree_subcube_le {m n : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    {f : BooleanFunction n} {g : BooleanFunction m}
    (wire : Fin n → Fin m ⊕ Bool)
    (hgf : ∀ x : BitString m, g x = f (fun i ↦ Sum.elim (fun j ↦ x j) id (wire i))) :
    probDegree R ε g ≤ probDegree R ε f := by
  rcases exists_probPoly_probDegree (R := R) hε f with ⟨P, hPd, hPf⟩
  let sub : Fin n → MvPolynomial (Fin m) R := fun i ↦
    match wire i with
    | Sum.inl j => X j
    | Sum.inr b => C (bitVal R b)
  have hsub_deg : ∀ i, (sub i).totalDegree ≤ 1 := fun i ↦ by
    dsimp [sub]; cases wire i with
    | inl j => exact totalDegree_X_le j
    | inr b => simp
  let P' := P.mapPoly (MvPolynomial.bind₁ sub)
  refine probDegree_le_of_approximates (P := P')
    (P.degree_mapPoly_le _ fun Q hQ ↦ by
      simpa using (totalDegree_bind₁_le sub Q hsub_deg).trans
        (Nat.mul_le_mul_right 1 ((P.totalDegree_le_degree hQ).trans hPd))) fun x ↦ ?_
  let y : BitString n := fun i ↦ Sum.elim (fun j ↦ x j) id (wire i)
  rw [ProbPoly.errorProb, ProbPoly.prob_mapPoly]
  refine (P.prob_mono fun Q _ hne hQ ↦ hne ?_).trans (hPf y)
  have hev : evalBitString (MvPolynomial.bind₁ sub Q) x = evalBitString Q y := by
    rw [evalBitString_bind₁]
    change MvPolynomial.eval (fun i ↦ evalBitString (sub i) x) Q =
      MvPolynomial.eval (bitPoint y) Q
    have hpt : (fun i ↦ evalBitString (sub i) x) = bitPoint y := by
      ext i; dsimp [sub, y, bitPoint]; cases wire i <;> simp
    rw [hpt]
  rw [hev, hQ, hgf x]

/-- Scalar extension along an arbitrary ring homomorphism `φ : R →+* S` never increases
probabilistic degree. -/
theorem probDegree_map_le {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (f : BooleanFunction n) :
    probDegree S ε f ≤ probDegree R ε f := by
  rcases exists_probPoly_probDegree (R := R) hε f with ⟨P, hPd, hPf⟩
  let P' := P.mapPoly (MvPolynomial.map φ)
  refine probDegree_le_of_approximates (P := P')
    (P.degree_mapPoly_le _ fun Q hQ ↦
      (Finset.sup_le fun d hd ↦
        Finset.le_sup (f := fun s : Fin n →₀ ℕ ↦ s.sum fun _ e ↦ e)
          (support_map_subset _ _ hd)).trans ((P.totalDegree_le_degree hQ).trans hPd))
    fun x ↦ ?_
  rw [ProbPoly.errorProb, ProbPoly.prob_mapPoly]
  refine (P.prob_mono fun Q _ hne hQ ↦ hne ?_).trans (hPf x)
  rw [evalBitString_map, hQ]
  cases f x <;> simp [bitVal]

end ProbDegree

/-! ### Harsha–Srinivasan Majority error reduction, composition, and mutually exclusive sums -/

section ClosureLaws

variable {R : Type*} [CommRing R]

/-- **Exact multilinear Majority absorbs arbitrary field errors on a strict minority of inputs**
(Harsha–Srinivasan 2019): if `M` is the multilinear extension of `strictMajority (2 * k + 1)` over
`R` and at least `k + 1` coordinates of `z : Fin (2 * k + 1) → R` equal `bitVal R b`, then
`eval z M = bitVal R b` regardless of the remaining (possibly non-Boolean) entries of `z`. -/
theorem eval_multilinearExtension_majority_of_majority_eq (k : ℕ) (b : Bool)
    (z : Fin (2 * k + 1) → R)
    [DecidablePred fun j : Fin (2 * k + 1) ↦ z j = bitVal R b]
    (hagree : k + 1 ≤ #(univ.filter (fun j : Fin (2 * k + 1) ↦ z j = bitVal R b))) :
    MvPolynomial.eval z
      (multilinearExtension (fun a : BitString (2 * k + 1) ↦
        bitVal R (strictMajority (2 * k + 1) a))) = bitVal R b := by
  let G : Finset (Fin (2 * k + 1)) := univ.filter (fun j : Fin (2 * k + 1) ↦ z j = bitVal R b)
  have hG_ge : k + 1 ≤ #G := hagree
  rw [eval_multilinearExtension_eq_sum]
  have hvan : ∀ a : BitString (2 * k + 1), (∃ j ∈ G, a j ≠ b) →
      MvPolynomial.eval z (indicatorPoly a : MvPolynomial (Fin (2 * k + 1)) R) = 0 := by
    intro a ⟨j, hjG, haj⟩
    rw [eval_indicatorPoly_apply]
    refine prod_eq_zero (mem_univ j) ?_
    have hzj : z j = bitVal R b := (mem_filter.mp hjG).2
    cases b <;> cases h : a j <;> simp_all [bitVal]
  have hmaj : ∀ a : BitString (2 * k + 1), (∀ j ∈ G, a j = b) →
      strictMajority (2 * k + 1) a = b := by
    intro a hall
    cases b
    · rw [strictMajority_eq_false_iff]
      have hsub : univ.filter (fun j : Fin (2 * k + 1) ↦ a j = true) ⊆ univ \ G := by
        intro j hj
        simp only [mem_filter, mem_sdiff, mem_univ, true_and] at hj ⊢
        intro hjG
        exact Bool.false_ne_true ((hall j hjG).symm.trans hj)
      have hcard := card_le_card hsub
      have hsdiff : #(univ \ G) = (2 * k + 1) - #G := by
        have := card_sdiff_add_card_eq_card (subset_univ G)
        simp only [card_univ, Fintype.card_fin] at this
        omega
      change weight a ≤ _ at hcard
      omega
    · rw [strictMajority_eq_true_iff]
      have hsub : G ⊆ univ.filter (fun j : Fin (2 * k + 1) ↦ a j = true) :=
        fun j hjG ↦ mem_filter.mpr ⟨mem_univ j, hall j hjG⟩
      have hcard := card_le_card hsub
      change #G ≤ weight a at hcard
      omega
  cases b
  · rw [bitVal_false]
    refine sum_eq_zero fun a _ ↦ ?_
    by_cases hall : ∀ j ∈ G, a j = false
    · have h0 : bitVal R (strictMajority (2 * k + 1) a) = 0 := by simp [hmaj a hall, bitVal]
      rw [h0, zero_mul]
    · push Not at hall
      rw [hvan a hall, mul_zero]
  · calc ∑ a : BitString (2 * k + 1),
          bitVal R (strictMajority (2 * k + 1) a) *
            eval z (indicatorPoly a : MvPolynomial (Fin (2 * k + 1)) R)
        = ∑ a : BitString (2 * k + 1),
            eval z (indicatorPoly a : MvPolynomial (Fin (2 * k + 1)) R) := by
          refine sum_congr rfl fun a _ ↦ ?_
          by_cases hall : ∀ j ∈ G, a j = true
          · have h1 : bitVal R (strictMajority (2 * k + 1) a) = 1 := by simp [hmaj a hall, bitVal]
            rw [h1, one_mul]
          · push Not at hall
            rw [hvan a hall, mul_zero]
      _ = ∏ j : Fin (2 * k + 1), ∑ c : Bool, (if c then z j else 1 - z j) := by
          simp_rw [eval_indicatorPoly_apply]
          exact (Fintype.prod_sum (fun j (c : Bool) ↦ if c then z j else 1 - z j)).symm
      _ = 1 := prod_eq_one fun j _ ↦ by simp
      _ = bitVal R true := bitVal_true.symm

/-- `k`-step Majority amplification on a single probabilistic polynomial `P`: combines `2 * k + 1`
independent draws from `P` via the exact multilinear Majority polynomial, multiplying degree by at
most `2 * k + 1` and reducing any pointwise error `p ∈ [0, 1/2]` to at most
`(4 * p * (1 - p)) ^ k` (and also at most `2^(2 * k + 1) * p^(k + 1)`). -/
noncomputable def ProbPoly.majorityAmplify {n : ℕ} (P : ProbPoly R n) (k : ℕ) : ProbPoly R n :=
  let ℓ := 2 * k + 1
  let M : MvPolynomial (Fin ℓ) R :=
    multilinearExtension (fun a : BitString ℓ ↦ bitVal R (strictMajority ℓ a))
  ProbPoly.indepCombine (fun _ : Fin ℓ ↦ P) (fun Qs ↦ MvPolynomial.bind₁ Qs M)

theorem ProbPoly.degree_majorityAmplify_le {n : ℕ} (P : ProbPoly R n) (k : ℕ) :
    (P.majorityAmplify k).degree ≤ (2 * k + 1) * P.degree := by
  refine ProbPoly.degree_indepCombine_le _ _ fun Qs hQs ↦ ?_
  refine (totalDegree_bind₁_le Qs _ hQs).trans ?_
  refine Nat.mul_le_mul_right P.degree ?_
  simpa using totalDegree_multilinearExtension_le (R := R)
    (fun a : BitString (2 * k + 1) ↦ bitVal R (strictMajority (2 * k + 1) a))

theorem ProbPoly.errorProb_majorityAmplify_le_binomial {n : ℕ} (P : ProbPoly R n) (k : ℕ)
    (f : BooleanFunction n) (x : BitString n) :
    (P.majorityAmplify k).errorProb f x ≤
      ∑ s ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose s : ℝ) * (P.errorProb f x) ^ s * (1 - P.errorProb f x) ^ (2 * k +
          1 - s) := by
  classical
  set ℓ := 2 * k + 1
  set p := P.errorProb f x
  let isBad : MvPolynomial (Fin n) R → Prop := fun Q ↦ evalBitString Q x ≠ bitVal R (f x)
  let Ω := Fin ℓ → P.dist.support
  rw [ProbPoly.errorProb, majorityAmplify, ProbPoly.prob_indepCombine]
  -- If `evalBitString (bind₁ Qs M) x ≠ bitVal R (f x)`, then strictly fewer than `k + 1`
  -- coordinates agree with `f x`, so at least `k + 1` coordinates satisfy `isBad`.
  let badMask : Ω → BitString ℓ := fun ω j ↦ decide (isBad (ω j).1)
  have hsub : univ.filter (fun ω : Ω ↦
      evalBitString (MvPolynomial.bind₁ (fun j ↦ (ω j).1)
        (multilinearExtension (fun a : BitString ℓ ↦ bitVal R (strictMajority ℓ a)))) x ≠
        bitVal R (f x)) ⊆
      univ.filter (fun ω : Ω ↦ k + 1 ≤ weight (badMask ω)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    by_contra hlt
    apply hω
    rw [evalBitString_bind₁]
    refine eval_multilinearExtension_majority_of_majority_eq k (f x)
      (fun j ↦ evalBitString (ω j).1 x) ?_
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ)))
      (fun j ↦ isBad (ω j).1)
    simp only [card_univ, Fintype.card_fin] at hpart
    have hbad_eq : #(univ.filter (fun j : Fin ℓ ↦ isBad (ω j).1)) = weight (badMask ω) := by
      simp [weight, badMask]
    have hgood_eq : #(univ.filter (fun j : Fin ℓ ↦ ¬isBad (ω j).1)) =
        #(univ.filter (fun j : Fin ℓ ↦ evalBitString (ω j).1 x = bitVal R (f x))) := by
      congr 1; ext j; simp [isBad]
    convert (show k + 1 ≤
        #(univ.filter (fun j : Fin ℓ ↦ evalBitString (ω j).1 x = bitVal R (f x))) by omega)
      using 2
  have hsum_le : (∑ ω ∈ univ.filter (fun ω : Ω ↦
        evalBitString (MvPolynomial.bind₁ (fun j ↦ (ω j).1)
          (multilinearExtension (fun a : BitString ℓ ↦ bitVal R (strictMajority ℓ a)))) x ≠
          bitVal R (f x)),
        ∏ j : Fin ℓ, P.dist (ω j).1) ≤
      ∑ ω ∈ univ.filter (fun ω : Ω ↦ k + 1 ≤ weight (badMask ω)),
        ∏ j : Fin ℓ, P.dist (ω j).1 :=
    sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ ↦
      prod_nonneg fun j _ ↦ P.weight_nonneg (ω j).1
  refine (le_of_eq (by refine sum_congr ?_ fun _ _ ↦ rfl; ext ω; simp [ℓ])).trans
    (hsum_le.trans (le_of_eq ?_))
  -- Partition `Ω` by the exact bad-coordinate mask `a : BitString ℓ` with `k + 1 ≤ weight a`.
  have hmask_prob : ∀ a : BitString ℓ,
      (∑ ω ∈ univ.filter (fun ω : Ω ↦ badMask ω = a), ∏ j : Fin ℓ, P.dist (ω j).1) =
        p ^ weight a * (1 - p) ^ (ℓ - weight a) := by
    intro a
    have hfilt : univ.filter (fun ω : Ω ↦ badMask ω = a) =
        univ.filter (fun ω : Ω ↦ ∀ j : Fin ℓ, if a j then isBad (ω j).1 else ¬isBad (ω j).1) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, funext_iff, badMask]
      refine forall_congr' fun j ↦ ?_
      cases a j <;> simp
    rw [hfilt, ProbPoly.sum_prod_coord_event (fun _ : Fin ℓ ↦ P)
      (fun j Q ↦ if a j = true then isBad Q else ¬isBad Q)]
    have hfac : ∀ j : Fin ℓ, P.prob (fun Q ↦ if a j then isBad Q else ¬isBad Q) =
        if a j then p else 1 - p := fun j ↦ by
      cases a j
      · simpa [p, ProbPoly.errorProb, isBad] using P.prob_not isBad
      · rfl
    simp_rw [hfac]
    rw [prod_ite, prod_const, prod_const]
    have ht : #(univ.filter (fun j : Fin ℓ ↦ a j = true)) = weight a := rfl
    have hf : #(univ.filter (fun j : Fin ℓ ↦ ¬a j = true)) = ℓ - weight a := by
      have hp' := card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ)))
        (fun j ↦ a j = true)
      simp only [card_univ, Fintype.card_fin] at hp'
      change weight a + _ = ℓ at hp'
      omega
    rw [ht, hf]
  have hbi : univ.filter (fun ω : Ω ↦ k + 1 ≤ weight (badMask ω)) =
      (univ.filter (fun a : BitString ℓ ↦ k + 1 ≤ weight a)).biUnion
        (fun a ↦ univ.filter (fun ω : Ω ↦ badMask ω = a)) := by
    ext ω; simp
  rw [hbi, sum_biUnion]
  · simp_rw [hmask_prob]
    have hlayer : univ.filter (fun a : BitString ℓ ↦ k + 1 ≤ weight a) =
        (Icc (k + 1) ℓ).biUnion (fun s ↦ weightLayer ℓ s) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, mem_weightLayer]
      refine ⟨fun h ↦ ⟨weight a, ⟨h, ?_⟩, rfl⟩, fun ⟨s, hs, hsa⟩ ↦ hsa ▸ hs.1⟩
      simpa [weight] using (card_filter_le (univ : Finset (Fin ℓ)) (fun j ↦ a j = true))
    rw [hlayer, sum_biUnion]
    · refine sum_congr rfl fun s _ ↦ ?_
      have hcon : ∀ a ∈ weightLayer ℓ s,
          p ^ weight a * (1 - p) ^ (ℓ - weight a) = p ^ s * (1 - p) ^ (ℓ - s) :=
        fun a ha ↦ by rw [mem_weightLayer.mp ha]
      rw [sum_congr rfl hcon, sum_const, card_weightLayer, nsmul_eq_mul, mul_assoc]
    · intro s₁ _ s₂ _ hne
      exact Finset.disjoint_left.mpr fun a h1 h2 ↦
        hne ((mem_weightLayer.mp h1).symm.trans (mem_weightLayer.mp h2))
  · intro a₁ _ a₂ _ hne
    exact Finset.disjoint_left.mpr fun ω h1 h2 ↦
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

/-- Crude power tail for `majorityAmplify`: error probability is at most
`2^(2 * k + 1) * (P.errorProb f x)^(k + 1)`, and for `P.errorProb f x ≤ ε ≤ 1 / 2` it is at most
`(4 * ε * (1 - ε)) ^ k`. -/
theorem ProbPoly.errorProb_majorityAmplify_le_pow {n : ℕ} (P : ProbPoly R n) (k : ℕ)
    (f : BooleanFunction n) (x : BitString n) :
    (P.majorityAmplify k).errorProb f x ≤ 2 ^ (2 * k + 1) * (P.errorProb f x) ^ (k + 1) := by
  set p := P.errorProb f x
  have hp0 : 0 ≤ p := P.prob_nonneg _
  have hp1 : p ≤ 1 := P.prob_le_one _
  refine (P.errorProb_majorityAmplify_le_binomial k f x).trans ?_
  calc ∑ s ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose s : ℝ) * p ^ s * (1 - p) ^ (2 * k + 1 - s)
      ≤ ∑ s ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose s : ℝ) * p ^ (k + 1) := by
        refine sum_le_sum fun s hs ↦ ?_
        have hks : k + 1 ≤ s := (mem_Icc.mp hs).1
        have hps : p ^ s ≤ p ^ (k + 1) := pow_le_pow_of_le_one hp0 hp1 hks
        have h1p : (1 - p) ^ (2 * k + 1 - s) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)
        calc ((2 * k + 1).choose s : ℝ) * p ^ s * (1 - p) ^ (2 * k + 1 - s)
            ≤ ((2 * k + 1).choose s : ℝ) * p ^ s * 1 :=
              mul_le_mul_of_nonneg_left h1p (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 s))
          _ ≤ ((2 * k + 1).choose s : ℝ) * p ^ (k + 1) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg _)
    _ = (∑ s ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose s : ℝ)) * p ^ (k + 1) :=
        (sum_mul _ _ _).symm
    _ ≤ (2 : ℝ) ^ (2 * k + 1) * p ^ (k + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
        have hsub : Icc (k + 1) (2 * k + 1) ⊆ range (2 * k + 2) := fun s hs ↦
          mem_range.mpr (by have := (mem_Icc.mp hs).2; omega)
        calc ∑ s ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose s : ℝ)
            ≤ ∑ s ∈ range (2 * k + 2), ((2 * k + 1).choose s : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
          _ = (2 : ℝ) ^ (2 * k + 1) := by
              rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

theorem ProbPoly.errorProb_majorityAmplify_le_four_mul {n : ℕ} (P : ProbPoly R n) (k : ℕ)
    {f : BooleanFunction n} {ε : ℝ} (hP : P.Approximates ε f) (hε : ε ≤ 1 / 2)
    (x : BitString n) :
    (P.majorityAmplify k).errorProb f x ≤ (4 * ε * (1 - ε)) ^ k := by
  set p := P.errorProb f x
  have hp0 : 0 ≤ p := P.prob_nonneg _
  have hpε : p ≤ ε := hP x
  have hp_half : p ≤ 1 / 2 := hpε.trans hε
  have hp1 : 0 ≤ 1 - p := by linarith
  have hmon_quad : p * (1 - p) ≤ ε * (1 - ε) := by
    have : ε * (1 - ε) - p * (1 - p) = (ε - p) * (1 - p - ε) := by ring
    nlinarith
  refine (P.errorProb_majorityAmplify_le_binomial k f x).trans ?_
  have hterm : ∀ s ∈ Icc (k + 1) (2 * k + 1),
      p ^ s * (1 - p) ^ (2 * k + 1 - s) ≤ (p * (1 - p)) ^ k := by
    intro s hs
    rcases mem_Icc.mp hs with ⟨hlo, hhi⟩
    have hsplit : p ^ s = p ^ k * p ^ (s - k) := by
      rw [← pow_add, show k + (s - k) = s by omega]
    have hps_le : p ^ (s - k) ≤ (1 - p) ^ (s - k) :=
      pow_le_pow_left₀ hp0 (by linarith) (s - k)
    calc p ^ s * (1 - p) ^ (2 * k + 1 - s)
        = p ^ k * (p ^ (s - k) * (1 - p) ^ (2 * k + 1 - s)) := by rw [hsplit]; ring
      _ ≤ p ^ k * ((1 - p) ^ (s - k) * (1 - p) ^ (2 * k + 1 - s)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hps_le (pow_nonneg hp1 _)) (pow_nonneg hp0 k)
      _ = p ^ k * (1 - p) ^ (k + 1) := by
          rw [← pow_add, show s - k + (2 * k + 1 - s) = k + 1 by omega]
      _ = (p * (1 - p)) ^ k * (1 - p) := by rw [mul_pow, pow_succ]; ring
      _ ≤ (p * (1 - p)) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (mul_nonneg hp0 hp1) k)
      _ = (p * (1 - p)) ^ k := mul_one _
  have hhalf_sum : ∑ s ∈ Icc (k + 1) (2 * k + 1), (2 * k + 1).choose s = 2 ^ (2 * k) := by
    have htot : ∑ s ∈ range (2 * k + 2), (2 * k + 1).choose s = 2 ^ (2 * k + 1) :=
      Nat.sum_range_choose (2 * k + 1)
    have hpart : range (2 * k + 2) = range (k + 1) ∪ Icc (k + 1) (2 * k + 1) := by
      ext s; simp only [mem_union, mem_range, mem_Icc]; omega
    have hdisj : Disjoint (range (k + 1)) (Icc (k + 1) (2 * k + 1)) := by
      rw [disjoint_left]; intro s h1 h2
      simp only [mem_range, mem_Icc] at h1 h2; omega
    have hsym : ∑ s ∈ range (k + 1), (2 * k + 1).choose s =
        ∑ t ∈ Icc (k + 1) (2 * k + 1), (2 * k + 1).choose t := by
      refine sum_nbij (fun s ↦ 2 * k + 1 - s)
        (fun s hs ↦ by have := mem_range.mp hs; simp only [mem_Icc]; omega)
        (fun a ha b hb h ↦ by
          have h1 : a < k + 1 := mem_range.mp ha
          have h2 : b < k + 1 := mem_range.mp hb
          dsimp only at h; omega)
        (fun t ht ↦ ⟨2 * k + 1 - t, by
          have := mem_Icc.mp ht; simp only [mem_coe, mem_range]; omega,
          by have := mem_Icc.mp ht; dsimp only; omega⟩)
        (fun s hs ↦ (Nat.choose_symm (by have := mem_range.mp hs; omega)).symm)
    rw [hpart, sum_union hdisj, hsym, pow_succ] at htot
    omega
  calc ∑ s ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose s : ℝ) * p ^ s * (1 - p) ^ (2 * k + 1 - s)
      ≤ ∑ s ∈ Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose s : ℝ) * (p * (1 - p)) ^ k :=
        sum_le_sum fun s hs ↦ by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hterm s hs) (Nat.cast_nonneg _)
    _ = (∑ s ∈ Icc (k + 1) (2 * k + 1), ((2 * k + 1).choose s : ℝ)) * (p * (1 - p)) ^ k :=
        (sum_mul _ _ _).symm
    _ = (4 : ℝ) ^ k * (p * (1 - p)) ^ k := by
        rw [← Nat.cast_sum, hhalf_sum, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
        norm_num
    _ = (4 * p * (1 - p)) ^ k := by rw [← mul_pow]; ring_nf
    _ ≤ (4 * ε * (1 - ε)) ^ k := pow_le_pow_left₀ (by nlinarith) (by nlinarith) k

/-- **Harsha–Srinivasan Majority error reduction for probabilistic polynomials**
(Harsha–Srinivasan 2019): for any `0 < δ < ε ≤ 1 / 3`, any Boolean function `f : BooleanFunction n`,
and any `ε`-error probabilistic polynomial `P` for `f`, choosing odd
`ℓ ≤ 63 * log(1/δ) / log(1/ε)` yields a `δ`-error probabilistic polynomial `P.majorityAmplify k`
(`ℓ = 2 * k + 1`) of degree at most `ℓ * P.degree`. -/
theorem exists_majority_error_reduction {n : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 3)
    {f : BooleanFunction n} {P : ProbPoly R n} (hP : P.Approximates ε f) :
    ∃ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ≤ 63 * (Real.log (1 / δ) / Real.log (1 / ε)) ∧
      (P.majorityAmplify k).degree ≤ (2 * k + 1) * P.degree ∧
      (P.majorityAmplify k).Approximates δ f := by
  have hε_pos : 0 < ε := hδ.trans hδε
  have hlogε_pos : 0 < Real.log (1 / ε) := Real.log_pos (by rw [one_lt_div hε_pos]; linarith)
  have hlogδ_gt : Real.log (1 / ε) < Real.log (1 / δ) :=
    Real.log_lt_log (one_div_pos.mpr hε_pos) (one_div_lt_one_div_of_lt hδ hδε)
  set ratio : ℝ := Real.log (1 / δ) / Real.log (1 / ε)
  have hratio_gt : 1 < ratio := (one_lt_div hlogε_pos).mpr hlogδ_gt
  let k : ℕ := Nat.ceil (30 * ratio)
  have hk_ge : 30 * ratio ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < 30 * ratio + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨k, ?_, P.degree_majorityAmplify_le k, fun x ↦ ?_⟩
  · push_cast
    linarith
  · refine (P.errorProb_majorityAmplify_le_four_mul k hP (by linarith) x).trans ?_
    by_cases hsmall : ε ≤ 1 / 16
    · -- For `ε ≤ 1/16`, `4 ε (1 - ε) ≤ 4 ε ≤ √ε`, so `(4 ε (1 - ε))^k ≤ ε^(k/2) ≤ δ`.
      have h4_le : 4 * ε * (1 - ε) ≤ Real.exp (-(Real.log (1 / ε) / 2)) := by
        have hsq : (4 * ε * (1 - ε)) ^ 2 ≤ ε := by
          have : (4 * ε * (1 - ε)) ^ 2 = ε * (16 * ε * (1 - ε) ^ 2) := by ring
          rw [this]
          refine mul_le_of_le_one_right hε_pos.le ?_
          have h1e : (1 - ε) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        have hexp : Real.exp (-(Real.log (1 / ε) / 2)) ^ 2 = ε := by
          rw [← Real.exp_nat_mul]
          have : (2 : ℕ) * -(Real.log (1 / ε) / 2) = -Real.log (1 / ε) := by push_cast; ring
          rw [this, Real.exp_neg, Real.exp_log (one_div_pos.mpr hε_pos), inv_div, div_one]
        exact le_of_sq_le_sq (hsq.trans hexp.symm.le) (Real.exp_pos _).le
      calc (4 * ε * (1 - ε)) ^ k
          ≤ Real.exp (-(Real.log (1 / ε) / 2)) ^ k :=
            pow_le_pow_left₀ (by nlinarith) h4_le k
        _ = Real.exp (-(k : ℝ) * Real.log (1 / ε) / 2) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (1 / δ)) := by
            apply Real.exp_le_exp.mpr
            have hkr : 2 * Real.log (1 / δ) ≤ (k : ℝ) * Real.log (1 / ε) := by
              have : 30 * Real.log (1 / δ) ≤ (k : ℝ) * Real.log (1 / ε) := by
                have := mul_le_mul_of_nonneg_right hk_ge hlogε_pos.le
                rwa [show 30 * ratio * Real.log (1 / ε) = 30 * Real.log (1 / δ) by
                  simp only [ratio]; field_simp] at this
              linarith
            linarith
        _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ), inv_div, div_one]
    · -- For `1/16 < ε ≤ 1/3`, `4 ε (1 - ε) ≤ 8/9 ≤ exp(-1/10)` and `log(1/ε) < log 16 < 3`.
      push Not at hsmall
      have h89 : 4 * ε * (1 - ε) ≤ 8 / 9 := by
        have : 8 / 9 - 4 * ε * (1 - ε) = (1 - 3 * ε) * (7 - 3 * ε) / 9 +
            (4 * (1 / 3 - ε) * (2 / 3 - ε) - (1 - 3 * ε) * (7 - 3 * ε) / 9) := by ring
        nlinarith
      have h89_exp : (8 / 9 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
        rw [Real.exp_neg, inv_eq_one_div, le_one_div (by norm_num) (Real.exp_pos _)]
        have h1 : Real.exp (1 / 10 : ℝ) ≤ 1 / (1 - 1 / 10) := by
          have h := add_one_le_exp (-(1 / 10 : ℝ))
          rw [Real.exp_neg, inv_eq_one_div, le_one_div (by norm_num) (Real.exp_pos _)] at h
          linarith
        linarith
      have hlog16 : Real.log (1 / ε) < 3 := by
        have hlt16 : 1 / ε < 16 := by rw [div_lt_iff₀ hε_pos]; linarith
        have h16_lt_exp3 : (16 : ℝ) < Real.exp 3 := by
          have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h3 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
            pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          rw [← Real.exp_nat_mul] at h3
          norm_num at h3
          linarith
        exact (Real.log_lt_iff_lt_exp (one_div_pos.mpr hε_pos)).mpr (hlt16.trans h16_lt_exp3)
      have hk10 : Real.log (1 / δ) ≤ (k : ℝ) / 10 := by
        have h1 : 30 * Real.log (1 / δ) ≤ (k : ℝ) * Real.log (1 / ε) := by
          have := mul_le_mul_of_nonneg_right hk_ge hlogε_pos.le
          rwa [show 30 * ratio * Real.log (1 / ε) = 30 * Real.log (1 / δ) by
            simp only [ratio]; field_simp] at this
        have h2 : (k : ℝ) * Real.log (1 / ε) ≤ (k : ℝ) * 3 :=
          mul_le_mul_of_nonneg_left hlog16.le (Nat.cast_nonneg k)
        linarith
      calc (4 * ε * (1 - ε)) ^ k
          ≤ Real.exp (-(1 / 10 : ℝ)) ^ k :=
            pow_le_pow_left₀ (by nlinarith) (h89.trans h89_exp) k
        _ = Real.exp (-((k : ℝ) / 10)) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδ), inv_div, div_one]

end ClosureLaws

section DegreeLaws

/-- **Probabilistic-degree error reduction** (Harsha–Srinivasan 2019): for any commutative ring `R`,
`0 < δ < ε ≤ 1 / 3`, and Boolean function `f : BooleanFunction n`,
`(probDegree R δ f : ℝ) ≤ 63 * (log(1/δ) / log(1/ε)) * probDegree R ε f`. -/
theorem probDegree_error_reduction (R : Type*) [CommRing R] {n : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε : ε ≤ 1 / 3) (f : BooleanFunction n) :
    (probDegree R δ f : ℝ) ≤
      63 * (Real.log (1 / δ) / Real.log (1 / ε)) * (probDegree R ε f : ℝ) := by
  rcases exists_probPoly_probDegree (R := R) (hδ.trans hδε).le f with ⟨P, hPd, hPf⟩
  obtain ⟨k, hk_bound, hk_deg, hk_app⟩ := exists_majority_error_reduction hδ hδε hε hPf
  have hle : probDegree R δ f ≤ (2 * k + 1) * probDegree R ε f :=
    probDegree_le_of_approximates (hk_deg.trans (Nat.mul_le_mul_left _ hPd)) hk_app
  calc (probDegree R δ f : ℝ)
      ≤ ((2 * k + 1 : ℕ) : ℝ) * (probDegree R ε f : ℝ) := by exact_mod_cast hle
    _ ≤ 63 * (Real.log (1 / δ) / Real.log (1 / ε)) * (probDegree R ε f : ℝ) :=
        mul_le_mul_of_nonneg_right hk_bound (Nat.cast_nonneg _)

/-- **Composition law for probabilistic degree**: for `f : BooleanFunction k`,
`g : Fin k → BooleanFunction m`, and any `ε, δ ≥ 0`,
`probDegree R (ε + k * δ) (f ∘ g) ≤ probDegree R ε f * sup_i probDegree R δ (g i)`. -/
theorem probDegree_comp_le (R : Type*) [CommRing R] {k m : ℕ}
    (f : BooleanFunction k) (g : Fin k → BooleanFunction m)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    probDegree R (ε + k * δ) (fun x ↦ f (fun i ↦ g i x)) ≤
      probDegree R ε f * univ.sup (fun i : Fin k ↦ probDegree R δ (g i)) := by
  classical
  rcases exists_probPoly_probDegree (R := R) hε f with ⟨Pf, hPfd, hPff⟩
  have hg_ex : ∀ i : Fin k, ∃ P : ProbPoly R m, P.degree ≤ probDegree R δ (g i) ∧
      P.Approximates δ (g i) := fun i ↦ exists_probPoly_probDegree hδ (g i)
  obtain ⟨Pg, hPg⟩ := Classical.axiomOfChoice hg_ex
  have hPgd : ∀ i, (Pg i).degree ≤ probDegree R δ (g i) := fun i ↦ (hPg i).1
  have hPgg : ∀ i, (Pg i).Approximates δ (g i) := fun i ↦ (hPg i).2
  set dmax : ℕ := univ.sup (fun i : Fin k ↦ probDegree R δ (g i))
  let dims : Fin (k + 1) → ℕ := Fin.cases k (fun _ ↦ m)
  let Ps : ∀ j : Fin (k + 1), ProbPoly R (dims j) := Fin.cases Pf Pg
  let combine : (∀ j : Fin (k + 1), MvPolynomial (Fin (dims j)) R) → MvPolynomial (Fin m) R :=
    fun Qs ↦ MvPolynomial.bind₁ (fun i : Fin k ↦ Qs i.succ) (Qs 0)
  let Ph : ProbPoly R m := ProbPoly.indepCombine Ps combine
  refine probDegree_le_of_approximates (P := Ph) ?_ fun x ↦ ?_
  · refine ProbPoly.degree_indepCombine_le Ps combine fun Qs hQs ↦ ?_
    have h0 : (Qs 0).totalDegree ≤ probDegree R ε f := (hQs 0).trans hPfd
    have hi : ∀ i : Fin k, (Qs i.succ).totalDegree ≤ dmax := fun i ↦
      (hQs i.succ).trans ((hPgd i).trans
        (Finset.le_sup (f := fun j : Fin k ↦ probDegree R δ (g j)) (mem_univ i)))
    have hbind : (MvPolynomial.bind₁ (σ := Fin k) (τ := Fin m)
        (fun i : Fin k ↦ Qs i.succ) (Qs 0)).totalDegree ≤
        (Qs 0 : MvPolynomial (Fin k) R).totalDegree * dmax :=
      @totalDegree_bind₁_le R _ (Fin k) (Fin m) (fun i ↦ Qs i.succ) (Qs 0) dmax hi
    exact hbind.trans (Nat.mul_le_mul_right dmax h0)
  · let y : BitString k := fun i ↦ g i x
    let bad : ∀ j : Fin (k + 1), MvPolynomial (Fin (dims j)) R → Prop :=
      Fin.cases (fun Qf ↦ evalBitString Qf y ≠ bitVal R (f y))
        (fun i Qi ↦ evalBitString Qi x ≠ bitVal R (g i x))
    refine (ProbPoly.prob_indepCombine_le_sum_of_imp Ps combine
      (fun Q ↦ evalBitString Q x ≠ bitVal R (f y)) bad fun Qs _ hne ↦ ?_).trans ?_
    · by_contra hnone
      push Not at hnone
      apply hne
      have hev := evalBitString_bind₁ (R := R)
        (fun i : Fin k ↦ (Qs i.succ : MvPolynomial (Fin m) R))
        (Qs 0 : MvPolynomial (Fin k) R) x
      have hcoord : (fun i : Fin k ↦ evalBitString (Qs i.succ : MvPolynomial (Fin m) R) x) =
          bitPoint y := funext fun i ↦ not_not.mp (hnone i.succ)
      exact hev.trans
        ((congr_arg (fun z ↦ MvPolynomial.eval z (Qs 0 : MvPolynomial (Fin k) R)) hcoord).trans
          (not_not.mp (hnone 0)))
    · calc ∑ j : Fin (k + 1), (Ps j).prob (bad j)
          = Pf.errorProb f y + ∑ i : Fin k, (Pg i).errorProb (g i) x := by
            rw [Fin.sum_univ_succ]; rfl
        _ ≤ ε + ∑ _i : Fin k, δ := add_le_add (hPff y) (sum_le_sum fun i _ ↦ hPgg i x)
        _ = ε + k * δ := by simp

/-- **Mutually exclusive sum law for probabilistic degree**: if Boolean functions
`f, g₁, …, g_k : BooleanFunction m` satisfy pairwise mutual exclusivity
(`i ≠ j → ¬(g i x = true ∧ g j x = true)`) and `f x = true ↔ ∃ i, g i x = true`, then for every
`δ ≥ 0`, `probDegree R (k * δ) f ≤ sup_i probDegree R δ (g i)`. -/
theorem probDegree_sum_disjoint_le (R : Type*) [CommRing R] {k m : ℕ}
    (f : BooleanFunction m) (g : Fin k → BooleanFunction m)
    (hdisj : ∀ x : BitString m, ∀ i j : Fin k, i ≠ j → ¬(g i x = true ∧ g j x = true))
    (hsum : ∀ x : BitString m, f x = true ↔ ∃ i : Fin k, g i x = true)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    probDegree R (k * δ) f ≤ univ.sup (fun i : Fin k ↦ probDegree R δ (g i)) := by
  classical
  have hg_ex : ∀ i : Fin k, ∃ P : ProbPoly R m, P.degree ≤ probDegree R δ (g i) ∧
      P.Approximates δ (g i) := fun i ↦ exists_probPoly_probDegree hδ (g i)
  obtain ⟨Pg, hPg⟩ := Classical.axiomOfChoice hg_ex
  have hPgd : ∀ i, (Pg i).degree ≤ probDegree R δ (g i) := fun i ↦ (hPg i).1
  have hPgg : ∀ i, (Pg i).Approximates δ (g i) := fun i ↦ (hPg i).2
  set dmax : ℕ := univ.sup (fun i : Fin k ↦ probDegree R δ (g i))
  let Pf : ProbPoly R m :=
    ProbPoly.indepCombine (m := fun _ : Fin k ↦ m) Pg (fun Qs ↦ ∑ i : Fin k, Qs i)
  refine probDegree_le_of_approximates (P := Pf) ?_ fun x ↦ ?_
  · refine ProbPoly.degree_indepCombine_le Pg _ fun Qs hQs ↦ ?_
    exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
      (hQs i).trans ((hPgd i).trans
        (Finset.le_sup (f := fun j : Fin k ↦ probDegree R δ (g j)) (mem_univ i))))
  · rw [ProbPoly.errorProb]
    have hbv_sum : ∑ i : Fin k, bitVal R (g i x) = bitVal R (f x) := by
      cases hfx : f x
      · have hall : ∀ i : Fin k, g i x = false := fun i ↦ by
          by_contra hgi
          have ht : g i x = true := Bool.eq_true_of_not_eq_false hgi
          exact Bool.false_ne_true (hfx.symm.trans ((hsum x).mpr ⟨i, ht⟩))
        simp [hall, bitVal]
      · obtain ⟨i₀, hi₀⟩ := (hsum x).mp hfx
        rw [sum_eq_single i₀]
        · simp [hi₀, bitVal]
        · intro i _ hne
          have hfalse : g i x = false := by
            cases hgi : g i x
            · rfl
            · exact absurd ⟨hgi, hi₀⟩ (hdisj x i i₀ hne)
          simp [hfalse, bitVal]
        · intro h; exact absurd (mem_univ i₀) h
    refine (ProbPoly.prob_indepCombine_le_sum_of_imp (m := fun _ : Fin k ↦ m) Pg
      (fun Qs ↦ ∑ i : Fin k, Qs i)
      (fun Q ↦ evalBitString Q x ≠ bitVal R (f x))
      (fun i Qi ↦ evalBitString Qi x ≠ bitVal R (g i x))
      fun Qs _ hne ↦ ?_).trans ?_
    · rw [evalBitString_sum] at hne
      by_contra hall
      push Not at hall
      exact hne ((sum_congr rfl fun i _ ↦ hall i).trans hbv_sum)
    · calc ∑ i : Fin k, (Pg i).errorProb (g i) x
          ≤ ∑ _i : Fin k, δ := sum_le_sum fun i _ ↦ hPgg i x
        _ = k * δ := by simp

end DegreeLaws

end BooleanCube

end PaperLib
