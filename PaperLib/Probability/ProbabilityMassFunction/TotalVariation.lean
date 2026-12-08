module

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Total Variation Distance and $\ell^q$ Norms for Finite Probability Mass Functions

This module develops total variation distance (`ProbabilityTheory.pmfTvDist`) and discrete $\ell^q$,
$\ell^2$, and $\ell^\infty$ norms (`ProbabilityTheory.pmfLqNorm`, `ProbabilityTheory.pmfL2Norm`,
`ProbabilityTheory.pmfLInfNorm`) for probability mass functions (`PMF`) on discrete and finite
types.

## Main declarations

* `ProbabilityTheory.pmfTvDist`: total variation distance `MeasureTheory.tvDist` on the
  discrete measurable space `⊤` for `PMF`s, with bridges to `MeasureTheory.tvDist` and
  `ProbabilityTheory.probTvDist`.
* `ProbabilityTheory.pmfTvDist_eq_sum`, `ProbabilityTheory.pmfTvDist_ge_abs_sub`,
  `ProbabilityTheory.pmfTvDist_triangle`, `ProbabilityTheory.pmfTvDist_le_two`: finite-sum
  representation, single-point lower bound, triangle inequality, and `[0, 2]` range.
* `ProbabilityTheory.pmfTvDist_map_le`, `ProbabilityTheory.pmfTvDist_map_eq_of_equiv`,
  `ProbabilityTheory.pmfTvDist_bind_kernel_le`, `ProbabilityTheory.pmfTvDist_bind_map_le`:
  data-processing contraction for deterministic pushforwards, Markov kernels, and independent
  couplings.
* `ProbabilityTheory.pmfLqNorm`, `ProbabilityTheory.pmfL2Norm`, `ProbabilityTheory.pmfLInfNorm`:
  discrete $\ell^q$ ($1 \le q$), $\ell^2$, and $\ell^\infty$ norms of finite `PMF`s, with sharp
  upper bounds `≤ 1`, Dirac characterization for `1 < q` and `∞`, `q = 1` counterexample witness on
  `Fin 2`, `‖μ‖_∞ ≤ ‖μ‖_2`, and Cauchy–Schwarz lower bound `1 / #α ≤ ‖μ‖_2 ^ 2`.
-/

public section

namespace ProbabilityTheory

open scoped BigOperators ENNReal
open MeasureTheory

section TotalVariation

variable {α β γ : Type*}

/-- Total variation distance between two `PMF`s equipped with the discrete measurable space `⊤`. -/
noncomputable def pmfTvDist (μ ν : PMF α) : ℝ :=
  @MeasureTheory.tvDist α ⊤ (@PMF.toMeasure α ⊤ μ) (@PMF.toMeasure α ⊤ ν)

/-- Definitional unfolding of `ProbabilityTheory.pmfTvDist`. -/
lemma pmfTvDist_def (μ ν : PMF α) :
    pmfTvDist μ ν = @MeasureTheory.tvDist α ⊤ (@PMF.toMeasure α ⊤ μ) (@PMF.toMeasure α ⊤ ν) := by
  unfold pmfTvDist
  rfl

/-- Compatibility of `ProbabilityTheory.pmfTvDist` with any `[DiscreteMeasurableSpace α]`. -/
theorem pmfTvDist_eq_tvDist [m : MeasurableSpace α] [DiscreteMeasurableSpace α]
    (μ ν : PMF α) :
    pmfTvDist μ ν = MeasureTheory.tvDist μ.toMeasure ν.toMeasure := by
  have hm : m = ⊤ := MeasurableSpace.ext fun _ => iff_of_true MeasurableSet.of_discrete trivial
  subst hm
  rw [pmfTvDist_def]

/-- Bridge to the `[0, 1]`-normalized total variation distance `ProbabilityTheory.probTvDist`. -/
theorem pmfTvDist_eq_two_mul_probTvDist (μ ν : PMF α) :
    pmfTvDist μ ν =
      2 * @ProbabilityTheory.probTvDist α ⊤ (@PMF.toMeasure α ⊤ μ) (@PMF.toMeasure α ⊤ ν) := by
  rw [pmfTvDist_def, @ProbabilityTheory.probTvDist_def α ⊤]
  ring

/-- Total variation distance from a `PMF` to itself is zero. -/
@[simp, grind =]
theorem pmfTvDist_self (μ : PMF α) : pmfTvDist μ μ = 0 := by
  rw [pmfTvDist_def]
  exact @MeasureTheory.tvDist_self α ⊤ (@PMF.toMeasure α ⊤ μ)

/-- Symmetry of `ProbabilityTheory.pmfTvDist`. -/
theorem pmfTvDist_comm (μ ν : PMF α) : pmfTvDist μ ν = pmfTvDist ν μ := by
  rw [pmfTvDist_def, pmfTvDist_def]
  exact @MeasureTheory.tvDist_comm α ⊤ _ _

/-- Nonnegativity of `ProbabilityTheory.pmfTvDist`. -/
theorem pmfTvDist_nonneg (μ ν : PMF α) : 0 ≤ pmfTvDist μ ν := by
  rw [pmfTvDist_def]
  exact @MeasureTheory.tvDist_nonneg α ⊤ _ _

/-- Triangle inequality for `ProbabilityTheory.pmfTvDist`. -/
theorem pmfTvDist_triangle (μ ν ξ : PMF α) :
    pmfTvDist μ ξ ≤ pmfTvDist μ ν + pmfTvDist ν ξ := by
  let _ : MeasurableSpace α := ⊤
  exact MeasureTheory.tvDist_triangle μ.toMeasure ν.toMeasure ξ.toMeasure

/-- `pmfTvDist μ ν ≤ 2` for any two `PMF`s. -/
theorem pmfTvDist_le_two (μ ν : PMF α) : pmfTvDist μ ν ≤ 2 := by
  let _ : MeasurableSpace α := ⊤
  calc
    MeasureTheory.tvDist μ.toMeasure ν.toMeasure
      ≤ μ.toMeasure.real Set.univ + ν.toMeasure.real Set.univ := MeasureTheory.tvDist_le_add
    _ = 1 + 1 := by simp [Measure.real]
    _ = 2 := by norm_num

/-- On a finite type, `ProbabilityTheory.pmfTvDist` equals the $\ell^1$ sum of absolute point
probability differences. -/
theorem pmfTvDist_eq_sum [Fintype α] (μ ν : PMF α) :
    pmfTvDist μ ν = ∑ x : α, |(μ x).toReal - (ν x).toReal| := by
  let _ : MeasurableSpace α := ⊤
  have _ : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  rw [pmfTvDist_def, tvDist_eq_tsum_abs_singleton, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, Measure.real,
    PMF.toMeasure_apply_singleton μ x trivial,
    PMF.toMeasure_apply_singleton ν x trivial]

/-- Single-point lower bound `|(μ x).toReal - (ν x).toReal| ≤ pmfTvDist μ ν` on a finite type. -/
theorem pmfTvDist_ge_abs_sub [Finite α] (μ ν : PMF α) (x : α) :
    |(μ x).toReal - (ν x).toReal| ≤ pmfTvDist μ ν := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [pmfTvDist_eq_sum]
  exact Finset.single_le_sum (f := fun y : α => |(μ y).toReal - (ν y).toReal|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ x)

/-- Data-processing inequality for deterministic pushforwards of `PMF`s. -/
theorem pmfTvDist_map_le (f : α → β) (μ ν : PMF α) :
    pmfTvDist (μ.map f) (ν.map f) ≤ pmfTvDist μ ν := by
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  have hf : Measurable f := fun _ _ => trivial
  rw [pmfTvDist_def, pmfTvDist_def,
    ← @PMF.toMeasure_map α β f ⊤ ⊤ μ hf,
    ← @PMF.toMeasure_map α β f ⊤ ⊤ ν hf]
  exact MeasureTheory.tvDist_map_le μ.toMeasure ν.toMeasure hf

/-- Exact invariance of `ProbabilityTheory.pmfTvDist` under a bijection. -/
theorem pmfTvDist_map_eq_of_equiv (e : α ≃ β) (μ ν : PMF α) :
    pmfTvDist (μ.map e) (ν.map e) = pmfTvDist μ ν := by
  refine le_antisymm (pmfTvDist_map_le e μ ν) ?_
  have h1 : (μ.map e).map e.symm = μ := by
    rw [PMF.map_comp]
    ext x
    simp
  have h2 : (ν.map e).map e.symm = ν := by
    rw [PMF.map_comp]
    ext x
    simp
  calc
    pmfTvDist μ ν = pmfTvDist ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [h1, h2]
    _ ≤ pmfTvDist (μ.map e) (ν.map e) := pmfTvDist_map_le e.symm (μ.map e) (ν.map e)

/-- Data-processing contraction of `ProbabilityTheory.pmfTvDist` under a Markov kernel
`κ : α → PMF β` on finite types. -/
theorem pmfTvDist_bind_kernel_le [Finite α] [Finite β]
    (μ ν : PMF α) (κ : α → PMF β) :
    pmfTvDist (μ.bind κ) (ν.bind κ) ≤ pmfTvDist μ ν := by
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  rw [pmfTvDist_eq_sum, pmfTvDist_eq_sum]
  have hpoint : ∀ b : β,
      |((μ.bind κ) b).toReal - ((ν.bind κ) b).toReal| ≤
        ∑ a : α, |(μ a).toReal - (ν a).toReal| * (κ a b).toReal := by
    intro b
    have hμ : ((μ.bind κ) b).toReal = ∑ a : α, (μ a).toReal * (κ a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.toReal_mul]
      · intro a _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top μ a) (PMF.apply_ne_top (κ a) b)
    have hν : ((ν.bind κ) b).toReal = ∑ a : α, (ν a).toReal * (κ a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [ENNReal.toReal_mul]
      · intro a _
        exact ENNReal.mul_ne_top (PMF.apply_ne_top ν a) (PMF.apply_ne_top (κ a) b)
    rw [hμ, hν, ← Finset.sum_sub_distrib]
    calc
      |∑ a : α, ((μ a).toReal * (κ a b).toReal - (ν a).toReal * (κ a b).toReal)|
        ≤ ∑ a : α, |(μ a).toReal * (κ a b).toReal - (ν a).toReal * (κ a b).toReal| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, |(μ a).toReal - (ν a).toReal| * (κ a b).toReal := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    ∑ b : β, |((μ.bind κ) b).toReal - ((ν.bind κ) b).toReal|
      ≤ ∑ b : β, ∑ a : α, |(μ a).toReal - (ν a).toReal| * (κ a b).toReal :=
        Finset.sum_le_sum fun b _ => hpoint b
    _ = ∑ a : α, ∑ b : β, |(μ a).toReal - (ν a).toReal| * (κ a b).toReal :=
        Finset.sum_comm
    _ = ∑ a : α, |(μ a).toReal - (ν a).toReal| * (∑ b : β, (κ a b).toReal) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ a : α, |(μ a).toReal - (ν a).toReal| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [(κ a).sum_toReal_eq_one, mul_one]

/-- Independent coupling contraction: if `A ~ ρ` is independent of `B ~ μ` (or `B ~ ν`), then
`pmfTvDist (f A B_μ) (f A B_ν) ≤ pmfTvDist μ ν`. -/
theorem pmfTvDist_bind_map_le [Finite α] [Finite β] [Finite γ]
    (ρ : PMF α) (μ ν : PMF β) (f : α → β → γ) :
    pmfTvDist (ρ.bind fun a => μ.map (f a)) (ρ.bind fun a => ν.map (f a)) ≤ pmfTvDist μ ν := by
  classical
  have _ : Fintype α := Fintype.ofFinite α
  have _ : Fintype β := Fintype.ofFinite β
  have _ : Fintype γ := Fintype.ofFinite γ
  let κ : α × β → PMF γ := fun p => PMF.pure (f p.1 p.2)
  have hμ : (ρ.bind fun a => μ.map (f a)) =
      (ρ.bind fun a => μ.map fun b => (a, b)).bind κ := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind ρ) (funext fun a => ?_)
    rw [PMF.bind_map]
    rfl
  have hν : (ρ.bind fun a => ν.map (f a)) =
      (ρ.bind fun a => ν.map fun b => (a, b)).bind κ := by
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind ρ) (funext fun a => ?_)
    rw [PMF.bind_map]
    rfl
  rw [hμ, hν]
  calc
    pmfTvDist ((ρ.bind fun a => μ.map fun b => (a, b)).bind κ)
        ((ρ.bind fun a => ν.map fun b => (a, b)).bind κ)
      ≤ pmfTvDist (ρ.bind fun a => μ.map fun b => (a, b))
          (ρ.bind fun a => ν.map fun b => (a, b)) :=
        pmfTvDist_bind_kernel_le _ _ κ
    _ = pmfTvDist μ ν := by
        rw [pmfTvDist_eq_sum, pmfTvDist_eq_sum, Fintype.sum_prod_type]
        have hpair : ∀ (σ : PMF β) (a : α) (b : β),
            ((ρ.bind fun a' => σ.map fun b' => (a', b')) (a, b)).toReal =
              (ρ a).toReal * (σ b).toReal := by
          intro σ a b
          have houter : (ρ.bind fun a' => σ.map fun b' => (a', b')) (a, b) =
              ρ a * (σ.map fun b' => (a, b')) (a, b) := by
            rw [PMF.bind_apply, tsum_fintype]
            refine Finset.sum_eq_single a (fun a' _ ha' => ?_)
              (fun h => False.elim (h (Finset.mem_univ a)))
            have hinner0 : (σ.map fun b' => (a', b')) (a, b) = 0 := by
              rw [PMF.map_apply, tsum_fintype]
              refine Finset.sum_eq_zero fun b' _ => ?_
              simp [Ne.symm ha']
            rw [hinner0, mul_zero]
          have hmap : (σ.map fun b' => (a, b')) (a, b) = σ b := by
            rw [PMF.map_apply, tsum_fintype]
            rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [Ne.symm hb'])
              (fun h => False.elim (h (Finset.mem_univ b)))]
            simp
          rw [houter, hmap, ENNReal.toReal_mul]
        calc
          ∑ a : α, ∑ b : β,
              |((ρ.bind fun a' => μ.map fun b' => (a', b')) (a, b)).toReal -
               ((ρ.bind fun a' => ν.map fun b' => (a', b')) (a, b)).toReal|
            = ∑ a : α, ∑ b : β, |(ρ a).toReal * (μ b).toReal - (ρ a).toReal * (ν b).toReal| := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [hpair μ a b, hpair ν a b]
          _ = ∑ a : α, (ρ a).toReal * (∑ b : β, |(μ b).toReal - (ν b).toReal|) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ = (∑ a : α, (ρ a).toReal) * (∑ b : β, |(μ b).toReal - (ν b).toReal|) := by
                rw [← Finset.sum_mul]
          _ = ∑ b : β, |(μ b).toReal - (ν b).toReal| := by
                rw [ρ.sum_toReal_eq_one, one_mul]

end TotalVariation

section LqNorms

variable {α : Type*} [Fintype α]

/-- The $\ell^q$ norm `‖μ‖_q = (∑ x, μ(x)^q)^{1/q}` of a `PMF` on a finite type. -/
noncomputable def pmfLqNorm (q : ℝ) (μ : PMF α) : ℝ :=
  (∑ x : α, ((μ x).toReal) ^ q) ^ (1 / q)

/-- Definitional unfolding of `ProbabilityTheory.pmfLqNorm`. -/
lemma pmfLqNorm_def (q : ℝ) (μ : PMF α) :
    pmfLqNorm q μ = (∑ x : α, ((μ x).toReal) ^ q) ^ (1 / q) := by
  unfold pmfLqNorm
  rfl

/-- `pmfLqNorm q μ` is always nonnegative. -/
lemma pmfLqNorm_nonneg (q : ℝ) (μ : PMF α) : 0 ≤ pmfLqNorm q μ := by
  rw [pmfLqNorm_def]
  exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _) _

/-- At `q = 1`, `pmfLqNorm 1 μ = 1` for every `PMF` on a finite type. -/
@[simp, grind =]
theorem pmfLqNorm_one (μ : PMF α) : pmfLqNorm 1 μ = 1 := by
  rw [pmfLqNorm_def]
  simp [μ.sum_toReal_eq_one]

/-- For a Dirac mass `PMF.pure x₀` and `0 < q`, `pmfLqNorm q (PMF.pure x₀) = 1`. -/
@[simp]
theorem pmfLqNorm_pure {q : ℝ} (hq : 0 < q) (x₀ : α) :
    pmfLqNorm q (PMF.pure x₀) = 1 := by
  classical
  rw [pmfLqNorm_def]
  have hsum : ∑ x : α, (((PMF.pure x₀) x).toReal) ^ q = 1 := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hx
      simp [hx, hq.ne']
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [hsum, Real.one_rpow]

/-- For `1 ≤ q`, `‖μ‖_q ≤ 1` for every `PMF` on a finite type. -/
theorem pmfLqNorm_le_one {q : ℝ} (hq : 1 ≤ q) (μ : PMF α) : pmfLqNorm q μ ≤ 1 := by
  rw [pmfLqNorm_def]
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hsum_le : ∑ x : α, ((μ x).toReal) ^ q ≤ 1 := by
    calc
      ∑ x : α, ((μ x).toReal) ^ q ≤ ∑ x : α, (μ x).toReal := by
        refine Finset.sum_le_sum fun x _ => ?_
        have h0 : 0 ≤ (μ x).toReal := ENNReal.toReal_nonneg
        have h1 : (μ x).toReal ≤ 1 := by
          calc
            (μ x).toReal ≤ ∑ y : α, (μ y).toReal :=
              Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x)
            _ = 1 := μ.sum_toReal_eq_one
        rcases eq_or_lt_of_le h0 with hz | hp
        · rw [← hz, Real.zero_rpow hqpos.ne']
        · simpa using Real.rpow_le_rpow_of_exponent_ge hp h1 hq
      _ = 1 := μ.sum_toReal_eq_one
  exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
    hsum_le (one_div_nonneg.mpr hqpos.le)

/-- For `1 < q`, `‖μ‖_q = 1` if and only if `μ` is concentrated on a single element. -/
theorem pmfLqNorm_eq_one_iff {q : ℝ} (hq : 1 < q) (μ : PMF α) :
    pmfLqNorm q μ = 1 ↔ ∃ x₀ : α, μ = PMF.pure x₀ := by
  classical
  have hqpos : 0 < q := zero_lt_one.trans hq
  constructor
  · intro h
    by_contra! hne
    have hlt1 : ∀ x : α, (μ x).toReal < 1 := by
      intro x
      refine lt_of_le_of_ne ?_ ?_
      · calc
          (μ x).toReal ≤ ∑ y : α, (μ y).toReal :=
            Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x)
          _ = 1 := μ.sum_toReal_eq_one
      · intro heq
        apply hne x
        have hμx : μ x = 1 := (ENNReal.toReal_eq_one_iff (μ x)).mp heq
        ext y
        by_cases hyx : y = x
        · subst hyx
          simp [hμx]
        · simp only [PMF.pure_apply, hyx, ↓reduceIte]
          have hpair : (μ x).toReal + (μ y).toReal ≤ ∑ z : α, (μ z).toReal := by
            have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun z : α => (μ z).toReal) (Finset.subset_univ ({x, y} : Finset α))
              (fun _ _ _ => ENNReal.toReal_nonneg)
            rwa [Finset.sum_pair (Ne.symm hyx)] at hsum_pair
          have hy0 : (μ y).toReal = 0 := by
            linarith [μ.sum_toReal_eq_one, ENNReal.toReal_nonneg (a := μ y)]
          exact ((ENNReal.toReal_eq_zero_iff (μ y)).mp hy0).resolve_right (PMF.apply_ne_top μ y)
    have hex_pos : ∃ x₁ : α, 0 < (μ x₁).toReal := by
      obtain ⟨x₁, _, hx₁⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun x _ => ENNReal.toReal_nonneg (a := μ x))).mp
        (by rw [μ.sum_toReal_eq_one]; exact zero_lt_one)
      exact ⟨x₁, hx₁⟩
    obtain ⟨x₁, hx₁⟩ := hex_pos
    have hsum_lt : ∑ x : α, ((μ x).toReal) ^ q < 1 := by
      calc
        ∑ x : α, ((μ x).toReal) ^ q < ∑ x : α, (μ x).toReal := by
          refine Finset.sum_lt_sum (fun x _ => ?_) ⟨x₁, Finset.mem_univ x₁, ?_⟩
          · rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ x)) with hz | hp
            · rw [← hz, Real.zero_rpow hqpos.ne']
            · simpa using Real.rpow_le_rpow_of_exponent_ge hp (hlt1 x).le hq.le
          · simpa using Real.rpow_lt_rpow_of_exponent_gt hx₁ (hlt1 x₁) hq
        _ = 1 := μ.sum_toReal_eq_one
    have hnorm_lt : pmfLqNorm q μ < 1 := by
      rw [pmfLqNorm_def]
      exact Real.rpow_lt_one (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
        hsum_lt (one_div_pos.mpr hqpos)
    linarith
  · rintro ⟨x₀, rfl⟩
    exact pmfLqNorm_pure hqpos x₀

/-- For `1 < q`, `‖μ‖_q < 1` if and only if `μ` is not concentrated at a single point. -/
theorem pmfLqNorm_lt_one_iff {q : ℝ} (hq : 1 < q) (μ : PMF α) :
    pmfLqNorm q μ < 1 ↔ ∀ x₀ : α, μ ≠ PMF.pure x₀ := by
  rw [lt_iff_le_and_ne]
  simp only [pmfLqNorm_le_one hq.le, true_and, ne_eq, pmfLqNorm_eq_one_iff hq, not_exists]

/-- Boundary witness at `q = 1`: `PMF.uniformFintype (Fin 2)` satisfies `‖μ‖_1 = 1` despite not
being a Dirac mass. -/
theorem pmfLqNorm_one_uniformFintype_fin_two :
    pmfLqNorm 1 (PMF.uniformFintype (Fin 2)) = 1 ∧
      ∀ x₀ : Fin 2, PMF.uniformFintype (Fin 2) ≠ PMF.pure x₀ := by
  refine ⟨pmfLqNorm_one _, fun x₀ h => ?_⟩
  have heval := congrArg (fun p : PMF (Fin 2) => p x₀) h
  simp [PMF.uniformFintype_apply] at heval

/-- The $\ell^2$ norm `‖μ‖_2 = (∑ x, μ(x)^2)^{1/2}` of a `PMF` on a finite type. -/
noncomputable def pmfL2Norm (μ : PMF α) : ℝ :=
  Real.sqrt (∑ x : α, ((μ x).toReal) ^ 2)

/-- Definitional unfolding of `ProbabilityTheory.pmfL2Norm`. -/
lemma pmfL2Norm_def (μ : PMF α) :
    pmfL2Norm μ = Real.sqrt (∑ x : α, ((μ x).toReal) ^ 2) := by
  unfold pmfL2Norm
  rfl

/-- `pmfL2Norm μ` coincides with `pmfLqNorm 2 μ`. -/
theorem pmfL2Norm_eq_pmfLqNorm (μ : PMF α) : pmfL2Norm μ = pmfLqNorm 2 μ := by
  rw [pmfL2Norm_def, pmfLqNorm_def, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Real.rpow_natCast]
  norm_num

/-- `pmfL2Norm` is always nonnegative. -/
lemma pmfL2Norm_nonneg (μ : PMF α) : 0 ≤ pmfL2Norm μ :=
  Real.sqrt_nonneg _

/-- `‖μ‖_2 ≤ 1` for any `PMF` on a finite type. -/
theorem pmfL2Norm_le_one (μ : PMF α) : pmfL2Norm μ ≤ 1 := by
  rw [pmfL2Norm_eq_pmfLqNorm]
  exact pmfLqNorm_le_one (by norm_num) μ

/-- `‖μ‖_2 = 1` if and only if `μ` is concentrated on a single element. -/
theorem pmfL2Norm_eq_one_iff (μ : PMF α) :
    pmfL2Norm μ = 1 ↔ ∃ x₀ : α, μ = PMF.pure x₀ := by
  rw [pmfL2Norm_eq_pmfLqNorm]
  exact pmfLqNorm_eq_one_iff (by norm_num) μ

/-- Strict inequality `‖μ‖_2 < 1` holds if and only if `μ` is not concentrated at a single
point. -/
theorem pmfL2Norm_lt_one_iff (μ : PMF α) :
    pmfL2Norm μ < 1 ↔ ∀ x₀ : α, μ ≠ PMF.pure x₀ := by
  rw [pmfL2Norm_eq_pmfLqNorm]
  exact pmfLqNorm_lt_one_iff (by norm_num) μ

/-- Cauchy–Schwarz lower bound: `(Fintype.card α : ℝ)⁻¹ ≤ (pmfL2Norm μ) ^ 2` for any `PMF` on a
nonempty finite type. -/
theorem one_div_card_le_pmfL2Norm_sq [Nonempty α] (μ : PMF α) :
    1 / (Fintype.card α : ℝ) ≤ (pmfL2Norm μ) ^ 2 := by
  have hcs : (∑ x : α, (μ x).toReal) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ x : α, (μ x).toReal ^ 2 := by
    simpa [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun x : α => (μ x).toReal))
  rw [μ.sum_toReal_eq_one, one_pow] at hcs
  have hsum_nn : 0 ≤ ∑ x : α, (μ x).toReal ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [pmfL2Norm_def, Real.sq_sqrt hsum_nn]
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  linarith

/-- Consequently, `1 / (Fintype.card α : ℝ) ≤ pmfL2Norm μ` for any `PMF` on a nonempty finite
type. -/
theorem one_div_card_le_pmfL2Norm [Nonempty α] (μ : PMF α) :
    1 / (Fintype.card α : ℝ) ≤ pmfL2Norm μ := by
  have hsq : (1 / (Fintype.card α : ℝ)) ^ 2 ≤ (pmfL2Norm μ) ^ 2 := by
    have hcard : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
    have h1 : 1 / (Fintype.card α : ℝ) ≤ 1 := div_le_one_of_le₀ hcard (by linarith)
    have h0 : 0 ≤ 1 / (Fintype.card α : ℝ) := by positivity
    calc
      (1 / (Fintype.card α : ℝ)) ^ 2 ≤ 1 / (Fintype.card α : ℝ) := by nlinarith
      _ ≤ (pmfL2Norm μ) ^ 2 := one_div_card_le_pmfL2Norm_sq μ
  have h0 : 0 ≤ 1 / (Fintype.card α : ℝ) := by positivity
  nlinarith [pmfL2Norm_nonneg μ]

end LqNorms

section LInfNorm

variable {α : Type*} [Fintype α] [Nonempty α]

/-- The $\ell^\infty$ norm `‖μ‖_∞ = max_x μ(x)` of a `PMF` on a nonempty finite type. -/
noncomputable def pmfLInfNorm (μ : PMF α) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun x : α => (μ x).toReal

/-- Definitional unfolding of `ProbabilityTheory.pmfLInfNorm`. -/
lemma pmfLInfNorm_def (μ : PMF α) :
    pmfLInfNorm μ = Finset.sup' Finset.univ Finset.univ_nonempty fun x : α => (μ x).toReal := by
  unfold pmfLInfNorm
  rfl

/-- `pmfLInfNorm` is always nonnegative. -/
lemma pmfLInfNorm_nonneg (μ : PMF α) : 0 ≤ pmfLInfNorm μ := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  rw [pmfLInfNorm_def]
  exact le_trans ENNReal.toReal_nonneg (Finset.le_sup' (fun x : α => (μ x).toReal)
    (Finset.mem_univ x₀))

/-- For every `x : α`, `(μ x).toReal ≤ pmfLInfNorm μ`. -/
lemma pmf_toReal_le_pmfLInfNorm (μ : PMF α) (x : α) :
    (μ x).toReal ≤ pmfLInfNorm μ := by
  rw [pmfLInfNorm_def]
  exact Finset.le_sup' (fun y : α => (μ y).toReal) (Finset.mem_univ x)

/-- `‖μ‖_∞ ≤ ‖μ‖_2` for any `PMF` on a nonempty finite type. -/
theorem pmfLInfNorm_le_pmfL2Norm (μ : PMF α) :
    pmfLInfNorm μ ≤ pmfL2Norm μ := by
  rw [pmfLInfNorm_def, Finset.sup'_le_iff]
  intro x _
  rw [pmfL2Norm_def, ← Real.sqrt_sq ENNReal.toReal_nonneg]
  refine Real.sqrt_le_sqrt ?_
  exact Finset.single_le_sum (fun y _ => sq_nonneg ((μ y).toReal)) (Finset.mem_univ x)

/-- `‖μ‖_∞ ≤ 1` for any `PMF` on a nonempty finite type. -/
theorem pmfLInfNorm_le_one (μ : PMF α) : pmfLInfNorm μ ≤ 1 :=
  (pmfLInfNorm_le_pmfL2Norm μ).trans (pmfL2Norm_le_one μ)

/-- `‖μ‖_∞ = 1` if and only if `μ` is concentrated on a single element. -/
theorem pmfLInfNorm_eq_one_iff (μ : PMF α) :
    pmfLInfNorm μ = 1 ↔ ∃ x₀ : α, μ = PMF.pure x₀ := by
  classical
  constructor
  · intro h
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun x : α => (μ x).toReal)
    have hval : (μ x₀).toReal = 1 := by
      rw [← h, pmfLInfNorm_def, hx₀]
    have hμx₀ : μ x₀ = 1 := (ENNReal.toReal_eq_one_iff (μ x₀)).mp hval
    refine ⟨x₀, ?_⟩
    ext x
    by_cases hxx₀ : x = x₀
    · subst hxx₀
      simp [hμx₀]
    · simp only [PMF.pure_apply, hxx₀, ↓reduceIte]
      have hpair : (μ x₀).toReal + (μ x).toReal ≤ ∑ y : α, (μ y).toReal := by
        have hsum_pair := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : α => (μ y).toReal)
          (Finset.subset_univ ({x₀, x} : Finset α)) (fun _ _ _ => ENNReal.toReal_nonneg)
        rwa [Finset.sum_pair (Ne.symm hxx₀)] at hsum_pair
      have hzero_real : (μ x).toReal = 0 := by
        linarith [μ.sum_toReal_eq_one, ENNReal.toReal_nonneg (a := μ x)]
      exact ((ENNReal.toReal_eq_zero_iff (μ x)).mp hzero_real).resolve_right
        (PMF.apply_ne_top μ x)
  · rintro ⟨x₀, rfl⟩
    refine le_antisymm (pmfLInfNorm_le_one _) ?_
    calc
      (1 : ℝ) = ((PMF.pure x₀) x₀).toReal := by simp
      _ ≤ pmfLInfNorm (PMF.pure x₀) := pmf_toReal_le_pmfLInfNorm _ x₀

end LInfNorm

end ProbabilityTheory
