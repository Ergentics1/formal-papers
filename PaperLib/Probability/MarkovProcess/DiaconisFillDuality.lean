module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovProcess.StrongStationaryTime
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Process.HittingTime

/-!
# Diaconis–Fill Duality, Conditional Survival Laws, and Sharp Strong Stationary Times

This module formalizes discrete separation discrepancy on finite state spaces, conditional survival
distributions for inclusive sharp strong stationary times, the Diaconis–Fill / Fill–Lyzinski
pure-birth killed dual Markov chain on `Option ℕ`, the explicit construction of an inclusive sharp
strong stationary time via the Diaconis–Fill bivariate chain on `Option ℕ × S`, and nontrivial
positive and negative witnesses on `Bool` and `Fin 2`.

## Main declarations

* `ProbabilityTheory.discreteSepDist`, `ProbabilityTheory.discreteSepDist_def`,
  `ProbabilityTheory.discreteSepDist_apply`, `ProbabilityTheory.discreteSepDist_nonneg`,
  `ProbabilityTheory.discreteSepDist_le_one`, `ProbabilityTheory.discreteSepDist_self`,
  `ProbabilityTheory.discreteSepDist_eq_zero_iff`, `ProbabilityTheory.discreteSepDist_pos_iff`,
  `ProbabilityTheory.discreteSepDist_eq_separationDiscrepancy`,
  `ProbabilityTheory.discreteSepDist_vecMul_le`,
  `ProbabilityTheory.discreteSepDist_vecMul_pow_antitone`: discrete separation discrepancy on
  nonempty finite state spaces, faithfulness, bridge to `ProbabilityTheory.separationDiscrepancy`,
  one-step contraction, and time antitonicity.
* `ProbabilityTheory.condGivenSurv`, `ProbabilityTheory.condGivenSurv_def`,
  `ProbabilityTheory.condGivenSurv_apply`, `ProbabilityTheory.probReal_gt_eq_discreteSepDist`,
  `ProbabilityTheory.isProbDist_condGivenSurv`, `ProbabilityTheory.condGivenSurv_eq_add_pi`,
  `ProbabilityTheory.condGivenSurv_sub_pi_eq`, `ProbabilityTheory.condGivenSurv_succ_eq`,
  `ProbabilityTheory.discreteSepDist_condGivenSurv_eq_one`,
  `ProbabilityTheory.exists_condGivenSurv_eq_zero`: conditional survival distributions $\varphi_t$
  given $\{\tau > t\}$ for any inclusive sharp strong stationary time, affine evolution equations,
  and halting-state zeros.
* `ProbabilityTheory.pureBirthKilledPMF`, `ProbabilityTheory.pureBirthKilledKernel`,
  `ProbabilityTheory.dualInitPMF`, `ProbabilityTheory.intertwineMap`,
  `ProbabilityTheory.intertwineMap_isProbDist`, `ProbabilityTheory.intertwine_eq`,
  `ProbabilityTheory.hittingNone`, `ProbabilityTheory.dualChain_prob_gt_eq`,
  `ProbabilityTheory.prob_tau_eq_dual_hitting`,
  `ProbabilityTheory.exists_sharpStrongStationaryTime`: the Diaconis–Fill / Fill–Lyzinski
  pure-birth killed chain on `Option ℕ`, intertwining relation with `intertwineMap`, exact
  matching of $\tau$ and the hitting time of `none`, and explicit realization of an inclusive
  sharp strong stationary time via the bivariate chain.
* `ProbabilityTheory.discreteSepDist_flipChainFinTwo_witness`,
  `ProbabilityTheory.exists_sharpSST_flipChainFinTwo`,
  `ProbabilityTheory.exists_discreteSepDist_ne_symm_bool`,
  `ProbabilityTheory.not_discreteSepDist_vecMul_le_of_not_stationary_fin_two`,
  `ProbabilityTheory.exists_discreteSepDist_neg_of_not_isProbDist_bool`,
  `ProbabilityTheory.exists_discreteSepDist_eq_one_gt_half_l1_bool`:
  nontrivial positive and negative witnesses on `Bool` and `Fin 2`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

scoped instance instMeasurableSingletonClassOption {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] : MeasurableSingletonClass (Option X) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
      have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
      rwa [Set.image_singleton] at h

private lemma withTop_natCast_eq_coe (t : ℕ) : (t : WithTop ℕ) = WithTop.some t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih, show (1 : WithTop ℕ) = WithTop.some 1 from rfl, ← WithTop.coe_add]

/-! ### 1. Discrete separation discrepancy on finite state spaces -/

section DiscreteSeparation

variable {S : Type*} [Fintype S] [Nonempty S]

/-- Discrete separation discrepancy on a nonempty finite state space $S$:
$s(p, q) = \max_{y \in S} \bigl(1 - p(y) / q(y)\bigr)$. Intended for strictly positive target
distributions $q > 0$, where it matches `ProbabilityTheory.separationDiscrepancy` (see
`ProbabilityTheory.discreteSepDist_eq_separationDiscrepancy`); for general $q : S \to \mathbb{R}$
it is totalized via real division in Lean. -/
noncomputable def discreteSepDist (p q : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun y ↦ 1 - p y / q y)

/-- Unfolding formula for `ProbabilityTheory.discreteSepDist`. -/
lemma discreteSepDist_def :
    discreteSepDist (S := S) =
      fun p q ↦ Finset.univ.sup' Finset.univ_nonempty (fun y ↦ 1 - p y / q y) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.discreteSepDist`. -/
@[simp, grind =]
lemma discreteSepDist_apply (p q : S → ℝ) :
    discreteSepDist p q = Finset.univ.sup' Finset.univ_nonempty (fun y ↦ 1 - p y / q y) :=
  rfl

/-- Coordinatewise lower bound $1 - p(y)/q(y) \le s(p, q)$. -/
lemma one_sub_div_le_discreteSepDist (p q : S → ℝ) (y : S) :
    1 - p y / q y ≤ discreteSepDist p q := by
  rw [discreteSepDist_apply]
  exact Finset.le_sup' (fun z ↦ 1 - p z / q z) (Finset.mem_univ y)

/-- Upper-bound characterization of `ProbabilityTheory.discreteSepDist`. -/
lemma discreteSepDist_le_iff (p q : S → ℝ) (r : ℝ) :
    discreteSepDist p q ≤ r ↔ ∀ y, 1 - p y / q y ≤ r := by
  rw [discreteSepDist_apply, Finset.sup'_le_iff]
  exact ⟨fun h y ↦ h y (Finset.mem_univ y), fun h y _ ↦ h y⟩

/-- Lower-domination rearrangement $(1 - s(p, q))\,q(y) \le p(y)$ when $q(y) > 0$. -/
lemma one_sub_discreteSepDist_mul_le (p q : S → ℝ) {y : S} (hq : 0 < q y) :
    (1 - discreteSepDist p q) * q y ≤ p y :=
  (le_div_iff₀ hq).mp (by linarith [one_sub_div_le_discreteSepDist p q y])

/-- Existence of a coordinate attaining `ProbabilityTheory.discreteSepDist`. -/
lemma exists_discreteSepDist_eq (p q : S → ℝ) : ∃ y : S, 1 - p y / q y = discreteSepDist p q := by
  obtain ⟨y, -, hy⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun z : S ↦ 1 - p z / q z)
  exact ⟨y, hy.symm⟩

/-- For finite probability distributions $p, q$ with $q > 0$, the discrete separation discrepancy
$s(p, q)$ is nonnegative. -/
theorem discreteSepDist_nonneg {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) : 0 ≤ discreteSepDist p q := by
  have hsum : ∑ y : S, (1 - discreteSepDist p q) * q y ≤ ∑ y : S, p y :=
    Finset.sum_le_sum fun y _ ↦ one_sub_discreteSepDist_mul_le p q (hq_pos y)
  rw [← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one, mul_one] at hsum; linarith

/-- If $p \ge 0$ and $q > 0$ pointwise, then $s(p, q) \le 1$. -/
theorem discreteSepDist_le_one {p q : S → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y) :
    discreteSepDist p q ≤ 1 := by
  rw [discreteSepDist_le_iff]; intro y
  linarith [div_nonneg (hp y) (hq y).le]

/-- For a strictly positive weight function $q > 0$, the self-separation discrepancy vanishes:
$s(q, q) = 0$. -/
theorem discreteSepDist_self {q : S → ℝ} (hq : ∀ y, 0 < q y) : discreteSepDist q q = 0 := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  refine le_antisymm ?_
    ((show (0 : ℝ) = 1 - q y₀ / q y₀ by rw [div_self (hq y₀).ne', sub_self]).trans_le
      (one_sub_div_le_discreteSepDist q q y₀))
  rw [discreteSepDist_apply]
  exact Finset.sup'_le _ _ fun y _ ↦ by rw [div_self (hq y).ne', sub_self]

/-- For finite probability distributions $p, q$ with $q > 0$, $s(p, q) = 0$ if and only if
$p = q$. -/
theorem discreteSepDist_eq_zero_iff {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) : discreteSepDist p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ funext fun y ↦ ?_, fun h ↦ by subst h; exact discreteSepDist_self hq_pos⟩
  have hle : ∀ z, q z ≤ p z := fun z ↦ by
    have h1 := one_sub_discreteSepDist_mul_le p q (hq_pos z); rwa [h0, sub_zero, one_mul] at h1
  have hsum : ∑ z : S, (p z - q z) = 0 := by
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sub_nonneg.mpr (hle z)).mp hsum
  exact sub_eq_zero.mp (hzero y (Finset.mem_univ y))

/-- For finite probability distributions $p, q$ with $q > 0$, $0 < s(p, q)$ if and only if
$p \ne q$. -/
theorem discreteSepDist_pos_iff {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hq_pos : ∀ y, 0 < q y) : 0 < discreteSepDist p q ↔ p ≠ q := by
  rw [← not_iff_not, not_ne_iff, not_lt]
  exact ⟨fun hle ↦ (discreteSepDist_eq_zero_iff hp hq hq_pos).mp
    (le_antisymm hle (discreteSepDist_nonneg hp hq hq_pos)),
    fun h ↦ ((discreteSepDist_eq_zero_iff hp hq hq_pos).mpr h).le⟩

/-- Bridge between discrete `ProbabilityTheory.discreteSepDist` and measure-theoretic
`ProbabilityTheory.separationDiscrepancy` for finite probability distributions $p, q$ with $q > 0$.
-/
theorem discreteSepDist_eq_separationDiscrepancy [MeasurableSpace S] [MeasurableSingletonClass S]
    {p q : S → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ y, 0 < q y) :
    discreteSepDist p q = separationDiscrepancy hp.toPMF.toMeasure hq.toPMF.toMeasure := by
  let μ := hp.toPMF.toMeasure
  let ν := hq.toPMF.toMeasure
  have hle_smul : ENNReal.ofReal (1 - discreteSepDist p q) • ν ≤ μ := by
    rw [Measure.le_iff]; intro A _
    rw [smul_apply, smul_eq_mul, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy, IsProbDist.toPMF_apply]
      rw [← ENNReal.ofReal_mul (sub_nonneg.mpr (discreteSepDist_le_one hp.nonneg hq_pos))]
      exact ENNReal.ofReal_le_ofReal (one_sub_discreteSepDist_mul_le p q (hq_pos y))
    · simp [hy]
  refine le_antisymm ?_
    (separationDiscrepancy_le_of_le_smul μ ν (discreteSepDist_le_one hp.nonneg hq_pos) hle_smul)
  rw [discreteSepDist_le_iff]; intro y
  have hνy : ν {y} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (hq_pos y)).ne'
  have hlow := one_sub_div_le_separationDiscrepancy μ ν (measurableSet_singleton y) hνy
  have hμreal : μ.real {y} = p y := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      hp.toReal_toPMF_apply]
  have hνreal : ν.real {y} = q y := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      hq.toReal_toPMF_apply]
  rwa [hμreal, hνreal] at hlow

/-- **One-step separation contraction**: for a row-stochastic matrix $P$ with strictly positive
stationary distribution $\pi$, $s(\mu P, \pi) \le s(\mu, \pi)$. -/
theorem discreteSepDist_vecMul_le {P : Matrix S S ℝ} {π μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (_hμ : IsProbDist μ) (_hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) :
    discreteSepDist (μ ᵥ* P) π ≤ discreteSepDist μ π := by
  rw [discreteSepDist_le_iff]; intro y
  have hsum : ∑ x : S, (1 - discreteSepDist μ π) * π x * P x y ≤ ∑ x : S, μ x * P x y :=
    Finset.sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_right (one_sub_discreteSepDist_mul_le μ π (hπ_pos x)) (hP.nonneg x y)
  have hlhs :
      ∑ x : S, (1 - discreteSepDist μ π) * π x * P x y = (1 - discreteSepDist μ π) * π y := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hrow : ∑ x : S, π x * P x y = π y := by
      simpa [Matrix.vecMul, dotProduct] using congrFun ((isStationaryMeasure_iff P π).mp hstat) y
    rw [hrow]
  rw [hlhs, show ∑ x : S, μ x * P x y = (μ ᵥ* P) y from rfl] at hsum
  linarith [(le_div_iff₀ (hπ_pos y)).mpr hsum]

/-- **Monotonicity along powers of $P$**: $t \mapsto s(\mu P^t, \pi)$ is antitone on $\mathbb{N}$.
-/
theorem discreteSepDist_vecMul_pow_antitone [DecidableEq S] {P : Matrix S S ℝ} {π μ : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hμ : IsProbDist μ) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) :
    Antitone (fun t : ℕ ↦ discreteSepDist (μ ᵥ* P ^ t) π) :=
  antitone_nat_of_succ_le fun t ↦ by
    rw [pow_succ, ← Matrix.vecMul_vecMul]
    exact discreteSepDist_vecMul_le hP hstat ((hP.pow t).vecMul_isProbDist hμ) hπ hπ_pos

end DiscreteSeparation

/-! ### 2. Conditional survival distributions for any inclusive sharp SST -/

section ConditionalSurvival

/-- Conditional survival distribution of $X_t$ given $\{\tau > t\}$:
$\varphi_t(y) = Q_{\mathbb{R}}(X_t = y \land t < \tau) / Q_{\mathbb{R}}(t < \tau)$. -/
noncomputable def condGivenSurv {Ω S : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ) (t : ℕ) (y : S) : ℝ :=
  Q.real {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} / Q.real {ω | (t : WithTop ℕ) < τ ω}

/-- Unfolding formula for `ProbabilityTheory.condGivenSurv`. -/
lemma condGivenSurv_def {Ω S : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ) (t : ℕ) :
    condGivenSurv Q X τ t = fun y ↦
      Q.real {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} / Q.real {ω | (t : WithTop ℕ) < τ ω} :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.condGivenSurv`. -/
@[simp, grind =]
lemma condGivenSurv_apply {Ω S : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ) (t : ℕ) (y : S) :
    condGivenSurv Q X τ t y =
      Q.real {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} / Q.real {ω | (t : WithTop ℕ) < τ ω} :=
  rfl

section SharpSSTProperties

variable {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S] [DecidableEq S]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  (Q : Measure Ω) [IsProbabilityMeasure Q] {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ}
  {P : Matrix S S ℝ} {π α : S → ℝ}
  (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
  (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
  (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
  (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)

omit [IsProbabilityMeasure Q] in
include hP hα hπ hπ_pos hτ hX_law in
/-- For an inclusive sharp strong stationary time $\tau$, the survival probability equals the
discrete separation discrepancy: $Q_{\mathbb{R}}(\tau > t) = s(\alpha P^t, \pi)$. -/
theorem probReal_gt_eq_discreteSepDist (t : ℕ) :
    Q.real {ω | (t : WithTop ℕ) < τ ω} = discreteSepDist (α ᵥ* P ^ t) π := by
  have hsharp := (isSharpStrongStationaryTime_iff Q X hπ.toPMF.toMeasure τ).mp hτ
  have h1 := hsharp.2 t
  have hcompl : {ω | τ ω ≤ WithTop.some t}ᶜ = {ω | (t : WithTop ℕ) < τ ω} := by
    ext ω; rw [← withTop_natCast_eq_coe]; simp
  rw [hcompl, hX_law t,
    ← discreteSepDist_eq_separationDiscrepancy ((hP.pow t).vecMul_isProbDist hα) hπ hπ_pos] at h1
  exact h1.symm

include hP hα hπ hπ_pos hτ hX_law in
private lemma probReal_eq_and_gt_eq (t : ℕ) (y : S) :
    Q.real {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} =
      (α ᵥ* P ^ t) y - (1 - discreteSepDist (α ᵥ* P ^ t) π) * π y := by
  have hsharp := (isSharpStrongStationaryTime_iff Q X hπ.toPMF.toMeasure τ).mp hτ
  have hstrong := (isStrongStationaryTime_iff Q X hπ.toPMF.toMeasure τ).mp hsharp.1
  have hSle : MeasurableSet {ω | τ ω ≤ WithTop.some t} := hstrong.1 t
  have hXmeas : Measurable (X t) := hstrong.2.1 t
  have hfactor := hstrong.2.2 t (measurableSet_singleton y)
  have hsplit := measure_inter_add_sdiff (X t ⁻¹' {y}) hSle (μ := Q)
  have hinter : X t ⁻¹' {y} ∩ {ω | τ ω ≤ WithTop.some t} =
      {ω | τ ω ≤ WithTop.some t} ∩ X t ⁻¹' {y} := Set.inter_comm _ _
  have hsdiff : X t ⁻¹' {y} \ {ω | τ ω ≤ WithTop.some t} =
      {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} := by
    ext ω; rw [← withTop_natCast_eq_coe]; simp
  rw [hinter, hsdiff, hfactor] at hsplit
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top Q _) (measure_ne_top _ _))
    (measure_ne_top Q _), ENNReal.toReal_mul] at hreal
  change Q.real {ω | τ ω ≤ WithTop.some t} * hπ.toPMF.toMeasure.real {y} +
      Q.real {ω | X t ω = y ∧ (t : WithTop ℕ) < τ ω} = Q.real (X t ⁻¹' {y}) at hreal
  have hπy : hπ.toPMF.toMeasure.real {y} = π y := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      hπ.toReal_toPMF_apply]
  have hXy : Q.real (X t ⁻¹' {y}) = (α ᵥ* P ^ t) y := by
    rw [Measure.real, ← Measure.map_apply hXmeas (measurableSet_singleton y), hX_law t,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
      ((hP.pow t).vecMul_isProbDist hα).toReal_toPMF_apply]
  have hS_le : Q.real {ω | τ ω ≤ WithTop.some t} = 1 - discreteSepDist (α ᵥ* P ^ t) π := by
    have hc : {ω | τ ω ≤ WithTop.some t}ᶜ = {ω | (t : WithTop ℕ) < τ ω} := by
      ext ω; rw [← withTop_natCast_eq_coe]; simp
    have hq := probReal_compl_eq_one_sub (μ := Q) hSle
    rw [hc, probReal_gt_eq_discreteSepDist Q hP hα hπ hπ_pos hτ hX_law t] at hq
    linarith
  rw [hπy, hXy, hS_le] at hreal
  linarith

include hP hα hπ hπ_pos hτ hX_law in
/-- Explicit affine formula for the conditional survival distribution $\varphi_t$ whenever
$s(\alpha P^t, \pi) > 0$: $\varphi_t = \frac{1}{s_t} (\alpha P^t - \pi) + \pi$. -/
theorem condGivenSurv_eq_add_pi {t : ℕ} (hs : 0 < discreteSepDist (α ᵥ* P ^ t) π) :
    condGivenSurv Q X τ t = (1 / discreteSepDist (α ᵥ* P ^ t) π) • (α ᵥ* P ^ t - π) + π := by
  ext y
  rw [condGivenSurv_apply, probReal_gt_eq_discreteSepDist Q hP hα hπ hπ_pos hτ hX_law t,
    probReal_eq_and_gt_eq Q hP hα hπ hπ_pos hτ hX_law t y]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hs.ne']; ring

include hP hα hπ hπ_pos hτ hX_law in
/-- Whenever $s(\alpha P^t, \pi) > 0$, the conditional survival distribution
`ProbabilityTheory.condGivenSurv` is a probability distribution on $S$. -/
theorem isProbDist_condGivenSurv {t : ℕ} (hs : 0 < discreteSepDist (α ᵥ* P ^ t) π) :
    IsProbDist (condGivenSurv Q X τ t) := by
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · rw [condGivenSurv_apply]; exact div_nonneg measureReal_nonneg measureReal_nonneg
  rw [condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hs]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ((hP.pow t).vecMul_isProbDist hα).sum_eq_one,
    hπ.sum_eq_one, sub_self, mul_zero, zero_add]

include hP hstat hα hπ hπ_pos hτ hX_law in
/-- Forward survival evolution from time $0$: when $s_t > 0$,
$\varphi_t - \pi = \frac{s_0}{s_t}(\varphi_0 P^t - \pi)$. -/
theorem condGivenSurv_sub_pi_eq {t : ℕ} (hs : 0 < discreteSepDist (α ᵥ* P ^ t) π) :
    condGivenSurv Q X τ t - π =
      (discreteSepDist α π / discreteSepDist (α ᵥ* P ^ t) π) •
        (condGivenSurv Q X τ 0 ᵥ* P ^ t - π) := by
  have hs0 : 0 < discreteSepDist α π := by
    have hle := discreteSepDist_vecMul_pow_antitone hP hstat hα hπ hπ_pos (Nat.zero_le t)
    dsimp only at hle; rw [pow_zero, Matrix.vecMul_one] at hle; exact hs.trans_le hle
  have hs0' : 0 < discreteSepDist (α ᵥ* P ^ 0) π := by simpa [pow_zero] using hs0
  have hvec :
      condGivenSurv Q X τ 0 ᵥ* P ^ t = (1 / discreteSepDist α π) • (α ᵥ* P ^ t - π) + π := by
    rw [condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hs0', pow_zero, Matrix.vecMul_one,
      Matrix.add_vecMul, Matrix.smul_vecMul]
    ext y
    have hstat_t : (π ᵥ* P ^ t) y = π y :=
      congrFun ((isStationaryMeasure_iff (P ^ t) π).mp (hstat.pow t)) y
    have hsub : ((α - π) ᵥ* P ^ t) y = (α ᵥ* P ^ t) y - (π ᵥ* P ^ t) y := by
      simp [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hsub, hstat_t]
  rw [condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hs, hvec]
  ext y; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hs.ne', hs0.ne']; ring

include hP hstat hα hπ hπ_pos hτ hX_law in
/-- One-step survival evolution equation: when $s_{t+1} > 0$,
$\varphi_{t+1} = \frac{s_t}{s_{t+1}}(\varphi_t P) + \bigl(1 - \frac{s_t}{s_{t+1}}\bigr)\pi$. -/
theorem condGivenSurv_succ_eq {t : ℕ} (hs : 0 < discreteSepDist (α ᵥ* P ^ (t + 1)) π) :
    condGivenSurv Q X τ (t + 1) =
      (discreteSepDist (α ᵥ* P ^ t) π / discreteSepDist (α ᵥ* P ^ (t + 1)) π) •
          (condGivenSurv Q X τ t ᵥ* P) +
        (1 - discreteSepDist (α ᵥ* P ^ t) π / discreteSepDist (α ᵥ* P ^ (t + 1)) π) • π := by
  have hst : 0 < discreteSepDist (α ᵥ* P ^ t) π :=
    hs.trans_le (discreteSepDist_vecMul_pow_antitone hP hstat hα hπ hπ_pos (Nat.le_succ t))
  have hvec : condGivenSurv Q X τ t ᵥ* P =
      (1 / discreteSepDist (α ᵥ* P ^ t) π) • (α ᵥ* P ^ (t + 1) - π) + π := by
    rw [condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hst,
      Matrix.add_vecMul, Matrix.smul_vecMul]
    ext y
    have hstat_1 : (π ᵥ* P) y = π y := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
    have hmul_pow : ((α ᵥ* P ^ t - π) ᵥ* P) y = (α ᵥ* P ^ (t + 1)) y - (π ᵥ* P) y := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      simp [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hmul_pow, hstat_1]
  rw [condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hs, hvec]
  ext y; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp [hs.ne', hst.ne']; ring

include hP hα hπ hπ_pos hτ hX_law in
/-- Whenever $s_t > 0$, the conditional survival distribution $\varphi_t$ vanishes at at least one
halting state $y \in S$. -/
theorem exists_condGivenSurv_eq_zero {t : ℕ} (hs : 0 < discreteSepDist (α ᵥ* P ^ t) π) :
    ∃ y : S, condGivenSurv Q X τ t y = 0 := by
  obtain ⟨y, hy⟩ := exists_discreteSepDist_eq (α ᵥ* P ^ t) π
  refine ⟨y, ?_⟩
  rw [condGivenSurv_eq_add_pi Q hP hα hπ hπ_pos hτ hX_law hs]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [(div_eq_iff (hπ_pos y).ne').mp (by linarith : (α ᵥ* P ^ t) y / π y =
    1 - discreteSepDist (α ᵥ* P ^ t) π)]
  field_simp [hs.ne']; ring

include hP hα hπ hπ_pos hτ hX_law in
/-- Whenever $s_t > 0$, the conditional survival distribution $\varphi_t$ has maximal separation
discrepancy $s(\varphi_t, \pi) = 1$. -/
theorem discreteSepDist_condGivenSurv_eq_one {t : ℕ} (hs : 0 < discreteSepDist (α ᵥ* P ^ t) π) :
    discreteSepDist (condGivenSurv Q X τ t) π = 1 := by
  have hprob := isProbDist_condGivenSurv Q hP hα hπ hπ_pos hτ hX_law hs
  refine le_antisymm (discreteSepDist_le_one hprob.nonneg hπ_pos) ?_
  obtain ⟨y, hy⟩ := exists_condGivenSurv_eq_zero Q hP hα hπ hπ_pos hτ hX_law hs
  have hlow := one_sub_div_le_discreteSepDist (condGivenSurv Q X τ t) π y
  rwa [hy, zero_div, sub_zero] at hlow

end SharpSSTProperties

end ConditionalSurvival

/-! ### 3. Pure-birth killed dual chain on `Option ℕ` and Diaconis–Fill duality -/

section DualChainAndIntertwining

lemma clampedRatio_mem_Icc (a b : ℝ) :
    (if 0 < a then min 1 (max 0 (b / a)) else 0) ∈ Set.Icc (0 : ℝ) 1 := by
  split_ifs
  · exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma sum_pair_ofReal_eq_one {a b : Option ℕ} (hab : a ≠ b) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v ∈ ({a, b} : Finset (Option ℕ)),
      (if v = a then ENNReal.ofReal p else if v = b then ENNReal.ofReal (1 - p) else 0) = 1 := by
  rw [Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right hab.symm, ite_eq_left rfl,
    ← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

/-- Helper two-point PMF on `Option ℕ` placing mass `p ∈ [0, 1]` on `a` and `1 - p` on `b`. -/
noncomputable def twoPointOptionPMF (a b : Option ℕ) (hab : a ≠ b) (p : ℝ)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF (Option ℕ) :=
  PMF.ofFinset
    (fun v ↦ if v = a then ENNReal.ofReal p else if v = b then ENNReal.ofReal (1 - p) else 0)
    {a, b} (sum_pair_ofReal_eq_one hab hp) fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [ite_eq_right hv.1, ite_eq_right hv.2]

/-- One-step transition PMF of the Diaconis–Fill / Fill–Lyzinski pure-birth killed chain on
`Option ℕ`, where `some t` represents alive state $t \in \mathbb{N}$ and `none` represents the
cemetery state $\dagger$. From `some t`, the chain advances to `some (t + 1)` with clamped ratio
$\min(1, \max(0, s(t+1)/s(t)))$ when $s(t) > 0$ (and $0$ otherwise), and jumps to `none` with
the complementary probability; `none` is absorbing. -/
noncomputable def pureBirthKilledPMF (s : ℕ → ℝ) : Option ℕ → PMF (Option ℕ)
  | none => PMF.pure none
  | some t =>
    twoPointOptionPMF (some (t + 1)) none (Option.some_ne_none (t + 1))
      (if 0 < s t then min 1 (max 0 (s (t + 1) / s t)) else 0)
      (clampedRatio_mem_Icc (s t) (s (t + 1)))

/-- Unfolding formula for `ProbabilityTheory.pureBirthKilledPMF`. -/
lemma pureBirthKilledPMF_def (s : ℕ → ℝ) (u : Option ℕ) :
    pureBirthKilledPMF s u = match u with
      | none => PMF.pure none
      | some t =>
        twoPointOptionPMF (some (t + 1)) none (Option.some_ne_none (t + 1))
          (if 0 < s t then min 1 (max 0 (s (t + 1) / s t)) else 0)
          (clampedRatio_mem_Icc (s t) (s (t + 1))) := by
  cases u <;> rfl

/-- From the absorbing state `none`, `ProbabilityTheory.pureBirthKilledPMF` stays at `none` with
probability $1$. -/
@[simp, grind =]
lemma pureBirthKilledPMF_none (s : ℕ → ℝ) : pureBirthKilledPMF s none = PMF.pure none := rfl

/-- Pointwise evaluation of `ProbabilityTheory.pureBirthKilledPMF` from an alive state `some t`.
-/
@[simp, grind =]
lemma pureBirthKilledPMF_some_apply (s : ℕ → ℝ) (t : ℕ) (v : Option ℕ) :
    pureBirthKilledPMF s (some t) v =
      if v = some (t + 1) then
        ENNReal.ofReal (if 0 < s t then min 1 (max 0 (s (t + 1) / s t)) else 0)
      else if v = none then
        ENNReal.ofReal (1 - (if 0 < s t then min 1 (max 0 (s (t + 1) / s t)) else 0))
      else 0 := rfl

/-- Markov transition kernel on `Option ℕ` induced by `ProbabilityTheory.pureBirthKilledPMF`. -/
noncomputable def pureBirthKilledKernel (s : ℕ → ℝ) : Kernel (Option ℕ) (Option ℕ) :=
  Kernel.ofPMF (pureBirthKilledPMF s)

/-- Unfolding formula for `ProbabilityTheory.pureBirthKilledKernel`. -/
lemma pureBirthKilledKernel_def (s : ℕ → ℝ) :
    pureBirthKilledKernel s = Kernel.ofPMF (pureBirthKilledPMF s) := rfl

/-- Row evaluation of `ProbabilityTheory.pureBirthKilledKernel`. -/
@[simp, grind =]
lemma pureBirthKilledKernel_apply (s : ℕ → ℝ) (u : Option ℕ) :
    pureBirthKilledKernel s u = (pureBirthKilledPMF s u).toMeasure :=
  Kernel.ofPMF_apply (pureBirthKilledPMF s) u

instance instIsMarkovKernelPureBirthKilledKernel (s : ℕ → ℝ) :
    IsMarkovKernel (pureBirthKilledKernel s) :=
  ⟨fun u ↦ by rw [pureBirthKilledKernel_apply]; infer_instance⟩

/-- Initial PMF on `Option ℕ` for the dual pure-birth killed chain: starts at `some 0` with
clamped probability $\min(1, \max(0, s_0))$ and at `none` with complementary probability. -/
noncomputable def dualInitPMF (s₀ : ℝ) : PMF (Option ℕ) :=
  twoPointOptionPMF (some 0) none (Option.some_ne_none 0) (min 1 (max 0 s₀))
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- Unfolding formula for `ProbabilityTheory.dualInitPMF`. -/
lemma dualInitPMF_def (s₀ : ℝ) :
    dualInitPMF s₀ =
      twoPointOptionPMF (some 0) none (Option.some_ne_none 0) (min 1 (max 0 s₀))
        ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.dualInitPMF`. -/
@[simp, grind =]
lemma dualInitPMF_apply (s₀ : ℝ) (v : Option ℕ) :
    dualInitPMF s₀ v =
      if v = some 0 then ENNReal.ofReal (min 1 (max 0 s₀))
      else if v = none then ENNReal.ofReal (1 - min 1 (max 0 s₀)) else 0 := rfl

/-- The Diaconis–Fill link map $\Lambda : \mathrm{Option}\,\mathbb{N} \to S \to \mathbb{R}$ sending
`none` to $\pi$ and `some t` to $\frac{1}{s_t}(\alpha P^t - \pi) + \pi$ when $s_t > 0$ (and $\pi$
otherwise). -/
noncomputable def intertwineMap {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (π α : S → ℝ) : Option ℕ → S → ℝ
  | none => π
  | some t =>
    let st : ℝ := discreteSepDist (α ᵥ* P ^ t) π
    if 0 < st then (1 / st) • (α ᵥ* P ^ t - π) + π else π

/-- Unfolding formula for `ProbabilityTheory.intertwineMap`. -/
lemma intertwineMap_def {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (π α : S → ℝ) (u : Option ℕ) :
    intertwineMap P π α u = match u with
      | none => π
      | some t =>
        let st : ℝ := discreteSepDist (α ᵥ* P ^ t) π
        if 0 < st then (1 / st) • (α ᵥ* P ^ t - π) + π else π := by
  cases u <;> rfl

/-- Evaluation of `ProbabilityTheory.intertwineMap` at the cemetery state `none`. -/
@[simp, grind =]
lemma intertwineMap_none {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (π α : S → ℝ) : intertwineMap P π α none = π := rfl

/-- Evaluation of `ProbabilityTheory.intertwineMap` at an alive state `some t`. -/
@[simp, grind =]
lemma intertwineMap_some {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (π α : S → ℝ) (t : ℕ) :
    intertwineMap P π α (some t) =
      if 0 < discreteSepDist (α ᵥ* P ^ t) π then
        (1 / discreteSepDist (α ᵥ* P ^ t) π) • (α ᵥ* P ^ t - π) + π
      else π := rfl

/-- Every row of `ProbabilityTheory.intertwineMap` is a probability distribution on $S$. -/
theorem intertwineMap_isProbDist {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P) (hα : IsProbDist α)
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) (u : Option ℕ) :
    IsProbDist (intertwineMap P π α u) := by
  cases u with
  | none => simpa using hπ
  | some t =>
    rw [intertwineMap_some]
    split_ifs with hs
    · have hμ := (hP.pow t).vecMul_isProbDist hα
      rw [isProbDist_iff]
      refine ⟨fun y ↦ ?_, ?_⟩
      · have hlow := one_sub_discreteSepDist_mul_le (α ᵥ* P ^ t) π (hπ_pos y)
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [show (1 / discreteSepDist (α ᵥ* P ^ t) π) * ((α ᵥ* P ^ t) y - π y) + π y =
            ((α ᵥ* P ^ t) y - (1 - discreteSepDist (α ᵥ* P ^ t) π) * π y) /
              discreteSepDist (α ᵥ* P ^ t) π by
          field_simp [hs.ne']; ring]
        exact div_nonneg (sub_nonneg.mpr hlow) hs.le
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_sub_distrib, hμ.sum_eq_one, hπ.sum_eq_one, sub_self,
          mul_zero, zero_add]
    · exact hπ

/-- **Diaconis–Fill intertwining identity**: $\widehat{P} \Lambda = \Lambda P$ for
$\widehat{P} = \mathrm{pureBirthKilledPMF}\,s$ with $s(t) = s(\alpha P^t, \pi)$ and
$\Lambda = \mathrm{intertwineMap}\,P\,\pi\,\alpha$. -/
theorem intertwine_eq {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) {s : ℕ → ℝ} (hs : ∀ t, s t = discreteSepDist (α ᵥ* P ^ t) π)
    (u : Option ℕ) (x : S) :
    ∑' v : Option ℕ, (pureBirthKilledPMF s u v).toReal * intertwineMap P π α v x =
      (intertwineMap P π α u ᵥ* P) x := by
  have hstat_x : (π ᵥ* P) x = π x := congrFun ((isStationaryMeasure_iff P π).mp hstat) x
  cases u with
  | none =>
    rw [tsum_eq_single (none : Option ℕ) fun v hv ↦ by
      rw [pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_right hv, ENNReal.toReal_zero, zero_mul]]
    simp [hstat_x]
  | some t =>
    have hsupp : ∀ v ∉ ({some (t + 1), none} : Finset (Option ℕ)),
        (pureBirthKilledPMF s (some t) v).toReal * intertwineMap P π α v x = 0 := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [pureBirthKilledPMF_some_apply, ite_eq_right hv.1, ite_eq_right hv.2,
        ENNReal.toReal_zero, zero_mul]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by simp : (some (t + 1) : Option ℕ) ≠ none)]
    have hst_nn : 0 ≤ s t :=
      (hs t).symm ▸ discreteSepDist_nonneg ((hP.pow t).vecMul_isProbDist hα) hπ hπ_pos
    have hsucc_nn : 0 ≤ s (t + 1) :=
      (hs (t + 1)).symm ▸ discreteSepDist_nonneg ((hP.pow (t + 1)).vecMul_isProbDist hα) hπ hπ_pos
    have hanti : s (t + 1) ≤ s t := by
      rw [hs t, hs (t + 1)]
      exact discreteSepDist_vecMul_pow_antitone hP hstat hα hπ hπ_pos (Nat.le_succ t)
    have hprob := clampedRatio_mem_Icc (s t) (s (t + 1))
    rw [show (pureBirthKilledPMF s (some t) (some (t + 1))).toReal =
        if 0 < s t then min 1 (max 0 (s (t + 1) / s t)) else 0 by
      rw [pureBirthKilledPMF_some_apply, ite_eq_left rfl, ENNReal.toReal_ofReal hprob.1]]
    rw [show (pureBirthKilledPMF s (some t) none).toReal =
        1 - (if 0 < s t then min 1 (max 0 (s (t + 1) / s t)) else 0) by
      rw [pureBirthKilledPMF_some_apply, ite_eq_right (by simp), ite_eq_left rfl,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hprob.2)]]
    by_cases hst_pos : 0 < s t
    · have hst_sep : 0 < discreteSepDist (α ᵥ* P ^ t) π := by rwa [← hs t]
      have hdiv_le : s (t + 1) / s t ≤ 1 := (div_le_one hst_pos).mpr hanti
      have hdiv_nn : 0 ≤ s (t + 1) / s t := div_nonneg hsucc_nn hst_pos.le
      have hp_eq : min 1 (max 0 (s (t + 1) / s t)) = s (t + 1) / s t := by
        rw [max_eq_right hdiv_nn, min_eq_right hdiv_le]
      have hrhs : (intertwineMap P π α (some t) ᵥ* P) x =
          (1 / discreteSepDist (α ᵥ* P ^ t) π) * ((α ᵥ* P ^ (t + 1)) x - π x) + π x := by
        rw [intertwineMap_some, ite_eq_left hst_sep, Matrix.add_vecMul, Matrix.smul_vecMul]
        have hsub : ((α ᵥ* P ^ t - π) ᵥ* P) x = (α ᵥ* P ^ (t + 1)) x - (π ᵥ* P) x := by
          rw [pow_succ, ← Matrix.vecMul_vecMul]
          simp [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsub, hstat_x]
      rw [ite_eq_left hst_pos, hp_eq, hrhs]
      by_cases hsucc_pos : 0 < s (t + 1)
      · have hsucc_sep : 0 < discreteSepDist (α ᵥ* P ^ (t + 1)) π := by rwa [← hs (t + 1)]
        rw [intertwineMap_some, ite_eq_left hsucc_sep, intertwineMap_none]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [← hs t, ← hs (t + 1)]; field_simp [hst_pos.ne', hsucc_pos.ne']; ring
      · have hsucc_zero : s (t + 1) = 0 := le_antisymm (not_lt.mp hsucc_pos) hsucc_nn
        have hμ_eq : α ᵥ* P ^ (t + 1) = π :=
          (discreteSepDist_eq_zero_iff ((hP.pow (t + 1)).vecMul_isProbDist hα) hπ hπ_pos).mp
            (by rwa [← hs (t + 1)])
        rw [hsucc_zero, zero_div, zero_mul, sub_zero, one_mul, intertwineMap_none, zero_add,
          hμ_eq, sub_self, mul_zero, zero_add]
    · have hsep_zero : discreteSepDist (α ᵥ* P ^ t) π = 0 := by
        rw [← hs t]; exact le_antisymm (not_lt.mp hst_pos) hst_nn
      rw [ite_eq_right hst_pos, zero_mul, sub_zero, one_mul, zero_add, intertwineMap_none,
        intertwineMap_some, ite_eq_right (by rw [hsep_zero]; exact lt_irrefl 0), hstat_x]

/-- First hitting time of the cemetery state `none` for a discrete-time path in `Option ℕ`. -/
noncomputable def hittingNone (ω : ℕ → Option ℕ) : WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t (ω' : ℕ → Option ℕ) ↦ ω' t) {none} 0 ω

/-- Unfolding formula for `ProbabilityTheory.hittingNone`. -/
lemma hittingNone_def (ω : ℕ → Option ℕ) :
    hittingNone ω = MeasureTheory.hittingAfter (fun t (ω' : ℕ → Option ℕ) ↦ ω' t) {none} 0 ω :=
  rfl

/-- Characterization of sublevel events of `ProbabilityTheory.hittingNone`. -/
lemma hittingNone_le_iff (ω : ℕ → Option ℕ) (t : ℕ) :
    hittingNone ω ≤ (t : WithTop ℕ) ↔ ∃ j ≤ t, ω j = none := by
  rw [hittingNone_def, withTop_natCast_eq_coe, MeasureTheory.hittingAfter_le_iff]
  simp

private lemma measurableSet_hittingNone_le (t : ℕ) :
    MeasurableSet {ω : ℕ → Option ℕ | hittingNone ω ≤ (t : WithTop ℕ)} := by
  have hset : {ω : ℕ → Option ℕ | hittingNone ω ≤ (t : WithTop ℕ)} =
      ⋃ j : ℕ, ⋃ (_ : j ≤ t), {ω : ℕ → Option ℕ | ω j = none} := by
    ext ω; simp [hittingNone_le_iff]
  rw [hset]
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    Option.measurableSet_none.preimage (measurable_pi_apply j)

private lemma exists_none_succ_ne_of_le {t : ℕ} {f : ℕ → Option ℕ} {j : ℕ} (hj : j ≤ t)
    (hnone : f j = none) (hne : f t ≠ none) :
    ∃ k < t, f k = none ∧ f (k + 1) ≠ none := by
  induction t generalizing j with
  | zero => exact absurd (Nat.le_zero.mp hj ▸ hnone) hne
  | succ n ih =>
    rcases eq_or_lt_of_le hj with rfl | hlt
    · exact absurd hnone hne
    · by_cases hn : f n = none
      · exact ⟨n, Nat.lt_succ_self n, hn, hne⟩
      · obtain ⟨k, hk_lt, hk⟩ := ih (Nat.lt_succ_iff.mp hlt) hnone hn
        exact ⟨k, hk_lt.trans (Nat.lt_succ_self n), hk⟩

private lemma markovChainLaw_hittingNone_sdiff_eq_zero {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {κ : Kernel β β} [IsMarkovKernel κ] [SFinite ν]
    (f : β → Option ℕ) (hf : Measurable f)
    (habs : ∀ b, f b = none → κ b {b' | f b' ≠ none} = 0) (t : ℕ) :
    TauCeti.Probability.markovChainLaw ν κ
      ({ω | hittingNone (fun n ↦ f (ω n)) ≤ (t : WithTop ℕ)} \ {ω | f (ω t) = none}) = 0 := by
  have hsub : {ω : ℕ → β | hittingNone (fun n ↦ f (ω n)) ≤ (t : WithTop ℕ)} \
      {ω | f (ω t) = none} ⊆
      ⋃ k ∈ Finset.range t, {ω | f (ω k) = none ∧ f (ω (k + 1)) ≠ none} := by
    intro ω ⟨hle, hne⟩
    change (fun n ↦ f (ω n)) t ≠ none at hne
    obtain ⟨j, hj, hj_none⟩ := (hittingNone_le_iff (fun n ↦ f (ω n)) t).mp hle
    obtain ⟨k, hk_lt, hk⟩ := exists_none_succ_ne_of_le (f := fun n ↦ f (ω n)) hj hj_none hne
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr ?_)
  intro k _
  let A : Set β := {b | f b = none}
  let B : Set β := {b | f b ≠ none}
  have hA : MeasurableSet A := hf Option.measurableSet_none
  have hB : MeasurableSet B := (hf Option.measurableSet_none).compl
  have hpre : {ω : ℕ → β | f (ω k) = none ∧ f (ω (k + 1)) ≠ none} =
      (fun ω : ℕ → β ↦ (ω k, ω (k + 1))) ⁻¹' (A ×ˢ B) := rfl
  rw [hpre, ← Measure.map_apply ((measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1)))
    (hA.prod hB), TauCeti.Probability.markovChainLaw_map_pair_succ ν κ k,
    Measure.compProd_apply_prod hA hB]
  calc
    ∫⁻ b in A, κ b B ∂((TauCeti.Probability.markovChainLaw ν κ).map (fun x ↦ x k))
        = ∫⁻ _ in A, (0 : ℝ≥0∞) ∂((TauCeti.Probability.markovChainLaw ν κ).map (fun x ↦ x k)) :=
      setLIntegral_congr_fun hA fun b hb ↦ habs b hb
    _ = 0 := by simp

private lemma dualChain_measure_eval_singleton (s : ℕ → ℝ) (hs_anti : Antitone s)
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : s 0 ≤ 1) (t : ℕ) :
    let Phat := TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
      (pureBirthKilledKernel s)
    Phat {ω | ω t = some t} = ENNReal.ofReal (s t) ∧
      (∀ k, k ≠ t → Phat {ω | ω t = some k} = 0) ∧
      Phat {ω | ω t = none} = ENNReal.ofReal (1 - s t) := by
  intro Phat
  have hmap_sing (n : ℕ) (v : Option ℕ) :
      Phat {ω | ω n = v} = (Phat.map (fun ω ↦ ω n)) {v} := by
    rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton v)]; rfl
  induction t with
  | zero =>
    have h0 (v : Option ℕ) : Phat {ω | ω 0 = v} = dualInitPMF (s 0) v := by
      rw [hmap_sing 0 v, TauCeti.Probability.markovChainLaw_map_eval_zero,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
    have hp0 : min 1 (max 0 (s 0)) = s 0 := by rw [max_eq_right (hs_nonneg 0), min_eq_right hs_le]
    refine ⟨?_, fun k hk ↦ ?_, ?_⟩
    · rw [h0 (some 0), dualInitPMF_apply, ite_eq_left rfl, hp0]
    · rw [h0 (some k), dualInitPMF_apply, ite_eq_right (by simp [hk]), ite_eq_right (by simp)]
    · rw [h0 none, dualInitPMF_apply, ite_eq_right (by simp), ite_eq_left rfl, hp0]
  | succ n ih =>
    obtain ⟨ih_some, ih_ne, ih_none⟩ := ih
    have hs_n_le : s n ≤ 1 := (hs_anti (Nat.zero_le n)).trans hs_le
    have hstep (v : Option ℕ) :
        Phat {ω | ω (n + 1) = v} =
          ENNReal.ofReal (s n) * pureBirthKilledPMF s (some n) v +
            ENNReal.ofReal (1 - s n) * pureBirthKilledPMF s none v := by
      rw [hmap_sing (n + 1) v, TauCeti.Probability.markovChainLaw_map_eval_succ,
        Measure.bind_apply (measurableSet_singleton v) (pureBirthKilledKernel s).aemeasurable,
        lintegral_countable']
      have hsupp : ∀ u ∉ ({some n, none} : Finset (Option ℕ)),
          pureBirthKilledKernel s u {v} * (Phat.map (fun ω ↦ ω n)) {u} = 0 := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        cases u with
        | none => exact absurd rfl hu.2
        | some k => rw [← hmap_sing n (some k), ih_ne k (fun h ↦ hu.1 (congrArg some h)), mul_zero]
      rw [tsum_eq_sum hsupp, Finset.sum_pair (by simp : (some n : Option ℕ) ≠ none)]
      simp only [← hmap_sing, ih_some, ih_none, pureBirthKilledKernel_apply,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton v)]
      ring
    refine ⟨?_, fun k hk ↦ ?_, ?_⟩
    · rw [hstep (some (n + 1)), pureBirthKilledPMF_some_apply, ite_eq_left rfl,
        pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_right (Option.some_ne_none (n + 1)),
        mul_zero, add_zero]
      by_cases hpos : 0 < s n
      · have hdiv_le : s (n + 1) / s n ≤ 1 := (div_le_one hpos).mpr (hs_anti (Nat.le_succ n))
        have hdiv_nn : 0 ≤ s (n + 1) / s n := div_nonneg (hs_nonneg (n + 1)) hpos.le
        rw [ite_eq_left hpos, max_eq_right hdiv_nn, min_eq_right hdiv_le,
          ← ENNReal.ofReal_mul (hs_nonneg n), mul_div_cancel₀ _ hpos.ne']
      · have hsn0 : s n = 0 := le_antisymm (not_lt.mp hpos) (hs_nonneg n)
        have hsucc0 : s (n + 1) = 0 :=
          le_antisymm ((hs_anti (Nat.le_succ n)).trans_eq hsn0) (hs_nonneg (n + 1))
        rw [ite_eq_right hpos, hsn0, hsucc0, ENNReal.ofReal_zero, zero_mul]
    · rw [hstep (some k), pureBirthKilledPMF_some_apply, ite_eq_right (by simp [hk]),
        ite_eq_right (Option.some_ne_none k), pureBirthKilledPMF_none, PMF.pure_apply,
        ite_eq_right (Option.some_ne_none k), mul_zero, mul_zero, add_zero]
    · rw [hstep none, pureBirthKilledPMF_some_apply,
        ite_eq_right (Option.some_ne_none (n + 1)).symm, ite_eq_left rfl,
        pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_left rfl, mul_one]
      by_cases hpos : 0 < s n
      · have hdiv_le : s (n + 1) / s n ≤ 1 := (div_le_one hpos).mpr (hs_anti (Nat.le_succ n))
        have hdiv_nn : 0 ≤ s (n + 1) / s n := div_nonneg (hs_nonneg (n + 1)) hpos.le
        rw [ite_eq_left hpos, max_eq_right hdiv_nn, min_eq_right hdiv_le,
          ← ENNReal.ofReal_mul (hs_nonneg n),
          ← ENNReal.ofReal_add (mul_nonneg (hs_nonneg n) (sub_nonneg.mpr hdiv_le))
            (sub_nonneg.mpr hs_n_le)]
        congr 1; field_simp [hpos.ne']; ring
      · have hsn0 : s n = 0 := le_antisymm (not_lt.mp hpos) (hs_nonneg n)
        have hsucc0 : s (n + 1) = 0 :=
          le_antisymm ((hs_anti (Nat.le_succ n)).trans_eq hsn0) (hs_nonneg (n + 1))
        rw [ite_eq_right hpos, hsn0, hsucc0, ENNReal.ofReal_zero, zero_mul, zero_add, sub_zero]

/-- Under the Diaconis–Fill pure-birth killed chain started from `dualInitPMF (s 0)`, for any
antitone $[0, 1]$-valued sequence $s$, the probability of surviving (`ω t ≠ none`) at time $t$
equals $s(t)$. -/
theorem dualChain_prob_ne_none_eq (s : ℕ → ℝ) (hs_anti : Antitone s)
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : s 0 ≤ 1) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
      (pureBirthKilledKernel s)).real {ω | ω t ≠ none} = s t := by
  let Phat := TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
    (pureBirthKilledKernel s)
  have hnone := (dualChain_measure_eval_singleton s hs_anti hs_nonneg hs_le t).2.2
  have hmeas : MeasurableSet {ω : ℕ → Option ℕ | ω t = none} :=
    Option.measurableSet_none.preimage (measurable_pi_apply t)
  have hcompl : {ω : ℕ → Option ℕ | ω t = none}ᶜ = {ω : ℕ → Option ℕ | ω t ≠ none} := rfl
  have hreal : Phat.real {ω | ω t = none} = 1 - s t := by
    rw [Measure.real, hnone,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ((hs_anti (Nat.zero_le t)).trans hs_le))]
  have hc := probReal_compl_eq_one_sub (μ := Phat) hmeas
  rw [hcompl, hreal] at hc; linarith

/-- Under the Diaconis–Fill pure-birth killed chain started from `dualInitPMF (s 0)`, for any
antitone $[0, 1]$-valued sequence $s$, the tail probability of `ProbabilityTheory.hittingNone`
equals $s(t)$: $\widehat{P}_{\mathbb{R}}(\tau_\dagger > t) = s(t)$. -/
theorem dualChain_prob_gt_eq (s : ℕ → ℝ) (hs_anti : Antitone s)
    (hs_nonneg : ∀ t, 0 ≤ s t) (hs_le : s 0 ≤ 1) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
      (pureBirthKilledKernel s)).real {ω | (t : WithTop ℕ) < hittingNone ω} = s t := by
  let Phat := TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
    (pureBirthKilledKernel s)
  have hnull : Phat ({ω | hittingNone ω ≤ (t : WithTop ℕ)} \ {ω | ω t = none}) = 0 :=
    markovChainLaw_hittingNone_sdiff_eq_zero id measurable_id (fun u hu ↦ by
      subst hu; rw [pureBirthKilledKernel_apply, pureBirthKilledPMF_none, PMF.toMeasure_pure]
      simp) t
  have hsub : {ω : ℕ → Option ℕ | ω t = none} ⊆ {ω | hittingNone ω ≤ (t : WithTop ℕ)} :=
    fun _ hω ↦ (hittingNone_le_iff _ t).mpr ⟨t, le_rfl, hω⟩
  have hm_none : MeasurableSet {ω : ℕ → Option ℕ | ω t = none} :=
    Option.measurableSet_none.preimage (measurable_pi_apply t)
  have heq : Phat {ω | hittingNone ω ≤ (t : WithTop ℕ)} = Phat {ω | ω t = none} := by
    have h1 := measure_inter_add_sdiff {ω : ℕ → Option ℕ | hittingNone ω ≤ (t : WithTop ℕ)}
      hm_none (μ := Phat)
    rw [Set.inter_eq_self_of_subset_right hsub, hnull, add_zero] at h1; exact h1.symm
  have hc1 : {ω : ℕ → Option ℕ | hittingNone ω ≤ (t : WithTop ℕ)}ᶜ =
      {ω | (t : WithTop ℕ) < hittingNone ω} := by ext ω; simp
  have hr1 := probReal_compl_eq_one_sub (μ := Phat) (measurableSet_hittingNone_le t)
  have hnone := (dualChain_measure_eval_singleton s hs_anti hs_nonneg hs_le t).2.2
  have hreal_none : Phat.real {ω | ω t = none} = 1 - s t := by
    rw [Measure.real, hnone,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ((hs_anti (Nat.zero_le t)).trans hs_le))]
  rw [hc1] at hr1
  rw [hr1, Measure.real, heq, ← Measure.real, hreal_none]; ring

private lemma probReal_eq_coe_of_meas {Ω : Type*} [MeasurableSpace Ω] (M : Measure Ω)
    [IsProbabilityMeasure M] (σ : Ω → WithTop ℕ)
    (hσ : ∀ k : ℕ, MeasurableSet {ω | σ ω ≤ (k : WithTop ℕ)}) (t : ℕ) :
    M.real {ω | σ ω = (t : WithTop ℕ)} = match t with
      | 0 => 1 - M.real {ω | ((0 : ℕ) : WithTop ℕ) < σ ω}
      | Nat.succ k => M.real {ω | (k : WithTop ℕ) < σ ω} -
          M.real {ω | ((k + 1 : ℕ) : WithTop ℕ) < σ ω} := by
  cases t with
  | zero =>
    have heq : {ω | σ ω = ((0 : ℕ) : WithTop ℕ)} = {ω | σ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
      ext ω; exact le_zero_iff.symm
    have hcompl : {ω | σ ω ≤ ((0 : ℕ) : WithTop ℕ)} = {ω | ((0 : ℕ) : WithTop ℕ) < σ ω}ᶜ := by
      ext ω; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_lt]
    have hlt_meas : MeasurableSet {ω | ((0 : ℕ) : WithTop ℕ) < σ ω} := by
      rw [← compl_compl {ω | ((0 : ℕ) : WithTop ℕ) < σ ω}, ← hcompl]; exact (hσ 0).compl
    rw [heq, hcompl, probReal_compl_eq_one_sub hlt_meas]
  | succ k =>
    have hpart : {ω | (k : WithTop ℕ) < σ ω} =
        {ω | σ ω = ((k + 1 : ℕ) : WithTop ℕ)} ∪ {ω | ((k + 1 : ℕ) : WithTop ℕ) < σ ω} := by
      ext ω; simp only [Set.mem_union, Set.mem_ofPred_eq]; constructor
      · intro hk; by_cases hgt : ((k + 1 : ℕ) : WithTop ℕ) < σ ω
        · exact Or.inr hgt
        · refine Or.inl ?_; have hle : σ ω ≤ ((k + 1 : ℕ) : WithTop ℕ) := not_lt.mp hgt
          cases hσw : σ ω with
          | top => simp [hσw] at hle
          | coe m =>
            rw [hσw, withTop_natCast_eq_coe k] at hk
            rw [hσw, withTop_natCast_eq_coe (k + 1)] at hle
            have hm1 : k < m := WithTop.coe_lt_coe.mp hk
            have hm2 : m ≤ k + 1 := WithTop.coe_le_coe.mp hle
            have hm : m = k + 1 := by omega
            simp [hm]
      · rintro (heq | hgt)
        · rw [heq]; exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)
        · exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)).trans hgt
    have hdisj : Disjoint {ω | σ ω = ((k + 1 : ℕ) : WithTop ℕ)}
        {ω | ((k + 1 : ℕ) : WithTop ℕ) < σ ω} := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      rw [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; exact (lt_irrefl _) h2
    have hm2 : MeasurableSet {ω | ((k + 1 : ℕ) : WithTop ℕ) < σ ω} := by
      convert (hσ (k + 1)).compl using 1; ext ω
      change ((k + 1 : ℕ) : WithTop ℕ) < σ ω ↔ ¬ σ ω ≤ ((k + 1 : ℕ) : WithTop ℕ); exact not_le.symm
    have hu := measureReal_union hdisj hm2 (μ := M); rw [← hpart] at hu; dsimp only; linarith

/-- **Exact law matching between $\tau$ and $\tau_\dagger$**: for any inclusive sharp strong
stationary time $\tau$ for $(X_t)$ with marginal laws $\alpha P^t$ and target $\pi$, the point-mass
distribution of $\tau$ coincides with the hitting time of `none` under the Diaconis–Fill pure-birth
killed dual chain: $Q_{\mathbb{R}}(\tau = t) = \widehat{P}_{\mathbb{R}}(\tau_\dagger = t)$. -/
theorem prob_tau_eq_dual_hitting {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (Q : Measure Ω) [IsProbabilityMeasure Q] {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ}
    {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {s : ℕ → ℝ} (hs : ∀ t, s t = discreteSepDist (α ᵥ* P ^ t) π) (t : ℕ) :
    Q.real {ω | τ ω = (t : WithTop ℕ)} =
      (TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
        (pureBirthKilledKernel s)).real {ω | hittingNone ω = (t : WithTop ℕ)} := by
  let Phat := TauCeti.Probability.markovChainLaw (dualInitPMF (s 0)).toMeasure
    (pureBirthKilledKernel s)
  have hQ_meas : ∀ k : ℕ, MeasurableSet {ω | τ ω ≤ (k : WithTop ℕ)} := fun k ↦ by
    have h1 := ((isStrongStationaryTime_iff Q X hπ.toPMF.toMeasure τ).mp hτ.1).1 k
    convert h1 using 2
  have hs_anti : Antitone s := fun i j hij ↦ by
    rw [hs i, hs j]; exact discreteSepDist_vecMul_pow_antitone hP hstat hα hπ hπ_pos hij
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ by
    rw [hs k]; exact discreteSepDist_nonneg ((hP.pow k).vecMul_isProbDist hα) hπ hπ_pos
  have hs_le : s 0 ≤ 1 := by
    rw [hs 0]; exact discreteSepDist_le_one ((hP.pow 0).vecMul_isProbDist hα).nonneg hπ_pos
  have hQ_gt (k : ℕ) : Q.real {ω | (k : WithTop ℕ) < τ ω} = s k := by
    rw [hs k]; exact probReal_gt_eq_discreteSepDist Q hP hα hπ hπ_pos hτ hX_law k
  have hPhat_gt (k : ℕ) : Phat.real {ω | (k : WithTop ℕ) < hittingNone ω} = s k :=
    dualChain_prob_gt_eq s hs_anti hs_nn hs_le k
  cases t with
  | zero =>
    rw [probReal_eq_coe_of_meas Q τ hQ_meas 0, probReal_eq_coe_of_meas Phat hittingNone
      measurableSet_hittingNone_le 0]; dsimp only; rw [hQ_gt 0, hPhat_gt 0]
  | succ k =>
    rw [probReal_eq_coe_of_meas Q τ hQ_meas (k + 1), probReal_eq_coe_of_meas Phat hittingNone
      measurableSet_hittingNone_le (k + 1)]; dsimp only
    rw [hQ_gt k, hQ_gt (k + 1), hPhat_gt k, hPhat_gt (k + 1)]

/-! #### Explicit Diaconis–Fill bivariate construction of an inclusive sharp SST -/

private def dualNextSupport : Option ℕ → Finset (Option ℕ)
  | none => {none}
  | some t => {some (t + 1), none}

private lemma pureBirthKilledPMF_eq_zero_of_notMem (s : ℕ → ℝ) (u v : Option ℕ)
    (hv : v ∉ dualNextSupport u) : pureBirthKilledPMF s u v = 0 := by
  cases u with
  | none =>
    simp only [dualNextSupport, Finset.mem_singleton] at hv
    rw [pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_right hv]
  | some t =>
    simp only [dualNextSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [pureBirthKilledPMF_some_apply, ite_eq_right hv.1, ite_eq_right hv.2]

private noncomputable def dfBivarWeight {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    (P : Matrix S S ℝ) (π α : S → ℝ) (u : Option ℕ) (x : S) (v : Option ℕ) (y : S) : ℝ :=
  let s := fun t ↦ discreteSepDist (α ᵥ* P ^ t) π
  let denom := (intertwineMap P π α u ᵥ* P) y
  if 0 < denom then
    P x y * ((pureBirthKilledPMF s u v).toReal * intertwineMap P π α v y / denom)
  else
    P x y * (pureBirthKilledPMF s u v).toReal

private lemma dfBivarWeight_nonneg {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P) (hα : IsProbDist α)
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) (u : Option ℕ) (x : S) (v : Option ℕ) (y : S) :
    0 ≤ dfBivarWeight P π α u x v y := by
  dsimp only [dfBivarWeight]
  split_ifs with hd
  · exact mul_nonneg (hP.nonneg x y) (div_nonneg (mul_nonneg ENNReal.toReal_nonneg
      ((intertwineMap_isProbDist hP hα hπ hπ_pos v).nonneg y)) hd.le)
  · exact mul_nonneg (hP.nonneg x y) ENNReal.toReal_nonneg

private lemma dfBivarWeight_sum_eq_one {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (u : Option ℕ) (x : S) :
    ∑ vy ∈ dualNextSupport u ×ˢ (Finset.univ : Finset S),
      ENNReal.ofReal (dfBivarWeight P π α u x vy.1 vy.2) = 1 := by
  let s := fun t ↦ discreteSepDist (α ᵥ* P ^ t) π
  have hnn (vy : Option ℕ × S) : 0 ≤ dfBivarWeight P π α u x vy.1 vy.2 :=
    dfBivarWeight_nonneg hP hα hπ hπ_pos u x vy.1 vy.2
  rw [← ENNReal.ofReal_sum_of_nonneg fun vy _ ↦ hnn vy, Finset.sum_product_right]
  have hinner (y : S) : ∑ v ∈ dualNextSupport u, dfBivarWeight P π α u x v y = P x y := by
    have hp_sum : ∑ v ∈ dualNextSupport u, (pureBirthKilledPMF s u v).toReal = 1 := by
      have hts : ∑' v : Option ℕ, (pureBirthKilledPMF s u v).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← (pureBirthKilledPMF s u).tsum_coe,
          ENNReal.tsum_toReal_eq (pureBirthKilledPMF s u).apply_ne_top]
      rw [← hts, tsum_eq_sum]; intro v hv
      rw [pureBirthKilledPMF_eq_zero_of_notMem s u v hv, ENNReal.toReal_zero]
    have hinter := intertwine_eq hP hstat hα hπ hπ_pos (s := s) (fun _ ↦ rfl) u y
    rw [tsum_eq_sum fun v hv ↦ by
      rw [pureBirthKilledPMF_eq_zero_of_notMem s u v hv, ENNReal.toReal_zero, zero_mul]] at hinter
    dsimp only [dfBivarWeight]; split_ifs with hd
    · rw [← Finset.mul_sum, ← Finset.sum_div, hinter, div_self hd.ne', mul_one]
    · rw [← Finset.mul_sum, hp_sum, mul_one]
  simp_rw [hinner, hP.row_sum x, ENNReal.ofReal_one]

private noncomputable def dfBivarPMF {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (ux : Option ℕ × S) : PMF (Option ℕ × S) :=
  PMF.ofFinset
    (fun vy ↦ ENNReal.ofReal (dfBivarWeight P π α ux.1 ux.2 vy.1 vy.2))
    (dualNextSupport ux.1 ×ˢ (Finset.univ : Finset S))
    (dfBivarWeight_sum_eq_one hP hstat hα hπ hπ_pos ux.1 ux.2)
    (fun vy hvy ↦ by
      have hv : vy.1 ∉ dualNextSupport ux.1 := fun hv1 ↦
        hvy (Finset.mem_product.mpr ⟨hv1, Finset.mem_univ vy.2⟩)
      have hz :=
        pureBirthKilledPMF_eq_zero_of_notMem (fun t ↦ discreteSepDist (α ᵥ* P ^ t) π) ux.1 vy.1 hv
      simp only [dfBivarWeight, hz, ENNReal.toReal_zero, zero_mul, zero_div, mul_zero, ite_self,
        ENNReal.ofReal_zero])

private noncomputable def dfBivarInitPMF {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P) (hα : IsProbDist α)
    (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y) : PMF (Option ℕ × S) :=
  let s₀ := discreteSepDist α π
  PMF.ofFinset
    (fun ux ↦ ENNReal.ofReal ((dualInitPMF s₀ ux.1).toReal * intertwineMap P π α ux.1 ux.2))
    (({some 0, none} : Finset (Option ℕ)) ×ˢ (Finset.univ : Finset S))
    (by
      have hnn (ux : Option ℕ × S) :
          0 ≤ (dualInitPMF s₀ ux.1).toReal * intertwineMap P π α ux.1 ux.2 :=
        mul_nonneg ENNReal.toReal_nonneg
          ((intertwineMap_isProbDist hP hα hπ hπ_pos ux.1).nonneg ux.2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun ux _ ↦ hnn ux), Finset.sum_product]
      have hrow (u : Option ℕ) :
          ∑ x : S, (dualInitPMF s₀ u).toReal * intertwineMap P π α u x =
            (dualInitPMF s₀ u).toReal := by
        rw [← Finset.mul_sum, (intertwineMap_isProbDist hP hα hπ hπ_pos u).sum_eq_one, mul_one]
      simp_rw [hrow, Finset.sum_pair (by simp : (some 0 : Option ℕ) ≠ none)]
      have hs0 := discreteSepDist_nonneg hα hπ hπ_pos
      have hs0_le := discreteSepDist_le_one hα.nonneg hπ_pos
      have hmin : min 1 (max 0 s₀) = s₀ := by rw [max_eq_right hs0, min_eq_right hs0_le]
      rw [dualInitPMF_apply, ite_eq_left rfl, hmin, ENNReal.toReal_ofReal hs0,
        dualInitPMF_apply, ite_eq_right (Option.some_ne_none 0).symm, ite_eq_left rfl, hmin,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hs0_le), add_sub_cancel, ENNReal.ofReal_one])
    (fun ux hux ↦ by
      have hu : ux.1 ∉ ({some 0, none} : Finset (Option ℕ)) := fun hu1 ↦
        hux (Finset.mem_product.mpr ⟨hu1, Finset.mem_univ ux.2⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      rw [dualInitPMF_apply, ite_eq_right hu.1, ite_eq_right hu.2, ENNReal.toReal_zero, zero_mul,
        ENNReal.ofReal_zero])

private lemma sum_intertwine_mul_dfBivarWeight {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (u v : Option ℕ) (y : S) :
    ∑ x : S, intertwineMap P π α u x * dfBivarWeight P π α u x v y =
      (pureBirthKilledPMF (fun t ↦ discreteSepDist (α ᵥ* P ^ t) π) u v).toReal *
        intertwineMap P π α v y := by
  let s := fun t ↦ discreteSepDist (α ᵥ* P ^ t) π
  let Λ := intertwineMap P π α
  have hinter := intertwine_eq hP hstat hα hπ hπ_pos (s := s) (fun _ ↦ rfl) u y
  dsimp only [dfBivarWeight]; split_ifs with hd
  · have hsum : ∑ x : S, Λ u x * (P x y * ((pureBirthKilledPMF s u v).toReal * Λ v y /
        (Λ u ᵥ* P) y)) = (Λ u ᵥ* P) y * ((pureBirthKilledPMF s u v).toReal * Λ v y /
        (Λ u ᵥ* P) y) := by simp_rw [← mul_assoc, ← Finset.sum_mul]; rfl
    rw [hsum, mul_div_cancel₀ _ hd.ne']
  · have hd0 : (Λ u ᵥ* P) y = 0 := le_antisymm (not_lt.mp hd) (Finset.sum_nonneg fun x _ ↦
      mul_nonneg ((intertwineMap_isProbDist hP hα hπ hπ_pos u).nonneg x) (hP.nonneg x y))
    have hLHS : ∑ x : S, Λ u x * (P x y * (pureBirthKilledPMF s u v).toReal) = 0 := by
      have h1 : ∑ x : S, Λ u x * (P x y * (pureBirthKilledPMF s u v).toReal) =
          (Λ u ᵥ* P) y * (pureBirthKilledPMF s u v).toReal := by
        simp_rw [← mul_assoc, ← Finset.sum_mul]; rfl
      rw [h1, hd0, zero_mul]
    have hRHS : (pureBirthKilledPMF s u v).toReal * Λ v y = 0 := by
      have hsumm : Summable fun w : Option ℕ ↦ (pureBirthKilledPMF s u w).toReal * Λ w y :=
        summable_of_ne_finset_zero (s := dualNextSupport u) fun w hw ↦ by
          rw [pureBirthKilledPMF_eq_zero_of_notMem s u w hw, ENNReal.toReal_zero, zero_mul]
      have hle : (pureBirthKilledPMF s u v).toReal * Λ v y ≤ (Λ u ᵥ* P) y := by
        rw [← hinter]
        exact hsumm.le_tsum v fun w _ ↦
          mul_nonneg ENNReal.toReal_nonneg ((intertwineMap_isProbDist hP hα hπ hπ_pos w).nonneg y)
      have hnn : 0 ≤ (pureBirthKilledPMF s u v).toReal * Λ v y :=
        mul_nonneg ENNReal.toReal_nonneg ((intertwineMap_isProbDist hP hα hπ hπ_pos v).nonneg y)
      linarith
    rw [hLHS, hRHS]

private lemma dfBivar_marginal {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (t : ℕ) :
    let K := Kernel.ofPMF (dfBivarPMF hP hstat hα hπ hπ_pos)
    let Q := TauCeti.Probability.markovChainLaw (dfBivarInitPMF hP hα hπ hπ_pos).toMeasure K
    let s := fun n ↦ discreteSepDist (α ᵥ* P ^ n) π
    (∀ y, Q {ω | ω t = (some t, y)} = ENNReal.ofReal (s t * intertwineMap P π α (some t) y)) ∧
      (∀ k, k ≠ t → ∀ y, Q {ω | ω t = (some k, y)} = 0) ∧
      (∀ y, Q {ω | ω t = (none, y)} = ENNReal.ofReal ((1 - s t) * π y)) := by
  intro K Q s
  have hmap_sing (n : ℕ) (vx : Option ℕ × S) :
      Q {ω | ω n = vx} = (Q.map (fun ω ↦ ω n)) {vx} := by
    rw [Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton vx)]; rfl
  induction t with
  | zero =>
    have h0 (vx : Option ℕ × S) : Q {ω | ω 0 = vx} = dfBivarInitPMF hP hα hπ hπ_pos vx := by
      rw [hmap_sing 0 vx, TauCeti.Probability.markovChainLaw_map_eval_zero,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton vx)]
    have hs0 := discreteSepDist_nonneg hα hπ hπ_pos
    have hs0_le := discreteSepDist_le_one hα.nonneg hπ_pos
    have hmin : min 1 (max 0 (discreteSepDist α π)) = discreteSepDist α π := by
      rw [max_eq_right hs0, min_eq_right hs0_le]
    have hd0 : (dualInitPMF (discreteSepDist α π) (some 0)).toReal = discreteSepDist α π := by
      rw [dualInitPMF_apply, ite_eq_left rfl, hmin, ENNReal.toReal_ofReal hs0]
    have hd_none : (dualInitPMF (discreteSepDist α π) none).toReal = 1 - discreteSepDist α π := by
      rw [dualInitPMF_apply, ite_eq_right (by simp), ite_eq_left rfl, hmin,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hs0_le)]
    refine ⟨fun y ↦ ?_, fun k hk y ↦ ?_, fun y ↦ ?_⟩
    · rw [h0 (some 0, y)]
      simp only [dfBivarInitPMF, PMF.ofFinset_apply, hd0, s, pow_zero, Matrix.vecMul_one]
    · rw [h0 (some k, y)]; dsimp only [dfBivarInitPMF]
      rw [PMF.ofFinset_apply, dualInitPMF_apply, ite_eq_right (by simp [hk]),
        ite_eq_right (by simp), ENNReal.toReal_zero, zero_mul, ENNReal.ofReal_zero]
    · rw [h0 (none, y)]
      simp only [dfBivarInitPMF, PMF.ofFinset_apply, hd_none, intertwineMap_none, s, pow_zero,
        Matrix.vecMul_one]
  | succ n ih =>
    obtain ⟨ih_some, ih_ne, ih_none⟩ := ih
    have hs_anti : Antitone s := discreteSepDist_vecMul_pow_antitone hP hstat hα hπ hπ_pos
    have hs_nn (k : ℕ) : 0 ≤ s k :=
      discreteSepDist_nonneg ((hP.pow k).vecMul_isProbDist hα) hπ hπ_pos
    have hs_le (k : ℕ) : s k ≤ 1 :=
      discreteSepDist_le_one ((hP.pow k).vecMul_isProbDist hα).nonneg hπ_pos
    have hstep (v : Option ℕ) (y : S) :
        Q {ω | ω (n + 1) = (v, y)} =
          ENNReal.ofReal (s n * (pureBirthKilledPMF s (some n) v).toReal *
            intertwineMap P π α v y) +
            ENNReal.ofReal ((1 - s n) * (pureBirthKilledPMF s none v).toReal *
            intertwineMap P π α v y) := by
      rw [hmap_sing (n + 1) (v, y), TauCeti.Probability.markovChainLaw_map_eval_succ,
        Measure.bind_apply (measurableSet_singleton (v, y)) K.aemeasurable, lintegral_countable']
      have hsupp : ∀ ux ∉ (({some n, none} : Finset (Option ℕ)) ×ˢ (Finset.univ : Finset S)),
          K ux {(v, y)} * (Q.map (fun ω ↦ ω n)) {ux} = 0 := by
        intro ux hux
        have hu : ux.1 ∉ ({some n, none} : Finset (Option ℕ)) := fun hu1 ↦
          hux (Finset.mem_product.mpr ⟨hu1, Finset.mem_univ ux.2⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        cases hu1 : ux.1 with
        | none => exact absurd hu1 hu.2
        | some k =>
          rw [← hmap_sing n ux, show ux = (some k, ux.2) from Prod.ext hu1 rfl,
            ih_ne k (fun h ↦ hu.1 (by simp [hu1, h])) ux.2, mul_zero]
      rw [tsum_eq_sum hsupp, Finset.sum_product,
        Finset.sum_pair (by simp : (some n : Option ℕ) ≠ none)]
      have hterm (u : Option ℕ) (c : ℝ) (hc : 0 ≤ c)
          (hQ_u : ∀ x : S, Q {ω | ω n = (u, x)} = ENNReal.ofReal (c * intertwineMap P π α u x)) :
          ∑ x : S, K (u, x) {(v, y)} * (Q.map (fun ω ↦ ω n)) {(u, x)} =
            ENNReal.ofReal (c * (pureBirthKilledPMF s u v).toReal * intertwineMap P π α v y) := by
        have ht (x : S) : K (u, x) {(v, y)} * (Q.map (fun ω ↦ ω n)) {(u, x)} =
            ENNReal.ofReal (c * (intertwineMap P π α u x * dfBivarWeight P π α u x v y)) := by
          rw [← hmap_sing n (u, x), hQ_u x, Kernel.ofPMF_apply_singleton]
          dsimp only [dfBivarPMF]
          rw [PMF.ofFinset_apply,
            ← ENNReal.ofReal_mul (dfBivarWeight_nonneg hP hα hπ hπ_pos u x v y)]
          congr 1; ring
        simp_rw [ht]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦
          mul_nonneg hc (mul_nonneg ((intertwineMap_isProbDist hP hα hπ hπ_pos u).nonneg x)
            (dfBivarWeight_nonneg hP hα hπ hπ_pos u x v y))),
          ← Finset.mul_sum, sum_intertwine_mul_dfBivarWeight hP hstat hα hπ hπ_pos u v y,
          mul_assoc]
      rw [hterm (some n) (s n) (hs_nn n) ih_some, hterm none (1 - s n) (sub_nonneg.mpr (hs_le n))
        (fun x ↦ by simpa [intertwineMap_none] using ih_none x)]
    refine ⟨fun y ↦ ?_, fun k hk y ↦ ?_, fun y ↦ ?_⟩
    · rw [hstep (some (n + 1)) y]
      have hp_none : (pureBirthKilledPMF s none (some (n + 1))).toReal = 0 := by
        rw [pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_right (by simp), ENNReal.toReal_zero]
      rw [hp_none, mul_zero, zero_mul, ENNReal.ofReal_zero, add_zero]
      by_cases hpos : 0 < s n
      · have hdiv_le : s (n + 1) / s n ≤ 1 := (div_le_one hpos).mpr (hs_anti (Nat.le_succ n))
        have hdiv_nn : 0 ≤ s (n + 1) / s n := div_nonneg (hs_nn (n + 1)) hpos.le
        have hp_some : (pureBirthKilledPMF s (some n) (some (n + 1))).toReal = s (n + 1) / s n := by
          rw [pureBirthKilledPMF_some_apply, ite_eq_left rfl, ite_eq_left hpos,
            max_eq_right hdiv_nn, min_eq_right hdiv_le, ENNReal.toReal_ofReal hdiv_nn]
        rw [hp_some, mul_div_cancel₀ _ hpos.ne']
      · have hsn0 : s n = 0 := le_antisymm (not_lt.mp hpos) (hs_nn n)
        have hsucc0 : s (n + 1) = 0 :=
          le_antisymm ((hs_anti (Nat.le_succ n)).trans_eq hsn0) (hs_nn (n + 1))
        rw [hsn0, hsucc0, zero_mul, zero_mul]
    · rw [hstep (some k) y]
      have hp1 : (pureBirthKilledPMF s (some n) (some k)).toReal = 0 := by
        rw [pureBirthKilledPMF_some_apply, ite_eq_right (by simp [hk]), ite_eq_right (by simp),
          ENNReal.toReal_zero]
      have hp2 : (pureBirthKilledPMF s none (some k)).toReal = 0 := by
        rw [pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_right (by simp), ENNReal.toReal_zero]
      rw [hp1, hp2]; simp
    · rw [hstep none y]
      have hp_none : (pureBirthKilledPMF s none none).toReal = 1 := by
        rw [pureBirthKilledPMF_none, PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one]
      rw [hp_none, mul_one, intertwineMap_none]
      by_cases hpos : 0 < s n
      · have hdiv_le : s (n + 1) / s n ≤ 1 := (div_le_one hpos).mpr (hs_anti (Nat.le_succ n))
        have hdiv_nn : 0 ≤ s (n + 1) / s n := div_nonneg (hs_nn (n + 1)) hpos.le
        have hp_some : (pureBirthKilledPMF s (some n) none).toReal = 1 - s (n + 1) / s n := by
          rw [pureBirthKilledPMF_some_apply, ite_eq_right (Option.some_ne_none (n + 1)).symm,
            ite_eq_left rfl, ite_eq_left hpos, max_eq_right hdiv_nn, min_eq_right hdiv_le,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hdiv_le)]
        rw [hp_some, ← ENNReal.ofReal_add
          (mul_nonneg (mul_nonneg (hs_nn n) (sub_nonneg.mpr hdiv_le)) (hπ_pos y).le)
          (mul_nonneg (sub_nonneg.mpr (hs_le n)) (hπ_pos y).le)]
        congr 1; field_simp [hpos.ne']; ring
      · have hsn0 : s n = 0 := le_antisymm (not_lt.mp hpos) (hs_nn n)
        have hsucc0 : s (n + 1) = 0 :=
          le_antisymm ((hs_anti (Nat.le_succ n)).trans_eq hsn0) (hs_nn (n + 1))
        rw [hsn0, hsucc0, zero_mul, zero_mul, ENNReal.ofReal_zero, zero_add, sub_zero]

/-- **Existence of an inclusive sharp strong stationary time** via the Diaconis–Fill bivariate
chain on $\mathrm{Option}\,\mathbb{N} \times S$: for any finite-state stochastic matrix $P$,
strictly positive stationary distribution $\pi$, and initial distribution $\alpha$, there exist a
probability space $(\Omega, Q)$, a process $X : \mathbb{N} \to \Omega \to S$ with one-dimensional
marginals $\alpha P^t$, and an inclusive sharp strong stationary time $\tau : \Omega \to
\mathrm{WithTop}\,\mathbb{N}$ for $X$ with target law $\pi$. -/
theorem exists_sharpStrongStationaryTime.{u} {S : Type u} [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ),
      IsProbabilityMeasure Q ∧
      IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ ∧
      ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure := by
  classical
  let K := Kernel.ofPMF (dfBivarPMF hP hstat hα hπ hπ_pos)
  let Q := TauCeti.Probability.markovChainLaw (dfBivarInitPMF hP hα hπ hπ_pos).toMeasure K
  let X : ℕ → (ℕ → Option ℕ × S) → S := fun t ω ↦ (ω t).2
  let τ : (ℕ → Option ℕ × S) → WithTop ℕ := fun ω ↦ hittingNone (fun n ↦ (ω n).1)
  let s : ℕ → ℝ := fun t ↦ discreteSepDist (α ᵥ* P ^ t) π
  have hs_le_s (t : ℕ) : s t ≤ 1 :=
    discreteSepDist_le_one ((hP.pow t).vecMul_isProbDist hα).nonneg hπ_pos
  have hm_none (t : ℕ) (y : S) : Q {ω | ω t = (none, y)} = ENNReal.ofReal ((1 - s t) * π y) :=
    (dfBivar_marginal hP hstat hα hπ hπ_pos t).2.2 y
  have hX_meas : ∀ t : ℕ, Measurable (X t) := fun t ↦ measurable_snd.comp (measurable_pi_apply t)
  have hτ_meas : ∀ t : ℕ, MeasurableSet {ω | τ ω ≤ (t : WithTop ℕ)} := fun t ↦
    (measurableSet_hittingNone_le t).preimage
      (measurable_pi_iff.mpr fun n ↦ measurable_fst.comp (measurable_pi_apply n))
  have habs : ∀ ux : Option ℕ × S, ux.1 = none → K ux {vy | vy.1 ≠ none} = 0 := by
    rintro ⟨u, x⟩ hux; dsimp only at hux; subst hux
    rw [Kernel.ofPMF_apply,
      show {vy : Option ℕ × S | vy.1 ≠ none} = (Prod.fst ⁻¹' {none})ᶜ from rfl,
      PMF.toMeasure_apply_eq_zero_iff _ (Option.measurableSet_none.preimage measurable_fst).compl,
      Set.disjoint_left]
    intro vy hmem hne; rw [PMF.mem_support_iff] at hmem; apply hmem
    have hvy : vy.1 ≠ none := hne
    dsimp only [dfBivarPMF]; rw [PMF.ofFinset_apply]; simp [dfBivarWeight, hvy]
  have hsdiff_null (t : ℕ) : Q ({ω | τ ω ≤ (t : WithTop ℕ)} \ {ω | (ω t).1 = none}) = 0 :=
    markovChainLaw_hittingNone_sdiff_eq_zero Prod.fst measurable_fst habs t
  have hsub (t : ℕ) : {ω : ℕ → Option ℕ × S | (ω t).1 = none} ⊆ {ω | τ ω ≤ (t : WithTop ℕ)} :=
    fun _ hω ↦ (hittingNone_le_iff _ t).mpr ⟨t, le_rfl, hω⟩
  have hnone_meas (t : ℕ) : MeasurableSet {ω : ℕ → Option ℕ × S | (ω t).1 = none} :=
    (measurable_fst.comp (measurable_pi_apply t)) Option.measurableSet_none
  have hQ_τ_eq (t : ℕ) : Q {ω | τ ω ≤ (t : WithTop ℕ)} = Q {ω | (ω t).1 = none} := by
    have h1 := measure_inter_add_sdiff {ω : ℕ → Option ℕ × S | τ ω ≤ (t : WithTop ℕ)}
      (hnone_meas t) (μ := Q)
    rw [Set.inter_eq_self_of_subset_right (hsub t), hsdiff_null t, add_zero] at h1; exact h1.symm
  have hQ_τ_inter (t : ℕ) (y : S) :
      Q ({ω | τ ω ≤ (t : WithTop ℕ)} ∩ X t ⁻¹' {y}) = Q {ω | ω t = (none, y)} := by
    have hsub_diff : ({ω | τ ω ≤ (t : WithTop ℕ)} ∩ X t ⁻¹' {y}) \
        ({ω | (ω t).1 = none} ∩ X t ⁻¹' {y}) ⊆
        {ω | τ ω ≤ (t : WithTop ℕ)} \ {ω | (ω t).1 = none} :=
      fun _ hω ↦ ⟨hω.1.1, fun hn ↦ hω.2 ⟨hn, hω.1.2⟩⟩
    have hm2 : MeasurableSet ({ω : ℕ → Option ℕ × S | (ω t).1 = none} ∩ X t ⁻¹' {y}) :=
      (hnone_meas t).inter ((hX_meas t) (measurableSet_singleton y))
    have h1 := measure_inter_add_sdiff ({ω : ℕ → Option ℕ × S | τ ω ≤ (t : WithTop ℕ)} ∩
      X t ⁻¹' {y}) hm2 (μ := Q)
    rw [Set.inter_eq_self_of_subset_right (Set.inter_subset_inter_left _ (hsub t)),
      measure_mono_null hsub_diff (hsdiff_null t), add_zero] at h1
    have hset : {ω : ℕ → Option ℕ × S | (ω t).1 = none} ∩ X t ⁻¹' {y} =
        {ω | ω t = (none, y)} := by ext ω; simp [X, Prod.ext_iff]
    rw [← h1, hset]
  have hQ_none_val (t : ℕ) : Q {ω | (ω t).1 = none} = ENNReal.ofReal (1 - s t) := by
    have hpart : {ω : ℕ → Option ℕ × S | (ω t).1 = none} = ⋃ y : S, {ω | ω t = (none, y)} := by
      ext ω; simp [Prod.ext_iff]
    have hdisj : Pairwise fun y₁ y₂ : S ↦
        Disjoint {ω : ℕ → Option ℕ × S | ω t = (none, y₁)} {ω | ω t = (none, y₂)} :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; exact hne (congrArg Prod.snd h2)
    rw [hpart, measure_iUnion hdisj (fun y ↦ (measurable_pi_apply t) (measurableSet_singleton _)),
      tsum_fintype]
    simp_rw [hm_none t]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (sub_nonneg.mpr (hs_le_s t))
      (hπ_pos y).le), ← Finset.mul_sum, hπ.sum_eq_one, mul_one]
  have hX_law (t : ℕ) : Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure := by
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    rw [Measure.map_apply (hX_meas t) (measurableSet_singleton y),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply]
    have hpart : X t ⁻¹' {y} = ⋃ u : Option ℕ, {ω : ℕ → Option ℕ × S | ω t = (u, y)} := by
      ext ω; simp [X, Prod.ext_iff]
    have hdisj : Pairwise fun u₁ u₂ : Option ℕ ↦
        Disjoint {ω : ℕ → Option ℕ × S | ω t = (u₁, y)} {ω | ω t = (u₂, y)} :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; exact hne (congrArg Prod.fst h2)
    rw [hpart, measure_iUnion hdisj (fun u ↦ (measurable_pi_apply t) (measurableSet_singleton _))]
    have hm := dfBivar_marginal hP hstat hα hπ hπ_pos t
    have hsupp : ∀ u ∉ ({some t, none} : Finset (Option ℕ)), Q {ω | ω t = (u, y)} = 0 := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      cases u with
      | none => exact absurd rfl hu.2
      | some k => exact hm.2.1 k (fun h ↦ hu.1 (congrArg some h)) y
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by simp : (some t : Option ℕ) ≠ none), hm.1 y, hm.2.2 y]
    have hnn_s : 0 ≤ s t := discreteSepDist_nonneg ((hP.pow t).vecMul_isProbDist hα) hπ hπ_pos
    rw [← ENNReal.ofReal_add
      (mul_nonneg hnn_s ((intertwineMap_isProbDist hP hα hπ hπ_pos (some t)).nonneg y))
      (mul_nonneg (sub_nonneg.mpr (hs_le_s t)) (hπ_pos y).le)]
    congr 1; rw [intertwineMap_some]
    by_cases hpos : 0 < s t
    · rw [ite_eq_left hpos]; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      change s t * (1 / s t * ((α ᵥ* P ^ t) y - π y) + π y) + (1 - s t) * π y = (α ᵥ* P ^ t) y
      field_simp [hpos.ne']; ring
    · have hs0 : s t = 0 := le_antisymm (not_lt.mp hpos) hnn_s
      have hμ_eq : α ᵥ* P ^ t = π :=
        (discreteSepDist_eq_zero_iff ((hP.pow t).vecMul_isProbDist hα) hπ hπ_pos).mp hs0
      rw [ite_eq_right hpos, hs0, zero_mul, sub_zero, one_mul, zero_add, hμ_eq]
  have hcoe_eq (t : ℕ) : {ω | τ ω ≤ WithTop.some t} = {ω | τ ω ≤ (t : WithTop ℕ)} := by
    ext ω; rw [← withTop_natCast_eq_coe]
  have hstrong : IsStrongStationaryTime Q X hπ.toPMF.toMeasure τ := by
    rw [isStrongStationaryTime_iff]
    refine ⟨fun t ↦ ?_, hX_meas, fun t A _ ↦ ?_⟩
    · convert hτ_meas t using 2
    · rw [hcoe_eq t]
      have hsplit_L : {ω | τ ω ≤ (t : WithTop ℕ)} ∩ X t ⁻¹' A =
          ⋃ y ∈ A.toFinset, {ω | τ ω ≤ (t : WithTop ℕ)} ∩ X t ⁻¹' {y} := by ext ω; simp
      have hdisj_L : (A.toFinset : Set S).PairwiseDisjoint
          (fun y ↦ {ω | τ ω ≤ (t : WithTop ℕ)} ∩ X t ⁻¹' {y}) := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (h1.symm.trans h2)
      rw [hsplit_L, measure_biUnion_finset hdisj_L
        (fun y _ ↦ (hτ_meas t).inter ((hX_meas t) (measurableSet_singleton y)))]
      simp_rw [hQ_τ_inter, hm_none t, hQ_τ_eq, hQ_none_val]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (sub_nonneg.mpr (hs_le_s t))
        (hπ_pos y).le), ← Finset.mul_sum, ENNReal.ofReal_mul (sub_nonneg.mpr (hs_le_s t))]
      congr 1; rw [PMF.toMeasure_apply_fintype]
      have hsum_A : ∑ y : S, A.indicator (hπ.toPMF : S → ℝ≥0∞) y =
          ∑ y ∈ A.toFinset, ENNReal.ofReal (π y) := by
        simp_rw [Set.indicator_apply, IsProbDist.toPMF_apply]
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
      rw [hsum_A, ← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (hπ_pos y).le)]
  refine ⟨ℕ → Option ℕ × S, inferInstance, Q, X, τ, inferInstance, ?_, hX_law⟩
  rw [isSharpStrongStationaryTime_iff]; refine ⟨hstrong, fun t ↦ ?_⟩
  rw [hX_law t,
    ← discreteSepDist_eq_separationDiscrepancy ((hP.pow t).vecMul_isProbDist hα) hπ hπ_pos]
  have hQ_le_real : Q.real {ω | τ ω ≤ (t : WithTop ℕ)} = 1 - s t := by
    rw [Measure.real, hQ_τ_eq t, hQ_none_val t,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hs_le_s t))]
  change discreteSepDist (α ᵥ* P ^ t) π = Q.real {ω | τ ω ≤ WithTop.some t}ᶜ
  rw [hcoe_eq t, probReal_compl_eq_one_sub (hτ_meas t), hQ_le_real]; ring

end DualChainAndIntertwining

/-! ### 4. Nontrivial positive and negative witnesses on `Bool` and `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2`: for the lazy flip chain `Matrix.flipChainFinTwo` with uniform
stationary distribution $\pi = (1/2, 1/2)$ and Dirac start $\alpha = \delta_0$, the step-$1$
discrete separation discrepancy equals $1 / 2 > 0$. -/
theorem discreteSepDist_flipChainFinTwo_witness :
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let α : Fin 2 → ℝ := Pi.single 0 1
    IsStochasticMatrix Matrix.flipChainFinTwo ∧
      IsStationaryMeasure Matrix.flipChainFinTwo π ∧
      IsProbDist α ∧ IsProbDist π ∧ (∀ y, 0 < π y) ∧
      discreteSepDist (α ᵥ* Matrix.flipChainFinTwo ^ 1) π = 1 / 2 ∧
      0 < discreteSepDist (α ᵥ* Matrix.flipChainFinTwo ^ 1) π := by
  intro π α
  have hP : IsStochasticMatrix Matrix.flipChainFinTwo := Matrix.isStochasticMatrix_flipChainFinTwo
  have hstat : IsStationaryMeasure Matrix.flipChainFinTwo π :=
    Matrix.isReversibleMeasure_flipChainFinTwo.isStationaryMeasure hP
  have hα : IsProbDist α := isProbDist_pi_single 0
  have hπ : IsProbDist π :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩
  have hπ_pos : ∀ y, 0 < π y := fun _ ↦ by norm_num [π]
  have hμ1_0 : (α ᵥ* Matrix.flipChainFinTwo) 0 = 3 / 4 := by
    norm_num [α, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]
  have hμ1_1 : (α ᵥ* Matrix.flipChainFinTwo) 1 = 1 / 4 := by
    norm_num [α, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.flipChainFinTwo_apply]
  have hsep : discreteSepDist (α ᵥ* Matrix.flipChainFinTwo ^ 1) π = 1 / 2 := by
    rw [pow_one]
    refine le_antisymm ?_
      ((show (1 / 2 : ℝ) = 1 - (α ᵥ* Matrix.flipChainFinTwo) 1 / π 1 by
        norm_num [π, hμ1_1]).trans_le (one_sub_div_le_discreteSepDist _ π 1))
    rw [discreteSepDist_apply]
    exact Finset.sup'_le _ _ fun y _ ↦ by fin_cases y <;> norm_num [π, hμ1_0, hμ1_1]
  exact ⟨hP, hstat, hα, hπ, hπ_pos, hsep, by linarith⟩

/-- Positive witness on `Fin 2`: existence of a concrete inclusive sharp strong stationary time for
`Matrix.flipChainFinTwo` started at $\delta_0$ with $Q_{\mathbb{R}}(\tau > 1) = 1 / 2$ and a
halting state $y \in \mathrm{Fin}\,2$ where the step-$1$ conditional survival distribution vanishes.
-/
theorem exists_sharpSST_flipChainFinTwo :
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let hπ : IsProbDist π := isProbDist_iff.mpr
      ⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (X : ℕ → Ω → Fin 2) (τ : Ω → WithTop ℕ),
      IsProbabilityMeasure Q ∧
      IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ ∧
      Q.real {ω | ((1 : ℕ) : WithTop ℕ) < τ ω} = 1 / 2 ∧
      ∃ y : Fin 2, condGivenSurv Q X τ 1 y = 0 := by
  intro π hπ
  obtain ⟨hP, hstat, hα, -, hπ_pos, hsep, hpos⟩ := discreteSepDist_flipChainFinTwo_witness
  obtain ⟨Ω, instM, Q, X, τ, hQ, hτ, hlaw⟩ :=
    exists_sharpStrongStationaryTime.{0} hP hstat hα hπ hπ_pos
  exact ⟨Ω, instM, Q, X, τ, hQ, hτ,
    by rw [probReal_gt_eq_discreteSepDist Q hP hα hπ hπ_pos hτ hlaw 1, hsep],
    exists_condGivenSurv_eq_zero Q hP hα hπ hπ_pos hτ hlaw hpos⟩

/-- Negative witness on `Bool`: discrete separation discrepancy is not symmetric ($s(p, q) \ne
s(q, p)$). -/
theorem exists_discreteSepDist_ne_symm_bool :
    ∃ p q : Bool → ℝ, IsProbDist p ∧ IsProbDist q ∧
      (∀ y, 0 < p y) ∧ (∀ y, 0 < q y) ∧ discreteSepDist p q ≠ discreteSepDist q p := by
  let p : Bool → ℝ := fun b ↦ if b then 1 / 4 else 3 / 4
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [p], by norm_num [p, Fintype.sum_bool]⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [q], by norm_num [q, Fintype.sum_bool]⟩
  have hspq : discreteSepDist p q = 1 / 2 := by
    refine le_antisymm ?_
      ((show (1 / 2 : ℝ) = 1 - p true / q true by norm_num [p, q]).trans_le
        (one_sub_div_le_discreteSepDist p q true))
    rw [discreteSepDist_apply]; exact Finset.sup'_le _ _ fun b _ ↦ by cases b <;> norm_num [p, q]
  have hsqp : discreteSepDist q p = 1 / 3 := by
    refine le_antisymm ?_
      ((show (1 / 3 : ℝ) = 1 - q false / p false by norm_num [p, q]).trans_le
        (one_sub_div_le_discreteSepDist q p false))
    rw [discreteSepDist_apply]; exact Finset.sup'_le _ _ fun b _ ↦ by cases b <;> norm_num [p, q]
  exact ⟨p, q, hp, hq, fun b ↦ by cases b <;> norm_num [p], fun _ ↦ by norm_num [q],
    by rw [hspq, hsqp]; norm_num⟩

/-- Negative witness on `Fin 2`: without stationarity ($\pi P = \pi$), one-step separation
contraction fails. -/
theorem not_discreteSepDist_vecMul_le_of_not_stationary_fin_two :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (μ π : Fin 2 → ℝ),
      IsStochasticMatrix P ∧ IsProbDist μ ∧ IsProbDist π ∧ (∀ y, 0 < π y) ∧
      ¬ IsStationaryMeasure P π ∧ discreteSepDist μ π < discreteSepDist (μ ᵥ* P) π := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j : Fin 2 ↦ if j = 0 then 1 else 0
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hπ : IsProbDist π :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [π], by norm_num [π, Fin.sum_univ_two]⟩
  have hπ_pos : ∀ y, 0 < π y := fun _ ↦ by norm_num [π]
  have hμP_1 : (π ᵥ* P) 1 = 0 := by norm_num [P, π, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hstep : 1 ≤ discreteSepDist (π ᵥ* P) π := by
    have h1 := one_sub_div_le_discreteSepDist (π ᵥ* P) π 1; rwa [hμP_1, zero_div, sub_zero] at h1
  exact ⟨P, π, π, ⟨fun i j ↦ by simp only [P, Matrix.of_apply]; split_ifs <;> norm_num,
    fun i ↦ by norm_num [P, Fin.sum_univ_two]⟩, hπ, hπ, hπ_pos,
    fun hstat ↦ by have h1 := congrFun ((isStationaryMeasure_iff P π).mp hstat) 1
                   rw [hμP_1] at h1; norm_num [π] at h1,
    by rw [discreteSepDist_self hπ_pos]; linarith⟩

/-- Negative witness on `Bool`: without probability-distribution normalization on $p$,
`ProbabilityTheory.discreteSepDist_nonneg` fails even when $p \ge 0$ and $q$ is a strictly positive
probability distribution ($s(\mathbf{1}, \mathrm{unif}) = -1 < 0$). -/
theorem exists_discreteSepDist_neg_of_not_isProbDist_bool :
    ∃ p q : Bool → ℝ, (∀ y, 0 ≤ p y) ∧ ¬ IsProbDist p ∧ IsProbDist q ∧ (∀ y, 0 < q y) ∧
      discreteSepDist p q < 0 := by
  let p : Bool → ℝ := fun _ ↦ 1
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [q], by norm_num [q, Fintype.sum_bool]⟩
  have hp_not : ¬ IsProbDist p := fun hp ↦ by
    have hsum := hp.sum_eq_one
    norm_num [p, Fintype.sum_bool] at hsum
  have hsep : discreteSepDist p q = -1 := by
    refine le_antisymm ?_
      ((show (-1 : ℝ) = 1 - p true / q true by norm_num [p, q]).trans_le
        (one_sub_div_le_discreteSepDist p q true))
    rw [discreteSepDist_apply]
    exact Finset.sup'_le _ _ fun b _ ↦ by cases b <;> norm_num [p, q]
  exact ⟨p, q, fun _ ↦ by norm_num [p], hp_not, hq, fun _ ↦ by norm_num [q],
    by rw [hsep]; norm_num⟩

/-- Witness on `Bool`: for a strictly positive target $q$, discrete separation discrepancy can
attain $1$ and strictly exceed total variation distance even when $p$ and $q$ share support
($p = \delta_{\mathrm{true}}$, $q = \mathrm{unif}$, where
$\frac{1}{2}\sum_{b} |p(b) - q(b)| = 1/2 < 1 = s(p, q)$). -/
theorem exists_discreteSepDist_eq_one_gt_half_l1_bool :
    ∃ p q : Bool → ℝ, IsProbDist p ∧ IsProbDist q ∧ (∀ y, 0 < q y) ∧
      (∃ y, 0 < p y ∧ 0 < q y) ∧
      (1 / 2 : ℝ) * ∑ b : Bool, |p b - q b| < discreteSepDist p q ∧
      discreteSepDist p q = 1 := by
  let p : Bool → ℝ := fun b ↦ if b then 1 else 0
  let q : Bool → ℝ := fun _ ↦ 1 / 2
  have hp : IsProbDist p :=
    isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [p], by norm_num [p, Fintype.sum_bool]⟩
  have hq : IsProbDist q :=
    isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [q], by norm_num [q, Fintype.sum_bool]⟩
  have hsep : discreteSepDist p q = 1 := by
    refine le_antisymm (discreteSepDist_le_one hp.nonneg fun _ ↦ by norm_num [q])
      ((show (1 : ℝ) = 1 - p false / q false by norm_num [p, q]).trans_le
        (one_sub_div_le_discreteSepDist p q false))
  have htv : (1 / 2 : ℝ) * ∑ b : Bool, |p b - q b| = 1 / 2 := by
    norm_num [p, q, Fintype.sum_bool]
  exact ⟨p, q, hp, hq, fun _ ↦ by norm_num [q], ⟨true, by norm_num [p, q]⟩,
    by rw [htv, hsep]; norm_num, hsep⟩

end Witnesses

end ProbabilityTheory
