module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.Decision.MarkovDecisionProcess.PolicyGradientExt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Tabular Softmax Policies, Row-Centering Projection, and Boltzmann–Gibbs Optimality

Algebraic and geometric foundations for tabular softmax and escort policies in finite-state,
finite-action entropy-regularized discounted MDPs: Shannon entropy and payoff linearity
(`mdpStateEntropy`, `mdpRegCostValue`, `mdpRegCostVec`), tabular softmax and power-$p$ escort
parametrizations (`softmaxPolicy`, `escortLogits`, `escortFromLogits`), the orthogonal
row-centering projection (`rowMeanLogits`, `rowCenterLogits`), global Boltzmann–Gibbs optimality
(`softmaxOptLogits`, Nachum et al., 2017), algebraic policy gradient (`mdpRegActionCost`,
`mdpRegAdvantage`, `mdpStateVisitation`, `softmaxRegGrad`), and a `Fin 2` witness.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Single-Stage Action Entropy and Reward Linearity -/

section StateEntropy
variable {S A : Type*} [Fintype A]

/-- Single-stage Shannon action entropy $H(\pi(\cdot \mid s))$ of policy $\pi$ at state $s$. -/
def mdpStateEntropy (π : S → PMF A) (s : S) : ℝ := ∑ a : A, Real.negMulLog (π s a).toReal

lemma mdpStateEntropy_def (π : S → PMF A) (s : S) :
    mdpStateEntropy π s = ∑ a : A, Real.negMulLog (π s a).toReal := (rfl)

/-- Single-stage Shannon action entropy is nonnegative at every state. -/
theorem mdpStateEntropy_nonneg (π : S → PMF A) (s : S) : 0 ≤ mdpStateEntropy π s := by
  refine Finset.sum_nonneg fun a _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  calc (π s a).toReal ≤ ∑ b : A, (π s b).toReal :=
        Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)
    _ = 1 := PMF.sum_toReal_eq_one (π s)

/-- On a nonempty finite action space, `mdpStateEntropy π s` is at most $\log |A|$. -/
theorem mdpStateEntropy_le_log_card [Nonempty A] (π : S → PMF A) (s : S) :
    mdpStateEntropy π s ≤ Real.log (Fintype.card A) := sum_negMulLog_toReal_le_log_card (π s)

end StateEntropy

section RegCostObjective
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S) {γ : ℝ}

/-- Expected discounted infinite-horizon cost $V^\pi(\rho) = \sum_s \rho(s) V^\pi_c(s)$. -/
def mdpCostValue (c : S → A → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * randPolicyValue P c hγ₀ hγ₁ π s

lemma mdpCostValue_def (c : S → A → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) :
    mdpCostValue P c hγ₀ hγ₁ π ρ =
      ∑ s : S, (ρ s).toReal * randPolicyValue P c hγ₀ hγ₁ π s := (rfl)

/-- Discounted cumulative policy entropy $\mathbb{H}(\rho, \pi)$ starting from $\rho$. -/
def mdpDiscountedEntropy (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) : ℝ :=
  ∑ s : S, (ρ s).toReal * randPolicyValue P (fun s' _ ↦ mdpStateEntropy π s') hγ₀ hγ₁ π s

lemma mdpDiscountedEntropy_def (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) :
    mdpDiscountedEntropy P hγ₀ hγ₁ π ρ = ∑ s : S,
      (ρ s).toReal * randPolicyValue P (fun s' _ ↦ mdpStateEntropy π s') hγ₀ hγ₁ π s := (rfl)

/-- Discounted cumulative policy entropy is nonnegative. -/
theorem mdpDiscountedEntropy_nonneg (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A) (ρ : PMF S) :
    0 ≤ mdpDiscountedEntropy P hγ₀ hγ₁ π ρ := by
  rw [mdpDiscountedEntropy_def, ← sum_policyOccupancyFlow_mul_reward P
    (fun s' _ ↦ mdpStateEntropy π s') hγ₀ hγ₁ (fun s ↦ (ρ s).toReal) π]
  refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ ?_
  rw [policyOccupancyFlow_apply]
  exact mul_nonneg (mul_nonneg
    (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s) ENNReal.toReal_nonneg)
    (mdpStateEntropy_nonneg π s)

section RegCostTemp
variable (c : S → A → ℝ) (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- Entropy-regularized discounted cost $V^\pi_\tau(\rho) = V^\pi(\rho) -
\tau\,\mathbb{H}(\rho, \pi)$. -/
def mdpRegCostValue (π : S → PMF A) (ρ : PMF S) : ℝ :=
  mdpCostValue P c hγ₀ hγ₁ π ρ - τ * mdpDiscountedEntropy P hγ₀ hγ₁ π ρ

lemma mdpRegCostValue_def (π : S → PMF A) (ρ : PMF S) :
    mdpRegCostValue P c τ hγ₀ hγ₁ π ρ =
      mdpCostValue P c hγ₀ hγ₁ π ρ - τ * mdpDiscountedEntropy P hγ₀ hγ₁ π ρ := (rfl)

/-- Statewise entropy-regularized discounted cost vector $V^\pi_\tau(s)$. -/
def mdpRegCostVec (π : S → PMF A) : S → ℝ :=
  randPolicyValue P (fun s' a ↦ c s' a - τ * mdpStateEntropy π s') hγ₀ hγ₁ π

lemma mdpRegCostVec_def (π : S → PMF A) : mdpRegCostVec P c τ hγ₀ hγ₁ π =
    randPolicyValue P (fun s' a ↦ c s' a - τ * mdpStateEntropy π s') hγ₀ hγ₁ π := (rfl)

/-- Decomposition of `mdpRegCostVec` into expected cost minus $\tau$ times discounted entropy. -/
theorem mdpRegCostVec_eq_sub (π : S → PMF A) (s : S) :
    mdpRegCostVec P c τ hγ₀ hγ₁ π s = randPolicyValue P c hγ₀ hγ₁ π s -
      τ * randPolicyValue P (fun s' _ ↦ mdpStateEntropy π s') hγ₀ hγ₁ π s := by
  have hfun : (fun s' a ↦ c s' a - τ * mdpStateEntropy π s') =
      c - τ • (fun s' (_ : A) ↦ mdpStateEntropy π s') := by ext s' a; simp
  rw [mdpRegCostVec_def, hfun, randPolicyValue_sub, randPolicyValue_smul]; rfl

/-- Expressing `mdpRegCostValue` as the expectation of `mdpRegCostVec` under $\rho$. -/
theorem mdpRegCostValue_eq_sum_mdpRegCostVec (π : S → PMF A) (ρ : PMF S) :
    mdpRegCostValue P c τ hγ₀ hγ₁ π ρ =
      ∑ s : S, (ρ s).toReal * mdpRegCostVec P c τ hγ₀ hγ₁ π s := by
  simp_rw [mdpRegCostVec_eq_sub, mul_sub, Finset.sum_sub_distrib, mdpRegCostValue_def,
    mdpCostValue_def, mdpDiscountedEntropy_def, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negated-reward duality identity relating `mdpRegCostVec` to `randPolicyValue` for $-c$. -/
theorem mdpRegCostVec_eq_neg_randPolicyValue (π : S → PMF A) :
    mdpRegCostVec P c τ hγ₀ hγ₁ π =
      -randPolicyValue P (fun s' a ↦ -c s' a + τ * mdpStateEntropy π s') hγ₀ hγ₁ π := by
  have hneg : (fun s' a ↦ c s' a - τ * mdpStateEntropy π s') =
      -(fun s' a ↦ -c s' a + τ * mdpStateEntropy π s') := by
    ext s' a; simp only [Pi.neg_apply]; ring
  rw [mdpRegCostVec_def, hneg, randPolicyValue_neg]

/-- Negated-reward identity relating `mdpRegCostValue` to the regularized reward return. -/
theorem mdpRegCostValue_eq_neg_randPolicyValue (π : S → PMF A) (ρ : PMF S) :
    mdpRegCostValue P c τ hγ₀ hγ₁ π ρ = -∑ s : S, (ρ s).toReal *
      randPolicyValue P (fun s' a ↦ -c s' a + τ * mdpStateEntropy π s') hγ₀ hγ₁ π s := by
  rw [mdpRegCostValue_eq_sum_mdpRegCostVec, mdpRegCostVec_eq_neg_randPolicyValue]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

end RegCostTemp

@[simp, grind =]
lemma mdpRegCostValue_zero_temp (c : S → A → ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (π : S → PMF A)
    (ρ : PMF S) : mdpRegCostValue P c 0 hγ₀ hγ₁ π ρ = mdpCostValue P c hγ₀ hγ₁ π ρ := by
  simp [mdpRegCostValue]

end RegCostObjective

/-! ### Tabular Softmax Policy and Escort Parametrization Bridge -/

section SoftmaxAndEscort
variable {S A : Type*}

section SoftmaxOps
variable [Fintype A] [Nonempty A]

/-- Tabular softmax policy $\pi_\theta(a \mid s) = \exp(\theta(s, a)) / \sum_b \exp(\theta(s, b))$
parameterized by $\theta \in \mathbb{R}^{S \times A}$. -/
def softmaxPolicy (θ : EuclideanSpace ℝ (S × A)) (s : S) : PMF A := gibbsPMF 1 (fun a ↦ θ (s, a))

lemma softmaxPolicy_def (θ : EuclideanSpace ℝ (S × A)) (s : S) :
    softmaxPolicy θ s = gibbsPMF 1 (fun a ↦ θ (s, a)) := (rfl)

@[grind =]
lemma softmaxPolicy_apply (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    softmaxPolicy θ s a = ENNReal.ofReal (gibbsWeight 1 (fun b ↦ θ (s, b)) a) :=
  gibbsPMF_apply 1 (fun b ↦ θ (s, b)) a

/-- `(softmaxPolicy θ s a).toReal` equals `Finset.univ.softmax` of the row logits. -/
@[simp, grind =]
theorem toReal_softmaxPolicy_apply (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    (softmaxPolicy θ s a).toReal = (Finset.univ : Finset A).softmax (fun b ↦ θ (s, b)) a := by
  rw [softmaxPolicy_def, toReal_gibbsPMF_apply, gibbsWeight_def, Finset.softmax_apply]; simp

/-- Explicit exponential-ratio formula for `(softmaxPolicy θ s a).toReal`. -/
theorem toReal_softmaxPolicy_eq_exp_div_sum (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    (softmaxPolicy θ s a).toReal = Real.exp (θ (s, a)) / ∑ b : A, Real.exp (θ (s, b)) := by
  rw [toReal_softmaxPolicy_apply, Finset.softmax_apply]

/-- Every action receives strictly positive probability under `softmaxPolicy θ`. -/
theorem softmaxPolicy_pos (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    0 < (softmaxPolicy θ s a).toReal := by
  rw [toReal_softmaxPolicy_apply]; exact Finset.softmax_pos Finset.univ_nonempty _ a

/-- Every action probability under `softmaxPolicy θ` is at most $1$. -/
theorem softmaxPolicy_toReal_le_one (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    (softmaxPolicy θ s a).toReal ≤ 1 := by
  rw [toReal_softmaxPolicy_apply]; exact Finset.softmax_le_one _ (Finset.mem_univ a)

/-- Log-probability identity $\log \pi_\theta(a \mid s) = \theta(s, a) -
\mathrm{LSE}(\theta(s, \cdot))$. -/
theorem log_toReal_softmaxPolicy (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    Real.log (softmaxPolicy θ s a).toReal =
      θ (s, a) - (Finset.univ : Finset A).logSumExp (fun b ↦ θ (s, b)) := by
  rw [toReal_softmaxPolicy_apply, Finset.log_softmax Finset.univ_nonempty]

/-- Adding a state-only baseline $b(s)$ to $\theta(s, a)$ leaves `softmaxPolicy` invariant. -/
theorem softmaxPolicy_shift_invariant (θ : EuclideanSpace ℝ (S × A)) (b : S → ℝ) :
    softmaxPolicy (WithLp.toLp 2 fun sa : S × A ↦ θ sa + b sa.1) = softmaxPolicy θ := by
  ext s a; refine (ENNReal.toReal_eq_toReal_iff' ((softmaxPolicy _ s).apply_ne_top a)
    ((softmaxPolicy θ s).apply_ne_top a)).mp ?_
  rw [toReal_softmaxPolicy_apply, toReal_softmaxPolicy_apply]
  exact congr_fun (Finset.softmax_add_const Finset.univ (fun a' ↦ θ (s, a')) (b s)) a

end SoftmaxOps

/-- Logarithmic escort-to-softmax map $\theta_p(w)_{(s, a)} = p \log |w(s, a)|$. -/
def escortLogits (p : ℝ) (w : EuclideanSpace ℝ (S × A)) : EuclideanSpace ℝ (S × A) :=
  WithLp.toLp 2 fun sa ↦ p * Real.log |w sa|

lemma escortLogits_def (p : ℝ) (w : EuclideanSpace ℝ (S × A)) :
    escortLogits p w = WithLp.toLp 2 fun sa ↦ p * Real.log |w sa| := (rfl)

@[simp, grind =]
lemma escortLogits_apply (p : ℝ) (w : EuclideanSpace ℝ (S × A)) (sa : S × A) :
    escortLogits p w sa = p * Real.log |w sa| := (rfl)

/-- Escort representation: `(softmaxPolicy (escortLogits p w) s a).toReal =
|w (s, a)|^p / ∑ b, |w (s, b)|^p`. -/
theorem toReal_softmaxPolicy_escortLogits [Fintype A] [Nonempty A] (p : ℝ)
    {w : EuclideanSpace ℝ (S × A)} (hw : ∀ s a, w (s, a) ≠ 0) (s : S) (a : A) :
    (softmaxPolicy (escortLogits p w) s a).toReal = |w (s, a)| ^ p / ∑ b : A, |w (s, b)| ^ p := by
  have hexp : ∀ b : A, Real.exp (escortLogits p w (s, b)) = |w (s, b)| ^ p := fun b ↦ by
    rw [escortLogits_apply, mul_comm, ← Real.rpow_def_of_pos (abs_pos.mpr (hw s b))]
  rw [toReal_softmaxPolicy_eq_exp_div_sum, hexp a]
  congr 1; exact Finset.sum_congr rfl fun b _ ↦ hexp b

/-- Continuous lift $w_p(\theta)_{(s, a)} = \exp(\theta(s, a) / p)$ into escort parameters. -/
def escortFromLogits (p : ℝ) (θ : EuclideanSpace ℝ (S × A)) : EuclideanSpace ℝ (S × A) :=
  WithLp.toLp 2 fun sa ↦ Real.exp (θ sa / p)

lemma escortFromLogits_def (p : ℝ) (θ : EuclideanSpace ℝ (S × A)) :
    escortFromLogits p θ = WithLp.toLp 2 fun sa ↦ Real.exp (θ sa / p) := (rfl)

@[simp, grind =]
lemma escortFromLogits_apply (p : ℝ) (θ : EuclideanSpace ℝ (S × A)) (sa : S × A) :
    escortFromLogits p θ sa = Real.exp (θ sa / p) := (rfl)

/-- Continuity of `escortFromLogits p` on finite-dimensional `EuclideanSpace ℝ (S × A)`. -/
theorem continuous_escortFromLogits [Finite S] [Finite A] (p : ℝ) :
    Continuous (escortFromLogits (S := S) (A := A) p) := by
  have := Fintype.ofFinite S; have := Fintype.ofFinite A
  exact (PiLp.continuous_toLp 2 (fun _ : S × A ↦ ℝ)).comp (continuous_pi fun sa ↦
    Real.continuous_exp.comp ((PiLp.continuous_apply 2 (fun _ : S × A ↦ ℝ) sa).div_const p))

/-- Every coordinate of `escortFromLogits p θ` is nonzero. -/
theorem escortFromLogits_ne_zero (p : ℝ) (θ : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    escortFromLogits p θ (s, a) ≠ 0 := (Real.exp_pos _).ne'

/-- For $p \ne 0$, `escortLogits p (escortFromLogits p θ)` recovers `softmaxPolicy θ`. -/
theorem softmaxPolicy_escortLogits_escortFromLogits [Fintype A] [Nonempty A] {p : ℝ} (hp : p ≠ 0)
    (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPolicy (escortLogits p (escortFromLogits p θ)) = softmaxPolicy θ := by
  congr 1; ext sa
  rw [escortLogits_apply, escortFromLogits_apply, abs_of_pos (Real.exp_pos _), Real.log_exp,
    mul_div_cancel₀ _ hp]

end SoftmaxAndEscort

/-! ### Row-Centering Orthogonal Projection -/

section RowCentering
variable {S A : Type*} [Fintype A]

/-- Per-state arithmetic mean $\bar{\theta}(s) = |A|^{-1} \sum_a \theta(s, a)$ of logits. -/
def rowMeanLogits (θ : EuclideanSpace ℝ (S × A)) (s : S) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a : A, θ (s, a)

lemma rowMeanLogits_def (θ : EuclideanSpace ℝ (S × A)) :
    rowMeanLogits θ = fun s ↦ (Fintype.card A : ℝ)⁻¹ * ∑ a : A, θ (s, a) := (rfl)

@[simp, grind =]
lemma rowMeanLogits_apply (θ : EuclideanSpace ℝ (S × A)) (s : S) :
    rowMeanLogits θ s = (Fintype.card A : ℝ)⁻¹ * ∑ a : A, θ (s, a) := (rfl)

private def rowCenterLogitsLM :
    EuclideanSpace ℝ (S × A) →ₗ[ℝ] EuclideanSpace ℝ (S × A) where
  toFun θ := WithLp.toLp 2 fun sa ↦ θ sa - rowMeanLogits θ sa.1
  map_add' u v := by
    ext sa; simp only [PiLp.add_apply, rowMeanLogits_apply, Finset.sum_add_distrib]; ring
  map_smul' c u := by
    ext sa; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, rowMeanLogits_apply,
      ← Finset.mul_sum]; ring

section RowCenteringMap
variable [Fintype S]

/-- Orthogonal row-centering projection $(P_0 \theta)(s, a) = \theta(s, a) - \bar{\theta}(s)$. -/
def rowCenterLogits : EuclideanSpace ℝ (S × A) →L[ℝ] EuclideanSpace ℝ (S × A) :=
  (rowCenterLogitsLM (S := S) (A := A)).toContinuousLinearMap

lemma rowCenterLogits_def (θ : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits θ = WithLp.toLp 2 fun sa : S × A ↦ θ sa - rowMeanLogits θ sa.1 := (rfl)

@[simp, grind =]
lemma rowCenterLogits_apply (θ : EuclideanSpace ℝ (S × A)) (sa : S × A) :
    rowCenterLogits θ sa = θ sa - rowMeanLogits θ sa.1 := (rfl)

section NonemptyA
variable [Nonempty A]

/-- Every state row of `rowCenterLogits θ` sums to zero. -/
theorem sum_rowCenterLogits_eq_zero (θ : EuclideanSpace ℝ (S × A)) (s : S) :
    ∑ a : A, rowCenterLogits θ (s, a) = 0 := by
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [rowCenterLogits_apply, rowMeanLogits_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- Idempotence of the row-centering projection: $P_0^2 = P_0$. -/
@[simp]
theorem rowCenterLogits_idem (θ : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits (rowCenterLogits θ) = rowCenterLogits θ := by
  ext ⟨s, a⟩
  rw [rowCenterLogits_apply, rowMeanLogits_apply, sum_rowCenterLogits_eq_zero, mul_zero, sub_zero]

/-- Self-adjointness of `rowCenterLogits` with respect to the Euclidean inner product. -/
theorem inner_rowCenterLogits_left (u v : EuclideanSpace ℝ (S × A)) :
    ⟪rowCenterLogits u, v⟫_ℝ = ⟪u, rowCenterLogits v⟫_ℝ := by
  have _ : Nonempty A := inferInstance
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hl : ∑ a : A, v (s, a) * rowCenterLogits u (s, a) = ∑ a : A, v (s, a) * u (s, a) -
      (Fintype.card A : ℝ)⁻¹ * (∑ a : A, v (s, a)) * (∑ a : A, u (s, a)) := by
    simp_rw [rowCenterLogits_apply, rowMeanLogits_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul]; ring
  have hr : ∑ a : A, rowCenterLogits v (s, a) * u (s, a) = ∑ a : A, v (s, a) * u (s, a) -
      (Fintype.card A : ℝ)⁻¹ * (∑ a : A, v (s, a)) * (∑ a : A, u (s, a)) := by
    simp_rw [rowCenterLogits_apply, rowMeanLogits_apply, sub_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  rw [hl, hr]

/-- Orthogonality of the image and kernel of `rowCenterLogits`. -/
theorem inner_rowCenterLogits_sub_self (u v : EuclideanSpace ℝ (S × A)) :
    ⟪rowCenterLogits u, v - rowCenterLogits v⟫_ℝ = 0 := by
  rw [inner_sub_right, inner_rowCenterLogits_left u (rowCenterLogits v), rowCenterLogits_idem,
    inner_rowCenterLogits_left u v, sub_self]

/-- Pythagorean decomposition of the squared Euclidean norm along `rowCenterLogits`. -/
theorem norm_sq_eq_norm_rowCenterLogits_sq_add (θ : EuclideanSpace ℝ (S × A)) :
    ‖θ‖ ^ 2 = ‖rowCenterLogits θ‖ ^ 2 + ‖θ - rowCenterLogits θ‖ ^ 2 := by
  have hdecomp : θ = rowCenterLogits θ + (θ - rowCenterLogits θ) := by abel
  conv_lhs => rw [hdecomp]
  rw [norm_add_sq_real, inner_rowCenterLogits_sub_self, mul_zero, add_zero]

/-- `rowCenterLogits` is non-expansive in Euclidean norm: $\|P_0 \theta\|_2 \le \|\theta\|_2$. -/
theorem norm_rowCenterLogits_le (θ : EuclideanSpace ℝ (S × A)) : ‖rowCenterLogits θ‖ ≤ ‖θ‖ := by
  nlinarith [norm_sq_eq_norm_rowCenterLogits_sq_add θ, norm_nonneg θ,
    norm_nonneg (rowCenterLogits θ), sq_nonneg ‖θ - rowCenterLogits θ‖]

/-- Row-centering logits leaves the induced tabular softmax policy unchanged. -/
@[simp]
theorem softmaxPolicy_rowCenterLogits (θ : EuclideanSpace ℝ (S × A)) :
    softmaxPolicy (rowCenterLogits θ) = softmaxPolicy θ := by
  have hshift : rowCenterLogits θ =
      WithLp.toLp 2 fun sa : S × A ↦ θ sa + (-rowMeanLogits θ sa.1) := by
    ext sa; simp only [rowCenterLogits_apply, sub_eq_add_neg]
  rw [hshift]; exact softmaxPolicy_shift_invariant θ (fun s ↦ -rowMeanLogits θ s)

/-- Two logit vectors induce the same softmax policy iff their row-centered projections agree. -/
theorem softmaxPolicy_eq_iff_rowCenterLogits_eq {θ₁ θ₂ : EuclideanSpace ℝ (S × A)} :
    softmaxPolicy θ₁ = softmaxPolicy θ₂ ↔ rowCenterLogits θ₁ = rowCenterLogits θ₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [← softmaxPolicy_rowCenterLogits θ₁, ← softmaxPolicy_rowCenterLogits θ₂, h]⟩
  have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff : ∀ s a, θ₁ (s, a) - θ₂ (s, a) =
      (Finset.univ : Finset A).logSumExp (fun b ↦ θ₁ (s, b)) -
        (Finset.univ : Finset A).logSumExp (fun b ↦ θ₂ (s, b)) := fun s a ↦ by
    have hlog := congr_arg (fun π : S → PMF A ↦ Real.log (π s a).toReal) h
    rw [log_toReal_softmaxPolicy, log_toReal_softmaxPolicy] at hlog; linarith
  ext ⟨s, a⟩
  have hmean : rowMeanLogits θ₁ s - rowMeanLogits θ₂ s =
      (Finset.univ : Finset A).logSumExp (fun b ↦ θ₁ (s, b)) -
        (Finset.univ : Finset A).logSumExp (fun b ↦ θ₂ (s, b)) := by
    simp only [rowMeanLogits_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [hdiff s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  rw [rowCenterLogits_apply, rowCenterLogits_apply]; linarith [hdiff s a]

/-- The kernel of `rowCenterLogits` consists precisely of state-only logit shifts. -/
theorem rowCenterLogits_eq_zero_iff {θ : EuclideanSpace ℝ (S × A)} :
    rowCenterLogits θ = 0 ↔ ∃ b : S → ℝ, ∀ s a, θ (s, a) = b s := by
  refine ⟨fun h ↦ ⟨rowMeanLogits θ, fun s a ↦ ?_⟩, ?_⟩
  · have hsa := congr_arg (fun v : EuclideanSpace ℝ (S × A) ↦ v (s, a)) h
    rw [rowCenterLogits_apply, PiLp.zero_apply] at hsa; linarith
  · rintro ⟨b, hb⟩
    have hcard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext ⟨s, a⟩; rw [rowCenterLogits_apply, PiLp.zero_apply, rowMeanLogits_apply, hb s a]
    simp_rw [hb s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul, sub_self]

end NonemptyA
end RowCenteringMap
end RowCentering

/-! ### Boltzmann–Gibbs Global Optimality and Canonical Optimum -/

section SoftmaxOptimality
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
variable (P : S → A → PMF S) (c : S → A → ℝ) {γ τ : ℝ}

omit [Nonempty A] in
private lemma randPolicyBellmanOp_reg_split (γ τ : ℝ) (π : S → PMF A) (v : S → ℝ) (s : S) :
    randPolicyBellmanOp P (fun s' a ↦ -c s' a + τ * mdpStateEntropy π s') γ π v s =
      ∑ a : A, (π s a).toReal * bellmanActionVal P (-c) γ v s a +
        τ * ∑ a : A, Real.negMulLog (π s a).toReal := by
  rw [randPolicyBellmanOp_apply, ← mdpStateEntropy_def]
  have h1 : ∀ a : A, (π s a).toReal * bellmanActionVal P
        (fun s' b ↦ -c s' b + τ * mdpStateEntropy π s') γ v s a =
      (π s a).toReal * bellmanActionVal P (-c) γ v s a +
        (π s a).toReal * (τ * mdpStateEntropy π s) := fun a ↦ by
    simp only [bellmanActionVal_def, Pi.neg_apply]; ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

section PosTemp
variable (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ)

/-- Lower bound `-softOptValue P (-c) hγ₀ hγ₁ hτ ≤ mdpRegCostVec P c τ hγ₀ hγ₁ π`. -/
theorem neg_softOptValue_le_mdpRegCostVec (π : S → PMF A) (s : S) :
    -softOptValue P (-c) hγ₀ hγ₁ hτ s ≤ mdpRegCostVec P c τ hγ₀ hγ₁ π s := by
  rw [mdpRegCostVec_eq_neg_randPolicyValue, Pi.neg_apply, neg_le_neg_iff]
  refine randPolicyValue_le_of_randPolicyBellmanOp_le P
    (fun s' a ↦ -c s' a + τ * mdpStateEntropy π s') hγ₀ hγ₁ π (fun s' ↦ ?_) s
  have hbell := congr_fun (softBellmanOp_softOptValue P (-c) hγ₀ hγ₁ hτ) s'
  rw [softBellmanOp_apply] at hbell; rw [randPolicyBellmanOp_reg_split, ← hbell]
  exact expectation_add_entropy_le_softMax hτ
    (bellmanActionVal P (-c) γ (softOptValue P (-c) hγ₀ hγ₁ hτ) s') (π s')

/-- The Boltzmann–Gibbs logits $\theta^\star(s, a) = Q^\star_{\mathrm{rew}}(s, a) / \tau$ attain
`-softOptValue P (-c) hγ₀ hγ₁ hτ` simultaneously at every state $s \in S$. -/
theorem mdpRegCostVec_softmaxPolicy_opt_eq :
    let vStar := softOptValue P (-c) hγ₀ hγ₁ hτ
    let θStar : EuclideanSpace ℝ (S × A) :=
      WithLp.toLp 2 fun sa ↦ bellmanActionVal P (-c) γ vStar sa.1 sa.2 / τ
    mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θStar) = -vStar := by
  intro vStar θStar
  have hπ : ∀ s : S, softmaxPolicy θStar s = gibbsPMF τ (bellmanActionVal P (-c) γ vStar s) := by
    intro s; ext a; rw [softmaxPolicy_apply, gibbsPMF_apply]
    congr 1; simp [gibbsWeight_def, θStar]
  rw [mdpRegCostVec_eq_neg_randPolicyValue, neg_inj]; symm
  refine randPolicyValue_unique P (fun s' a ↦ -c s' a + τ * mdpStateEntropy (softmaxPolicy θStar)
    s') hγ₀ hγ₁ (softmaxPolicy θStar) ?_
  ext s
  have hbell := congr_fun (softBellmanOp_softOptValue P (-c) hγ₀ hγ₁ hτ) s
  rw [softBellmanOp_apply] at hbell
  have hzero := (softMax_sub_expectation_add_entropy_eq_zero_iff hτ
    (bellmanActionVal P (-c) γ vStar s) (softmaxPolicy θStar s)).mpr (hπ s)
  rw [randPolicyBellmanOp_reg_split]; linarith

/-- Global optimality of the Boltzmann–Gibbs softmax policy for the entropy-regularized MDP cost
objective (Nachum, Norouzi, Xu, and Schuurmans, 2017). -/
theorem exists_isMin_mdpRegCostValue_softmaxPolicy (ρ : PMF S) :
    ∃ θStar : EuclideanSpace ℝ (S × A),
      mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ =
        -∑ s : S, (ρ s).toReal * softOptValue P (-c) hγ₀ hγ₁ hτ s ∧
      ∀ π : S → PMF A, mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θStar) ρ ≤
        mdpRegCostValue P c τ hγ₀ hγ₁ π ρ := by
  let vStar := softOptValue P (-c) hγ₀ hγ₁ hτ
  let θStar : EuclideanSpace ℝ (S × A) :=
    WithLp.toLp 2 fun sa ↦ bellmanActionVal P (-c) γ vStar sa.1 sa.2 / τ
  refine ⟨θStar, ?_, fun π ↦ ?_⟩
  · rw [mdpRegCostValue_eq_sum_mdpRegCostVec, mdpRegCostVec_softmaxPolicy_opt_eq P c hγ₀ hγ₁ hτ]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  · rw [mdpRegCostValue_eq_sum_mdpRegCostVec, mdpRegCostValue_eq_sum_mdpRegCostVec,
      mdpRegCostVec_softmaxPolicy_opt_eq P c hγ₀ hγ₁ hτ]
    exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (neg_softOptValue_le_mdpRegCostVec P c hγ₀ hγ₁ hτ π s) ENNReal.toReal_nonneg

/-- Canonical row-centered optimal logit vector
$\theta^\star_\tau = P_0\bigl(Q^\star_{\mathrm{rew}} / \tau\bigr)$ for temperature $\tau > 0$. -/
def softmaxOptLogits : EuclideanSpace ℝ (S × A) :=
  rowCenterLogits (WithLp.toLp 2 fun sa ↦
    bellmanActionVal P (-c) γ (softOptValue P (-c) hγ₀ hγ₁ hτ) sa.1 sa.2 / τ)

lemma softmaxOptLogits_def :
    softmaxOptLogits P c hγ₀ hγ₁ hτ = rowCenterLogits (WithLp.toLp 2 fun sa ↦
      bellmanActionVal P (-c) γ (softOptValue P (-c) hγ₀ hγ₁ hτ) sa.1 sa.2 / τ) := (rfl)

/-- The canonical optimal logit vector `softmaxOptLogits` is already row-centered. -/
@[simp]
theorem rowCenterLogits_softmaxOptLogits :
    rowCenterLogits (softmaxOptLogits P c hγ₀ hγ₁ hτ) = softmaxOptLogits P c hγ₀ hγ₁ hτ :=
  rowCenterLogits_idem _

/-- At every state, `softmaxPolicy (softmaxOptLogits ...)` equals the temperature-$\tau$
Boltzmann–Gibbs distribution of the optimal soft action values. -/
theorem softmaxPolicy_softmaxOptLogits_eq_gibbsPMF (s : S) :
    softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) s =
      gibbsPMF τ (bellmanActionVal P (-c) γ (softOptValue P (-c) hγ₀ hγ₁ hτ) s) := by
  rw [softmaxOptLogits_def, softmaxPolicy_rowCenterLogits]
  ext a; rw [softmaxPolicy_apply, gibbsPMF_apply]; congr 1; simp [gibbsWeight_def]

/-- Statewise cost value of `softmaxPolicy (softmaxOptLogits ...)` equals `-softOptValue`. -/
theorem mdpRegCostVec_softmaxOptLogits_eq :
    mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) =
      -softOptValue P (-c) hγ₀ hγ₁ hτ := by
  rw [softmaxOptLogits_def, softmaxPolicy_rowCenterLogits]
  exact mdpRegCostVec_softmaxPolicy_opt_eq P c hγ₀ hγ₁ hτ

/-- Global optimality of `softmaxPolicy (softmaxOptLogits ...)` over stationary policies. -/
theorem mdpRegCostValue_softmaxOptLogits_le (ρ : PMF S) (π : S → PMF A) :
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ ≤
      mdpRegCostValue P c τ hγ₀ hγ₁ π ρ := by
  rw [mdpRegCostValue_eq_sum_mdpRegCostVec, mdpRegCostValue_eq_sum_mdpRegCostVec,
    mdpRegCostVec_softmaxOptLogits_eq P c hγ₀ hγ₁ hτ]
  exact Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
    (neg_softOptValue_le_mdpRegCostVec P c hγ₀ hγ₁ hτ π s) ENNReal.toReal_nonneg

/-- Characterization of global minimizers under a full-support initial distribution $\rho$:
`softmaxPolicy θ` minimizes `mdpRegCostValue` iff `rowCenterLogits θ = softmaxOptLogits`. -/
theorem mdpRegCostValue_eq_min_iff_rowCenterLogits_eq {ρ : PMF S}
    (hρ : ∀ s : S, 0 < (ρ s).toReal) (θ : EuclideanSpace ℝ (S × A)) :
    mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy θ) ρ =
        mdpRegCostValue P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) ρ ↔
      rowCenterLogits θ = softmaxOptLogits P c hγ₀ hγ₁ hτ := by
  constructor
  · intro heq; let vStar := softOptValue P (-c) hγ₀ hγ₁ hτ
    have hsum : ∑ s : S, (ρ s).toReal * (-vStar s) =
        ∑ s : S, (ρ s).toReal * mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s := by
      rw [← mdpRegCostValue_eq_sum_mdpRegCostVec, heq, mdpRegCostValue_eq_sum_mdpRegCostVec,
        mdpRegCostVec_softmaxOptLogits_eq P c hγ₀ hγ₁ hτ]; rfl
    have hle : ∀ s ∈ (Finset.univ : Finset S), (ρ s).toReal * (-vStar s) ≤
        (ρ s).toReal * mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) s := fun s _ ↦
      mul_le_mul_of_nonneg_left
        (neg_softOptValue_le_mdpRegCostVec P c hγ₀ hγ₁ hτ (softmaxPolicy θ) s) (hρ s).le
    have hvec : mdpRegCostVec P c τ hγ₀ hγ₁ (softmaxPolicy θ) = -vStar := by
      ext s; exact (mul_left_cancel₀ (hρ s).ne'
        ((Finset.sum_eq_sum_iff_of_le hle).mp hsum s (Finset.mem_univ s))).symm
    have hrval : randPolicyValue P
        (fun s' a ↦ -c s' a + τ * mdpStateEntropy (softmaxPolicy θ) s') hγ₀ hγ₁
        (softmaxPolicy θ) = vStar := by
      rw [mdpRegCostVec_eq_neg_randPolicyValue, neg_inj] at hvec; exact hvec
    have hpol : softmaxPolicy θ = softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) := by
      funext s; rw [softmaxPolicy_softmaxOptLogits_eq_gibbsPMF P c hγ₀ hγ₁ hτ s]
      refine (softMax_sub_expectation_add_entropy_eq_zero_iff hτ
        (bellmanActionVal P (-c) γ vStar s) (softmaxPolicy θ s)).mp ?_
      have hbell := congr_fun (softBellmanOp_softOptValue P (-c) hγ₀ hγ₁ hτ) s
      rw [softBellmanOp_apply] at hbell
      have hr := congr_fun (randPolicyBellmanOp_randPolicyValue P
        (fun s' a ↦ -c s' a + τ * mdpStateEntropy (softmaxPolicy θ) s') hγ₀ hγ₁
        (softmaxPolicy θ)) s
      rw [hrval, randPolicyBellmanOp_reg_split] at hr; linarith
    have hrc := softmaxPolicy_eq_iff_rowCenterLogits_eq.mp hpol
    rwa [rowCenterLogits_softmaxOptLogits] at hrc
  · intro h; rw [← softmaxPolicy_rowCenterLogits θ, h]

end PosTemp
end SoftmaxOptimality

/-! ### Regularized Action Cost, Advantage, Visitation, and Algebraic Policy Gradient -/

section PolicyGradientAlgebra
variable {S A : Type*} [Fintype S] [Fintype A] (P : S → A → PMF S)

section AdvantageProps
variable (c : S → A → ℝ) {γ : ℝ} (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)

/-- State-action expected cost-to-go $Q^\pi_\tau(s, a)$ associated with `mdpRegCostVec`. -/
def mdpRegActionCost (π : S → PMF A) (s : S) (a : A) : ℝ :=
  bellmanActionVal P c γ (mdpRegCostVec P c τ hγ₀ hγ₁ π) s a

lemma mdpRegActionCost_def (π : S → PMF A) (s : S) (a : A) :
    mdpRegActionCost P c τ hγ₀ hγ₁ π s a =
      bellmanActionVal P c γ (mdpRegCostVec P c τ hγ₀ hγ₁ π) s a := (rfl)

/-- Entropy-regularized advantage $A^\pi_\tau(s, a) = Q^\pi_\tau(s, a) + \tau \log \pi(a \mid s) -
V^\pi_\tau(s)$. -/
def mdpRegAdvantage (π : S → PMF A) (s : S) (a : A) : ℝ :=
  mdpRegActionCost P c τ hγ₀ hγ₁ π s a + τ * Real.log (π s a).toReal -
    mdpRegCostVec P c τ hγ₀ hγ₁ π s

lemma mdpRegAdvantage_def (π : S → PMF A) (s : S) (a : A) :
    mdpRegAdvantage P c τ hγ₀ hγ₁ π s a = mdpRegActionCost P c τ hγ₀ hγ₁ π s a +
      τ * Real.log (π s a).toReal - mdpRegCostVec P c τ hγ₀ hγ₁ π s := (rfl)

/-- Bellman consistency relating `mdpRegCostVec` to `mdpRegActionCost` and `mdpStateEntropy`. -/
theorem mdpRegCostVec_eq_sum_actionCost_sub_entropy (π : S → PMF A) (s : S) :
    mdpRegCostVec P c τ hγ₀ hγ₁ π s =
      ∑ a : A, (π s a).toReal * mdpRegActionCost P c τ hγ₀ hγ₁ π s a -
        τ * mdpStateEntropy π s := by
  have hv := congr_fun (randPolicyBellmanOp_randPolicyValue P
    (fun s' a ↦ c s' a - τ * mdpStateEntropy π s') hγ₀ hγ₁ π) s
  rw [← mdpRegCostVec_def, randPolicyBellmanOp_apply] at hv; rw [← hv]
  have h1 : ∀ a : A, (π s a).toReal * bellmanActionVal P
        (fun s' b ↦ c s' b - τ * mdpStateEntropy π s') γ (mdpRegCostVec P c τ hγ₀ hγ₁ π) s a =
      (π s a).toReal * mdpRegActionCost P c τ hγ₀ hγ₁ π s a -
        (π s a).toReal * (τ * mdpStateEntropy π s) := fun a ↦ by
    simp only [mdpRegActionCost_def, bellmanActionVal_def]; ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- The policy-weighted advantage vanishes: $\sum_a \pi(a \mid s) A^\pi_\tau(s, a) = 0$. -/
theorem sum_mul_mdpRegAdvantage_eq_zero (π : S → PMF A) (s : S) :
    ∑ a : A, (π s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a = 0 := by
  have hterm : ∀ a : A, (π s a).toReal * mdpRegAdvantage P c τ hγ₀ hγ₁ π s a =
      (π s a).toReal * mdpRegActionCost P c τ hγ₀ hγ₁ π s a -
        τ * Real.negMulLog (π s a).toReal -
        (π s a).toReal * mdpRegCostVec P c τ hγ₀ hγ₁ π s := fun a ↦ by
    rw [mdpRegAdvantage_def, Real.negMulLog_def]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← mdpStateEntropy_def,
    ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul,
    mdpRegCostVec_eq_sum_actionCost_sub_entropy P c τ hγ₀ hγ₁ π s, sub_self]

end AdvantageProps

/-- The entropy-regularized advantage vanishes identically at `softmaxOptLogits`. -/
theorem mdpRegAdvantage_softmaxOptLogits_eq_zero [Nonempty A] (c : S → A → ℝ) {γ τ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hτ : 0 < τ) (s : S) (a : A) :
    mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) s a = 0 := by
  let vStar := softOptValue P (-c) hγ₀ hγ₁ hτ; let qStar := bellmanActionVal P (-c) γ vStar
  have hq : mdpRegActionCost P c τ hγ₀ hγ₁
      (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ)) s a = -qStar s a := by
    rw [mdpRegActionCost_def, mdpRegCostVec_softmaxOptLogits_eq P c hγ₀ hγ₁ hτ]
    dsimp only [qStar]; rw [bellmanActionVal_def, bellmanActionVal_def]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]; ring
  have hlog : τ * Real.log (softmaxPolicy (softmaxOptLogits P c hγ₀ hγ₁ hτ) s a).toReal =
      qStar s a - vStar s := by
    rw [softmaxPolicy_softmaxOptLogits_eq_gibbsPMF P c hγ₀ hγ₁ hτ s, toReal_gibbsPMF_apply,
      gibbsWeight_def]
    have hsumpos : 0 < ∑ b : A, Real.exp (qStar s b / τ) :=
      Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [Real.log_div (Real.exp_pos _).ne' hsumpos.ne', Real.log_exp, mul_sub,
      mul_div_cancel₀ _ hτ.ne']
    have hbell := congr_fun (softBellmanOp_softOptValue P (-c) hγ₀ hγ₁ hτ) s
    rw [softBellmanOp_apply, softMax_def] at hbell; rw [hbell]
  rw [mdpRegAdvantage_def, hq, hlog, mdpRegCostVec_softmaxOptLogits_eq P c hγ₀ hγ₁ hτ]
  simp only [Pi.neg_apply]; ring

section VisitationProps
variable {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S) (π : S → PMF A)

/-- Normalized discounted state-visitation $d^\pi_\rho(s) = (1 - \gamma)\,\rho_\pi(s)$. -/
def mdpStateVisitation (s : S) : ℝ :=
  (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π s

lemma mdpStateVisitation_def (s : S) : mdpStateVisitation P hγ₀ hγ₁ ρ π s =
    (1 - γ) * stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π s := (rfl)

/-- Every coordinate of `mdpStateVisitation` is bounded below by $(1 - \gamma)\rho(s)$. -/
theorem mul_toReal_le_mdpStateVisitation (s : S) :
    (1 - γ) * (ρ s).toReal ≤ mdpStateVisitation P hγ₀ hγ₁ ρ π s := by
  rw [mdpStateVisitation_def]; refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr hγ₁).le
  have hflow := stateOccupancy_flow_eq P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π s
  have hnn : 0 ≤ γ * ∑ s₁ : S, ∑ a : A, stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π s₁ *
      (π s₁ a).toReal * (P s₁ a s).toReal :=
    mul_nonneg hγ₀ (Finset.sum_nonneg fun s₁ _ ↦ Finset.sum_nonneg fun a _ ↦ mul_nonneg
      (mul_nonneg (stateOccupancy_nonneg P hγ₀ hγ₁ (fun _ ↦ ENNReal.toReal_nonneg) π s₁)
        ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  linarith

/-- Total mass identity $\sum_{s \in S} d^\pi_\rho(s) = 1$ for `mdpStateVisitation`. -/
@[simp, grind =]
theorem sum_mdpStateVisitation : ∑ s : S, mdpStateVisitation P hγ₀ hγ₁ ρ π s = 1 := by
  simp_rw [mdpStateVisitation_def, ← Finset.mul_sum]
  have hflow := (isBellmanOccupancyFlow_policyOccupancyFlow P hγ₀ hγ₁
    (fun s : S ↦ (ENNReal.toReal_nonneg : 0 ≤ (ρ s).toReal)) π).one_sub_mul_sum_eq
  have hsum : ∑ s : S, ∑ a : A, policyOccupancyFlow P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π (s, a) =
      ∑ s : S, stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) π s :=
    Finset.sum_congr rfl fun s _ ↦ by
      simp_rw [policyOccupancyFlow_apply, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  rw [← hsum, hflow, PMF.sum_toReal_eq_one]

end VisitationProps

section SoftmaxRegGradProps
variable [Nonempty A] (c : S → A → ℝ) {γ : ℝ} (τ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (ρ : PMF S)

/-- Algebraic policy gradient vector
$g(\theta)_{(s, a)} = (1 - \gamma)^{-1} d^{\pi_\theta}_\rho(s)\,\pi_\theta(a \mid s)\,
A^{\pi_\theta}_\tau(s, a)$. -/
def softmaxRegGrad (θ : EuclideanSpace ℝ (S × A)) : EuclideanSpace ℝ (S × A) :=
  WithLp.toLp 2 fun sa : S × A ↦
    (1 - γ)⁻¹ * mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) sa.1 *
      (softmaxPolicy θ sa.1 sa.2).toReal *
      mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) sa.1 sa.2

lemma softmaxRegGrad_def (θ : EuclideanSpace ℝ (S × A)) :
    softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ = WithLp.toLp 2 fun sa : S × A ↦
      (1 - γ)⁻¹ * mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) sa.1 *
        (softmaxPolicy θ sa.1 sa.2).toReal *
        mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) sa.1 sa.2 := (rfl)

@[simp, grind =]
lemma softmaxRegGrad_apply (θ : EuclideanSpace ℝ (S × A)) (sa : S × A) :
    softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ sa =
      (1 - γ)⁻¹ * mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) sa.1 *
        (softmaxPolicy θ sa.1 sa.2).toReal *
        mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) sa.1 sa.2 := (rfl)

/-- Expressing `softmaxRegGrad` directly in terms of unnormalized `stateOccupancy`. -/
theorem softmaxRegGrad_apply_eq_stateOccupancy (θ : EuclideanSpace ℝ (S × A)) (sa : S × A) :
    softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ sa =
      stateOccupancy P hγ₀ hγ₁ (fun s' ↦ (ρ s').toReal) (softmaxPolicy θ) sa.1 *
        (softmaxPolicy θ sa.1 sa.2).toReal *
        mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) sa.1 sa.2 := by
  rw [softmaxRegGrad_apply, mdpStateVisitation_def, inv_mul_cancel_left₀ (sub_pos.mpr hγ₁).ne']

/-- Every state row of `softmaxRegGrad` sums to zero. -/
theorem sum_softmaxRegGrad_eq_zero (θ : EuclideanSpace ℝ (S × A)) (s : S) :
    ∑ a : A, softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ (s, a) = 0 := by
  have hfactor : ∀ a : A, softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ (s, a) =
      ((1 - γ)⁻¹ * mdpStateVisitation P hγ₀ hγ₁ ρ (softmaxPolicy θ) s) *
        ((softmaxPolicy θ s a).toReal *
          mdpRegAdvantage P c τ hγ₀ hγ₁ (softmaxPolicy θ) s a) := fun a ↦ by
    rw [softmaxRegGrad_apply]; ring
  simp_rw [hfactor, ← Finset.mul_sum, sum_mul_mdpRegAdvantage_eq_zero, mul_zero]

/-- `softmaxRegGrad` lies in the row-centered subspace at every logit vector $\theta$. -/
@[simp]
theorem rowCenterLogits_softmaxRegGrad (θ : EuclideanSpace ℝ (S × A)) :
    rowCenterLogits (softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ) = softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ := by
  ext ⟨s, a⟩
  rw [rowCenterLogits_apply, rowMeanLogits_apply, sum_softmaxRegGrad_eq_zero, mul_zero, sub_zero]

/-- `softmaxRegGrad` is invariant under row-centering its logit argument. -/
@[simp]
theorem softmaxRegGrad_rowCenterLogits (θ : EuclideanSpace ℝ (S × A)) :
    softmaxRegGrad P c τ hγ₀ hγ₁ ρ (rowCenterLogits θ) = softmaxRegGrad P c τ hγ₀ hγ₁ ρ θ := by
  simp only [softmaxRegGrad_def, softmaxPolicy_rowCenterLogits]

end SoftmaxRegGradProps

/-- Stationarity of `softmaxOptLogits`: `softmaxRegGrad` vanishes identically there. -/
@[simp]
theorem softmaxRegGrad_softmaxOptLogits [Nonempty A] (c : S → A → ℝ) {γ τ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (hτ : 0 < τ) (ρ : PMF S) :
    softmaxRegGrad P c τ hγ₀ hγ₁ ρ (softmaxOptLogits P c hγ₀ hγ₁ hτ) = 0 := by
  ext ⟨s, a⟩
  rw [softmaxRegGrad_apply, mdpRegAdvantage_softmaxOptLogits_eq_zero, mul_zero, PiLp.zero_apply]

end PolicyGradientAlgebra

/-! ### Concrete `Fin 2` Witness -/

section FinTwoWitness

/-- Concrete two-state, two-action witness exhibiting nontrivial shift invariance and a strict
optimality gap between `softmaxOptLogits` and the uniform zero-logit policy. -/
theorem exists_softmaxOptLogits_witness_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (c : Fin 2 → Fin 2 → ℝ) (ρ : PMF (Fin 2))
      (b : Fin 2 → ℝ),
      let hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
      let hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
      let hτ : (0 : ℝ) < 1 := by norm_num
      let θStar := softmaxOptLogits P c hγ₀ hγ₁ hτ
      (∃ s a₁ a₂, c s a₁ ≠ c s a₂) ∧
      (WithLp.toLp 2 fun sa : Fin 2 × Fin 2 ↦ θStar sa + b sa.1) ≠ θStar ∧
      softmaxPolicy (WithLp.toLp 2 fun sa : Fin 2 × Fin 2 ↦ θStar sa + b sa.1) =
        softmaxPolicy θStar ∧
      mdpRegCostValue P c 1 hγ₀ hγ₁ (softmaxPolicy θStar) ρ <
        mdpRegCostValue P c 1 hγ₀ hγ₁ (softmaxPolicy 0) ρ := by
  let P : Fin 2 → Fin 2 → PMF (Fin 2) := fun _ _ ↦ PMF.pure 0
  let c : Fin 2 → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 0 else 1
  let ρ : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (2 : ℝ≥0∞)⁻¹)
    (by rw [Fin.sum_univ_two, ENNReal.inv_two_add_inv_two])
  let b : Fin 2 → ℝ := fun _ ↦ 1
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hτ : (0 : ℝ) < 1 := by norm_num
  refine ⟨P, c, ρ, b, ⟨0, 0, 1, by simp [c]⟩, ?_, softmaxPolicy_shift_invariant _ b, ?_⟩
  · intro heq
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) heq
    simp only [b] at h0; linarith
  · have hρ : ∀ s : Fin 2, 0 < (ρ s).toReal := fun s ↦ by simp [ρ]
    refine lt_of_le_of_ne
      (mdpRegCostValue_softmaxOptLogits_le P c hγ₀ hγ₁ hτ ρ (softmaxPolicy 0)) ?_
    intro heq
    have hrc := (mdpRegCostValue_eq_min_iff_rowCenterLogits_eq P c hγ₀ hγ₁ hτ hρ 0).mp heq.symm
    rw [map_zero] at hrc; have hpol := congr_arg (fun θ ↦ softmaxPolicy θ 0) hrc
    have h0 : (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) 0 0).toReal =
        (softmaxPolicy (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) 0 1).toReal := by
      rw [toReal_softmaxPolicy_eq_exp_div_sum, toReal_softmaxPolicy_eq_exp_div_sum]; simp
    rw [hpol, softmaxPolicy_softmaxOptLogits_eq_gibbsPMF P c hγ₀ hγ₁ hτ 0,
      toReal_gibbsPMF_apply, toReal_gibbsPMF_apply, gibbsWeight_def, gibbsWeight_def] at h0
    have hsumpos : 0 < ∑ a : Fin 2,
        Real.exp (bellmanActionVal P (-c) (1 / 2) (softOptValue P (-c) hγ₀ hγ₁ hτ) 0 a / 1) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hq := Real.exp_injective ((div_left_inj₀ hsumpos.ne').mp h0)
    simp only [div_one, bellmanActionVal_def, Pi.neg_apply, P, c] at hq; norm_num at hq

end FinTwoWitness

end ProbabilityTheory

end
end
