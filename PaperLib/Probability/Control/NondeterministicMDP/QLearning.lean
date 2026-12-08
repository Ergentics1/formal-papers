module

public import PaperLib.Probability.Control.NondeterministicMDP.Basic
public import PaperLib.Probability.Control.NondeterministicMDP.OptimalBellman
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Asynchronous Stochastic Q-Learning and Interval Bellman Convergence

Convergence of deterministic and stochastic asynchronous contraction iterations, classical
Watkins–Dayan finite-MDP Q-learning, and optimistic/pessimistic interval Q-learning for discounted
nondeterministic Markov decision processes (MDPs):

1. **Deterministic asynchronous contraction iteration**
   (`PaperLib.ProbabilityTheory.norm_asyncContraction_le`,
   `PaperLib.ProbabilityTheory.detAsyncContraction_tendsto`):
   for any finite coordinate space $\iota$ and supremum-norm $\gamma$-contraction
   $T : \mathbb{R}^\iota \to \mathbb{R}^\iota$ with $0 \le \gamma < 1$, the asynchronous update
   $x_{n+1}(i) = (1 - \alpha_n(i)) x_n(i) + \alpha_n(i) ((T x_n)(i) + w_n(i))$ with
   $\alpha_n(i) \in [0, 1]$, $\sum_{n=0}^\infty \alpha_n(i) = \infty$, and $w_n(i) \to 0$ is
   uniformly bounded and converges to the unique fixed point of $T$ via iterative
   $\varepsilon$-envelope contraction.
2. **Asynchronous stochastic contraction convergence**
   (`PaperLib.ProbabilityTheory.asyncNoiseAvg`,
   `PaperLib.ProbabilityTheory.stochastic_contraction_ae_tendsto`): following Jaakkola, Jordan,
   and Singh, decomposing $X_n - x^* = Y_n + W_n$ into an auxiliary Robbins–Siegmund
   martingale-noise average $W_n \to 0$ a.s. and a pathwise perturbed deterministic contraction
   $Y_n \to 0$ proves $X_n \to x^*$ almost surely under standard Lean axioms.
3. **Classical finite-MDP asynchronous Q-learning**
   (`PaperLib.ProbabilityTheory.mdpQBellmanOp`,
   `PaperLib.ProbabilityTheory.contractingWith_mdpQBellmanOp`,
   `PaperLib.ProbabilityTheory.mdpOptQValue`,
   `PaperLib.ProbabilityTheory.watkins_qLearning_ae_tendsto`): supremum-norm $\gamma$-contraction
   of the tabular optimal $Q$-Bellman operator and almost-sure convergence of sample-based
   asynchronous Q-learning updates to $q^*$.
4. **Nondeterministic interval Q-learning**
   (`PaperLib.ProbabilityTheory.ndMaxQLearning_det_tendsto`,
   `PaperLib.ProbabilityTheory.ndMinQLearning_det_tendsto`,
   `PaperLib.ProbabilityTheory.ndMaxQLearning_ae_tendsto`,
   `PaperLib.ProbabilityTheory.ndMinQLearning_ae_tendsto`,
   `PaperLib.ProbabilityTheory.exists_ndMaxAndMinQLearning_tendsto_fin_two`): deterministic and
   stochastic asynchronous convergence to the upper and lower optimal $Q$-value functions
   $\overline{q}^*$ and $\underline{q}^*$, plus an explicit two-state separation witness on
   `Fin 2`.

## Main declarations

- `PaperLib.ProbabilityTheory.norm_asyncContraction_le`,
  `PaperLib.ProbabilityTheory.detAsyncContraction_tendsto`: uniform boundedness and convergence of
  deterministic asynchronous contraction iterations.
- `PaperLib.ProbabilityTheory.asyncNoiseAvg`,
  `PaperLib.ProbabilityTheory.stochastic_contraction_ae_tendsto`: auxiliary martingale-noise
  averaging sequence and Jaakkola–Jordan–Singh almost-sure convergence.
- `PaperLib.ProbabilityTheory.mdpQBellmanOp`,
  `PaperLib.ProbabilityTheory.contractingWith_mdpQBellmanOp`,
  `PaperLib.ProbabilityTheory.mdpOptQValue`,
  `PaperLib.ProbabilityTheory.watkins_qLearning_ae_tendsto`: tabular MDP optimal $Q$-Bellman
  contraction and Watkins–Dayan Q-learning convergence.
- `PaperLib.ProbabilityTheory.ndMaxQLearning_det_tendsto`,
  `PaperLib.ProbabilityTheory.ndMinQLearning_det_tendsto`,
  `PaperLib.ProbabilityTheory.ndMaxQLearning_ae_tendsto`,
  `PaperLib.ProbabilityTheory.ndMinQLearning_ae_tendsto`,
  `PaperLib.ProbabilityTheory.exists_ndMaxAndMinQLearning_tendsto_fin_two`: upper and lower
  asynchronous Q-learning convergence for nondeterministic MDPs and two-state witness.
-/

public section
noncomputable section

open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Deterministic Asynchronous Contraction Iteration -/

section DetAsyncContraction

private lemma norm_pi_apply_le {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm v i

private lemma contractingWith_norm_sub_le {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hT : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) (v w : ι → ℝ) :
    ‖T v - T w‖ ≤ γ * ‖v - w‖ := by
  have hdist := hT.2.dist_le_mul v w
  rwa [dist_eq_norm, dist_eq_norm] at hdist

private lemma contractingWith_lt_one {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hT : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T) :
    γ < 1 :=
  Subtype.mk_lt_mk.mp hT.1

/-- Deterministic asynchronous contraction iterates remain uniformly bounded in supremum norm: if
$T : \mathbb{R}^\iota \to \mathbb{R}^\iota$ is a $\gamma$-contraction with $0 \le \gamma < 1$,
$\alpha_n(i) \in [0, 1]$, and $|w_n(i)| \le M_w$, then
$\|x_n\|_\infty \le \max\bigl(\|x_0\|_\infty, (\|T 0\|_\infty + M_w)/(1 - \gamma)\bigr)$ for all
$n \in \mathbb{N}$. -/
theorem norm_asyncContraction_le {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hT : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T)
    {x α w : ℕ → ι → ℝ}
    (hx : ∀ n i, x (n + 1) i = (1 - α n i) * x n i + α n i * (T (x n) i + w n i))
    (hα₀ : ∀ n i, 0 ≤ α n i) (hα₁ : ∀ n i, α n i ≤ 1)
    {M_w : ℝ} (hw : ∀ n i, |w n i| ≤ M_w) (n : ℕ) :
    ‖x n‖ ≤ max ‖x 0‖ ((‖T 0‖ + M_w) / (1 - γ)) := by
  have hγ₁ : γ < 1 := contractingWith_lt_one hγ₀ hT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let M : ℝ := max ‖x 0‖ ((‖T 0‖ + M_w) / (1 - γ))
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (x 0)) (le_max_left _ _)
  have hM_frac : (‖T 0‖ + M_w) / (1 - γ) ≤ M := le_max_right _ _
  have hM_inv : γ * M + ‖T 0‖ + M_w ≤ M := by
    have hmul : ‖T 0‖ + M_w ≤ M * (1 - γ) := (div_le_iff₀ h1γ).mp hM_frac
    linarith
  induction n with
  | zero => exact le_max_left _ _
  | succ k ih =>
    refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, hx k i]
    have hx_le : |x k i| ≤ M := (norm_pi_apply_le (x k) i).trans ih
    have hT_norm : ‖T (x k)‖ ≤ γ * M + ‖T 0‖ := by
      have hlip : ‖T (x k) - T 0‖ ≤ γ * ‖x k - 0‖ :=
        contractingWith_norm_sub_le hγ₀ hT (x k) 0
      rw [sub_zero] at hlip
      have htri : ‖T (x k)‖ ≤ ‖T (x k) - T 0‖ + ‖T 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (T (x k) - T 0) (T 0)
      have hgm : γ * ‖x k‖ ≤ γ * M := mul_le_mul_of_nonneg_left ih hγ₀
      linarith
    have hTi_le : |T (x k) i| ≤ γ * M + ‖T 0‖ := (norm_pi_apply_le (T (x k)) i).trans hT_norm
    have htarget : |T (x k) i + w k i| ≤ M :=
      (abs_add_le (T (x k) i) (w k i)).trans (by linarith [hw k i, hM_inv])
    have h1α : 0 ≤ 1 - α k i := sub_nonneg.mpr (hα₁ k i)
    calc |(1 - α k i) * x k i + α k i * (T (x k) i + w k i)|
        ≤ |(1 - α k i) * x k i| + |α k i * (T (x k) i + w k i)| := abs_add_le _ _
      _ = (1 - α k i) * |x k i| + α k i * |T (x k) i + w k i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα₀ k i)]
      _ ≤ (1 - α k i) * M + α k i * M :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le h1α)
            (mul_le_mul_of_nonneg_left htarget (hα₀ k i))
      _ = M := by ring

private lemma eventually_le_of_contraction_envelope {u α β : ℕ → ℝ} {c ε : ℝ} {N : ℕ}
    (hα₀ : ∀ n, 0 ≤ α n) (hα₁ : ∀ n, α n ≤ 1)
    (hα_ns : ¬ Summable α) (hβ : Tendsto β atTop (𝓝 0)) (hε : 0 < ε)
    (hstep : ∀ n ≥ N, u (n + 1) ≤ (1 - α n) * u n + α n * (c + β n)) :
    ∀ᶠ n in atTop, u n ≤ c + ε := by
  let v : ℕ → ℝ := fun n ↦ max (u n - c) 0
  have hv_nn : ∀ n, 0 ≤ v n := fun n ↦ le_max_right _ _
  have hv_rec : ∀ᶠ n in atTop, v (n + 1) ≤ (1 - α n) * v n + α n * |β n| + 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr (hα₁ n)
    have hle1 : u (n + 1) - c ≤ (1 - α n) * v n + α n * |β n| := by
      calc u (n + 1) - c
          ≤ (1 - α n) * u n + α n * (c + β n) - c := by linarith [hstep n hn]
        _ = (1 - α n) * (u n - c) + α n * β n := by ring
        _ ≤ (1 - α n) * v n + α n * |β n| :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1α)
              (mul_le_mul_of_nonneg_left (le_abs_self _) (hα₀ n))
    have hnonneg : 0 ≤ (1 - α n) * v n + α n * |β n| + 0 :=
      add_nonneg (add_nonneg (mul_nonneg h1α (hv_nn n))
        (mul_nonneg (hα₀ n) (abs_nonneg _))) le_rfl
    exact max_le (hle1.trans_eq (add_zero _).symm) hnonneg
  have hβ_abs : Tendsto (fun n ↦ |β n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hβ.abs
  have hv_tendsto : Tendsto v atTop (𝓝 0) :=
    tendsto_zero_of_contraction_perturbation hv_nn hα₀ (fun _ ↦ le_rfl)
      hα_ns (Eventually.of_forall hα₁) hβ_abs summable_zero hv_rec
  filter_upwards [hv_tendsto.eventually (gt_mem_nhds hε)] with n hn
  have hle : u n - c ≤ v n := le_max_left _ _
  linarith

/-- **Deterministic asynchronous contraction convergence theorem**: on any finite type $\iota$, if
$T : (\iota \to \mathbb{R}) \to (\iota \to \mathbb{R})$ is a supremum-norm $\gamma$-contraction
with $0 \le \gamma < 1$, and the asynchronous iterates
$x_{n+1}(i) = (1 - \alpha_n(i)) x_n(i) + \alpha_n(i)((T x_n)(i) + w_n(i))$ satisfy
$0 \le \alpha_n(i) \le 1$, $\sum_{n=0}^\infty \alpha_n(i) = \infty$, and $w_n(i) \to 0$ for every
$i \in \iota$, then $x_n \to x^*$ in supremum norm, where $x^*$ is the unique fixed point of $T$. -/
theorem detAsyncContraction_tendsto {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hT : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T)
    {x α w : ℕ → ι → ℝ}
    (hx : ∀ n i, x (n + 1) i = (1 - α n i) * x n i + α n i * (T (x n) i + w n i))
    (hα₀ : ∀ n i, 0 ≤ α n i) (hα₁ : ∀ n i, α n i ≤ 1)
    (hα_ns : ∀ i, ¬ Summable (fun n ↦ α n i))
    (hw : ∀ i, Tendsto (fun n ↦ w n i) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (hT.fixedPoint T)) := by
  rcases isEmpty_or_nonempty ι with h_empty | h_nonempty
  · have hx_eq : x = fun _ ↦ hT.fixedPoint T :=
      funext fun n ↦ funext fun i ↦ h_empty.elim i
    rw [hx_eq]
    exact tendsto_const_nhds
  let xstar : ι → ℝ := hT.fixedPoint T
  have hxstar_fp : T xstar = xstar := hT.fixedPoint_isFixedPt
  have hγ₁ : γ < 1 := contractingWith_lt_one hγ₀ hT
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hw_bdd_i : ∀ i : ι, ∃ C ≥ 0, ∀ n, |w n i| ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := (hw i).norm.bddAbove_range
    refine ⟨max C 0, le_max_right _ _, fun n ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (hC ⟨n, rfl⟩).trans (le_max_left _ _)
  let M_w : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (hw_bdd_i i).choose)
  have hw_bdd : ∀ n i, |w n i| ≤ M_w := fun n i ↦
    (hw_bdd_i i).choose_spec.2 n |>.trans
      (Finset.le_sup' (fun j ↦ (hw_bdd_i j).choose) (Finset.mem_univ i))
  let M₀ : ℝ := max ‖x 0 - xstar‖ (M_w / (1 - γ))
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hM₀_inv : γ * M₀ + M_w ≤ M₀ := by
    have hdiv : M_w / (1 - γ) ≤ M₀ := le_max_right _ _
    have hmul : M_w ≤ M₀ * (1 - γ) := (div_le_iff₀ h1γ).mp hdiv
    linarith
  have hx_sub_rec : ∀ n i,
      x (n + 1) i - xstar i =
        (1 - α n i) * (x n i - xstar i) + α n i * (T (x n) i - T xstar i + w n i) := by
    intro n i
    have hfp_i : T xstar i = xstar i := congr_fun hxstar_fp i
    rw [hx n i, hfp_i]
    ring
  have hbdd_all : ∀ n, ‖x n - xstar‖ ≤ M₀ := by
    intro n
    induction n with
    | zero => exact le_max_left _ _
    | succ k ih =>
      refine (pi_norm_le_iff_of_nonneg hM₀_nn).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs, hx_sub_rec k i]
      have hxk : |x k i - xstar i| ≤ M₀ := (norm_pi_apply_le (x k - xstar) i).trans ih
      have hTk : |T (x k) i - T xstar i| ≤ γ * M₀ :=
        (norm_pi_apply_le (T (x k) - T xstar) i).trans
          ((contractingWith_norm_sub_le hγ₀ hT (x k) xstar).trans
            (mul_le_mul_of_nonneg_left ih hγ₀))
      have h1α : 0 ≤ 1 - α k i := sub_nonneg.mpr (hα₁ k i)
      have hrhs : |T (x k) i - T xstar i + w k i| ≤ M₀ :=
        (abs_add_le _ _).trans (by linarith [hw_bdd k i, hM₀_inv])
      calc |(1 - α k i) * (x k i - xstar i) + α k i * (T (x k) i - T xstar i + w k i)|
          ≤ |(1 - α k i) * (x k i - xstar i)| + |α k i * (T (x k) i - T xstar i + w k i)| :=
            abs_add_le _ _
        _ = (1 - α k i) * |x k i - xstar i| + α k i * |T (x k) i - T xstar i + w k i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα₀ k i)]
        _ ≤ (1 - α k i) * M₀ + α k i * M₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hxk h1α)
              (mul_le_mul_of_nonneg_left hrhs (hα₀ k i))
        _ = M₀ := by ring
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := (1 - γ) * δ / 2
  have hε : 0 < ε := by positivity
  let B : ℕ → ℝ := Nat.rec M₀ (fun _ prev ↦ γ * prev + ε)
  have hB_nn : ∀ k, 0 ≤ B k := fun k ↦ by
    induction k with
    | zero => exact hM₀_nn
    | succ k ih => exact add_nonneg (mul_nonneg hγ₀ ih) hε.le
  have hB_ev : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖x n - xstar‖ ≤ B k := by
    intro k
    induction k with
    | zero => exact ⟨0, fun n _ ↦ hbdd_all n⟩
    | succ k ih =>
      obtain ⟨N_k, hN_k⟩ := ih
      have hi_ev : ∀ i : ι, ∃ N_i : ℕ, ∀ n ≥ N_i, |x n i - xstar i| ≤ γ * B k + ε := by
        intro i
        have hstep_i : ∀ n ≥ N_k,
            |x (n + 1) i - xstar i| ≤
              (1 - α n i) * |x n i - xstar i| + α n i * (γ * B k + |w n i|) := by
          intro n hn
          have h1α : 0 ≤ 1 - α n i := sub_nonneg.mpr (hα₁ n i)
          have hTi : |T (x n) i - T xstar i| ≤ γ * B k :=
            (norm_pi_apply_le (T (x n) - T xstar) i).trans
              ((contractingWith_norm_sub_le hγ₀ hT (x n) xstar).trans
                (mul_le_mul_of_nonneg_left (hN_k n hn) hγ₀))
          calc |x (n + 1) i - xstar i|
              = |(1 - α n i) * (x n i - xstar i) +
                  α n i * (T (x n) i - T xstar i + w n i)| := by rw [hx_sub_rec n i]
            _ ≤ |(1 - α n i) * (x n i - xstar i)| +
                  |α n i * (T (x n) i - T xstar i + w n i)| := abs_add_le _ _
            _ = (1 - α n i) * |x n i - xstar i| +
                  α n i * |T (x n) i - T xstar i + w n i| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα₀ n i)]
            _ ≤ (1 - α n i) * |x n i - xstar i| +
                  α n i * (γ * B k + |w n i|) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left
                  ((abs_add_le _ _).trans (add_le_add hTi le_rfl)) (hα₀ n i))
        have hw_abs : Tendsto (fun n ↦ |w n i|) atTop (𝓝 0) := by
          simpa only [abs_zero] using (hw i).abs
        exact eventually_atTop.mp (eventually_le_of_contraction_envelope
          (fun n ↦ hα₀ n i) (fun n ↦ hα₁ n i) (hα_ns i) hw_abs hε hstep_i)
      let N_next : ℕ := Finset.univ.sup fun i ↦ (hi_ev i).choose
      refine ⟨N_next, fun n hn ↦ ?_⟩
      refine (pi_norm_le_iff_of_nonneg (hB_nn (k + 1))).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (hi_ev i).choose_spec n ((Finset.le_sup (Finset.mem_univ i)).trans hn)
  have hB_eq : ∀ k : ℕ, B k - ε / (1 - γ) = γ ^ k * (M₀ - ε / (1 - γ)) := by
    intro k
    induction k with
    | zero => simp [B]
    | succ k ih =>
      have hsucc : B (k + 1) = γ * B k + ε := rfl
      rw [hsucc]
      have h1 : γ * B k + ε - ε / (1 - γ) = γ * (B k - ε / (1 - γ)) := by
        field_simp [h1γ.ne']
        ring
      rw [h1, ih, pow_succ']
      ring
  have hB_tendsto : Tendsto B atTop (𝓝 (ε / (1 - γ))) := by
    have hpow : Tendsto (fun k : ℕ ↦ γ ^ k * (M₀ - ε / (1 - γ))) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const _
    have hlim : Tendsto (fun k : ℕ ↦ ε / (1 - γ) + γ ^ k * (M₀ - ε / (1 - γ)))
        atTop (𝓝 (ε / (1 - γ))) := by
      simpa only [add_zero] using tendsto_const_nhds.add hpow
    refine hlim.congr fun k ↦ ?_
    linarith [hB_eq k]
  have hlim_lt : ε / (1 - γ) < δ := by
    have heq : ε / (1 - γ) = δ / 2 := by
      dsimp [ε]
      field_simp [h1γ.ne']
    linarith
  obtain ⟨k, hk⟩ := (hB_tendsto.eventually (gt_mem_nhds hlim_lt)).exists
  obtain ⟨N, hN⟩ := hB_ev k
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hN n hn).trans_lt hk

end DetAsyncContraction

/-! ### Asynchronous Stochastic Contraction Convergence -/

section StochasticContractionConvergence

/-- Auxiliary martingale-noise averaging sequence associated with step sizes `α` and noise `w`:
`W 0 i = 0` and `W (n + 1) i = (1 - α n i) * W n i + α n i * w n i`. -/
def asyncNoiseAvg {ι : Type*} (α w : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0, _ => 0
  | n + 1, i => (1 - α n i) * asyncNoiseAvg α w n i + α n i * w n i

/-- Definitional evaluation of `asyncNoiseAvg` at step `0`. -/
@[simp, grind =]
lemma asyncNoiseAvg_zero {ι : Type*} (α w : ℕ → ι → ℝ) (i : ι) :
    asyncNoiseAvg α w 0 i = 0 := (rfl)

/-- One-step recurrence for `asyncNoiseAvg`. -/
@[simp, grind =]
lemma asyncNoiseAvg_succ {ι : Type*} (α w : ℕ → ι → ℝ) (n : ℕ) (i : ι) :
    asyncNoiseAvg α w (n + 1) i =
      (1 - α n i) * asyncNoiseAvg α w n i + α n i * w n i := (rfl)

/-- Uniform absolute bound `|asyncNoiseAvg α w n i| ≤ M_w` whenever `0 ≤ α n i ≤ 1` and
`|w n i| ≤ M_w`. -/
theorem abs_asyncNoiseAvg_le {ι : Type*} (α w : ℕ → ι → ℝ)
    (hα₀ : ∀ n i, 0 ≤ α n i) (hα₁ : ∀ n i, α n i ≤ 1)
    {M_w : ℝ} (hMw : 0 ≤ M_w) (hw : ∀ n i, |w n i| ≤ M_w) (n : ℕ) (i : ι) :
    |asyncNoiseAvg α w n i| ≤ M_w := by
  induction n with
  | zero => simpa using hMw
  | succ k ih =>
    rw [asyncNoiseAvg_succ]
    have h1α : 0 ≤ 1 - α k i := sub_nonneg.mpr (hα₁ k i)
    calc |(1 - α k i) * asyncNoiseAvg α w k i + α k i * w k i|
        ≤ |(1 - α k i) * asyncNoiseAvg α w k i| + |α k i * w k i| := abs_add_le _ _
      _ = (1 - α k i) * |asyncNoiseAvg α w k i| + α k i * |w k i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα₀ k i)]
      _ ≤ (1 - α k i) * M_w + α k i * M_w :=
          add_le_add (mul_le_mul_of_nonneg_left ih h1α)
            (mul_le_mul_of_nonneg_left (hw k i) (hα₀ k i))
      _ = M_w := by ring

private lemma integrable_of_stronglyMeasurable_abs_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (m₀ : MeasurableSpace Ω) (hm : m₀ ≤ mΩ) {f : Ω → ℝ} (hf : StronglyMeasurable[m₀] f)
    {C : ℝ} (hbdd : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound (hf.mono hm).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ Real.norm_eq_abs (f ω) ▸ hbdd ω)

/-- On a probability space with filtration `ℱ`, for each coordinate `i : ι`, the auxiliary
martingale-noise averaging sequence `W n ω i` forms a Robbins–Siegmund almost-supermartingale
quadruple under squaring and converges to `0` almost surely whenever
`∑ n, α n ω i = ∞` and `∑ n, α n ω i ^ 2 < ∞`. -/
theorem asyncNoiseAvg_ae_tendsto_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {ι : Type*}
    {α w : ℕ → Ω → (ι → ℝ)}
    (hα_meas : StronglyAdapted ℱ α)
    (hw_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (w n))
    (hα₀ : ∀ n ω i, 0 ≤ α n ω i) (hα₁ : ∀ n ω i, α n ω i ≤ 1)
    {M_w : ℝ} (hMw : 0 ≤ M_w) (hw_bdd : ∀ n ω i, |w n ω i| ≤ M_w)
    (hw_mean : ∀ n i, μ[(fun ω ↦ w n ω i) | ℱ n] =ᵐ[μ] 0) (i : ι) :
    ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω i ^ 2) → ¬ Summable (fun n ↦ α n ω i) →
      Tendsto (fun n ↦ asyncNoiseAvg (fun k ↦ α k ω) (fun k ↦ w k ω) n i) atTop (𝓝 0) := by
  let a : ℕ → Ω → ℝ := fun n ω ↦ α n ω i
  let η : ℕ → Ω → ℝ := fun n ω ↦ w n ω i
  let W : ℕ → Ω → ℝ := fun n ω ↦ asyncNoiseAvg (fun k ↦ α k ω) (fun k ↦ w k ω) n i
  let V : ℕ → Ω → ℝ := fun n ω ↦ W n ω ^ 2
  let D : ℕ → Ω → ℝ := fun n ω ↦ a n ω * W n ω ^ 2
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ M_w ^ 2 * a n ω ^ 2
  have ha_sm : ∀ n, StronglyMeasurable[ℱ n] (a n) := fun n ↦
    (continuous_apply i).comp_stronglyMeasurable (hα_meas n)
  have hη_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (η n) := fun n ↦
    (continuous_apply i).comp_stronglyMeasurable (hw_meas n)
  have hW_sm : ∀ n, StronglyMeasurable[ℱ n] (W n) := fun n ↦ by
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ k ih =>
      have heq : W (k + 1) = fun ω ↦ (1 - a k ω) * W k ω + a k ω * η k ω := rfl
      rw [heq]
      exact ((stronglyMeasurable_const.sub ((ha_sm k).mono (ℱ.mono k.le_succ))).mul
        (ih.mono (ℱ.mono k.le_succ))).add (((ha_sm k).mono (ℱ.mono k.le_succ)).mul (hη_sm k))
  have hV_sm : ∀ n, StronglyMeasurable[ℱ n] (V n) := fun n ↦ (hW_sm n).pow 2
  have hD_sm : ∀ n, StronglyMeasurable[ℱ n] (D n) := fun n ↦ (ha_sm n).mul (hV_sm n)
  have hξ_sm : ∀ n, StronglyMeasurable[ℱ n] (ξ n) := fun n ↦
    stronglyMeasurable_const.mul ((ha_sm n).pow 2)
  have hW_bdd : ∀ n ω, |W n ω| ≤ M_w := fun n ω ↦
    abs_asyncNoiseAvg_le (fun k ↦ α k ω) (fun k ↦ w k ω)
      (fun k j ↦ hα₀ k ω j) (fun k j ↦ hα₁ k ω j) hMw (fun k j ↦ hw_bdd k ω j) n i
  have hV_bdd : ∀ n ω, |V n ω| ≤ M_w ^ 2 := fun n ω ↦ by
    rw [abs_of_nonneg (sq_nonneg (W n ω)), ← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (W n ω), hW_bdd n ω]) (hW_bdd n ω)
  have hV_int : ∀ n, Integrable (V n) μ := fun n ↦
    integrable_of_stronglyMeasurable_abs_le (ℱ n) (ℱ.le n) (hV_sm n) (hV_bdd n)
  have hcond : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + 0) * V n ω - D n ω + ξ n ω := by
    intro n
    let T₁ : Ω → ℝ := fun ω ↦ (1 - a n ω) ^ 2 * V n ω
    let Z : Ω → ℝ := fun ω ↦ 2 * (1 - a n ω) * a n ω * W n ω
    let T₂ : Ω → ℝ := fun ω ↦ Z ω * η n ω
    let T₃ : Ω → ℝ := fun ω ↦ a n ω ^ 2 * η n ω ^ 2
    have hV_split : V (n + 1) = (T₁ + T₂) + T₃ := by
      ext ω
      have hWsucc : W (n + 1) ω = (1 - a n ω) * W n ω + a n ω * η n ω := rfl
      simp only [V, Pi.add_apply, T₁, T₂, T₃, Z]
      rw [hWsucc]
      ring
    have h1a_bdd : ∀ ω, |1 - a n ω| ≤ 1 := fun ω ↦ abs_le.mpr
      ⟨by linarith [hα₁ n ω i], by linarith [hα₀ n ω i]⟩
    have ha_bdd : ∀ ω, |a n ω| ≤ 1 := fun ω ↦ abs_le.mpr
      ⟨by linarith [hα₀ n ω i], hα₁ n ω i⟩
    have hT₁_sm : StronglyMeasurable[ℱ n] T₁ :=
      ((stronglyMeasurable_const.sub (ha_sm n)).pow 2).mul (hV_sm n)
    have hT₁_int : Integrable T₁ μ := by
      refine integrable_of_stronglyMeasurable_abs_le (ℱ n) (ℱ.le n) hT₁_sm (C := M_w ^ 2)
        fun ω ↦ ?_
      rw [abs_mul, abs_pow]
      have h1a_sq : |1 - a n ω| ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (1 - a n ω), h1a_bdd ω]) (h1a_bdd ω)
      calc |1 - a n ω| ^ 2 * |V n ω|
          ≤ 1 ^ 2 * M_w ^ 2 :=
            mul_le_mul h1a_sq (hV_bdd n ω) (abs_nonneg _) (by norm_num)
        _ = M_w ^ 2 := by ring
    have hZ_sm : StronglyMeasurable[ℱ n] Z :=
      (((stronglyMeasurable_const.mul (stronglyMeasurable_const.sub (ha_sm n))).mul
        (ha_sm n)).mul (hW_sm n))
    have hT₂_sm : StronglyMeasurable[ℱ (n + 1)] T₂ :=
      (hZ_sm.mono (ℱ.mono n.le_succ)).mul (hη_sm n)
    have hT₂_int : Integrable T₂ μ := by
      refine integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1)) hT₂_sm
        (C := 2 * M_w * M_w) fun ω ↦ ?_
      simp only [T₂, Z, abs_mul]
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2]
      calc 2 * |1 - a n ω| * |a n ω| * |W n ω| * |η n ω|
          ≤ 2 * 1 * 1 * M_w * M_w := by
            gcongr
            · exact h1a_bdd ω
            · exact ha_bdd ω
            · exact hW_bdd n ω
            · exact hw_bdd n ω i
        _ = 2 * M_w * M_w := by ring
    have hη_int : Integrable (η n) μ :=
      integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1))
        (hη_sm n) (hw_bdd n · i)
    have hT₃_sm : StronglyMeasurable[ℱ (n + 1)] T₃ :=
      (((ha_sm n).mono (ℱ.mono n.le_succ)).pow 2).mul ((hη_sm n).pow 2)
    have hη_sq_bdd : ∀ ω, |η n ω ^ 2| ≤ M_w ^ 2 := fun ω ↦ by
      rw [abs_of_nonneg (sq_nonneg (η n ω)), ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg (η n ω), hw_bdd n ω i]) (hw_bdd n ω i)
    have hT₃_int : Integrable T₃ μ := by
      refine integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1)) hT₃_sm
        (C := M_w ^ 2) fun ω ↦ ?_
      rw [abs_mul, abs_pow]
      have ha_sq : |a n ω| ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (a n ω), ha_bdd ω]) (ha_bdd ω)
      calc |a n ω| ^ 2 * |η n ω ^ 2|
          ≤ 1 ^ 2 * M_w ^ 2 :=
            mul_le_mul ha_sq (hη_sq_bdd ω) (abs_nonneg _) (by norm_num)
        _ = M_w ^ 2 := by ring
    have hξ_int : Integrable (ξ n) μ := by
      refine integrable_of_stronglyMeasurable_abs_le (ℱ n) (ℱ.le n) (hξ_sm n) (C := M_w ^ 2)
        fun ω ↦ ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg M_w), abs_pow]
      calc M_w ^ 2 * |a n ω| ^ 2
          ≤ M_w ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [abs_nonneg (a n ω), ha_bdd ω]) (ha_bdd ω)) (sq_nonneg M_w)
        _ = M_w ^ 2 := by ring
    have hT₁_cond : μ[T₁ | ℱ n] = T₁ :=
      condExp_of_stronglyMeasurable (ℱ.le n) hT₁_sm hT₁_int
    have hT₂_cond : μ[T₂ | ℱ n] =ᵐ[μ] 0 := by
      have hpull : μ[T₂ | ℱ n] =ᵐ[μ] fun ω ↦ Z ω * μ[η n | ℱ n] ω :=
        condExp_mul_of_stronglyMeasurable_left hZ_sm hT₂_int hη_int
      filter_upwards [hpull, hw_mean n i] with ω hpullω hmeanω
      simp only [Pi.zero_apply] at hmeanω ⊢
      rw [hpullω, hmeanω, mul_zero]
    have hT₃_le : T₃ ≤ᵐ[μ] ξ n := ae_of_all _ fun ω ↦ by
      have hsq : η n ω ^ 2 ≤ M_w ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (η n ω), hw_bdd n ω i]) (hw_bdd n ω i)
      calc T₃ ω = a n ω ^ 2 * η n ω ^ 2 := rfl
        _ ≤ a n ω ^ 2 * M_w ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = ξ n ω := by ring
    have hT₃_cond : μ[T₃ | ℱ n] ≤ᵐ[μ] ξ n := by
      have hcm := condExp_mono (m := ℱ n) hT₃_int hξ_int hT₃_le
      rwa [condExp_of_stronglyMeasurable (ℱ.le n) (hξ_sm n) hξ_int] at hcm
    have hadd1 : μ[(T₁ + T₂) + T₃ | ℱ n] =ᵐ[μ] μ[T₁ + T₂ | ℱ n] + μ[T₃ | ℱ n] :=
      condExp_add (hT₁_int.add hT₂_int) hT₃_int (ℱ n)
    have hadd2 : μ[T₁ + T₂ | ℱ n] =ᵐ[μ] μ[T₁ | ℱ n] + μ[T₂ | ℱ n] :=
      condExp_add hT₁_int hT₂_int (ℱ n)
    rw [hV_split]
    filter_upwards [hadd1, hadd2, hT₂_cond, hT₃_cond] with ω ha1 ha2 ht2 ht3
    simp only [Pi.add_apply, Pi.zero_apply] at ha1 ha2 ht2 ht3 ⊢
    rw [ha1, ha2, hT₁_cond, ht2, add_zero]
    have hquad : (1 - a n ω) ^ 2 * V n ω ≤ (1 - a n ω) * V n ω := by
      have ha0 : 0 ≤ a n ω := hα₀ n ω i
      have ha1 : a n ω ≤ 1 := hα₁ n ω i
      have hdiff : (1 - a n ω) - (1 - a n ω) ^ 2 = a n ω * (1 - a n ω) := by ring
      have hle : (1 - a n ω) ^ 2 ≤ 1 - a n ω :=
        sub_nonneg.mp (hdiff ▸ mul_nonneg ha0 (sub_nonneg.mpr ha1))
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    calc T₁ ω + μ[T₃ | ℱ n] ω
        ≤ (1 - a n ω) ^ 2 * V n ω + ξ n ω := add_le_add le_rfl ht3
      _ ≤ (1 - a n ω) * V n ω + ξ n ω := add_le_add hquad le_rfl
      _ = (1 + 0) * V n ω - D n ω + ξ n ω := by
          dsimp [D, ξ]
          ring
  have hasm : MeasureTheory.IsAlmostSupermartingale V 0 D ξ ℱ μ :=
    isAlmostSupermartingale_iff.mpr
      ⟨hV_sm, stronglyAdapted_zero ℝ ℱ, hD_sm, hξ_sm, hV_int,
        fun n ↦ ae_of_all _ fun ω ↦ sq_nonneg (W n ω),
        fun _ ↦ EventuallyLE.rfl,
        fun n ↦ ae_of_all _ fun ω ↦ mul_nonneg (hα₀ n ω i) (sq_nonneg (W n ω)),
        fun n ↦ ae_of_all _ fun ω ↦ mul_nonneg (sq_nonneg M_w) (sq_nonneg (a n ω)),
        hcond⟩
  filter_upwards [hasm.ae_summable_and_exists_tendsto_on_event] with ω hω ha_sq ha_ns
  have hξ_sum : Summable (fun n ↦ ξ n ω) := ha_sq.mul_left (M_w ^ 2)
  obtain ⟨hD_sum, v, hv₀, hv_tendsto⟩ := hω summable_zero hξ_sum
  have hv_eq_zero : v = 0 := by
    by_contra hv_ne
    have hv_pos : 0 < v := lt_of_le_of_ne hv₀ (Ne.symm hv_ne)
    obtain ⟨N, hN⟩ :=
      (eventually_atTop.mp (hv_tendsto.eventually (Ici_mem_nhds (half_lt_self hv_pos))))
    have hshift_sum : Summable (fun k : ℕ ↦ a (k + N) ω) := by
      have hD_shift : Summable (fun k : ℕ ↦ D (k + N) ω) :=
        (summable_nat_add_iff N).mpr hD_sum
      have hscaled : Summable (fun k : ℕ ↦ (v / 2) * a (k + N) ω) := by
        refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (half_pos hv_pos).le (hα₀ _ ω i))
          (fun k ↦ ?_) hD_shift
        dsimp [D, V]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hN (k + N) (Nat.le_add_left N k)) (hα₀ _ ω i)
      exact (hscaled.mul_left (v / 2)⁻¹).congr fun k ↦
        inv_mul_cancel_left₀ (half_pos hv_pos).ne' (a (k + N) ω)
    exact ha_ns ((summable_nat_add_iff N).mp hshift_sum)
  rw [hv_eq_zero] at hv_tendsto
  have habs_tendsto : Tendsto (fun n ↦ |W n ω|) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ √(W n ω ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp hv_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq_eq_abs (W n ω)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_tendsto

/-- **General asynchronous stochastic contraction convergence (Jaakkola–Jordan–Singh)**:
on a filtered probability space $(\Omega, \mathcal{F}, (\mathcal{F}_n)_{n \in \mathbb{N}}, \mu)$,
let $\iota$ be a finite index type and $T : \mathbb{R}^\iota \to \mathbb{R}^\iota$ be a
supremum-norm $\gamma$-contraction with $0 \le \gamma < 1$ and fixed point $x^*$. Suppose the
iterates $X_n : \Omega \to \mathbb{R}^\iota$ evolve asynchronously by
$$X_{n+1}(\omega, i) = (1 - \alpha_n(\omega, i)) X_n(\omega, i)
  + \alpha_n(\omega, i) \bigl((T X_n(\omega))(i) + w_n(\omega, i)\bigr)$$
where $X_n$ and $\alpha_n$ are $\mathcal{F}_n$-adapted, $w_n$ is $\mathcal{F}_{n+1}$-measurable,
$0 \le \alpha_n(\omega, i) \le 1$, $|w_n(\omega, i)| \le M_w$,
$\mathbb{E}_\mu[w_n(\cdot, i) \mid \mathcal{F}_n] = 0$ a.s., and for every $i \in \iota$ the
learning rates satisfy $\sum_{n=0}^\infty \alpha_n(\omega, i) = \infty$ and
$\sum_{n=0}^\infty \alpha_n(\omega, i)^2 < \infty$ a.s. Then
$X_n(\omega) \to x^*$ in supremum norm as $n \to \infty$ for $\mu$-almost every $\omega$. -/
theorem stochastic_contraction_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {ι : Type*} [Fintype ι]
    {T : (ι → ℝ) → (ι → ℝ)} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hT : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) T)
    {X α w : ℕ → Ω → (ι → ℝ)}
    (hα_meas : StronglyAdapted ℱ α)
    (hw_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (w n))
    (hX : ∀ n ω i,
      X (n + 1) ω i = (1 - α n ω i) * X n ω i + α n ω i * (T (X n ω) i + w n ω i))
    (hα₀ : ∀ n ω i, 0 ≤ α n ω i) (hα₁ : ∀ n ω i, α n ω i ≤ 1)
    {M_w : ℝ} (hw_bdd : ∀ n ω i, |w n ω i| ≤ M_w)
    (hw_mean : ∀ n i, μ[(fun ω ↦ w n ω i) | ℱ n] =ᵐ[μ] 0)
    (hα_ns : ∀ i, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω i))
    (hα_sq : ∀ i, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω i ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (hT.fixedPoint T)) := by
  rcases isEmpty_or_nonempty ι with h_empty | h_nonempty
  · refine ae_of_all _ fun ω ↦ ?_
    have hX_eq : (fun n ↦ X n ω) = fun _ ↦ hT.fixedPoint T :=
      funext fun n ↦ funext fun i ↦ h_empty.elim i
    rw [hX_eq]
    exact tendsto_const_nhds
  obtain ⟨ω₀, _⟩ := (ae_of_all μ fun _ ↦ True.intro).exists
  let i₀ : ι := Classical.arbitrary ι
  have hMw : 0 ≤ M_w := (abs_nonneg (w 0 ω₀ i₀)).trans (hw_bdd 0 ω₀ i₀)
  have hW_ae : ∀ i : ι, ∀ᵐ ω ∂μ,
      Summable (fun n ↦ α n ω i ^ 2) → ¬ Summable (fun n ↦ α n ω i) →
      Tendsto (fun n ↦ asyncNoiseAvg (fun k ↦ α k ω) (fun k ↦ w k ω) n i) atTop (𝓝 0) :=
    asyncNoiseAvg_ae_tendsto_zero hα_meas hw_meas hα₀ hα₁ hMw hw_bdd hw_mean
  let xstar : ι → ℝ := hT.fixedPoint T
  have hxstar_fp : T xstar = xstar := hT.fixedPoint_isFixedPt
  let Ttilde : (ι → ℝ) → (ι → ℝ) := fun y ↦ T (y + xstar) - xstar
  have hTtilde : ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) Ttilde := by
    refine ⟨hT.1, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    dsimp [Ttilde]
    rw [dist_sub_right]
    exact (hT.2.dist_le_mul (y₁ + xstar) (y₂ + xstar)).trans_eq (by rw [dist_add_right])
  have hTtilde_fp : hTtilde.fixedPoint Ttilde = 0 := by
    symm
    refine hTtilde.fixedPoint_unique ?_
    change T (0 + xstar) - xstar = 0
    rw [zero_add, hxstar_fp, sub_self]
  filter_upwards [ae_all_iff.mpr hW_ae, ae_all_iff.mpr hα_ns, ae_all_iff.mpr hα_sq] with
    ω hWω hnsω hsqω
  let Wω : ℕ → ι → ℝ := fun n i ↦ asyncNoiseAvg (fun k ↦ α k ω) (fun k ↦ w k ω) n i
  have hW_lim : Tendsto Wω atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    exact hWω i (hsqω i) (hnsω i)
  let Yω : ℕ → ι → ℝ := fun n i ↦ X n ω i - xstar i - Wω n i
  let wtildeω : ℕ → ι → ℝ := fun n i ↦ T (X n ω) i - T (Yω n + xstar) i
  have hY_rec : ∀ n i,
      Yω (n + 1) i =
        (1 - α n ω i) * Yω n i + α n ω i * (Ttilde (Yω n) i + wtildeω n i) := by
    intro n i
    have hW_step : Wω (n + 1) i = (1 - α n ω i) * Wω n i + α n ω i * w n ω i := rfl
    have hX_step := hX n ω i
    have hTt : Ttilde (Yω n) i = T (Yω n + xstar) i - xstar i := rfl
    dsimp only [Yω, wtildeω] at hTt ⊢
    rw [hX_step, hW_step, hTt]
    ring
  have hwtilde_lim : ∀ i : ι, Tendsto (fun n ↦ wtildeω n i) atTop (𝓝 0) := by
    intro i
    have hnorm_lim : Tendsto (fun n ↦ γ * ‖Wω n‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hW_lim).const_mul γ
    refine squeeze_zero_norm (fun n ↦ ?_) hnorm_lim
    rw [Real.norm_eq_abs]
    have hdiff : X n ω - (Yω n + xstar) = Wω n := by
      ext j
      simp [Yω]
      ring
    calc |T (X n ω) i - T (Yω n + xstar) i|
        ≤ ‖T (X n ω) - T (Yω n + xstar)‖ := norm_pi_apply_le (T (X n ω) - T (Yω n + xstar)) i
      _ ≤ γ * ‖X n ω - (Yω n + xstar)‖ :=
          contractingWith_norm_sub_le hγ₀ hT (X n ω) (Yω n + xstar)
      _ = γ * ‖Wω n‖ := by rw [hdiff]
  have hY_lim : Tendsto Yω atTop (𝓝 0) := by
    have hconv := detAsyncContraction_tendsto hγ₀ hTtilde hY_rec
      (fun n i ↦ hα₀ n ω i) (fun n i ↦ hα₁ n ω i) hnsω hwtilde_lim
    rwa [hTtilde_fp] at hconv
  have hX_eq : (fun n ↦ X n ω) = fun n ↦ Yω n + xstar + Wω n := by
    ext n i
    simp [Yω]
    ring
  rw [hX_eq]
  simpa only [zero_add, add_zero] using (hY_lim.add tendsto_const_nhds).add hW_lim

end StochasticContractionConvergence

/-! ### Classical Finite-MDP Asynchronous Q-Learning -/

section ClassicalMDPQLearning

private lemma finset_sup'_add_const {ι : Type*} (t : Finset ι) (ht : t.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    t.sup' ht (fun i ↦ f i + c) = t.sup' ht f + c :=
  (Finset.sup'_add t f c ht).symm

private lemma pmf_toReal_sum_one {S : Type*} [Fintype S] (p : PMF S) :
    ∑ s' : S, (p s').toReal = 1 := by
  have htsum : ∑' s' : S, (p s' : ℝ≥0∞) = 1 := p.tsum_coe
  rw [tsum_fintype] at htsum
  have hreal : (∑ s' : S, (p s' : ℝ≥0∞)).toReal = ∑ s' : S, (p s').toReal :=
    ENNReal.toReal_sum fun s' _ ↦ p.apply_ne_top s'
  rw [← hreal, htsum, ENNReal.toReal_one]

/-- Optimal $Q$-Bellman operator for a discounted finite Markov decision process with transition
kernel $P : S \to A \to \mathrm{PMF}(S)$, reward function $r : S \to A \to \mathbb{R}$, and
discount factor $\gamma \in \mathbb{R}$:
$$(T^* q)(s, a) = r(s, a) + \gamma \sum_{s' \in S} P(s, a)(s') \max_{a' \in A} q(s', a').$$ -/
def mdpQBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ)
    (q : S × A → ℝ) (sa : S × A) : ℝ :=
  r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a'))

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mdpQBellmanOp`. -/
lemma mdpQBellmanOp_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (q : S × A → ℝ) :
    mdpQBellmanOp P r γ q = fun sa ↦ r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a')) := (rfl)

/-- Pointwise evaluation formula for `PaperLib.ProbabilityTheory.mdpQBellmanOp`. -/
@[simp, grind =]
lemma mdpQBellmanOp_apply {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (q : S × A → ℝ) (sa : S × A) :
    mdpQBellmanOp P r γ q sa = r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal *
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a')) := (rfl)

/-- For $\gamma \ge 0$, `mdpQBellmanOp` is monotone in $q$. -/
theorem mdpQBellmanOp_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    Monotone (mdpQBellmanOp P r γ) := by
  intro q₁ q₂ hq sa
  rw [mdpQBellmanOp_apply, mdpQBellmanOp_apply]
  have hsum : ∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q₁ (s', a')) ≤
      ∑ s' : S, (P sa.1 sa.2 s').toReal *
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q₂ (s', a')) :=
    Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (Finset.sup'_mono_fun fun a' _ ↦ hq (s', a'))
        ENNReal.toReal_nonneg
  exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hγ₀) _

/-- Constant-shift equivariance for `mdpQBellmanOp`. -/
theorem mdpQBellmanOp_add_const {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) (γ : ℝ) (q : S × A → ℝ) (c : ℝ) :
    mdpQBellmanOp P r γ (q + Function.const (S × A) c) =
      mdpQBellmanOp P r γ q + Function.const (S × A) (γ * c) := by
  ext sa
  simp only [mdpQBellmanOp_apply, Pi.add_apply, Function.const_apply]
  have hsup : ∀ s' : S,
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a') + c) =
        Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a')) + c :=
    fun s' ↦ finset_sup'_add_const Finset.univ Finset.univ_nonempty (fun a' ↦ q (s', a')) c
  simp_rw [hsup, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    pmf_toReal_sum_one (P sa.1 sa.2), one_mul]
  ring

/-- Supremum-norm Lipschitz bound for `mdpQBellmanOp`. -/
theorem norm_mdpQBellmanOp_sub_le {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (q₁ q₂ : S × A → ℝ) :
    ‖mdpQBellmanOp P r γ q₁ - mdpQBellmanOp P r γ q₂‖ ≤ γ * ‖q₁ - q₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (q₁ - q₂)))).mpr fun sa ↦ ?_
  have h12 : q₁ ≤ q₂ + Function.const (S × A) ‖q₁ - q₂‖ := fun sa' ↦ by
    have hn : |q₁ sa' - q₂ sa'| ≤ ‖q₁ - q₂‖ := norm_pi_apply_le (q₁ - q₂) sa'
    rw [Pi.add_apply, Function.const_apply]
    linarith [le_abs_self (q₁ sa' - q₂ sa')]
  have h21 : q₂ ≤ q₁ + Function.const (S × A) ‖q₁ - q₂‖ := fun sa' ↦ by
    have hn : |q₁ sa' - q₂ sa'| ≤ ‖q₁ - q₂‖ := norm_pi_apply_le (q₁ - q₂) sa'
    rw [Pi.add_apply, Function.const_apply]
    linarith [neg_le_abs (q₁ sa' - q₂ sa')]
  have hup := mdpQBellmanOp_mono P r hγ₀ h12 sa
  have hlo := mdpQBellmanOp_mono P r hγ₀ h21 sa
  rw [mdpQBellmanOp_add_const, Pi.add_apply, Function.const_apply] at hup hlo
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For $0 \le \gamma < 1$, `mdpQBellmanOp P r γ` is a supremum-norm $\gamma$-contraction on
$S \times A \to \mathbb{R}$. -/
theorem contractingWith_mdpQBellmanOp {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith (⟨γ, hγ₀⟩ : ℝ≥0) (mdpQBellmanOp P r γ) := by
  refine ⟨Subtype.mk_lt_mk.mpr hγ₁, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩
  change dist (mdpQBellmanOp P r γ q₁) (mdpQBellmanOp P r γ q₂) ≤ γ * dist q₁ q₂
  simpa only [dist_eq_norm] using norm_mdpQBellmanOp_sub_le P r hγ₀ q₁ q₂

/-- Unique optimal $Q$-value function $q^* : S \times A \to \mathbb{R}$ for a discounted finite MDP
with $0 \le \gamma < 1$. -/
def mdpOptQValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    S × A → ℝ :=
  (contractingWith_mdpQBellmanOp P r hγ₀ hγ₁).fixedPoint (mdpQBellmanOp P r γ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.mdpOptQValue`. -/
lemma mdpOptQValue_def {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpOptQValue P r hγ₀ hγ₁ =
      (contractingWith_mdpQBellmanOp P r hγ₀ hγ₁).fixedPoint (mdpQBellmanOp P r γ) := (rfl)

/-- Bellman optimality fixed-point equation for `mdpOptQValue`. -/
@[simp, grind =]
theorem mdpQBellmanOp_mdpOptQValue {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    mdpQBellmanOp P r γ (mdpOptQValue P r hγ₀ hγ₁) = mdpOptQValue P r hγ₀ hγ₁ :=
  (contractingWith_mdpQBellmanOp P r hγ₀ hγ₁).fixedPoint_isFixedPt

/-- Fixed-point uniqueness for `mdpOptQValue`. -/
theorem mdpOptQValue_unique {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q : S × A → ℝ} (hq : mdpQBellmanOp P r γ q = q) :
    q = mdpOptQValue P r hγ₀ hγ₁ :=
  (contractingWith_mdpQBellmanOp P r hγ₀ hγ₁).fixedPoint_unique hq

private lemma finset_stronglyMeasurable_sum_fun {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    (t : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ t, StronglyMeasurable[m₀] (f i)) :
    StronglyMeasurable[m₀] (fun ω ↦ ∑ i ∈ t, f i ω) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact stronglyMeasurable_const
  | @insert i t hi ih =>
    have heq : (fun ω ↦ ∑ x ∈ insert i t, f x ω) = fun ω ↦ f i ω + ∑ x ∈ t, f x ω := by
      ext ω
      exact Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma stronglyMeasurable_pi_fun_aux {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    (f : Ω → ι → ℝ) (hf : ∀ i, StronglyMeasurable (fun ω ↦ f ω i)) :
    StronglyMeasurable f :=
  (measurable_pi_iff.mpr fun i ↦ (hf i).measurable).stronglyMeasurable

private lemma stronglyMeasurable_pi_fun {Ω ι : Type*} (m₀ : MeasurableSpace Ω) [Finite ι]
    (f : Ω → ι → ℝ) (hf : ∀ i, StronglyMeasurable[m₀] (fun ω ↦ f ω i)) :
    StronglyMeasurable[m₀] f :=
  @stronglyMeasurable_pi_fun_aux Ω ι m₀ _ f hf

private lemma eval_discrete_eq_sum {Ω S : Type*} [Fintype S] (f : Ω → S) (g : S → Ω → ℝ) (ω : Ω) :
    g (f ω) ω = ∑ s' : S, Set.indicator {ω' : Ω | f ω' = s'} (fun _ ↦ (1 : ℝ)) ω * g s' ω := by
  classical
  symm
  rw [Finset.sum_eq_single (f ω)]
  · simp
  · intro s' _ hs'
    have hnot : ω ∉ {ω' : Ω | f ω' = s'} := fun hmem ↦ hs' hmem.symm
    rw [Set.indicator_of_notMem hnot, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (f ω)) hmem

private lemma condExp_eval_discrete_ae_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {n : ℕ} {S' : Ω → S} (hS' : Measurable[ℱ (n + 1)] S')
    {V : S → Ω → ℝ} (hV_sm : ∀ s', StronglyMeasurable[ℱ n] (V s'))
    {M : ℝ} (hV_bdd : ∀ s' ω, |V s' ω| ≤ M)
    {p : S → ℝ}
    (hP_law : ∀ s',
      μ[Set.indicator {ω | S' ω = s'} (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ] fun _ ↦ p s') :
    μ[fun ω ↦ V (S' ω) ω | ℱ n] =ᵐ[μ] fun ω ↦ ∑ s' : S, p s' * V s' ω := by
  classical
  let ind : S → Ω → ℝ := fun s' ↦
    Set.indicator {ω | S' ω = s'} (fun _ ↦ (1 : ℝ))
  let term : S → Ω → ℝ := fun s' ω ↦ ind s' ω * V s' ω
  have hind_sm : ∀ s', StronglyMeasurable[ℱ (n + 1)] (ind s') := fun s' ↦
    stronglyMeasurable_const.indicator (hS' (MeasurableSet.singleton s'))
  have hind_bdd : ∀ s' ω, |ind s' ω| ≤ 1 := by
    intro s' ω
    dsimp [ind]
    by_cases hmem : ω ∈ {ω' : Ω | S' ω' = s'}
    · rw [Set.indicator_of_mem hmem, abs_one]
    · rw [Set.indicator_of_notMem hmem, abs_zero]
      exact zero_le_one
  have hind_int : ∀ s', Integrable (ind s') μ := fun s' ↦
    integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1))
      (hind_sm s') (hind_bdd s')
  have hdecomp : (fun ω ↦ V (S' ω) ω) = fun ω ↦ ∑ s' : S, term s' ω := by
    ext ω
    exact eval_discrete_eq_sum S' V ω
  have hterm_sm : ∀ s', StronglyMeasurable[ℱ (n + 1)] (term s') := fun s' ↦
    (hind_sm s').mul ((hV_sm s').mono (ℱ.mono n.le_succ))
  have hterm_bdd : ∀ s' ω, |term s' ω| ≤ max M 0 := by
    intro s' ω
    dsimp [term, ind]
    by_cases hmem : ω ∈ {ω' : Ω | S' ω' = s'}
    · rw [Set.indicator_of_mem hmem, one_mul]
      exact (hV_bdd s' ω).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hmem, zero_mul, abs_zero]
      exact le_max_right _ _
  have hterm_int : ∀ s', Integrable (term s') μ := fun s' ↦
    integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1))
      (hterm_sm s') (hterm_bdd s')
  have hterm_cond : ∀ s', μ[term s' | ℱ n] =ᵐ[μ] fun ω ↦ p s' * V s' ω := by
    intro s'
    have hpull : μ[term s' | ℱ n] =ᵐ[μ] fun ω ↦ μ[ind s' | ℱ n] ω * V s' ω :=
      condExp_mul_of_stronglyMeasurable_right (hV_sm s') (hterm_int s') (hind_int s')
    filter_upwards [hpull, hP_law s'] with ω hp hl
    rw [hp, hl]
  have hsum_cond : ∀ t : Finset S,
      (μ[fun ω ↦ ∑ s' ∈ t, term s' ω | ℱ n] =ᵐ[μ] fun ω ↦ ∑ s' ∈ t, p s' * V s' ω) ∧
        Integrable (fun ω ↦ ∑ s' ∈ t, term s' ω) μ := by
    intro t
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      have hz : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
      refine ⟨?_, integrable_zero Ω ℝ μ⟩
      rw [hz, condExp_zero]
    | @insert s' t hs' ih =>
      have hins_fn : (fun ω ↦ ∑ x ∈ insert s' t, term x ω) =
          term s' + fun ω ↦ ∑ x ∈ t, term x ω := by
        ext ω
        exact Finset.sum_insert hs'
      have hint_ins : Integrable (fun ω ↦ ∑ x ∈ insert s' t, term x ω) μ := by
        rw [hins_fn]
        exact (hterm_int s').add ih.2
      refine ⟨?_, hint_ins⟩
      rw [hins_fn]
      filter_upwards [condExp_add (hterm_int s') ih.2 (ℱ n), hterm_cond s', ih.1] with
        ω hadd h1 h2
      simp only [Pi.add_apply] at hadd ⊢
      rw [hadd, h1, h2, Finset.sum_insert hs']
  rw [hdecomp]
  exact (hsum_cond Finset.univ).1

/-- **Watkins–Dayan asynchronous Q-learning convergence theorem**: on a filtered probability
space $(\Omega, \mathcal{F}, (\mathcal{F}_n)_{n \in \mathbb{N}}, \mu)$ for a finite discounted
MDP $(S, A, P, r, \gamma)$ with $0 \le \gamma < 1$, suppose the asynchronous Q-learning
iterates $Q_n : \Omega \to S \times A \to \mathbb{R}$ evolve by
$$Q_{n+1}(s, a) = (1 - \alpha_n(s, a)) Q_n(s, a) + \alpha_n(s, a)\bigl(R_n(s, a)
  + \gamma \max_{a' \in A} Q_n(S'_n(s, a), a')\bigr)$$
with bounded initial Q-table $\|Q_0\|_\infty \le Q_{\max}$, $\mathcal{F}_n$-adapted Q-tables
$Q_n$ and learning rates $\alpha_n(s, a) \in [0, 1]$, $\mathcal{F}_{n+1}$-measurable reward
samples $R_n(s, a)$ bounded by $|R_n(s, a)| \le R_{\max}$, $\mathcal{F}_{n+1}$-measurable
next-state samples $S'_n(s, a) \in S$ having conditional transition law
$\mu[\mathbf{1}_{\{S'_n(s, a) = s'\}} \mid \mathcal{F}_n] = P(s, a)(s')$ a.s. and conditional mean
reward $\mu[R_n(s, a) \mid \mathcal{F}_n] = r(s, a)$ a.s., and Robbins–Monro step sizes
$\sum_{n=0}^\infty \alpha_n(s, a) = \infty$ and $\sum_{n=0}^\infty \alpha_n(s, a)^2 < \infty$ a.s.
for every $(s, a) \in S \times A$. Then $Q_n \to q^*$ almost surely in supremum norm. -/
theorem watkins_qLearning_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : S → A → PMF S) (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : ℕ → Ω → S × A → ℝ} {α : ℕ → Ω → S × A → ℝ}
    {nextState : ℕ → S → A → Ω → S} {rewardSample : ℕ → S → A → Ω → ℝ}
    (hQ_meas : StronglyAdapted ℱ Q) (hα_meas : StronglyAdapted ℱ α)
    (hS'_meas : ∀ n s a, Measurable[ℱ (n + 1)] (nextState n s a))
    (hR_meas : ∀ n s a, StronglyMeasurable[ℱ (n + 1)] (rewardSample n s a))
    (hQ_upd : ∀ n ω (sa : S × A),
      Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
        α n ω sa * (rewardSample n sa.1 sa.2 ω +
          γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q n ω (nextState n sa.1 sa.2 ω, a'))))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {Q_max R_max : ℝ} (hQ₀ : ∀ ω sa, |Q 0 ω sa| ≤ Q_max)
    (hR_bdd : ∀ n s a ω, |rewardSample n s a ω| ≤ R_max)
    (hR_mean : ∀ n s a, μ[rewardSample n s a | ℱ n] =ᵐ[μ] fun _ ↦ r s a)
    (hP_law : ∀ n s a s',
      μ[Set.indicator {ω | nextState n s a ω = s'} (fun _ ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun _ ↦ (P s a s').toReal)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Q n ω) atTop (𝓝 (mdpOptQValue P r hγ₀ hγ₁)) := by
  classical
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hr_bdd : ∀ s a, |r s a| ≤ R_max := by
    intro s a
    have hR_int : Integrable (rewardSample 0 s a) μ :=
      integrable_of_stronglyMeasurable_abs_le (ℱ 1) (ℱ.le 1) (hR_meas 0 s a) (hR_bdd 0 s a)
    have hlo : μ[fun _ ↦ (-R_max : ℝ) | ℱ 0] ≤ᵐ[μ] μ[rewardSample 0 s a | ℱ 0] :=
      condExp_mono (integrable_const _) hR_int
        (ae_of_all _ fun ω ↦ (abs_le.mp (hR_bdd 0 s a ω)).1)
    have hhi : μ[rewardSample 0 s a | ℱ 0] ≤ᵐ[μ] μ[fun _ ↦ (R_max : ℝ) | ℱ 0] :=
      condExp_mono hR_int (integrable_const _)
        (ae_of_all _ fun ω ↦ (abs_le.mp (hR_bdd 0 s a ω)).2)
    rw [condExp_const (ℱ.le 0)] at hlo hhi
    have hae : ∀ᵐ _ω ∂μ, -R_max ≤ r s a ∧ r s a ≤ R_max := by
      filter_upwards [hlo, hhi, hR_mean 0 s a] with _ω h1 h2 hm
      rw [← hm]
      exact ⟨h1, h2⟩
    obtain ⟨_, hr1, hr2⟩ := hae.exists
    exact abs_le.mpr ⟨hr1, hr2⟩
  let M_Q : ℝ := max Q_max (R_max / (1 - γ))
  have hMQ_inv : R_max + γ * M_Q ≤ M_Q := by
    have hdiv : R_max / (1 - γ) ≤ M_Q := le_max_right _ _
    have hmul : R_max ≤ M_Q * (1 - γ) := (div_le_iff₀ h1γ).mp hdiv
    linarith
  have hsup_abs_le : ∀ (q : S × A → ℝ), (∀ sa, |q sa| ≤ M_Q) →
      ∀ s' : S, |Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a'))| ≤ M_Q := by
    intro q hq s'
    rw [abs_le]
    refine ⟨?_, Finset.sup'_le _ _ fun b' _ ↦ (abs_le.mp (hq (s', b'))).2⟩
    have ha₀ := Classical.arbitrary A
    have hle : q (s', ha₀) ≤ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a')) :=
      Finset.le_sup' (fun a' ↦ q (s', a')) (Finset.mem_univ ha₀)
    linarith [(abs_le.mp (hq (s', ha₀))).1]
  have hQ_bdd : ∀ n ω sa, |Q n ω sa| ≤ M_Q := by
    intro n
    induction n with
    | zero => exact fun ω sa ↦ (hQ₀ ω sa).trans (le_max_left _ _)
    | succ k ih =>
      intro ω sa
      rw [hQ_upd k ω sa]
      have hsup : |Finset.univ.sup' Finset.univ_nonempty
          (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a'))| ≤ M_Q :=
        hsup_abs_le (Q k ω) (ih ω) (nextState k sa.1 sa.2 ω)
      have htarget : |rewardSample k sa.1 sa.2 ω +
          γ * Finset.univ.sup' Finset.univ_nonempty
            (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a'))| ≤ M_Q := by
        calc |rewardSample k sa.1 sa.2 ω +
              γ * Finset.univ.sup' Finset.univ_nonempty
                (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a'))|
            ≤ |rewardSample k sa.1 sa.2 ω| +
              |γ * Finset.univ.sup' Finset.univ_nonempty
                (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a'))| := abs_add_le _ _
          _ = |rewardSample k sa.1 sa.2 ω| +
              γ * |Finset.univ.sup' Finset.univ_nonempty
                (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a'))| := by
              rw [abs_mul, abs_of_nonneg hγ₀]
          _ ≤ R_max + γ * M_Q :=
              add_le_add (hR_bdd k sa.1 sa.2 ω) (mul_le_mul_of_nonneg_left hsup hγ₀)
          _ ≤ M_Q := hMQ_inv
      have h1α : 0 ≤ 1 - α k ω sa := sub_nonneg.mpr (hα₁ k ω sa)
      calc |(1 - α k ω sa) * Q k ω sa + α k ω sa * (rewardSample k sa.1 sa.2 ω +
              γ * Finset.univ.sup' Finset.univ_nonempty
                (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a')))|
          ≤ |(1 - α k ω sa) * Q k ω sa| +
              |α k ω sa * (rewardSample k sa.1 sa.2 ω +
                γ * Finset.univ.sup' Finset.univ_nonempty
                  (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a')))| := abs_add_le _ _
        _ = (1 - α k ω sa) * |Q k ω sa| +
              α k ω sa * |rewardSample k sa.1 sa.2 ω +
                γ * Finset.univ.sup' Finset.univ_nonempty
                  (fun a' ↦ Q k ω (nextState k sa.1 sa.2 ω, a'))| := by
              rw [abs_mul, abs_mul, abs_of_nonneg h1α, abs_of_nonneg (hα₀ k ω sa)]
        _ ≤ (1 - α k ω sa) * M_Q + α k ω sa * M_Q :=
            add_le_add (mul_le_mul_of_nonneg_left (ih ω sa) h1α)
              (mul_le_mul_of_nonneg_left htarget (hα₀ k ω sa))
        _ = M_Q := by ring
  let V : ℕ → S → Ω → ℝ := fun n s' ω ↦
    Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q n ω (s', a'))
  have hV_bdd : ∀ n s' ω, |V n s' ω| ≤ M_Q := fun n s' ω ↦
    hsup_abs_le (Q n ω) (hQ_bdd n ω) s'
  have hV_sm : ∀ n s', StronglyMeasurable[ℱ n] (V n s') := by
    intro n s'
    let supMap : (S × A → ℝ) → ℝ := fun q ↦
      Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ q (s', a'))
    have hsup_cont : Continuous supMap := by
      refine continuous_iff_continuousAt.mpr fun q ↦ ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {q'} hqq' ↦ ?_⟩
      rw [dist_eq_norm] at hqq' ⊢
      have hsub1 : supMap q' ≤ supMap q + ‖q' - q‖ := by
        refine Finset.sup'_le _ _ fun b' _ ↦ ?_
        have h1 : q' (s', b') - q (s', b') ≤ ‖q' - q‖ :=
          (abs_le.mp (norm_pi_apply_le (q' - q) (s', b'))).2
        have h2 : q (s', b') ≤ supMap q :=
          Finset.le_sup' (fun a' ↦ q (s', a')) (Finset.mem_univ b')
        linarith
      have hsub2 : supMap q ≤ supMap q' + ‖q' - q‖ := by
        refine Finset.sup'_le _ _ fun b' _ ↦ ?_
        have h1 : -‖q' - q‖ ≤ q' (s', b') - q (s', b') :=
          (abs_le.mp (norm_pi_apply_le (q' - q) (s', b'))).1
        have h2 : q' (s', b') ≤ supMap q' :=
          Finset.le_sup' (fun a' ↦ q' (s', a')) (Finset.mem_univ b')
        linarith
      have habs : |supMap q' - supMap q| ≤ ‖q' - q‖ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      exact habs.trans_lt hqq'
    exact hsup_cont.comp_stronglyMeasurable (hQ_meas n)
  have hV_comp_sm : ∀ n (s : S) (a : A),
      StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ V n (nextState n s a ω) ω) := by
    intro n s a
    have heq : (fun ω ↦ V n (nextState n s a ω) ω) =
        fun ω ↦ ∑ s' : S,
          Set.indicator {ω' : Ω | nextState n s a ω' = s'} (fun _ ↦ (1 : ℝ)) ω * V n s' ω := by
      ext ω
      exact eval_discrete_eq_sum (nextState n s a) (V n) ω
    rw [heq]
    refine finset_stronglyMeasurable_sum_fun Finset.univ _ fun s' _ ↦ ?_
    exact (stronglyMeasurable_const.indicator
      ((hS'_meas n s a) (MeasurableSet.singleton s'))).mul
      ((hV_sm n s').mono (ℱ.mono n.le_succ))
  let w : ℕ → Ω → S × A → ℝ := fun n ω sa ↦
    rewardSample n sa.1 sa.2 ω + γ * V n (nextState n sa.1 sa.2 ω) ω -
      mdpQBellmanOp P r γ (Q n ω) sa
  have hw_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (w n) := by
    intro n
    refine stronglyMeasurable_pi_fun (ℱ (n + 1)) (w n) fun sa ↦ ?_
    have hbell_sm : StronglyMeasurable[ℱ (n + 1)]
        (fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa) := by
      have heq : (fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa) =
          fun ω ↦ r sa.1 sa.2 +
            γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω := rfl
      rw [heq]
      exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul
        (finset_stronglyMeasurable_sum_fun Finset.univ _ fun s' _ ↦
          stronglyMeasurable_const.mul ((hV_sm n s').mono (ℱ.mono n.le_succ))))
    exact ((hR_meas n sa.1 sa.2).add
      (stronglyMeasurable_const.mul (hV_comp_sm n sa.1 sa.2))).sub hbell_sm
  have hQ_eq : ∀ n ω (sa : S × A),
      Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
        α n ω sa * (mdpQBellmanOp P r γ (Q n ω) sa + w n ω sa) := by
    intro n ω sa
    rw [hQ_upd n ω sa]
    dsimp [w, V]
    ring
  let M_w : ℝ := 2 * (R_max + γ * M_Q)
  have hw_bdd : ∀ n ω (sa : S × A), |w n ω sa| ≤ M_w := by
    intro n ω sa
    have hbell_bdd : |mdpQBellmanOp P r γ (Q n ω) sa| ≤ R_max + γ * M_Q := by
      rw [mdpQBellmanOp_apply]
      have hsum_bdd : |∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω| ≤ M_Q := by
        calc |∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω|
            ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal * V n s' ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s' : S, (P sa.1 sa.2 s').toReal * |V n s' ω| := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * M_Q :=
              Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (hV_bdd n s' ω) ENNReal.toReal_nonneg
          _ = M_Q := by
              rw [← Finset.sum_mul, pmf_toReal_sum_one (P sa.1 sa.2), one_mul]
      calc |r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω|
          ≤ |r sa.1 sa.2| + |γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω| :=
            abs_add_le _ _
        _ = |r sa.1 sa.2| + γ * |∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω| := by
            rw [abs_mul, abs_of_nonneg hγ₀]
        _ ≤ R_max + γ * M_Q :=
            add_le_add (hr_bdd sa.1 sa.2) (mul_le_mul_of_nonneg_left hsum_bdd hγ₀)
    have h1 : |rewardSample n sa.1 sa.2 ω + γ * V n (nextState n sa.1 sa.2 ω) ω| ≤
        R_max + γ * M_Q := by
      calc |rewardSample n sa.1 sa.2 ω + γ * V n (nextState n sa.1 sa.2 ω) ω|
          ≤ |rewardSample n sa.1 sa.2 ω| + |γ * V n (nextState n sa.1 sa.2 ω) ω| :=
            abs_add_le _ _
        _ = |rewardSample n sa.1 sa.2 ω| + γ * |V n (nextState n sa.1 sa.2 ω) ω| := by
            rw [abs_mul, abs_of_nonneg hγ₀]
        _ ≤ R_max + γ * M_Q :=
            add_le_add (hR_bdd n sa.1 sa.2 ω) (mul_le_mul_of_nonneg_left (hV_bdd n _ ω) hγ₀)
    calc |w n ω sa|
        = |(rewardSample n sa.1 sa.2 ω + γ * V n (nextState n sa.1 sa.2 ω) ω) -
            mdpQBellmanOp P r γ (Q n ω) sa| := rfl
      _ ≤ |rewardSample n sa.1 sa.2 ω + γ * V n (nextState n sa.1 sa.2 ω) ω| +
            |mdpQBellmanOp P r γ (Q n ω) sa| := abs_sub _ _
      _ ≤ (R_max + γ * M_Q) + (R_max + γ * M_Q) := add_le_add h1 hbell_bdd
      _ = M_w := by ring
  have hw_mean : ∀ n (sa : S × A), μ[(fun ω ↦ w n ω sa) | ℱ n] =ᵐ[μ] 0 := by
    intro n sa
    have hV_comp_cond :
        μ[fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω | ℱ n] =ᵐ[μ]
          fun ω ↦ ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω :=
      condExp_eval_discrete_ae_eq (hS'_meas n sa.1 sa.2) (hV_sm n) (hV_bdd n)
        (hP_law n sa.1 sa.2)
    have hR_int : Integrable (rewardSample n sa.1 sa.2) μ :=
      integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1))
        (hR_meas n sa.1 sa.2) (hR_bdd n sa.1 sa.2)
    have hV_comp_int : Integrable (fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω) μ :=
      integrable_of_stronglyMeasurable_abs_le (ℱ (n + 1)) (ℱ.le (n + 1))
        (hV_comp_sm n sa.1 sa.2) fun ω ↦ hV_bdd n (nextState n sa.1 sa.2 ω) ω
    have hbell_sm : StronglyMeasurable[ℱ n]
        (fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa) := by
      have heq : (fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa) =
          fun ω ↦ r sa.1 sa.2 +
            γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω := rfl
      rw [heq]
      exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul
        (finset_stronglyMeasurable_sum_fun Finset.univ _ fun s' _ ↦
          stronglyMeasurable_const.mul (hV_sm n s')))
    have hbell_int : Integrable (fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa) μ := by
      refine integrable_of_stronglyMeasurable_abs_le (ℱ n) (ℱ.le n) hbell_sm
        (C := R_max + γ * M_Q) fun ω ↦ ?_
      rw [mdpQBellmanOp_apply]
      have hsum_bdd : |∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω| ≤ M_Q := by
        calc |∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω|
            ≤ ∑ s' : S, |(P sa.1 sa.2 s').toReal * V n s' ω| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s' : S, (P sa.1 sa.2 s').toReal * |V n s' ω| := by
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          _ ≤ ∑ s' : S, (P sa.1 sa.2 s').toReal * M_Q :=
              Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (hV_bdd n s' ω) ENNReal.toReal_nonneg
          _ = M_Q := by
              rw [← Finset.sum_mul, pmf_toReal_sum_one (P sa.1 sa.2), one_mul]
      calc |r sa.1 sa.2 + γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω|
          ≤ |r sa.1 sa.2| + γ * |∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω| := by
            simpa only [abs_mul, abs_of_nonneg hγ₀] using
              abs_add_le (r sa.1 sa.2) (γ * ∑ s' : S, (P sa.1 sa.2 s').toReal * V n s' ω)
        _ ≤ R_max + γ * M_Q :=
            add_le_add (hr_bdd sa.1 sa.2) (mul_le_mul_of_nonneg_left hsum_bdd hγ₀)
    have hw_split : (fun ω ↦ w n ω sa) =
        (rewardSample n sa.1 sa.2 + γ • fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω) -
          fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa := rfl
    have hsub : μ[(fun ω ↦ w n ω sa) | ℱ n] =ᵐ[μ]
        μ[rewardSample n sa.1 sa.2 + γ • fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω | ℱ n] -
          μ[fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa | ℱ n] := by
      rw [hw_split]
      exact condExp_sub (hR_int.add (hV_comp_int.smul γ)) hbell_int (ℱ n)
    have hadd :
        μ[rewardSample n sa.1 sa.2 + γ • fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω | ℱ n] =ᵐ[μ]
          μ[rewardSample n sa.1 sa.2 | ℱ n] +
            μ[γ • fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω | ℱ n] :=
      condExp_add hR_int (hV_comp_int.smul γ) (ℱ n)
    have hsmul : μ[γ • fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω | ℱ n] =ᵐ[μ]
        γ • μ[fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω | ℱ n] :=
      condExp_smul γ (fun ω ↦ V n (nextState n sa.1 sa.2 ω) ω) (ℱ n)
    have hbell_cond : μ[fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa | ℱ n] =
        fun ω ↦ mdpQBellmanOp P r γ (Q n ω) sa :=
      condExp_of_stronglyMeasurable (ℱ.le n) hbell_sm hbell_int
    filter_upwards [hsub, hadd, hsmul, hR_mean n sa.1 sa.2, hV_comp_cond] with
      ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at *
    have hbell_ω := congr_fun hbell_cond ω
    rw [h1, h2, h3, h4, h5, hbell_ω]
    dsimp [mdpQBellmanOp]
    ring
  rw [mdpOptQValue_def]
  exact stochastic_contraction_ae_tendsto hγ₀ (contractingWith_mdpQBellmanOp P r hγ₀ hγ₁)
    hα_meas hw_meas hQ_eq hα₀ hα₁ hw_bdd hw_mean hα_ns hα_sq

end ClassicalMDPQLearning

/-! ### Nondeterministic Upper and Lower Asynchronous Q-Learning -/

section NondeterministicQLearning

/-- Deterministic asynchronous upper Q-learning convergence for discounted nondeterministic MDPs:
for $0 \le \gamma < 1$, asynchronous updates
$q_{n+1}(s, a) = (1 - \alpha_n(s, a)) q_n(s, a)
  + \alpha_n(s, a)((\overline{T}_Q^* q_n)(s, a) + w_n(s, a))$
with $\alpha_n(s, a) \in [0, 1]$, $\sum_{n=0}^\infty \alpha_n(s, a) = \infty$, and
$w_n(s, a) \to 0$ converge in supremum norm to $\overline{q}^*$. -/
theorem ndMaxQLearning_det_tendsto {S A : Type*} [Fintype S]
    (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
    (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q α w : ℕ → (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ∀ n sa,
      q (n + 1) sa = (1 - α n sa) * q n sa +
        α n sa * (ndMaxOptQBellmanOp E hE Δ hΔ r γ (q n) sa + w n sa))
    (hα₀ : ∀ n sa, 0 ≤ α n sa) (hα₁ : ∀ n sa, α n sa ≤ 1)
    (hα_ns : ∀ sa, ¬ Summable (fun n ↦ α n sa))
    (hw : ∀ sa, Tendsto (fun n ↦ w n sa) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 (ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁)) := by
  rw [ndMaxOptQValue_def]
  exact detAsyncContraction_tendsto hγ₀
    (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hq hα₀ hα₁ hα_ns hw

/-- Deterministic asynchronous lower Q-learning convergence for discounted nondeterministic MDPs:
for $0 \le \gamma < 1$, asynchronous updates
$q_{n+1}(s, a) = (1 - \alpha_n(s, a)) q_n(s, a)
  + \alpha_n(s, a)((\underline{T}_Q^* q_n)(s, a) + w_n(s, a))$
with $\alpha_n(s, a) \in [0, 1]$, $\sum_{n=0}^\infty \alpha_n(s, a) = \infty$, and
$w_n(s, a) \to 0$ converge in supremum norm to $\underline{q}^*$. -/
theorem ndMinQLearning_det_tendsto {S A : Type*} [Fintype S]
    (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
    (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {q α w : ℕ → (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hq : ∀ n sa,
      q (n + 1) sa = (1 - α n sa) * q n sa +
        α n sa * (ndMinOptQBellmanOp E hE Δ hΔ r γ (q n) sa + w n sa))
    (hα₀ : ∀ n sa, 0 ≤ α n sa) (hα₁ : ∀ n sa, α n sa ≤ 1)
    (hα_ns : ∀ sa, ¬ Summable (fun n ↦ α n sa))
    (hw : ∀ sa, Tendsto (fun n ↦ w n sa) atTop (𝓝 0)) :
    Tendsto q atTop (𝓝 (ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁)) := by
  rw [ndMinOptQValue_def]
  exact detAsyncContraction_tendsto hγ₀
    (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁) hq hα₀ hα₁ hα_ns hw

/-- Stochastic asynchronous upper Q-learning convergence for discounted nondeterministic MDPs:
under bounded zero-conditional-mean noise and Robbins–Monro learning rates, the stochastic
upper Q-learning iterates converge almost surely in supremum norm to $\overline{q}^*$. -/
theorem ndMaxQLearning_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S A : Type*} [Fintype S]
    (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
    (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q α w : ℕ → Ω → (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hα_meas : StronglyAdapted ℱ α)
    (hw_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (w n))
    (hQ : ∀ n ω sa,
      Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
        α n ω sa * (ndMaxOptQBellmanOp E hE Δ hΔ r γ (Q n ω) sa + w n ω sa))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {M_w : ℝ} (hw_bdd : ∀ n ω sa, |w n ω sa| ≤ M_w)
    (hw_mean : ∀ n sa, μ[(fun ω ↦ w n ω sa) | ℱ n] =ᵐ[μ] 0)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Q n ω) atTop (𝓝 (ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁)) := by
  rw [ndMaxOptQValue_def]
  exact stochastic_contraction_ae_tendsto hγ₀
    (contractingWith_ndMaxOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁)
    hα_meas hw_meas hQ hα₀ hα₁ hw_bdd hw_mean hα_ns hα_sq

/-- Stochastic asynchronous lower Q-learning convergence for discounted nondeterministic MDPs:
under bounded zero-conditional-mean noise and Robbins–Monro learning rates, the stochastic
lower Q-learning iterates converge almost surely in supremum norm to $\underline{q}^*$. -/
theorem ndMinQLearning_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {S A : Type*} [Fintype S]
    (E : S → Finset A) (hE : ∀ s, (E s).Nonempty)
    (Δ : S → A → Finset S) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
    (r : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q α w : ℕ → Ω → (Σ s : S, {a : A // a ∈ E s}) → ℝ}
    (hα_meas : StronglyAdapted ℱ α)
    (hw_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (w n))
    (hQ : ∀ n ω sa,
      Q (n + 1) ω sa = (1 - α n ω sa) * Q n ω sa +
        α n ω sa * (ndMinOptQBellmanOp E hE Δ hΔ r γ (Q n ω) sa + w n ω sa))
    (hα₀ : ∀ n ω sa, 0 ≤ α n ω sa) (hα₁ : ∀ n ω sa, α n ω sa ≤ 1)
    {M_w : ℝ} (hw_bdd : ∀ n ω sa, |w n ω sa| ≤ M_w)
    (hw_mean : ∀ n sa, μ[(fun ω ↦ w n ω sa) | ℱ n] =ᵐ[μ] 0)
    (hα_ns : ∀ sa, ∀ᵐ ω ∂μ, ¬ Summable (fun n ↦ α n ω sa))
    (hα_sq : ∀ sa, ∀ᵐ ω ∂μ, Summable (fun n ↦ α n ω sa ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Q n ω) atTop (𝓝 (ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁)) := by
  rw [ndMinOptQValue_def]
  exact stochastic_contraction_ae_tendsto hγ₀
    (contractingWith_ndMinOptQBellmanOp E hE Δ hΔ r hγ₀ hγ₁)
    hα_meas hw_meas hQ hα₀ hα₁ hw_bdd hw_mean hα_ns hα_sq

private lemma finTwo_sup'_eval (f : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' f (Finset.mem_univ (0 : Fin 2)))
      (Finset.le_sup' f (Finset.mem_univ (1 : Fin 2)))

private lemma finTwo_inf'_eval (f : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  refine le_antisymm ?_ ?_
  · exact le_min
      (Finset.inf'_le f (Finset.mem_univ (0 : Fin 2)))
      (Finset.inf'_le f (Finset.mem_univ (1 : Fin 2)))
  · refine Finset.le_inf' Finset.univ_nonempty f fun i _ ↦ ?_
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma finTwo_attach_sup'_eval (g : Fin 2 → ℝ) :
    (Finset.univ : Finset (Fin 2)).attach.sup' Finset.univ_nonempty.attach (fun b ↦ g b.1) =
      max (g 0) (g 1) := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty.attach (fun b ↦ g b.1) fun ⟨b, _⟩ _ ↦ ?_
    fin_cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin 2)).attach) (fun b ↦ g b.1)
        ((Finset.univ : Finset (Fin 2)).mem_attach ⟨(0 : Fin 2), Finset.mem_univ 0⟩))
      (Finset.le_sup' (s := (Finset.univ : Finset (Fin 2)).attach) (fun b ↦ g b.1)
        ((Finset.univ : Finset (Fin 2)).mem_attach ⟨(1 : Fin 2), Finset.mem_univ 1⟩))

/-- Concrete two-state convergence and interval-separation witness on `Fin 2`: starting from zero
initialization under harmonic learning rates $\alpha_n = 1 / (n + 1)$, the deterministic upper
and lower Q-learning iterates satisfy their Bellman update recurrences, converge to
$\overline{q}^*$ and $\underline{q}^*$ respectively, and their limiting values strictly separate
$\underline{q}^*(s, a) < \overline{q}^*(s, a)$ at every enabled state-action pair. -/
theorem exists_ndMaxAndMinQLearning_tendsto_fin_two :
    ∃ (E : Fin 2 → Finset (Fin 2)) (hE : ∀ s, (E s).Nonempty)
      (Δ : Fin 2 → Fin 2 → Finset (Fin 2)) (hΔ : ∀ s, ∀ a ∈ E s, (Δ s a).Nonempty)
      (r : Fin 2 → Fin 2 → ℝ) (hγ₀ : (0 : ℝ) ≤ 1 / 2) (hγ₁ : (1 / 2 : ℝ) < 1)
      (qMax qMin : ℕ → (Σ s : Fin 2, {a : Fin 2 // a ∈ E s}) → ℝ),
      qMax 0 = 0 ∧ qMin 0 = 0 ∧
      (∀ n sa, qMax (n + 1) sa =
        (1 - 1 / ((n : ℝ) + 1)) * qMax n sa +
          (1 / ((n : ℝ) + 1)) * ndMaxOptQBellmanOp E hE Δ hΔ r (1 / 2) (qMax n) sa) ∧
      (∀ n sa, qMin (n + 1) sa =
        (1 - 1 / ((n : ℝ) + 1)) * qMin n sa +
          (1 / ((n : ℝ) + 1)) * ndMinOptQBellmanOp E hE Δ hΔ r (1 / 2) (qMin n) sa) ∧
      Tendsto qMax atTop (𝓝 (ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁)) ∧
      Tendsto qMin atTop (𝓝 (ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁)) ∧
      ∀ sa : Σ s : Fin 2, {a : Fin 2 // a ∈ E s},
        ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ sa < ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ sa := by
  let E : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  have hE : ∀ s : Fin 2, (E s).Nonempty := fun _ ↦ Finset.univ_nonempty
  let Δ : Fin 2 → Fin 2 → Finset (Fin 2) := fun _ _ ↦ Finset.univ
  have hΔ : ∀ s : Fin 2, ∀ a ∈ E s, (Δ s a).Nonempty := fun _ _ _ ↦ Finset.univ_nonempty
  let r : Fin 2 → Fin 2 → ℝ := fun s a ↦ if s = 1 then 2 else if a = 1 then 1 else 0
  have hγ₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let α : ℕ → (Σ s : Fin 2, {a : Fin 2 // a ∈ E s}) → ℝ :=
    fun n _ ↦ 1 / ((n : ℝ) + 1)
  have hα₀ : ∀ n sa, 0 ≤ α n sa := fun n _ ↦ by positivity
  have hα₁ : ∀ n sa, α n sa ≤ 1 := fun n _ ↦ by
    dsimp [α]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hα_ns : ∀ sa, ¬ Summable (fun n ↦ α n sa) := fun _ ↦
    isRobbinsMonroStepSize_one_div_succ.not_summable
  let qMax : ℕ → (Σ s : Fin 2, {a : Fin 2 // a ∈ E s}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun n prev sa ↦
      (1 - α n sa) * prev sa + α n sa * ndMaxOptQBellmanOp E hE Δ hΔ r (1 / 2) prev sa)
  let qMin : ℕ → (Σ s : Fin 2, {a : Fin 2 // a ∈ E s}) → ℝ :=
    Nat.rec (fun _ ↦ 0) (fun n prev sa ↦
      (1 - α n sa) * prev sa + α n sa * ndMinOptQBellmanOp E hE Δ hΔ r (1 / 2) prev sa)
  have hqMax_rec : ∀ n sa, qMax (n + 1) sa =
      (1 - 1 / ((n : ℝ) + 1)) * qMax n sa +
        (1 / ((n : ℝ) + 1)) * ndMaxOptQBellmanOp E hE Δ hΔ r (1 / 2) (qMax n) sa :=
    fun _ _ ↦ rfl
  have hqMin_rec : ∀ n sa, qMin (n + 1) sa =
      (1 - 1 / ((n : ℝ) + 1)) * qMin n sa +
        (1 / ((n : ℝ) + 1)) * ndMinOptQBellmanOp E hE Δ hΔ r (1 / 2) (qMin n) sa :=
    fun _ _ ↦ rfl
  have hconvMax : Tendsto qMax atTop (𝓝 (ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁)) :=
    ndMaxQLearning_det_tendsto E hE Δ hΔ r hγ₀ hγ₁ (fun n sa ↦ by simp [qMax])
      hα₀ hα₁ hα_ns (fun _ ↦ tendsto_const_nhds)
  have hconvMin : Tendsto qMin atTop (𝓝 (ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁)) :=
    ndMinQLearning_det_tendsto E hE Δ hΔ r hγ₀ hγ₁ (fun n sa ↦ by simp [qMin])
      hα₀ hα₁ hα_ns (fun _ ↦ tendsto_const_nhds)
  let qMaxStar : (Σ s : Fin 2, {a : Fin 2 // a ∈ E s}) → ℝ := fun sa ↦ r sa.1 sa.2.1 + 2
  let qMinStar : (Σ s : Fin 2, {a : Fin 2 // a ∈ E s}) → ℝ := fun sa ↦ r sa.1 sa.2.1 + 1
  have hqMax_eq : ndMaxOptQValue E hE Δ hΔ r hγ₀ hγ₁ = qMaxStar := by
    symm
    refine ndMaxOptQValue_unique E hE Δ hΔ r hγ₀ hγ₁ ?_
    ext ⟨s, a, ha⟩
    rw [ndMaxOptQBellmanOp_apply]
    have hinner : ∀ s' : Fin 2,
        (E s').attach.sup' (hE s').attach (fun b ↦ qMaxStar ⟨s', b⟩) =
          max (qMaxStar ⟨s', ⟨0, Finset.mem_univ 0⟩⟩) (qMaxStar ⟨s', ⟨1, Finset.mem_univ 1⟩⟩) :=
      fun s' ↦ finTwo_attach_sup'_eval fun b ↦ qMaxStar ⟨s', ⟨b, Finset.mem_univ b⟩⟩
    simp_rw [hinner]
    change r s a + (1 / 2 : ℝ) * (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty _ =
      qMaxStar ⟨s, ⟨a, ha⟩⟩
    rw [finTwo_sup'_eval]
    dsimp [qMaxStar, r]
    norm_num
  have hqMin_eq : ndMinOptQValue E hE Δ hΔ r hγ₀ hγ₁ = qMinStar := by
    symm
    refine ndMinOptQValue_unique E hE Δ hΔ r hγ₀ hγ₁ ?_
    ext ⟨s, a, ha⟩
    rw [ndMinOptQBellmanOp_apply]
    have hinner : ∀ s' : Fin 2,
        (E s').attach.sup' (hE s').attach (fun b ↦ qMinStar ⟨s', b⟩) =
          max (qMinStar ⟨s', ⟨0, Finset.mem_univ 0⟩⟩) (qMinStar ⟨s', ⟨1, Finset.mem_univ 1⟩⟩) :=
      fun s' ↦ finTwo_attach_sup'_eval fun b ↦ qMinStar ⟨s', ⟨b, Finset.mem_univ b⟩⟩
    simp_rw [hinner]
    change r s a + (1 / 2 : ℝ) * (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty _ =
      qMinStar ⟨s, ⟨a, ha⟩⟩
    rw [finTwo_inf'_eval]
    dsimp [qMinStar, r]
    norm_num
  refine ⟨E, hE, Δ, hΔ, r, hγ₀, hγ₁, qMax, qMin, rfl, rfl, hqMax_rec, hqMin_rec,
    hconvMax, hconvMin, fun sa ↦ ?_⟩
  rw [hqMin_eq, hqMax_eq]
  dsimp [qMinStar, qMaxStar]
  linarith

end NondeterministicQLearning

end PaperLib.ProbabilityTheory

end
end
