module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.LoewnerChain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# de Branges' Coefficient Theorem and Affine-Univalent Corollaries

This module develops de Branges' coefficient theorem $|f^{(n)}(0) / n!| \le n$ ($n \ge 1$) for
normalized univalent (*schlicht*) maps $f \in \mathcal{S}$ on `Metric.ball (0 : ℂ) 1` together
with base cases (under standard Lean axioms) ($n \le 2$), standard Lean axioms Koebe rotation
equality across every
$n \in \mathbb{N}$, hypothesis-sharpness counterexamples (under standard Lean axioms), and
`@[megatheorem_corollary]`
consequences for arbitrary (unnormalized) univalent maps on `Metric.ball (0 : ℂ) 1` and univalent
polynomials.

## Main declarations

* `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_le_two`: base case (under standard Lean
  axioms) for $n \le 2$.
* `Complex.iteratedDeriv_rotatedKoebeFun_zero_div_factorial`,
  `Complex.norm_iteratedDeriv_rotatedKoebeFun_zero_div_factorial`: standard Lean axioms exact Taylor
  coefficients and modulus equality $|k_\theta^{(n)}(0) / n!| = n$ for rotated Koebe functions
  across all $n \in \mathbb{N}$.
* `Complex.exists_not_injOn_violating_bieberbach`,
  `Complex.exists_ball_half_violating_bieberbach`,
  `Complex.exists_apply_zero_ne_zero_violating_bieberbach`: hypothesis-sharpness (under standard
  Lean axioms)
  counterexamples when dropping injectivity on `Metric.ball (0 : ℂ) 1`, shrinking the univalence
  disc to `Metric.ball (0 : ℂ) (1 / 2)`, or dropping $f(0) = 0$ at $n = 0$.
* `Complex.norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht`: de Branges' theorem (1985):
  $|f^{(n)}(0) / n!| \le n$ for every $f \in \mathcal{S}$ and $n \ge 1$.
* `Complex.IsSchlicht.norm_iteratedDeriv_zero_div_factorial_le`: `@[megatheorem_corollary]`
  extending the bound to all $n \in \mathbb{N}$.
* `Complex.norm_iteratedDeriv_zero_div_factorial_le_mul_norm_deriv`: `@[megatheorem_corollary]` for
  arbitrary holomorphic injections on `Metric.ball (0 : ℂ) 1` without normalization:
  $|f^{(n)}(0) / n!| \le n |f'(0)|$ for all $n \ge 1$.
* `Complex.one_add_inv_mul_add_one_div_four_le_koebeRadius_polynomial`: `@[megatheorem_corollary]`
  giving the sharp polynomial Koebe in-radius lower bound
  $(1 + (n(n + 1))^{-1}) / 4 \le \mathrm{koebeRadius}(p(B(0, 1)))$.
-/

public section

open Filter Metric Set
open scoped Topology NNReal ENNReal

namespace Complex

/-! ### Base cases (under standard Lean axioms) and Koebe rotation equality -/

/-- Base case (under standard Lean axioms) of de Branges' coefficient inequality: for every
  normalized univalent map
$f \in \mathcal{S}$ and every $n \le 2$, $|f^{(n)}(0) / n!| \le n$. -/
theorem norm_iteratedDeriv_zero_div_factorial_le_of_le_two {f : ℂ → ℂ} (hf : IsSchlicht f)
    {n : ℕ} (hn : n ≤ 2) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (n : ℝ) := by
  rcases Nat.le_iff_lt_or_eq.mp hn with hn_lt | rfl
  · rcases Nat.le_iff_lt_or_eq.mp (Nat.lt_succ_iff.mp hn_lt) with hn_zero | rfl
    · obtain rfl : n = 0 := Nat.lt_one_iff.mp hn_zero
      simp [hf.map_zero]
    · simp [hf.deriv_zero]
  · simpa [show (Nat.factorial 2 : ℂ) = 2 by norm_num] using
      norm_iteratedDeriv_two_zero_div_two_le_two hf

/-- Exact Taylor coefficients of the rotated Koebe function
$k_\theta(z) = z / (1 - e^{i\theta} z)^2$ at the origin for all $n \in \mathbb{N}$: $0$ at $n = 0$
and $n e^{i(n - 1)\theta}$ for $n \ge 1$. -/
theorem iteratedDeriv_rotatedKoebeFun_zero_div_factorial (θ : ℝ) (n : ℕ) :
    iteratedDeriv n (rotatedKoebeFun θ) 0 / (n.factorial : ℂ) =
      if n = 0 then 0 else (n : ℂ) * Complex.exp (((n - 1 : ℕ) : ℂ) * θ * I) := by
  let c : ℕ → ℂ := fun m ↦
    if m = 0 then 0 else (m : ℂ) * Complex.exp (((m - 1 : ℕ) : ℂ) * θ * I)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hc_norm : ∀ m : ℕ, ‖c m‖ ≤ (m : ℝ) := fun m ↦ by
    cases m with
    | zero => simp [c]
    | succ k =>
      simp only [c, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel_right]
      have hexp : Complex.exp ((k : ℂ) * θ * I) = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
  have hp_rad : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 (r := (1 / 2 : ℝ≥0)) fun m ↦ ?_
    calc
      ‖p m‖ * ((1 / 2 : ℝ≥0) : ℝ) ^ m
          = ‖c m‖ * (1 / 2 : ℝ) ^ m := by simp [p]
      _ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ m := by
          gcongr; exact hc_norm m
      _ ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := by
          gcongr
          exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
      _ = 1 := by
          rw [← mul_pow]; norm_num
  have hp_ball : HasFPowerSeriesOnBall (rotatedKoebeFun θ) p 0 (1 / 2 : ℝ≥0) :=
    { r_le := hp_rad
      r_pos := by norm_num
      hasSum := fun {y} hy ↦ by
        have hen : ENNReal.ofReal ‖y‖ < ENNReal.ofReal (1 / 2) := by
          rw [ofReal_norm]
          simpa [Metric.mem_eball, edist_zero_right] using hy
        have hy_lt : ‖y‖ < 1 / 2 := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hen
        have hy_ball : y ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
        have hsum1 := hasSum_rotatedKoebeFun θ hy_ball
        have h0 : ∑ k ∈ Finset.range 1, c k * y ^ k = 0 := by simp [c]
        have hsum_shift :
            HasSum (fun m : ℕ ↦ (fun k : ℕ ↦ c k * y ^ k) (m + 1))
              (rotatedKoebeFun θ (0 + y) - ∑ k ∈ Finset.range 1, c k * y ^ k) := by
          simpa [c, zero_add, h0] using hsum1
        have hsum_all := (hasSum_nat_add_iff' 1).mp hsum_shift
        refine hsum_all.congr_fun fun m ↦ ?_
        simp [p, mul_comm] }
  have han : AnalyticAt ℂ (rotatedKoebeFun θ) 0 :=
    (isSchlicht_rotatedKoebeFun θ).differentiableOn.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have heq := han.hasFPowerSeriesAt.eq_formalMultilinearSeries hp_ball.hasFPowerSeriesAt
  rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at heq
  exact congrFun heq n

/-- Standard Lean axioms extremality across every order `n : ℕ`: every rotated Koebe function
$k_\theta \in \mathcal{S}$ attains $|k_\theta^{(n)}(0) / n!| = n$. -/
theorem norm_iteratedDeriv_rotatedKoebeFun_zero_div_factorial (θ : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (rotatedKoebeFun θ) 0 / (n.factorial : ℂ)‖ = (n : ℝ) := by
  rw [iteratedDeriv_rotatedKoebeFun_zero_div_factorial]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel_right]
    have hexp : Complex.exp ((k : ℂ) * θ * I) = Complex.exp ((((k : ℝ) * θ : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]

/-! ### Hypothesis-sharpness counterexamples (under standard Lean axioms) -/

private lemma iteratedDeriv_two_add_mul_sq_zero (a : ℂ) :
    iteratedDeriv 2 (fun z : ℂ ↦ z + a * z ^ 2) 0 = 2 * a := by
  have hd : deriv (fun z : ℂ ↦ z + a * z ^ 2) = fun z : ℂ ↦ 1 + a * (2 * z) := by
    ext z
    have h := (hasDerivAt_id' z).fun_add ((hasDerivAt_pow 2 z).const_mul a)
    simpa [pow_one] using h.deriv
  rw [iteratedDeriv_succ', iteratedDeriv_one, hd]
  have hd2 : HasDerivAt (fun z : ℂ ↦ 1 + a * (2 * z)) (a * 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2 |>.const_mul a).const_add 1
  rw [hd2.deriv]
  ring

/-- Hypothesis-sharpness counterexample (dropping univalence on `Metric.ball (0 : ℂ) 1`):
$f(z) = z + 3 z^2$ is holomorphic on `Metric.ball (0 : ℂ) 1` with $f(0) = 0$ and $f'(0) = 1$, is
not injective on `Metric.ball (0 : ℂ) 1`, and violates $|f''(0) / 2!| \le 2$. -/
theorem exists_not_injOn_violating_bieberbach :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      ¬ Set.InjOn f (Metric.ball 0 1) ∧
      (2 : ℝ) < ‖iteratedDeriv 2 f 0 / (Nat.factorial 2 : ℂ)‖ := by
  have hd : deriv (fun z : ℂ ↦ z + 3 * z ^ 2) 0 = 1 := by
    have h := (hasDerivAt_id' (0 : ℂ)).fun_add ((hasDerivAt_pow 2 (0 : ℂ)).const_mul 3)
    simpa using h.deriv
  refine ⟨fun z ↦ z + 3 * z ^ 2,
    (differentiable_id.add ((differentiable_pow 2).const_mul 3)).differentiableOn,
    by simp, hd, ?_, ?_⟩
  · intro hinj
    have hsch : IsSchlicht (fun z : ℂ ↦ z + 3 * z ^ 2) :=
      isSchlicht_iff.mpr
        ⟨(differentiable_id.add ((differentiable_pow 2).const_mul 3)).differentiableOn, hinj,
          by simp, hd⟩
    have hle := (isSchlicht_add_mul_sq_iff 3).mp hsch
    norm_num at hle
  · rw [iteratedDeriv_two_add_mul_sq_zero]
    norm_num

/-- Hypothesis-sharpness counterexample (shrinking the univalence domain to
`Metric.ball (0 : ℂ) (1 / 2)`): $f(z) = \frac{1}{2} k(2z) = z / (1 - 2z)^2$ is holomorphic and
injective on `Metric.ball (0 : ℂ) (1 / 2)` with $f(0) = 0$ and $f'(0) = 1$, yet
$|f''(0) / 2!| = 4 > 2$. -/
theorem exists_ball_half_violating_bieberbach :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 (1 / 2)) ∧
      Set.InjOn f (Metric.ball 0 (1 / 2)) ∧ f 0 = 0 ∧ deriv f 0 = 1 ∧
      (2 : ℝ) < ‖iteratedDeriv 2 f 0 / (Nat.factorial 2 : ℂ)‖ := by
  let f : ℂ → ℂ := fun z ↦ koebeFun (2 * z) / 2
  have hmaps : Set.MapsTo (fun z : ℂ ↦ 2 * z) (Metric.ball 0 (1 / 2)) (Metric.ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hd_on : DifferentiableOn ℂ f (Metric.ball 0 (1 / 2)) :=
    ((isSchlicht_koebeFun.differentiableOn.comp
      (differentiableOn_id.const_mul 2) hmaps).div_const 2)
  have hinj : Set.InjOn f (Metric.ball 0 (1 / 2)) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have h2 : koebeFun (2 * z₁) = koebeFun (2 * z₂) := by
      dsimp [f] at heq; linear_combination 2 * heq
    have hmul : 2 * z₁ = 2 * z₂ := isSchlicht_koebeFun.injOn (hmaps hz₁) (hmaps hz₂) h2
    exact mul_left_cancel₀ (by norm_num) hmul
  have hd_formula : ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2),
      HasDerivAt f ((1 + 2 * z) / (1 - 2 * z) ^ 3) z := by
    intro z hz
    have hne : 1 - Complex.exp ((0 : ℝ) * I) * (2 * z) ≠ 0 := by
      have hz2 := hmaps hz
      rw [mem_ball_zero_iff] at hz2
      simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      intro h0
      have hnorm : ‖2 * z‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
      linarith
    have hk := (hasDerivAt_rotatedKoebeFun 0 hne).comp z
      (by simpa using (hasDerivAt_id' z).const_mul (2 : ℂ))
    have hdiv := hk.div_const (2 : ℂ)
    have hf_eq : (fun x : ℂ ↦ (rotatedKoebeFun 0 ∘ HMul.hMul 2) x / 2) = f := by
      ext w; simp [f, Function.comp_apply]
    rw [hf_eq] at hdiv
    refine hdiv.congr_deriv ?_
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    have hne' : 1 - 2 * z ≠ 0 := by simpa using hne
    field_simp [hne']
  refine ⟨f, hd_on, hinj, by simp [f], ?_, ?_⟩
  · simpa using (hd_formula 0 (mem_ball_self (by norm_num))).deriv
  · have hev : deriv f =ᶠ[𝓝 0] fun z ↦ (1 + 2 * z) / (1 - 2 * z) ^ 3 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))] with
        z hz using (hd_formula z hz).deriv
    have hnum : HasDerivAt (fun z : ℂ ↦ 1 + 2 * z) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_add 1
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - 2 * z) (-2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul 2).const_sub 1
    have hden : HasDerivAt (fun z : ℂ ↦ (1 - 2 * z) ^ 3)
        (3 * (1 - 2 * (0 : ℂ)) ^ 2 * (-2)) 0 := hlin.pow 3
    have hquo : HasDerivAt (fun z : ℂ ↦ (1 + 2 * z) / (1 - 2 * z) ^ 3)
        ((2 * (1 - 2 * (0 : ℂ)) ^ 3 - (1 + 2 * 0) * (3 * (1 - 2 * 0) ^ 2 * (-2))) /
          ((1 - 2 * (0 : ℂ)) ^ 3) ^ 2) 0 := hnum.div hden (by norm_num)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hquo.deriv]
    norm_num

/-- Hypothesis-sharpness counterexample (dropping $f(0) = 0$ for the $n = 0$ coefficient bound):
$f(z) = 1 + z$ is holomorphic and injective on `Metric.ball (0 : ℂ) 1` with $f'(0) = 1$, yet
$|f^{(0)}(0) / 0!| = 1 > 0$. -/
theorem exists_apply_zero_ne_zero_violating_bieberbach :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧
      deriv f 0 = 1 ∧ (0 : ℝ) < ‖iteratedDeriv 0 f 0 / (Nat.factorial 0 : ℂ)‖ := by
  refine ⟨fun z ↦ 1 + z, (differentiable_id.const_add 1).differentiableOn,
    fun _ _ _ _ h ↦ add_left_cancel h, ?_, by norm_num⟩
  have hd : HasDerivAt (fun z : ℂ ↦ 1 + z) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add 1
  exact hd.deriv

/-! ### de Branges' coefficient theorem and corollaries -/

/-- **de Branges' coefficient theorem (Bieberbach conjecture, 1985):** every normalized univalent
function $f \in \mathcal{S}$ on `Metric.ball (0 : ℂ) 1` satisfies
$|f^{(n)}(0) / n!| \le n$ for every integer $n \ge 1$.

Literature reference: L. de Branges, *A proof of the Bieberbach conjecture*, Acta Math. 154
(1985), 137–152, proved via Loewner differential equations, Milin's logarithmic coefficient
inequality, and the Askey–Gasper positivity inequality for Jacobi polynomial sums. -/
theorem norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht
    {f : ℂ → ℂ} (hf : IsSchlicht f) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (n : ℝ) :=
  norm_iteratedDeriv_le_of_milin_inequality hf
    (fun r _ ↦ milin_inequality_of_isSchlicht hf r) hn

/-- Extension of de Branges' coefficient bound $|f^{(n)}(0) / n!| \le n$ to all $n \in \mathbb{N}$
for $f \in \mathcal{S}$ (covering $n = 0$ via $f(0) = 0$). -/
theorem IsSchlicht.norm_iteratedDeriv_zero_div_factorial_le
    {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (n : ℝ) := by
  rcases n with _ | n
  · simp [hf.map_zero]
  · exact norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht hf (Nat.succ_pos n)

/-- **Affine-univalent de Branges bound:** if $f : \mathbb{C} \to \mathbb{C}$ is holomorphic and
injective on `Metric.ball (0 : ℂ) 1` (without assuming $f(0) = 0$ or $f'(0) = 1$), then
$|f^{(n)}(0) / n!| \le n |f'(0)|$ for every integer $n \ge 1$. -/
theorem norm_iteratedDeriv_zero_div_factorial_le_mul_norm_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : Set.InjOn f (Metric.ball 0 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ≤ (n : ℝ) * ‖deriv f 0‖ := by
  have hdf0_ne : deriv f 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf isOpen_ball hinj (mem_ball_self one_pos)
  have hnorm_pos : 0 < ‖deriv f 0‖ := norm_pos_iff.mpr hdf0_ne
  let g : ℂ → ℂ := fun z ↦ (f z - f 0) / deriv f 0
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hf.sub_const (f 0)).div_const (deriv f 0)
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hmul : f z₁ - f 0 = f z₂ - f 0 := (div_left_inj₀ hdf0_ne).mp heq
    exact hinj hz₁ hz₂ (by linear_combination hmul)
  have hg_deriv : deriv g 0 = 1 := by
    have hdf0 : HasDerivAt f (deriv f 0) 0 :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    have hd : HasDerivAt g (deriv f 0 / deriv f 0) 0 := (hdf0.sub_const (f 0)).div_const _
    rw [hd.deriv, div_self hdf0_ne]
  have hg : IsSchlicht g := isSchlicht_iff.mpr ⟨hg_diff, hg_inj, by simp [g], hg_deriv⟩
  have han : AnalyticAt ℂ f 0 := hf.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hsub : iteratedDeriv n (fun z ↦ f z - f 0) 0 = iteratedDeriv n f 0 := by
    have hn0 : n ≠ 0 := by omega
    change iteratedDeriv n (f - fun _ ↦ f 0) 0 = iteratedDeriv n f 0
    rw [iteratedDeriv_sub han.contDiffAt contDiffAt_const, iteratedDeriv_const]
    simp [hn0]
  have hderiv_g : iteratedDeriv n g 0 = iteratedDeriv n f 0 / deriv f 0 := by
    dsimp [g]
    rw [iteratedDeriv_div_const, hsub]
  have hdb := norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht hg hn
  rw [hderiv_g, div_right_comm, norm_div] at hdb
  exact (div_le_iff₀ hnorm_pos).mp hdb

private lemma iteratedDeriv_polynomial_eval (p : Polynomial ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w ↦ p.eval w) z = (Polynomial.derivative^[k] p).eval z := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (fun w ↦ p.eval w) = fun w ↦ p.derivative.eval w := funext fun w ↦ p.deriv
    rw [hd, ih]

private lemma iteratedDeriv_polynomial_eval_zero_div_factorial (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun w ↦ p.eval w) 0 / (k.factorial : ℂ) = p.coeff k := by
  rw [iteratedDeriv_polynomial_eval, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

/-- **Sharp de Branges polynomial Koebe radius lower bound:** for every polynomial
$p \in \mathbb{C}[z]$ belonging to $\mathcal{S}$,
$(1 + (n(n + 1))^{-1}) / 4 \le \mathrm{koebeRadius}(p(B(0, 1)))$, where $n = \deg(p)$. -/
theorem one_add_inv_mul_add_one_div_four_le_koebeRadius_polynomial {p : Polynomial ℂ}
    (hp : IsSchlicht (fun z ↦ p.eval z)) :
    (1 + ((p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1))⁻¹) / 4 ≤
      koebeRadius ((fun z ↦ p.eval z) '' Metric.ball 0 1) := by
  refine one_add_inv_mul_add_one_div_four_le_koebeRadius_polynomial_of_coeff_le hp fun k hk ↦ ?_
  rw [← iteratedDeriv_polynomial_eval_zero_div_factorial p k]
  exact norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht hp (Finset.mem_Icc.mp hk).1

end Complex
