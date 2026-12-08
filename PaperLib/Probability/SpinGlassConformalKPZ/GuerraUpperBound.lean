module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import PaperLib.Probability.SpinGlassConformalKPZ.NestedDeriv
public import PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Analytical Prerequisites for Guerra's RSB Upper Bound

Formalizes (under standard Lean axioms) the analytical components underlying Guerra's 2003
replica-symmetry-breaking (RSB) upper bound for the finite-volume Sherrington–Kirkpatrick model:

- The discrete Parisi Gaussian step `guerraStep` and `k`-step cascade `guerraCascade`, together
  with uniform continuity in the mass parameters `m ∈ [0, 1]^k` (`tendsto_guerraCascade_m`);
- Finite-sum linearity, constant preservation, additivity, and positivity of the multi-replica
  nested expectations `nestedExpect`, `nestedExpectPair`, and `nestedExpect2`;
- Boundary evaluations of `nestedParisi` at zero coupling (`nestedParisi_zero_coupling`) and on
  separable spin Hamiltonians (`nestedParisi_separable`);
- Continuity of `zDerivTerm` (`continuous_zDerivTerm`) and the parametric chain rule for
  `nestedParisi` along differentiable curves (`hasDerivAt_nestedParisi_comp`).

The SK coupling field `skField` and Guerra's 2003 RSB upper bound `guerra_sk_upper_bound` are
completed in `PaperLib.Probability.SpinGlassConformalKPZ.GuerraBound`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section ParisiCascadeContinuity

/-- Single-step Parisi Gaussian propagation operator for Guerra upper bound continuity. -/
noncomputable def guerraStep (β m Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if m = 0 then ∫ z, ϕ (x + β * √Δq * z) ∂gaussianReal 0 1
  else parisiLogMoment (gaussianReal 0 1) m (fun z ↦ ϕ (x + β * √Δq * z))

lemma guerraStep_def (β m Δq : ℝ) (ϕ : ℝ → ℝ) (x : ℝ) :
    guerraStep β m Δq ϕ x = if m = 0 then ∫ z, ϕ (x + β * √Δq * z) ∂gaussianReal 0 1
      else parisiLogMoment (gaussianReal 0 1) m (fun z ↦ ϕ (x + β * √Δq * z)) := rfl

/-- `k`-step Parisi cascade for Guerra upper bound continuity. -/
noncomputable def guerraCascade (β : ℝ) : (k : ℕ) → (Fin k → ℝ) → (Fin (k + 1) → ℝ) → ℝ → ℝ
  | 0, _, _, x => Real.log (Real.cosh x)
  | k + 1, m, q, x => guerraStep β (m 0) (q 1 - q 0)
      (guerraCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ)) x

lemma guerraCascade_zero (β : ℝ) (m : Fin 0 → ℝ) (q : Fin 1 → ℝ) (x : ℝ) :
    guerraCascade β 0 m q x = Real.log (Real.cosh x) := rfl

lemma guerraCascade_succ (β : ℝ) (k : ℕ) (m : Fin (k + 1) → ℝ) (q : Fin (k + 2) → ℝ) (x : ℝ) :
    guerraCascade β (k + 1) m q x = guerraStep β (m 0) (q 1 - q 0)
      (guerraCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ)) x := rfl

private lemma abs_log_cosh_sub_le' (x y : ℝ) :
    |Real.log (Real.cosh x) - Real.log (Real.cosh y)| ≤ |x - y| := by
  have hle (a b : ℝ) : Real.log (Real.cosh a) - Real.log (Real.cosh b) ≤ |a - b| := by
    have hcosh : Real.cosh a ≤ Real.exp |a - b| * Real.cosh b := by
      rw [Real.cosh_eq, Real.cosh_eq]
      have h1 := Real.exp_le_exp.mpr (show a ≤ |a - b| + b by linarith [le_abs_self (a - b)])
      have h2 := Real.exp_le_exp.mpr (show -a ≤ |a - b| + -b by linarith [neg_le_abs (a - b)])
      rw [Real.exp_add] at h1 h2; linarith
    have hlog := Real.log_le_log (Real.cosh_pos a) hcosh
    rw [Real.log_mul (Real.exp_ne_zero _) (Real.cosh_pos b).ne', Real.log_exp] at hlog; linarith
  exact abs_sub_le_iff.mpr ⟨hle x y, by simpa [abs_sub_comm] using hle y x⟩

private lemma integrable_lip_shift {ϕ : ℝ → ℝ} (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|)
    (x a : ℝ) : Integrable (fun z ↦ ϕ (x + a * z) - ϕ x) (gaussianReal 0 1) := by
  have hcont : Continuous (fun z ↦ ϕ (x + a * z) - ϕ x) := by
    have hc : Continuous ϕ := continuous_iff_continuousAt.mpr fun t ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
        (hlip s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
    exact (hc.comp (by fun_prop)).sub continuous_const
  refine ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |a|).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hlip (x + a * z) x).trans_eq (by rw [add_sub_cancel_left, abs_mul])

private lemma integrable_exp_lip_shift {ϕ : ℝ → ℝ} (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|)
    (m x a : ℝ) : Integrable (fun z ↦ Real.exp (m * (ϕ (x + a * z) - ϕ x))) (gaussianReal 0 1) := by
  have hcont : Continuous (fun z ↦ Real.exp (m * (ϕ (x + a * z) - ϕ x))) := by
    have hc : Continuous ϕ := continuous_iff_continuousAt.mpr fun t ↦
      Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun s hs ↦
        (hlip s t).trans_lt (by simpa [Real.dist_eq] using hs)⟩
    exact Real.continuous_exp.comp
      (continuous_const.mul ((hc.comp (by fun_prop)).sub continuous_const))
  refine (integrable_exp_abs_mul_gaussianReal |m * a|).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have h1 : |m * (ϕ (x + a * z) - ϕ x)| ≤ |m * a| * |z| := by
    rw [abs_mul]
    calc |m| * |ϕ (x + a * z) - ϕ x|
        ≤ |m| * |a * z| := mul_le_mul_of_nonneg_left
          ((hlip _ _).trans_eq (by rw [add_sub_cancel_left])) (abs_nonneg m)
      _ = |m * a| * |z| := by rw [abs_mul, abs_mul, mul_assoc]
  exact (le_abs_self _).trans h1

private lemma guerraStep_lip {β m Δq : ℝ} (hm : m ∈ Set.Icc 0 1) {ϕ : ℝ → ℝ}
    (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) :
    ∀ x y, |guerraStep β m Δq ϕ x - guerraStep β m Δq ϕ y| ≤ |x - y| := by
  have hint_full (x : ℝ) : Integrable (fun z ↦ ϕ (x + β * √Δq * z)) (gaussianReal 0 1) :=
    ((integrable_lip_shift hlip x (β * √Δq)).add (integrable_const (ϕ x))).congr
      (ae_of_all _ fun z ↦ sub_add_cancel _ _)
  have hint_exp (x : ℝ) :
      Integrable (fun z ↦ Real.exp (m * ϕ (x + β * √Δq * z))) (gaussianReal 0 1) := by
    simpa [mul_sub, Real.exp_sub, div_eq_mul_inv] using
      (integrable_exp_lip_shift hlip m x (β * √Δq)).mul_const (Real.exp (m * ϕ x))
  have hsub (x y : ℝ) : guerraStep β m Δq ϕ x - guerraStep β m Δq ϕ y ≤ |x - y| := by
    have hpt (z : ℝ) : ϕ (x + β * √Δq * z) ≤ ϕ (y + β * √Δq * z) + |x - y| := by
      have h1 := hlip (x + β * √Δq * z) (y + β * √Δq * z)
      rw [add_sub_add_right_eq_sub] at h1
      linarith [le_abs_self (ϕ (x + β * √Δq * z) - ϕ (y + β * √Δq * z))]
    by_cases hm0 : m = 0
    · simp only [guerraStep_def, hm0, ↓reduceIte]
      have hint_add : Integrable (fun z ↦ ϕ (y + β * √Δq * z) + |x - y|) (gaussianReal 0 1) :=
        (hint_full y).add (integrable_const _)
      have hmono : ∫ z, ϕ (x + β * √Δq * z) ∂gaussianReal 0 1 ≤
          ∫ z, (ϕ (y + β * √Δq * z) + |x - y|) ∂gaussianReal 0 1 :=
        integral_mono (hint_full x) hint_add hpt
      rw [integral_add (f := fun z ↦ ϕ (y + β * √Δq * z)) (g := fun _ ↦ |x - y|)
        (hint_full y) (integrable_const _), integral_const, probReal_univ, one_smul] at hmono
      linarith
    · simp only [guerraStep_def, hm0, ↓reduceIte]
      have hintYc : Integrable (fun z ↦ Real.exp (m * (ϕ (y + β * √Δq * z) + |x - y|)))
          (gaussianReal 0 1) := by
        simpa only [mul_add, Real.exp_add] using (hint_exp y).mul_const (Real.exp (m * |x - y|))
      have hmono := parisiLogMoment_mono_ae (lt_of_le_of_ne hm.1 (Ne.symm hm0))
        (ae_of_all _ hpt) (hint_exp x) hintYc
      rw [parisiLogMoment_add_const hm0 (hint_exp y) |x - y|] at hmono
      linarith
  exact fun x y ↦ abs_sub_le_iff.mpr ⟨hsub x y, by simpa [abs_sub_comm] using hsub y x⟩

private lemma guerraCascade_lip (β : ℝ) {k : ℕ} {m : Fin k → ℝ} (hm : ∀ i, m i ∈ Set.Icc 0 1)
    (q : Fin (k + 1) → ℝ) :
    ∀ x y, |guerraCascade β k m q x - guerraCascade β k m q y| ≤ |x - y| := by
  induction k with
  | zero => exact abs_log_cosh_sub_le'
  | succ k ih =>
    rw [funext fun x ↦ guerraCascade_succ β k m q x]
    exact guerraStep_lip (hm 0) (ih (fun i ↦ hm i.succ) (fun i ↦ q i.succ))

private lemma abs_guerraStep_sub_lip_phi (β m Δq : ℝ) (hm : m ∈ Set.Icc 0 1)
    {ϕ ψ : ℝ → ℝ} (hϕ : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) (hψ : ∀ x y, |ψ x - ψ y| ≤ |x - y|)
    {ε : ℝ} (hε : ∀ x, |ϕ x - ψ x| ≤ ε) (x : ℝ) :
    |guerraStep β m Δq ϕ x - guerraStep β m Δq ψ x| ≤ ε := by
  have hint_full (f : ℝ → ℝ) (hf : ∀ u v, |f u - f v| ≤ |u - v|) :
      Integrable (fun z ↦ f (x + β * √Δq * z)) (gaussianReal 0 1) :=
    ((integrable_lip_shift hf x (β * √Δq)).add (integrable_const (f x))).congr
      (ae_of_all _ fun z ↦ sub_add_cancel _ _)
  have hint_exp (f : ℝ → ℝ) (hf : ∀ u v, |f u - f v| ≤ |u - v|) :
      Integrable (fun z ↦ Real.exp (m * f (x + β * √Δq * z))) (gaussianReal 0 1) := by
    simpa [mul_sub, Real.exp_sub, div_eq_mul_inv] using
      (integrable_exp_lip_shift hf m x (β * √Δq)).mul_const (Real.exp (m * f x))
  have h1 (f g : ℝ → ℝ) (hf : ∀ u v, |f u - f v| ≤ |u - v|) (hg : ∀ u v, |g u - g v| ≤ |u - v|)
      (hfg : ∀ u, f u ≤ g u + ε) :
      guerraStep β m Δq f x - guerraStep β m Δq g x ≤ ε := by
    by_cases hm0 : m = 0
    · simp only [guerraStep_def, hm0, ↓reduceIte]
      have hint_add : Integrable (fun z ↦ g (x + β * √Δq * z) + ε) (gaussianReal 0 1) :=
        (hint_full g hg).add (integrable_const ε)
      have hm1 := integral_mono (hint_full f hf) hint_add (fun z ↦ hfg _)
      rw [integral_add (f := fun z ↦ g (x + β * √Δq * z)) (g := fun _ ↦ ε)
        (hint_full g hg) (integrable_const ε), integral_const, probReal_univ, one_smul] at hm1
      linarith
    · simp only [guerraStep_def, hm0, ↓reduceIte]
      have hge : Integrable (fun z ↦ Real.exp (m * (g (x + β * √Δq * z) + ε)))
          (gaussianReal 0 1) := by
        simpa only [mul_add, Real.exp_add] using (hint_exp g hg).mul_const (Real.exp (m * ε))
      have hm1 := parisiLogMoment_mono_ae (lt_of_le_of_ne hm.1 (Ne.symm hm0))
        (ae_of_all _ fun z ↦ hfg _) (hint_exp f hf) hge
      rw [parisiLogMoment_add_const hm0 (hint_exp g hg) ε] at hm1
      linarith
  exact abs_sub_le_iff.mpr
    ⟨h1 ϕ ψ hϕ hψ fun u ↦ by linarith [(abs_le.mp (hε u)).2],
     h1 ψ ϕ hψ hϕ fun u ↦ by linarith [(abs_le.mp (hε u)).1]⟩

private lemma abs_guerraStep_sub_zero_le (β Δq : ℝ) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1)
    {ϕ : ℝ → ℝ} (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) (x : ℝ) :
    |guerraStep β m Δq ϕ x - guerraStep β 0 Δq ϕ x| ≤
      m * (β * √Δq) ^ 2 * ∫ z : ℝ, z ^ 2 * Real.exp (|β * √Δq| * |z|) ∂gaussianReal 0 1 := by
  set a := β * √Δq
  let Y : ℝ → ℝ := fun z ↦ ϕ (x + a * z) - ϕ x
  have hY_int : Integrable Y (gaussianReal 0 1) := integrable_lip_shift hlip x a
  have hY_exp : Integrable (fun z ↦ Real.exp (m * Y z)) (gaussianReal 0 1) :=
    integrable_exp_lip_shift hlip m x a
  have hshift_m : guerraStep β m Δq ϕ x = parisiLogMoment (gaussianReal 0 1) m Y + ϕ x := by
    simp only [guerraStep_def, hm0.ne', ↓reduceIte]
    rw [← parisiLogMoment_add_const hm0.ne' hY_exp (ϕ x)]
    simp [Y, a]
  have hshift_0 : guerraStep β 0 Δq ϕ x = (∫ z, Y z ∂gaussianReal 0 1) + ϕ x := by
    simp only [guerraStep_def, ↓reduceIte]
    have heq := integral_add (f := Y) (g := fun _ ↦ ϕ x) hY_int (integrable_const (ϕ x))
    rw [integral_const, probReal_univ, one_smul] at heq
    simpa [Y] using heq
  rw [hshift_m, hshift_0, add_sub_add_right_eq_sub]
  have hlo : ∫ z, Y z ∂gaussianReal 0 1 ≤ parisiLogMoment (gaussianReal 0 1) m Y :=
    integral_le_parisiLogMoment hm0 hY_int hY_exp
  have hhi : parisiLogMoment (gaussianReal 0 1) m Y - ∫ z, Y z ∂gaussianReal 0 1 ≤
      m * a ^ 2 * ∫ z : ℝ, z ^ 2 * Real.exp (|a| * |z|) ∂gaussianReal 0 1 := by
    have hlog : Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) ≤
        (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) - 1 :=
      Real.log_le_sub_one_of_pos (mgf_pos hY_exp)
    have hsub1 : (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) - 1 - m * ∫ z, Y z ∂gaussianReal 0 1 =
        ∫ z, (Real.exp (m * Y z) - 1 - m * Y z) ∂gaussianReal 0 1 := by
      have h1 : ∫ z, (Real.exp (m * Y z) - 1) ∂gaussianReal 0 1 =
          (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) - 1 := by
        simpa [integral_const, probReal_univ] using
          integral_sub (f := fun z ↦ Real.exp (m * Y z)) (g := fun _ ↦ (1 : ℝ))
            hY_exp (integrable_const 1)
      have h2 := integral_sub (f := fun z ↦ Real.exp (m * Y z) - 1) (g := fun z ↦ m * Y z)
        (hY_exp.sub (integrable_const 1)) (hY_int.const_mul m)
      rw [h1, integral_const_mul] at h2
      simpa using h2.symm
    have hpt (z : ℝ) : Real.exp (m * Y z) - 1 - m * Y z ≤
        (m ^ 2 * a ^ 2) * (z ^ 2 * Real.exp (|a| * |z|)) := by
      have h1 := (le_abs_self _).trans
        (PaperLib.Probability.SpinGlassConformalKPZ.abs_exp_sub_one_sub_le (m * Y z))
      have hYz : |Y z| ≤ |a| * |z| := by
        simpa [Y, add_sub_cancel_left, abs_mul] using hlip (x + a * z) x
      have hmYz : |m * Y z| ≤ |a| * |z| := by
        rw [abs_mul, abs_of_pos hm0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hm1).trans hYz
      have hsq : (m * Y z) ^ 2 ≤ m ^ 2 * (a ^ 2 * z ^ 2) := by
        calc (m * Y z) ^ 2 = m ^ 2 * |Y z| ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ m ^ 2 * (|a| * |z|) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hYz 2) (sq_nonneg m)
          _ = m ^ 2 * (a ^ 2 * z ^ 2) := by rw [mul_pow, sq_abs, sq_abs]
      calc Real.exp (m * Y z) - 1 - m * Y z
          ≤ (m * Y z) ^ 2 * Real.exp |m * Y z| := h1
        _ ≤ (m ^ 2 * (a ^ 2 * z ^ 2)) * Real.exp (|a| * |z|) :=
            mul_le_mul hsq (Real.exp_le_exp.mpr hmYz) (Real.exp_pos _).le (by positivity)
        _ = (m ^ 2 * a ^ 2) * (z ^ 2 * Real.exp (|a| * |z|)) := by ring
    have hint_dom := (integrable_sq_mul_exp_abs_gaussianReal |a|).const_mul (m ^ 2 * a ^ 2)
    have hmono := integral_mono (f := fun z ↦ Real.exp (m * Y z) - 1 - m * Y z)
      ((hY_exp.sub (integrable_const 1)).sub (hY_int.const_mul m)) hint_dom hpt
    rw [← hsub1, integral_const_mul] at hmono
    rw [parisiLogMoment_def]
    have hdiv : m⁻¹ * ((∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) - 1) -
        ∫ z, Y z ∂gaussianReal 0 1 ≤
        m * a ^ 2 * ∫ z : ℝ, z ^ 2 * Real.exp (|a| * |z|) ∂gaussianReal 0 1 := by
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hm0.le)
      have hrew1 : m⁻¹ * ((∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) - 1 -
          m * ∫ z, Y z ∂gaussianReal 0 1) =
          m⁻¹ * ((∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) - 1) -
            ∫ z, Y z ∂gaussianReal 0 1 := by
        rw [mul_sub, mul_sub, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
      have hrew2 : m⁻¹ * ((m ^ 2 * a ^ 2) *
          ∫ z, z ^ 2 * Real.exp (|a| * |z|) ∂gaussianReal 0 1) =
          m * a ^ 2 * ∫ z, z ^ 2 * Real.exp (|a| * |z|) ∂gaussianReal 0 1 := by
        field_simp [hm0.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm0.le)
    linarith
  exact abs_of_nonneg (sub_nonneg.mpr hlo) |>.trans_le hhi

private lemma tendsto_guerraStep_m {β Δq : ℝ} {m : ℝ} (hm : m ∈ Set.Icc 0 1)
    {ϕ : ℝ → ℝ} (hlip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y|) :
    ∀ ε > 0, ∃ δ > 0, ∀ m' ∈ Set.Ioc 0 1, |m' - m| < δ →
      ∀ x, |guerraStep β m' Δq ϕ x - guerraStep β m Δq ϕ x| < ε := by
  intro ε hε
  by_cases hm0 : m = 0
  · subst hm0
    set C := (β * √Δq) ^ 2 * ∫ z : ℝ, z ^ 2 * Real.exp (|β * √Δq| * |z|) ∂gaussianReal 0 1
    have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
    refine ⟨ε / (C + 1), by positivity, fun m' hm' hdist x ↦ ?_⟩
    have hle := abs_guerraStep_sub_zero_le β Δq hm'.1 hm'.2 hlip x
    have hlt : m' * C < ε := by
      have hm'abs : m' < ε / (C + 1) := by simpa [abs_of_pos hm'.1] using hdist
      calc m' * C ≤ m' * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hm'.1.le
        _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right hm'abs (by linarith)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  · have hmpos : 0 < m := lt_of_le_of_ne hm.1 (Ne.symm hm0)
    set a := β * √Δq
    set A := ∫ z : ℝ, |a| * |z| ∂gaussianReal 0 1
    set B := ∫ z : ℝ, Real.exp (|a| * |z|) ∂gaussianReal 0 1
    set D := ∫ z : ℝ, |a| * |z| * Real.exp (|a| * |z|) ∂gaussianReal 0 1
    have hB_pos : 0 < B := mgf_pos (integrable_exp_abs_mul_gaussianReal |a|)
    have hc_min : 0 < Real.exp (-A) := Real.exp_pos _
    set L := (2 / m) * (D / Real.exp (-A)) +
      (2 / m ^ 2) * max |Real.log (Real.exp (-A))| |Real.log B|
    have hL : 0 ≤ L := by positivity
    refine ⟨min (m / 2) (ε / (L + 1)), lt_min (half_pos hmpos) (by positivity),
      fun m' hm' hdist x ↦ ?_⟩
    have hm'_ge : m / 2 ≤ m' := by
      have := (abs_lt.mp (hdist.trans_le (min_le_left _ _))).1; linarith
    have hm'_pos : 0 < m' := lt_of_lt_of_le (half_pos hmpos) hm'_ge
    let Y : ℝ → ℝ := fun z ↦ ϕ (x + a * z) - ϕ x
    have hYz : ∀ z, |Y z| ≤ |a| * |z| := fun z ↦ by
      simpa [Y, add_sub_cancel_left, abs_mul] using hlip (x + a * z) x
    have hY_int : Integrable Y (gaussianReal 0 1) := integrable_lip_shift hlip x a
    have hY_exp (r : ℝ) : Integrable (fun z ↦ Real.exp (r * Y z)) (gaussianReal 0 1) :=
      integrable_exp_lip_shift hlip r x a
    have hshift (r : ℝ) (hr : r ≠ 0) :
        guerraStep β r Δq ϕ x = parisiLogMoment (gaussianReal 0 1) r Y + ϕ x := by
      simp only [guerraStep_def, hr, ↓reduceIte]
      simpa [Y] using parisiLogMoment_add_const hr (hY_exp r) (ϕ x)
    rw [hshift m' hm'_pos.ne', hshift m hm0, add_sub_add_right_eq_sub]
    have hA_nn : 0 ≤ A := integral_nonneg fun z ↦ mul_nonneg (abs_nonneg a) (abs_nonneg z)
    have hI_lo (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
        Real.exp (-A) ≤ ∫ z, Real.exp (r * Y z) ∂gaussianReal 0 1 := by
      have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
        (ae_of_all _ fun _ ↦ mem_univ _) (hY_int.const_mul r) (hY_exp r)
      have h_int_ge : -A ≤ r * ∫ z, Y z ∂gaussianReal 0 1 := by
        have h1 : |∫ z, Y z ∂gaussianReal 0 1| ≤ A :=
          (norm_integral_le_integral_norm Y).trans
            (integral_mono hY_int.norm
              ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |a|) hYz)
        have h2 := (abs_le.mp h1).1
        nlinarith [mul_le_of_le_one_left hA_nn hr1]
      rw [integral_const_mul] at hj
      exact (Real.exp_le_exp.mpr h_int_ge).trans hj
    have hI_hi (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
        ∫ z, Real.exp (r * Y z) ∂gaussianReal 0 1 ≤ B := by
      refine integral_mono (hY_exp r) (integrable_exp_abs_mul_gaussianReal |a|) fun z ↦ ?_
      refine Real.exp_le_exp.mpr ?_
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg hr0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr1).trans (hYz z))
    have hI_diff :
        |∫ z, Real.exp (m' * Y z) ∂gaussianReal 0 1 - ∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1| ≤
          |m' - m| * D := by
      rw [← integral_sub (hY_exp m') (hY_exp m), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : Integrable (fun z ↦ |m' - m| * (|a| * |z| * Real.exp (|a| * |z|)))
          (gaussianReal 0 1) := by
        simpa [mul_assoc] using
          (integrable_abs_mul_exp_abs_gaussianReal |a|).const_mul (|m' - m| * |a|)
      refine (integral_mono ((hY_exp m').sub (hY_exp m)).norm hdom fun z ↦ ?_).trans_eq ?_
      · rw [Real.norm_eq_abs]
        have hMV : |Real.exp (m' * Y z) - Real.exp (m * Y z)| ≤
            Real.exp (|a| * |z|) * |m' * Y z - m * Y z| := by
          have h : ‖Real.exp (m' * Y z) - Real.exp (m * Y z)‖ ≤
              Real.exp (|a| * |z|) * ‖m' * Y z - m * Y z‖ :=
            Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
              (f' := Real.exp) (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
              (fun s hs ↦ by
                rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
                exact Real.exp_le_exp.mpr hs.2)
              (convex_Icc (-|a| * |z|) (|a| * |z|))
              ⟨by nlinarith [hm.1, hm.2, hYz z, abs_nonneg a, abs_nonneg z, abs_le.mp (hYz z)],
               by nlinarith [hm.1, hm.2, hYz z, abs_nonneg a, abs_nonneg z, abs_le.mp (hYz z)]⟩
              ⟨by nlinarith [hm'.1, hm'.2, hYz z, abs_nonneg a, abs_nonneg z, abs_le.mp (hYz z)],
               by nlinarith [hm'.1, hm'.2, hYz z, abs_nonneg a, abs_nonneg z, abs_le.mp (hYz z)]⟩
          simpa only [Real.norm_eq_abs] using h
        calc |Real.exp (m' * Y z) - Real.exp (m * Y z)|
            ≤ Real.exp (|a| * |z|) * |m' * Y z - m * Y z| := hMV
          _ = Real.exp (|a| * |z|) * (|m' - m| * |Y z|) := by
              rw [← sub_mul, abs_mul (m' - m) (Y z)]
          _ = |m' - m| * (|Y z| * Real.exp (|a| * |z|)) := by ring
          _ ≤ |m' - m| * (|a| * |z| * Real.exp (|a| * |z|)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hYz z) (Real.exp_pos _).le) (abs_nonneg _)
      · rw [integral_const_mul]
    have hlog_diff :
        |Real.log (∫ z, Real.exp (m' * Y z) ∂gaussianReal 0 1) -
            Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1)| ≤
          |m' - m| * (D / Real.exp (-A)) := by
      have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Real.log) (f' := fun t ↦ t⁻¹)
        (fun t ht ↦ (Real.hasDerivAt_log (lt_of_lt_of_le hc_min ht).ne').hasDerivWithinAt)
        (fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc_min ht))]
          exact inv_anti₀ hc_min ht)
        (convex_Ici (Real.exp (-A)))
        (hI_lo m hm.1 hm.2) (hI_lo m' hm'.1.le hm'.2)
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
      calc |Real.log (∫ z, Real.exp (m' * Y z) ∂gaussianReal 0 1) -
              Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1)|
          ≤ (Real.exp (-A))⁻¹ * |∫ z, Real.exp (m' * Y z) ∂gaussianReal 0 1 -
              ∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1| := hMV
        _ ≤ (Real.exp (-A))⁻¹ * (|m' - m| * D) :=
            mul_le_mul_of_nonneg_left hI_diff (inv_nonneg.mpr hc_min.le)
        _ = |m' - m| * (D / Real.exp (-A)) := by ring
    have hlog_bnd : |Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1)| ≤
        max |Real.log (Real.exp (-A))| |Real.log B| := by
      have hlo_log : -max |Real.log (Real.exp (-A))| |Real.log B| ≤
          Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) := by
        have h1 := Real.log_le_log hc_min (hI_lo m hm.1 hm.2)
        have h2 := neg_abs_le (Real.log (Real.exp (-A)))
        have h3 := le_max_left |Real.log (Real.exp (-A))| |Real.log B|
        linarith
      have hhi_log : Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1) ≤
          max |Real.log (Real.exp (-A))| |Real.log B| := by
        have h1 := Real.log_le_log (mgf_pos (hY_exp m)) (hI_hi m hm.1 hm.2)
        rw [mgf] at h1
        have h2 := le_abs_self (Real.log B)
        have h3 := le_max_right |Real.log (Real.exp (-A))| |Real.log B|
        linarith
      exact abs_le.mpr ⟨hlo_log, hhi_log⟩
    have hinv_diff : |(m')⁻¹ - m⁻¹| ≤ |m' - m| * (2 / m ^ 2) := by
      rw [inv_sub_inv hm'_pos.ne' hm0, abs_div, abs_sub_comm, abs_mul,
        abs_of_pos hm'_pos, abs_of_pos hmpos, div_eq_mul_inv, mul_comm |m' - m|]
      have hle : (m' * m)⁻¹ ≤ 2 / m ^ 2 :=
        (inv_anti₀ (by positivity) (by nlinarith : m ^ 2 / 2 ≤ m' * m)).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans_eq (mul_comm _ _)
    rw [parisiLogMoment_def, parisiLogMoment_def]
    set I' := Real.log (∫ z, Real.exp (m' * Y z) ∂gaussianReal 0 1)
    set I := Real.log (∫ z, Real.exp (m * Y z) ∂gaussianReal 0 1)
    have hsplit : (m')⁻¹ * I' - m⁻¹ * I = (m')⁻¹ * (I' - I) + ((m')⁻¹ - m⁻¹) * I := by ring
    have hm'_inv : |(m')⁻¹| ≤ 2 / m := by
      rw [abs_of_pos (inv_pos.mpr hm'_pos)]
      exact (inv_anti₀ (half_pos hmpos) hm'_ge).trans_eq (by ring)
    have htot : |(m')⁻¹ * I' - m⁻¹ * I| ≤ |m' - m| * L := by
      rw [hsplit]
      calc |(m')⁻¹ * (I' - I) + ((m')⁻¹ - m⁻¹) * I|
          ≤ |(m')⁻¹ * (I' - I)| + |((m')⁻¹ - m⁻¹) * I| := abs_add_le _ _
        _ = |(m')⁻¹| * |I' - I| + |(m')⁻¹ - m⁻¹| * |I| := by rw [abs_mul, abs_mul]
        _ ≤ (2 / m) * (|m' - m| * (D / Real.exp (-A))) +
              (|m' - m| * (2 / m ^ 2)) * max |Real.log (Real.exp (-A))| |Real.log B| :=
            add_le_add (mul_le_mul hm'_inv hlog_diff (abs_nonneg _) (by positivity))
              (mul_le_mul hinv_diff hlog_bnd (abs_nonneg _) (by positivity))
        _ = |m' - m| * L := by dsimp only [L]; ring
    have hlt : |m' - m| * L < ε := by
      have hm'' : |m' - m| < ε / (L + 1) := hdist.trans_le (min_le_right _ _)
      calc |m' - m| * L
          ≤ |m' - m| * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (L + 1)) * (L + 1) := mul_lt_mul_of_pos_right hm'' (by linarith)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    exact htot.trans_lt hlt

lemma tendsto_guerraCascade_m (β : ℝ) {k : ℕ} {m : Fin k → ℝ} (hm : ∀ i, m i ∈ Set.Icc 0 1)
    (q : Fin (k + 1) → ℝ) :
    ∀ ε > 0, ∃ δ > 0, ∀ m' : Fin k → ℝ, (∀ i, m' i ∈ Set.Ioc 0 1) →
      (∀ i, |m' i - m i| < δ) →
      ∀ x, |guerraCascade β k m' q x - guerraCascade β k m q x| < ε := by
  induction k with
  | zero => intro ε hε; refine ⟨1, zero_lt_one, fun _ _ _ x ↦ by simpa [guerraCascade_zero]⟩
  | succ k ih =>
    intro ε hε
    set ϕ := guerraCascade β k (fun i ↦ m i.succ) (fun i ↦ q i.succ)
    have hϕ_lip : ∀ x y, |ϕ x - ϕ y| ≤ |x - y| :=
      guerraCascade_lip β (fun i ↦ hm i.succ) (fun i ↦ q i.succ)
    obtain ⟨δ₁, hδ₁, hstep⟩ := tendsto_guerraStep_m (β := β) (Δq := q 1 - q 0) (hm 0) hϕ_lip
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, htail⟩ := ih (fun i ↦ hm i.succ) (fun i ↦ q i.succ) (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m' hm' hdist x ↦ ?_⟩
    set ϕ' := guerraCascade β k (fun i ↦ m' i.succ) (fun i ↦ q i.succ)
    have hϕ'_lip : ∀ x y, |ϕ' x - ϕ' y| ≤ |x - y| :=
      guerraCascade_lip β (fun i ↦ ⟨(hm' i.succ).1.le, (hm' i.succ).2⟩) (fun i ↦ q i.succ)
    have hdiff_tail : ∀ y, |ϕ' y - ϕ y| ≤ ε / 2 := fun y ↦
      (htail (fun i ↦ m' i.succ) (fun i ↦ hm' i.succ)
        (fun i ↦ (hdist i.succ).trans_le (min_le_right _ _)) y).le
    have h1 := abs_guerraStep_sub_lip_phi β (m' 0) (q 1 - q 0)
      ⟨(hm' 0).1.le, (hm' 0).2⟩ hϕ'_lip hϕ_lip hdiff_tail x
    have h2 := hstep (m' 0) (hm' 0) ((hdist 0).trans_le (min_le_left _ _)) x
    rw [guerraCascade_succ, guerraCascade_succ]
    exact (abs_sub_le _ (guerraStep β (m' 0) (q 1 - q 0) ϕ x) _).trans_lt (by linarith)

end ParisiCascadeContinuity

section NestedExpectAlgebraAndPositivity

private lemma integrable_exp_nestedParisi_mul_bdd {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ)
    {g : (Fin N → ℝ) → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) * g z) (gaussVec N) := by
  have hcont : Continuous (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r
      (fun i ↦ m i.succ) (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) * g z) :=
    (Real.continuous_exp.comp (continuous_const.mul ((continuous_nestedParisi
      (fun i ↦ hm i.succ)).comp (Continuous.prodMk continuous_const (continuous_pi fun σ ↦
        continuous_const.add (continuous_const.mul (continuous_spinLin σ))))))).mul hg
  refine ((integrable_exp_nestedParisi hm a F).const_mul C).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC z) (Real.exp_pos _).le

lemma nestedExpect_finsetSum {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) {ι : Type*} (s : Finset ι)
    (Φ : ι → (Fin N → Bool) → ℝ) :
    nestedExpect N r m a F (fun σ ↦ ∑ i ∈ s, Φ i σ) =
      ∑ i ∈ s, nestedExpect N r m a F (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nestedExpect_const hm]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [nestedExpect_add hm, ih]

lemma nestedExpectPair_nonneg {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ)
    {Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ} (hΦ : ∀ σ τ, 0 ≤ Φ₂ σ τ) :
    0 ≤ nestedExpectPair N r m a F₁ F₂ Φ₂ := by
  induction r generalizing F₁ F₂ with
  | zero =>
    rw [nestedExpectPair_zero]
    exact Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun τ _ ↦
      mul_nonneg (mul_nonneg (Finset.univ.softmax_nonneg F₁ σ) (Finset.univ.softmax_nonneg F₂ τ))
        (hΦ σ τ)
  | succ r ih =>
    rw [nestedExpectPair_succ]
    refine div_nonneg (integral_nonneg fun z₁ ↦ mul_nonneg (Real.exp_pos _).le
      (integral_nonneg fun z₂ ↦ mul_nonneg (Real.exp_pos _).le
        (ih (fun i ↦ hm i.succ) (fun i ↦ a i.succ) _ _))) ?_
    exact mul_nonneg (integral_exp_nestedParisi_pos hm a F₁).le
      (integral_exp_nestedParisi_pos hm a F₂).le

lemma nestedExpect2_nonneg {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    {Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ} (hΦ : ∀ σ τ, 0 ≤ Φ₂ σ τ) :
    0 ≤ nestedExpect2 N r c m a F Φ₂ := by
  induction r generalizing c F with
  | zero =>
    cases c with
    | zero => rw [nestedExpect2_zero]; exact nestedExpectPair_nonneg hm a F F hΦ
    | succ c =>
      rw [nestedExpect2_zero_succ]
      exact Finset.sum_nonneg fun σ _ ↦ mul_nonneg (Finset.univ.softmax_nonneg F σ) (hΦ σ σ)
  | succ r ih =>
    cases c with
    | zero => rw [nestedExpect2_zero]; exact nestedExpectPair_nonneg hm a F F hΦ
    | succ c =>
      rw [nestedExpect2_succ_succ]
      refine div_nonneg (integral_nonneg fun z ↦ mul_nonneg (Real.exp_pos _).le
        (ih (fun i ↦ hm i.succ) (fun i ↦ a i.succ) _))
        (integral_exp_nestedParisi_pos hm a F).le

lemma nestedExpectPair_const {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ) (k : ℝ) :
    nestedExpectPair N r m a F₁ F₂ (fun _ _ ↦ k) = k := by
  induction r generalizing F₁ F₂ with
  | zero =>
    rw [nestedExpectPair_zero]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_softmax Finset.univ_nonempty,
      mul_one, Finset.sum_softmax Finset.univ_nonempty, one_mul]
  | succ r ih =>
    rw [nestedExpectPair_succ]
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have h1 : ∀ z₁, (∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) * nestedExpectPair N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ) (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)
          (fun _ _ ↦ k) ∂gaussVec N) =
        (∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N) * k := fun z₁ ↦ by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun z₂ ↦ by dsimp only; rw [ih hm'])
    simp_rw [h1, ← mul_assoc]
    rw [integral_mul_const, integral_mul_const]
    have hD₁ : (∫ z₁, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) ∂gaussVec N) ≠ 0 :=
      (integral_exp_nestedParisi_pos hm a F₁).ne'
    have hD₂ : (∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N) ≠ 0 :=
      (integral_exp_nestedParisi_pos hm a F₂).ne'
    field_simp [hD₁, hD₂]

lemma nestedExpect2_const {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (k : ℝ) :
    nestedExpect2 N r c m a F (fun _ _ ↦ k) = k := by
  induction r generalizing c F with
  | zero =>
    cases c with
    | zero => rw [nestedExpect2_zero, nestedExpectPair_const hm]
    | succ c =>
      rw [nestedExpect2_zero_succ, ← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty,
        one_mul]
  | succ r ih =>
    cases c with
    | zero => rw [nestedExpect2_zero, nestedExpectPair_const hm]
    | succ c =>
      rw [nestedExpect2_succ_succ]
      have h1 : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
          (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          nestedExpect2 N r c (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) (fun _ _ ↦ k) ∂gaussVec N) =
          (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
            (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N) * k := by
        rw [← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [ih (fun i ↦ hm i.succ)])
      rw [h1, mul_div_cancel_left₀ _ (integral_exp_nestedParisi_pos hm a F).ne']

lemma nestedExpectPair_add {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ)
    (Φ₂ Ψ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpectPair N r m a F₁ F₂ (fun σ τ ↦ Φ₂ σ τ + Ψ₂ σ τ) =
      nestedExpectPair N r m a F₁ F₂ Φ₂ + nestedExpectPair N r m a F₁ F₂ Ψ₂ := by
  induction r generalizing F₁ F₂ with
  | zero =>
    simp_rw [nestedExpectPair_zero, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    rw [nestedExpectPair_succ, nestedExpectPair_succ, nestedExpectPair_succ]
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hcont2 (z₁ : Fin N → ℝ) (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
        Continuous (fun z₂ : Fin N → ℝ ↦ nestedExpectPair N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ) (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) χ) :=
      (continuous_nestedExpectPair hm' χ).comp (Continuous.prodMk continuous_const
        (Continuous.prodMk continuous_const (continuous_pi fun τ ↦ continuous_const.add
          (continuous_const.mul (continuous_spinLin τ)))))
    have hInt2 (z₁ : Fin N → ℝ) (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
        Integrable (fun z₂ : Fin N → ℝ ↦
          Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r m' (fun i ↦ a i.succ) (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) χ) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_bdd hm a F₂ (hcont2 z₁ χ) fun z₂ ↦
        abs_nestedExpectPair_le hm' _ _ _ χ
    have hcont1 (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
        Continuous (fun z₁ : Fin N → ℝ ↦ ∫ z₂ : Fin N → ℝ,
          Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r m' (fun i ↦ a i.succ) (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) χ ∂gaussVec N) := by
      refine continuous_iff_continuousAt.mpr fun z₀ ↦ continuousAt_of_dominated
        (bound := fun z₂ ↦ Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) * ‖χ‖)
        (Eventually.of_forall fun z₁ ↦ ((Real.continuous_exp.comp (continuous_const.mul
          ((continuous_nestedParisi hm').comp (Continuous.prodMk continuous_const
            (continuous_pi fun τ ↦ continuous_const.add (continuous_const.mul
              (continuous_spinLin τ))))))).mul (hcont2 z₁ χ)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ ae_of_all _ fun z₂ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (abs_nestedExpectPair_le hm' _ _ _ χ)
            (Real.exp_pos _).le)
        ((integrable_exp_nestedParisi hm a F₂).mul_const ‖χ‖)
        (ae_of_all _ fun z₂ ↦ Continuous.continuousAt (continuous_const.mul
          ((continuous_nestedExpectPair hm' χ).comp (Continuous.prodMk continuous_const
            (Continuous.prodMk (continuous_pi fun σ ↦ continuous_const.add
              (continuous_const.mul (continuous_spinLin σ))) continuous_const)))))
    have hInt1 (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
        Integrable (fun z₁ : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) * ∫ z₂ : Fin N → ℝ,
            Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
              (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
            nestedExpectPair N r m' (fun i ↦ a i.succ) (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
              (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) χ ∂gaussVec N) (gaussVec N) := by
      refine integrable_exp_nestedParisi_mul_bdd hm a F₁ (hcont1 χ)
        (C := (∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N) * ‖χ‖) fun z₁ ↦ ?_
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono (hInt2 z₁ χ).norm ((integrable_exp_nestedParisi hm a F₂).mul_const ‖χ‖)
        fun z₂ ↦ ?_).trans_eq (integral_mul_const _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_nestedExpectPair_le hm' _ _ _ χ) (Real.exp_pos _).le
    have hcongr : (∫ z₁, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) * ∫ z₂, Real.exp (m 0 * nestedParisi N r m'
            (fun i ↦ a i.succ) (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) * nestedExpectPair N r m'
              (fun i ↦ a i.succ) (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
              (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) (fun σ τ ↦ Φ₂ σ τ + Ψ₂ σ τ) ∂gaussVec N
            ∂gaussVec N) =
        (∫ z₁, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) * ∫ z₂, Real.exp (m 0 * nestedParisi N r m'
              (fun i ↦ a i.succ) (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) * nestedExpectPair N r m'
                (fun i ↦ a i.succ) (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
                (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N ∂gaussVec N) +
        (∫ z₁, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) * ∫ z₂, Real.exp (m 0 * nestedParisi N r m'
              (fun i ↦ a i.succ) (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) * nestedExpectPair N r m'
                (fun i ↦ a i.succ) (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
                (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Ψ₂ ∂gaussVec N ∂gaussVec N) := by
      rw [← integral_add (hInt1 Φ₂) (hInt1 Ψ₂)]
      refine integral_congr_ae (ae_of_all _ fun z₁ ↦ ?_)
      dsimp only
      rw [← mul_add, ← integral_add (hInt2 z₁ Φ₂) (hInt2 z₁ Ψ₂)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun z₂ ↦ ?_)
      dsimp only
      rw [ih hm', mul_add]
    rw [hcongr, add_div]

lemma nestedExpect2_add {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    (Φ₂ Ψ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N r c m a F (fun σ τ ↦ Φ₂ σ τ + Ψ₂ σ τ) =
      nestedExpect2 N r c m a F Φ₂ + nestedExpect2 N r c m a F Ψ₂ := by
  induction r generalizing c F with
  | zero =>
    cases c with
    | zero =>
      rw [nestedExpect2_zero, nestedExpect2_zero, nestedExpect2_zero, nestedExpectPair_add hm]
    | succ c => simp_rw [nestedExpect2_zero_succ, mul_add, Finset.sum_add_distrib]
  | succ r ih =>
    cases c with
    | zero =>
      rw [nestedExpect2_zero, nestedExpect2_zero, nestedExpect2_zero, nestedExpectPair_add hm]
    | succ c =>
      rw [nestedExpect2_succ_succ, nestedExpect2_succ_succ, nestedExpect2_succ_succ]
      set m' : Fin r → ℝ := fun i ↦ m i.succ
      have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
      have hInt (χ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
          Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r m'
            (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) * nestedExpect2 N r c m'
              (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) χ) (gaussVec N) :=
        integrable_exp_nestedParisi_mul_bdd hm a F
          ((continuous_nestedExpect2 hm' χ).comp (Continuous.prodMk continuous_const
            (continuous_pi fun σ ↦ continuous_const.add (continuous_const.mul
              (continuous_spinLin σ)))))
          fun z ↦ abs_nestedExpect2_le hm' _ _ χ
      have hcongr : (∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ)) * nestedExpect2 N r c m' (fun i ↦ a i.succ)
              (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ τ ↦ Φ₂ σ τ + Ψ₂ σ τ) ∂gaussVec N) =
          (∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
              (fun σ ↦ F σ + a 0 * spinLin z σ)) * nestedExpect2 N r c m' (fun i ↦ a i.succ)
                (fun σ ↦ F σ + a 0 * spinLin z σ) Φ₂ ∂gaussVec N) +
          (∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
              (fun σ ↦ F σ + a 0 * spinLin z σ)) * nestedExpect2 N r c m' (fun i ↦ a i.succ)
                (fun σ ↦ F σ + a 0 * spinLin z σ) Ψ₂ ∂gaussVec N) := by
        rw [← integral_add (hInt Φ₂) (hInt Ψ₂)]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [ih hm', mul_add]
      rw [hcongr, add_div]

lemma nestedExpect2_sub {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    (Φ₂ Ψ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N r c m a F (fun σ τ ↦ Φ₂ σ τ - Ψ₂ σ τ) =
      nestedExpect2 N r c m a F Φ₂ - nestedExpect2 N r c m a F Ψ₂ := by
  have heq : (fun σ τ ↦ Φ₂ σ τ - Ψ₂ σ τ) = fun σ τ ↦ Φ₂ σ τ + (-1 : ℝ) * Ψ₂ σ τ := by
    ext σ τ; ring
  rw [heq, nestedExpect2_add hm, nestedExpect2_smul_right hm]; ring

lemma nestedParisi_zero_coupling {N k : ℕ} {m : Fin k → ℝ} (hm : ∀ i, 0 < m i)
    (F : (Fin N → Bool) → ℝ) :
    nestedParisi N k m 0 F = Finset.univ.logSumExp F := by
  induction k with
  | zero => rw [nestedParisi_zero]
  | succ k ih =>
    rw [nestedParisi_succ]
    simp only [Pi.zero_apply, zero_mul, add_zero]
    change (m 0)⁻¹ * Real.log (∫ _z : Fin N → ℝ, Real.exp (m 0 *
      nestedParisi N k (fun i ↦ m i.succ) 0 F) ∂gaussVec N) = _
    rw [ih (fun i ↦ hm i.succ), integral_const, probReal_univ, one_smul,
      Real.log_exp, ← mul_assoc, inv_mul_cancel₀ (hm 0).ne', one_mul]

private lemma logSumExp_separable (N : ℕ) (x : Fin N → ℝ) :
    Finset.univ.logSumExp (fun σ : Fin N → Bool ↦ ∑ i : Fin N, x i * isingSpin (σ i)) =
      (N : ℝ) * Real.log 2 + ∑ i : Fin N, Real.log (Real.cosh (x i)) := by
  rw [Finset.logSumExp_def]
  have h1 : ∀ σ : Fin N → Bool, Real.exp (∑ i : Fin N, x i * isingSpin (σ i)) =
      ∏ i : Fin N, Real.exp (x i * isingSpin (σ i)) := fun σ ↦ Real.exp_sum _ _
  have h2 : ∀ i : Fin N, ∑ b : Bool, Real.exp (x i * isingSpin b) = 2 * Real.cosh (x i) :=
    fun i ↦ by
      rw [Fintype.sum_bool, isingSpin_true, isingSpin_false, mul_one, mul_neg, mul_one,
        Real.cosh_eq]
      ring
  simp_rw [h1, ← Fintype.prod_sum fun (i : Fin N) (b : Bool) ↦ Real.exp (x i * isingSpin b), h2]
  rw [Real.log_prod fun i _ ↦ (mul_pos two_pos (Real.cosh_pos (x i))).ne']
  have h3 : ∑ i : Fin N, Real.log (2 * Real.cosh (x i)) =
      ∑ i : Fin N, (Real.log 2 + Real.log (Real.cosh (x i))) :=
    Finset.sum_congr rfl fun i _ ↦ Real.log_mul two_ne_zero (Real.cosh_pos (x i)).ne'
  rw [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma nestedParisi_separable {N : ℕ} (β : ℝ) {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ i, m i ∈ Set.Ioc 0 1) (q : Fin (k + 1) → ℝ) (x : Fin N → ℝ) :
    nestedParisi N k m (fun c ↦ β * √(q c.succ - q c.castSucc))
      (fun σ ↦ ∑ i : Fin N, x i * isingSpin (σ i)) =
      (N : ℝ) * Real.log 2 + ∑ i : Fin N, guerraCascade β k m q (x i) := by
  induction k generalizing x with
  | zero =>
    rw [nestedParisi_zero, logSumExp_separable]
    simp [guerraCascade_zero]
  | succ k ih =>
    rw [nestedParisi_succ]; simp_rw [guerraCascade_succ]
    set m' : Fin k → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, m' i ∈ Set.Ioc 0 1 := fun i ↦ hm i.succ
    set q' : Fin (k + 1) → ℝ := fun i ↦ q i.succ
    set ϕ : ℝ → ℝ := guerraCascade β k m' q'
    set a0 : ℝ := β * √(q 1 - q 0)
    have hϕ_lip : ∀ u v, |ϕ u - ϕ v| ≤ |u - v| :=
      guerraCascade_lip β (k := k) (m := m') (fun i ↦ ⟨(hm' i).1.le, (hm' i).2⟩) q'
    have hsep : ∀ z : Fin N → ℝ,
        nestedParisi N k m' (fun i ↦ β * √(q' i.succ - q' i.castSucc))
          (fun σ ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ) =
          (N : ℝ) * Real.log 2 + ∑ i : Fin N, ϕ (x i + a0 * z i) := fun z ↦ by
      have harg : (fun σ : Fin N → Bool ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ) =
          fun σ ↦ ∑ i : Fin N, (x i + a0 * z i) * isingSpin (σ i) := by
        ext σ; simp only [spinLin_def, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [harg]
      exact ih hm' q' (fun i ↦ x i + a0 * z i)
    have hint_g (i : Fin N) :
        Integrable (fun y : ℝ ↦ Real.exp (m 0 * ϕ (x i + a0 * y))) (gaussianReal 0 1) := by
      have heq : (fun y : ℝ ↦ Real.exp (m 0 * ϕ (x i + a0 * y))) =
          fun y ↦ Real.exp (m 0 * ϕ (x i)) * Real.exp (m 0 * (ϕ (x i + a0 * y) - ϕ (x i))) := by
        ext y; rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact (integrable_exp_lip_shift hϕ_lip (m 0) (x i) a0).const_mul _
    have hpos_g (i : Fin N) :
        0 < ∫ y : ℝ, Real.exp (m 0 * ϕ (x i + a0 * y)) ∂gaussianReal 0 1 := by
      have hmgf := mgf_pos (hint_g i)
      simpa [mgf] using hmgf
    have hint_eq : (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N k m'
          (fun i ↦ β * √(q' i.succ - q' i.castSucc))
          (fun σ ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ)) ∂gaussVec N) =
        Real.exp (m 0 * ((N : ℝ) * Real.log 2)) *
          ∏ i : Fin N, ∫ y : ℝ, Real.exp (m 0 * ϕ (x i + a0 * y)) ∂gaussianReal 0 1 := by
      have hcongr : (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N k m'
            (fun i ↦ β * √(q' i.succ - q' i.castSucc))
            (fun σ ↦ (∑ i : Fin N, x i * isingSpin (σ i)) + a0 * spinLin z σ))) =
          fun z ↦ Real.exp (m 0 * ((N : ℝ) * Real.log 2)) *
            ∏ i : Fin N, Real.exp (m 0 * ϕ (x i + a0 * z i)) := by
        ext z; rw [hsep z, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
      rw [hcongr, integral_const_mul, gaussVec_def,
        integral_fintype_prod_eq_prod (f := fun i (y : ℝ) ↦ Real.exp (m 0 * ϕ (x i + a0 * y)))]
    have hprod_pos :
        0 < ∏ i : Fin N, ∫ y : ℝ, Real.exp (m 0 * ϕ (x i + a0 * y)) ∂gaussianReal 0 1 :=
      Finset.prod_pos fun i _ ↦ hpos_g i
    have ha0_eq : β * √(q (0 : Fin (k + 1)).succ - q (0 : Fin (k + 1)).castSucc) = a0 := rfl
    have htail_eq : (fun i : Fin k ↦ β * √(q i.succ.succ - q i.succ.castSucc)) =
        fun i : Fin k ↦ β * √(q' i.succ - q' i.castSucc) := rfl
    rw [ha0_eq, htail_eq, hint_eq, Real.log_mul (Real.exp_ne_zero _) hprod_pos.ne', Real.log_exp,
      Real.log_prod fun i _ ↦ (hpos_g i).ne', mul_add, ← mul_assoc,
      inv_mul_cancel₀ (hm 0).1.ne', one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [guerraStep_def, (hm 0).1.ne', ↓reduceIte, parisiLogMoment_def]
    rfl

end NestedExpectAlgebraAndPositivity

section NestedParisiChainRule

private lemma abs_le_of_hasDerivAt_ball {f f' : ℝ → ℝ} {t₀ η C : ℝ} (hη : 0 < η)
    (hf : ∀ t ∈ Metric.ball t₀ η, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Metric.ball t₀ η, |f' t| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η, |f t| ≤ |f t₀| + η * C := by
  intro t ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hf' t₀ (Metric.mem_ball_self hη))
  have hMV := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hf s hs).hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hf' s hs)
    (convex_ball t₀ η) (Metric.mem_ball_self hη) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hMV
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hle : |f t - f t₀| ≤ η * C :=
    hMV.trans ((mul_le_mul_of_nonneg_left ht.le hC0).trans_eq (mul_comm C η))
  linarith [abs_sub_abs_le_abs_sub (f t) (f t₀)]

lemma continuous_zDerivTerm {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) (p : Fin r) :
    Continuous (fun q : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ zDerivTerm N r m q.1 q.2 p) := by
  have heq : (fun q : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ zDerivTerm N r m q.1 q.2 p) =
      fun q ↦ q.1 p * ∑ i : Fin N, (1 - ∑ c : Fin (r + 1),
        if (p : ℕ) < (c : ℕ) then parisiDeltaM r m c * nestedExpect2 N r c m q.1 q.2
          (fun σ τ ↦ isingSpin (σ i) * isingSpin (τ i)) else 0) :=
    funext fun q ↦ zDerivTerm_eq hm q.1 q.2 p
  rw [heq]
  refine ((continuous_apply p).comp continuous_fst).mul (continuous_finsetSum _ fun i _ ↦
    continuous_const.sub (continuous_finsetSum _ fun c _ ↦ ?_))
  by_cases hpc : (p : ℕ) < (c : ℕ)
  · simp only [hpc, ↓reduceIte]; exact continuous_const.mul (continuous_nestedExpect2 hm _)
  · simp only [hpc, ↓reduceIte]; exact continuous_const

/-- Chain rule for `nestedParisi N r m (a s) (F s)` along differentiable curves `(a, F)`
with bounded derivatives on `Metric.ball t₀ η`. -/
lemma hasDerivAt_nestedParisi_comp {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    {a a' : ℝ → Fin r → ℝ} {F F' : ℝ → (Fin N → Bool) → ℝ} {t₀ η : ℝ} (hη : 0 < η)
    (ha : ∀ p, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun s ↦ a s p) (a' t p) t)
    (hF : ∀ σ, ∀ t ∈ Metric.ball t₀ η, HasDerivAt (fun s ↦ F s σ) (F' t σ) t)
    (ha'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ p, |a' t p| ≤ C)
    (hF'_bnd : ∃ C, ∀ t ∈ Metric.ball t₀ η, ∀ σ, |F' t σ| ≤ C) :
    ∀ t ∈ Metric.ball t₀ η,
      HasDerivAt (fun s ↦ nestedParisi N r m (a s) (F s))
        (nestedExpect N r m (a t) (F t) (F' t) +
          ∑ p : Fin r, a' t p * zDerivTerm N r m (a t) (F t) p) t := by
  induction r generalizing F F' with
  | zero =>
    intro t ht
    simp only [nestedParisi_zero, nestedExpect_zero, Fin.sum_univ_zero, add_zero]
    exact hasDerivAt_logSumExp_comp Finset.univ_nonempty fun σ _ ↦ hF σ t ht
  | succ r ih =>
    intro t ht
    obtain ⟨Ca', hCa'⟩ := ha'_bnd
    obtain ⟨CF', hCF'⟩ := hF'_bnd
    have hCa'0 : 0 ≤ Ca' := (abs_nonneg _).trans (hCa' t₀ (Metric.mem_ball_self hη) 0)
    have hCF'0 : 0 ≤ CF' := by
      by_cases hN : Nonempty (Fin N → Bool)
      · exact (abs_nonneg _).trans (hCF' t₀ (Metric.mem_ball_self hη) hN.some)
      · exact (hN ⟨fun _ ↦ false⟩).elim
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set MA : ℝ := ‖a t₀‖ + η * Ca'
    set MF : ℝ := ‖F t₀‖ + η * CF'
    have hMA : 0 ≤ MA := by positivity
    have ha_bnd : ∀ s ∈ Metric.ball t₀ η, ‖a s‖ ≤ MA := fun s hs ↦
      (pi_norm_le_iff_of_nonneg hMA).mpr fun p ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_le_of_hasDerivAt_ball hη (ha p) (fun u hu ↦ hCa' u hu p) s hs).trans
          (add_le_add ((Real.norm_eq_abs (a t₀ p)) ▸ norm_le_pi_norm (a t₀) p) le_rfl)
    have hF_bnd : ∀ s ∈ Metric.ball t₀ η, ‖F s‖ ≤ MF := fun s hs ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun σ ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_le_of_hasDerivAt_ball hη (hF σ) (fun u hu ↦ hCF' u hu σ) s hs).trans
          (add_le_add ((Real.norm_eq_abs (F t₀ σ)) ▸ norm_le_pi_norm (F t₀) σ) le_rfl)
    obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' hMA
    set E : ℝ → (Fin N → ℝ) → ℝ := fun s z ↦
      Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a s i.succ)
        (fun σ ↦ F s σ + a s 0 * spinLin z σ))
    set YΔ : ℝ → (Fin N → ℝ) → ℝ := fun s z ↦
      nestedExpect N r m' (fun i ↦ a s i.succ) (fun σ ↦ F s σ + a s 0 * spinLin z σ)
        (fun σ ↦ F' s σ + a' s 0 * spinLin z σ) +
      ∑ q : Fin r, a' s q.succ * zDerivTerm N r m' (fun i ↦ a s i.succ)
        (fun σ ↦ F s σ + a s 0 * spinLin z σ) q
    set E' : ℝ → (Fin N → ℝ) → ℝ := fun s z ↦ m 0 * (E s z * YΔ s z)
    set C_Y : ℝ := CF' + Ca' +
      ∑ q : Fin r, Ca' * (MA * (N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c|))
    set C_tot : ℝ := m 0 * Real.exp (m 0 * ((N : ℝ) * Real.log 2 + MF + K)) * C_Y
    set bound : (Fin N → ℝ) → ℝ := fun z ↦
      C_tot * (prodExpAbs (m 0 * MA) z + vecAbsSum z * prodExpAbs (m 0 * MA) z)
    have hE_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (E s) (gaussVec N) :=
      Eventually.of_forall fun s ↦ (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_nestedParisi hm').comp (Continuous.prodMk continuous_const
          (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ))))))).aestronglyMeasurable
    have hlin_split (z : Fin N → ℝ) (F₀ : (Fin N → Bool) → ℝ) :
        nestedExpect N r m' (fun i ↦ a t i.succ) F₀ (spinLin z) =
          ∑ i : Fin N, z i * nestedExpect N r m' (fun i ↦ a t i.succ) F₀
            (fun σ ↦ isingSpin (σ i)) := by
      have harg : nestedExpect N r m' (fun i ↦ a t i.succ) F₀ (spinLin z) =
          nestedExpect N r m' (fun i ↦ a t i.succ) F₀
            (fun σ ↦ ∑ i : Fin N, z i * isingSpin (σ i)) := by congr 1
      rw [harg, nestedExpect_finsetSum hm']
      exact Finset.sum_congr rfl fun i _ ↦ nestedExpect_smul hm' _ _ _ _
    have hE'_cont : Continuous (E' t) := by
      have hX : Continuous (fun z : Fin N → ℝ ↦ nestedParisi N r m' (fun i ↦ a t i.succ)
          (fun σ ↦ F t σ + a t 0 * spinLin z σ)) :=
        (continuous_nestedParisi hm').comp (Continuous.prodMk continuous_const
          (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ))))
      have hY1 : Continuous (fun z : Fin N → ℝ ↦ nestedExpect N r m' (fun i ↦ a t i.succ)
          (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ F' t σ + a' t 0 * spinLin z σ)) := by
        have heq : (fun z : Fin N → ℝ ↦ nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ F' t σ + a' t 0 * spinLin z σ)) =
            fun z ↦ nestedExpect N r m' (fun i ↦ a t i.succ)
              (fun σ ↦ F t σ + a t 0 * spinLin z σ) (F' t) +
              a' t 0 * ∑ i : Fin N, z i * nestedExpect N r m' (fun i ↦ a t i.succ)
                (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i)) := by
          ext z
          rw [nestedExpect_add hm', nestedExpect_smul hm', hlin_split]
        rw [heq]
        refine ((continuous_nestedExpect hm' _).comp (Continuous.prodMk continuous_const
          (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ))))).add (continuous_const.mul
              (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul
                ((continuous_nestedExpect hm' _).comp (Continuous.prodMk continuous_const
                  (continuous_pi fun σ ↦ continuous_const.add
                    (continuous_const.mul (continuous_spinLin σ)))))))
      have hY2 : Continuous (fun z : Fin N → ℝ ↦ ∑ q : Fin r, a' t q.succ *
          zDerivTerm N r m' (fun i ↦ a t i.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ) q) :=
        continuous_finsetSum _ fun q _ ↦ continuous_const.mul ((continuous_zDerivTerm hm' q).comp
          (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ)))))
      exact continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul hX)).mul
        (hY1.add hY2))
    have h_diff : ∀ᵐ z ∂gaussVec N, ∀ s ∈ Metric.ball t₀ η,
        HasDerivAt (fun u ↦ E u z) (E' s z) s := by
      refine ae_of_all _ fun z s hs ↦ ?_
      have hih := ih hm' (a := fun u i ↦ a u i.succ) (a' := fun u i ↦ a' u i.succ)
        (F := fun u σ ↦ F u σ + a u 0 * spinLin z σ)
        (F' := fun u σ ↦ F' u σ + a' u 0 * spinLin z σ)
        (fun q u hu ↦ ha q.succ u hu)
        (fun σ u hu ↦ (hF σ u hu).add ((ha 0 u hu).mul_const (spinLin z σ)))
        ⟨Ca', fun u hu q ↦ hCa' u hu q.succ⟩
        ⟨CF' + Ca' * vecAbsSum z, fun u hu σ ↦ by
          refine (abs_add_le _ _).trans (add_le_add (hCF' u hu σ) ?_)
          rw [abs_mul]
          exact mul_le_mul (hCa' u hu 0) (abs_spinLin_le z σ) (abs_nonneg _) hCa'0⟩
        s hs
      exact ((hih.const_mul (m 0)).exp).congr_deriv (by dsimp only [E', E, YΔ]; ring)
    have h_bound : ∀ᵐ z ∂gaussVec N, ∀ s ∈ Metric.ball t₀ η, ‖E' s z‖ ≤ bound z := by
      refine ae_of_all _ fun z s hs ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp only [E', E, YΔ, bound]
      rw [abs_mul, abs_of_pos (hm 0), abs_mul, abs_of_pos (Real.exp_pos _)]
      have hE := exp_nestedParisi_shift_le (hm 0) hMA hK (ha_bnd s hs) (hF_bnd s hs) z
      have hY : |nestedExpect N r m' (fun i ↦ a s i.succ) (fun σ ↦ F s σ + a s 0 * spinLin z σ)
            (fun σ ↦ F' s σ + a' s 0 * spinLin z σ) +
            ∑ q : Fin r, a' s q.succ * zDerivTerm N r m' (fun i ↦ a s i.succ)
              (fun σ ↦ F s σ + a s 0 * spinLin z σ) q| ≤
          C_Y * (1 + vecAbsSum z) := by
        have h1 : |nestedExpect N r m' (fun i ↦ a s i.succ)
            (fun σ ↦ F s σ + a s 0 * spinLin z σ)
            (fun σ ↦ F' s σ + a' s 0 * spinLin z σ)| ≤ (CF' + Ca') * (1 + vecAbsSum z) := by
          have hve := vecAbsSum_nonneg z
          refine (abs_nestedExpect_le hm' _ _ _).trans ?_
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun σ ↦ ?_
          rw [Real.norm_eq_abs]
          calc |F' s σ + a' s 0 * spinLin z σ|
              ≤ |F' s σ| + |a' s 0| * |spinLin z σ| := (abs_add_le _ _).trans (by rw [abs_mul])
            _ ≤ CF' + Ca' * vecAbsSum z :=
                add_le_add (hCF' s hs σ) (mul_le_mul (hCa' s hs 0) (abs_spinLin_le z σ)
                  (abs_nonneg _) hCa'0)
            _ ≤ CF' * (1 + vecAbsSum z) + Ca' * (1 + vecAbsSum z) :=
                add_le_add (le_mul_of_one_le_right hCF'0 (by linarith))
                  (mul_le_mul_of_nonneg_left (by linarith) hCa'0)
            _ = (CF' + Ca') * (1 + vecAbsSum z) := by ring
        have h2 : |∑ q : Fin r, a' s q.succ * zDerivTerm N r m' (fun i ↦ a s i.succ)
              (fun σ ↦ F s σ + a s 0 * spinLin z σ) q| ≤
            (∑ q : Fin r, Ca' * (MA * (N : ℝ) * (1 + ∑ c : Fin (r + 1), |parisiDeltaM r m' c|))) *
              (1 + vecAbsSum z) := by
          refine (le_mul_of_one_le_right ?_ (by linarith [vecAbsSum_nonneg z])).trans' ?_
          · exact Finset.sum_nonneg fun q _ ↦ by positivity
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [abs_mul]
          have haq : |a s q.succ| ≤ MA :=
            (Real.norm_eq_abs (a s q.succ)) ▸ (norm_le_pi_norm (a s) q.succ).trans (ha_bnd s hs)
          refine mul_le_mul (hCa' s hs q.succ)
            ((abs_zDerivTerm_le hm' _ _ q).trans ?_) (abs_nonneg _) hCa'0
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haq (Nat.cast_nonneg N))
            (by positivity)
        exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [C_Y]; ring)
      calc m 0 * (E s z * |YΔ s z|)
          ≤ m 0 * ((Real.exp (m 0 * ((N : ℝ) * Real.log 2 + MF + K)) * prodExpAbs (m 0 * MA) z) *
              (C_Y * (1 + vecAbsSum z))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hE hY (abs_nonneg _)
              (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le) (hm 0).le
        _ = C_tot * (prodExpAbs (m 0 * MA) z + vecAbsSum z * prodExpAbs (m 0 * MA) z) := by
            dsimp only [C_tot]; ring
    have h_int_bound : Integrable bound (gaussVec N) :=
      ((integrable_prodExpAbs _).add (integrable_vecAbsSum_mul_prodExpAbs _)).const_mul C_tot
    have hI_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.isOpen_ball.mem_nhds ht) hE_meas (integrable_exp_nestedParisi hm (a t) (F t))
      hE'_cont.aestronglyMeasurable h_bound h_int_bound h_diff).2
    have hD_pos := integral_exp_nestedParisi_pos hm (a t) (F t)
    have hlog := (hI_deriv.log hD_pos.ne').const_mul (m 0)⁻¹
    have heq_f : (fun s ↦ nestedParisi N (r + 1) m (a s) (F s)) =
        fun s ↦ (m 0)⁻¹ * Real.log (∫ z, E s z ∂gaussVec N) := by
      ext s; rw [nestedParisi_succ]
    rw [heq_f]
    refine hlog.congr_deriv ?_
    have h_split (z : Fin N → ℝ) :
        E' t z = m 0 * (E t z * nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (F' t)) +
          (m 0 * a' t 0) * (E t z * ∑ i : Fin N, z i * nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) +
          ∑ q : Fin r, (m 0 * a' t q.succ) * (E t z * zDerivTerm N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) q) := by
      dsimp only [E', YΔ]
      rw [nestedExpect_add hm', nestedExpect_smul hm', hlin_split]
      simp only [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (by ring) ?_) ?_
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hInt1 : Integrable (fun z ↦ E t z * nestedExpect N r m' (fun i ↦ a t i.succ)
        (fun σ ↦ F t σ + a t 0 * spinLin z σ) (F' t)) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_bdd hm (a t) (F t)
        ((continuous_nestedExpect hm' (F' t)).comp (Continuous.prodMk continuous_const
          (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ)))))
        fun z ↦ abs_nestedExpect_le hm' _ _ (F' t)
    have hInt2 : Integrable (fun z ↦ E t z * ∑ i : Fin N, z i * nestedExpect N r m'
        (fun i ↦ a t i.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i)))
        (gaussVec N) := by
      have heq2 : (fun z ↦ E t z * ∑ i : Fin N, z i * nestedExpect N r m' (fun i ↦ a t i.succ)
          (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) =
          fun z ↦ ∑ i : Fin N, E t z * (z i * nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) := by
        ext z; rw [Finset.mul_sum]
      rw [heq2]
      refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
      have hcont : Continuous (fun z : Fin N → ℝ ↦ E t z * (z i * nestedExpect N r m'
          (fun j ↦ a t j.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ)
            (fun σ ↦ isingSpin (σ i)))) :=
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_nestedParisi hm').comp
          (Continuous.prodMk continuous_const (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ))))))).mul ((continuous_apply i).mul
          ((continuous_nestedExpect hm' _).comp (Continuous.prodMk continuous_const
            (continuous_pi fun σ ↦ continuous_const.add
              (continuous_const.mul (continuous_spinLin σ))))))
      obtain ⟨K₀, _, hK₀⟩ :=
        exists_bound_nestedParisi_sub_logSumExp (N := N) hm' (norm_nonneg (a t))
      refine (((integrable_vecAbsSum_mul_prodExpAbs (m 0 * ‖a t‖)).const_mul
        (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + ‖F t‖ + K₀))))).mono'
          hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul]
      have hEz := exp_nestedParisi_shift_le (hm 0) (norm_nonneg (a t)) hK₀ (a := a t) (F := F t)
        le_rfl le_rfl z
      have hzi : |z i| ≤ vecAbsSum z :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j)) (Finset.mem_univ i)
      have hne : |nestedExpect N r m' (fun j ↦ a t j.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ)
          (fun σ ↦ isingSpin (σ i))| ≤ 1 :=
        (abs_nestedExpect_le hm' _ _ _).trans ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun σ ↦
          by rw [Real.norm_eq_abs, abs_isingSpin])
      calc E t z * (|z i| * |nestedExpect N r m' _ _ _|)
          ≤ (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + ‖F t‖ + K₀)) *
              prodExpAbs (m 0 * ‖a t‖) z) * (vecAbsSum z * 1) :=
            mul_le_mul hEz (mul_le_mul hzi hne (abs_nonneg _) (vecAbsSum_nonneg z))
              (by positivity) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
        _ = Real.exp (m 0 * ((N : ℝ) * Real.log 2 + ‖F t‖ + K₀)) *
              (vecAbsSum z * prodExpAbs (m 0 * ‖a t‖) z) := by ring
    have hInt3 (q : Fin r) : Integrable (fun z ↦ E t z * zDerivTerm N r m' (fun i ↦ a t i.succ)
        (fun σ ↦ F t σ + a t 0 * spinLin z σ) q) (gaussVec N) :=
      integrable_exp_nestedParisi_mul_bdd hm (a t) (F t)
        ((continuous_zDerivTerm hm' q).comp (Continuous.prodMk continuous_const
          (continuous_pi fun σ ↦ continuous_const.add
            (continuous_const.mul (continuous_spinLin σ)))))
        fun z ↦ abs_zDerivTerm_le hm' _ _ q
    have hI'_eq : (∫ z, E' t z ∂gaussVec N) =
        m 0 * (∫ z, E t z * nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (F' t) ∂gaussVec N) +
          (m 0 * a' t 0) * (∫ z, E t z * ∑ i : Fin N, z i * nestedExpect N r m'
            (fun i ↦ a t i.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ)
            (fun σ ↦ isingSpin (σ i)) ∂gaussVec N) +
          ∑ q : Fin r, (m 0 * a' t q.succ) * (∫ z, E t z * zDerivTerm N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) q ∂gaussVec N) := by
      have h1' := hInt1.const_mul (m 0)
      have h2' := hInt2.const_mul (m 0 * a' t 0)
      have h3' : Integrable (fun z ↦ ∑ q : Fin r, (m 0 * a' t q.succ) * (E t z * zDerivTerm N r m'
          (fun i ↦ a t i.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ) q)) (gaussVec N) :=
        integrable_finsetSum Finset.univ fun q _ ↦ (hInt3 q).const_mul _
      rw [integral_congr_ae (ae_of_all _ h_split),
        integral_add (f := fun z ↦ m 0 * (E t z * nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (F' t)) +
          (m 0 * a' t 0) * (E t z * ∑ i : Fin N, z i * nestedExpect N r m' (fun i ↦ a t i.succ)
            (fun σ ↦ F t σ + a t 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))))
          (h1'.add h2') h3',
        integral_add h1' h2', integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun q _ ↦ (hInt3 q).const_mul _]
      congr 1
      exact Finset.sum_congr rfl fun q _ ↦ integral_const_mul _ _
    rw [hI'_eq, nestedExpect_succ, Fin.sum_univ_succ, zDerivTerm_succ, Fin.cases_zero]
    have htail_sum : ∑ q : Fin r, a' t q.succ * zDerivTerm N (r + 1) m (a t) (F t) q.succ =
        ∑ q : Fin r, a' t q.succ * ((∫ z, E t z * zDerivTerm N r m' (fun i ↦ a t i.succ)
          (fun σ ↦ F t σ + a t 0 * spinLin z σ) q ∂gaussVec N) / ∫ z, E t z ∂gaussVec N) :=
      Finset.sum_congr rfl fun q _ ↦ by rw [zDerivTerm_succ, Fin.cases_succ]
    rw [htail_sum]
    set D : ℝ := ∫ z, E t z ∂gaussVec N
    have hm0_ne : m 0 ≠ 0 := (hm 0).ne'
    have hsum_m0 : (∑ q : Fin r, m 0 * a' t q.succ * (∫ z, E t z * zDerivTerm N r m'
          (fun i ↦ a t i.succ) (fun σ ↦ F t σ + a t 0 * spinLin z σ) q ∂gaussVec N)) =
        m 0 * ∑ q : Fin r, a' t q.succ * (∫ z, E t z * zDerivTerm N r m' (fun i ↦ a t i.succ)
          (fun σ ↦ F t σ + a t 0 * spinLin z σ) q ∂gaussVec N) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsum_m0, mul_assoc (m 0) (a' t 0), ← mul_add, ← mul_add, mul_div_assoc, ← mul_assoc,
      inv_mul_cancel₀ hm0_ne, one_mul, add_div, add_div, Finset.sum_div, add_assoc]
    congr 1; congr 1
    · rw [mul_div_assoc]
    · exact Finset.sum_congr rfl fun q _ ↦ by rw [mul_div_assoc]

end NestedParisiChainRule

end ProbabilityTheory


