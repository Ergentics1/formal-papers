module

public import PaperLib.Dynamics.NonautonomousDichotomy.Continuous

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval

/-!
# Perturbed Evolution Families, Adapted Norms, and Analytic Integral Helpers

This module defines continuous-time perturbed evolution families satisfying the
variation-of-constants equation on $[0, \infty)$, $\mathbb{R}$, or general sets
$I \subseteq \mathbb{R}$, proves time-rescaling invariance along $C^1$ growth rates with strictly
positive derivative, introduces adapted Lyapunov norms for nonuniform exponential dichotomies, and
establishes Bochner integrability and continuity of the Lyapunov–Perron forward and backward
integral operators.

## Main declarations

- `Dynamics.IsPerturbedEvolOn`, `Dynamics.IsPerturbedHalfLineEvol`,
  `Dynamics.IsPerturbedWholeLineEvol`, `Dynamics.rescaledHalfLinePert`,
  `Dynamics.rescaledWholeLinePert`: variation-of-constants perturbed evolution families and
  time-rescaling along $C^1$ growth rates.
- `Dynamics.adaptedDichotomyNorm`, `Dynamics.norm_le_adaptedDichotomyNorm`,
  `Dynamics.adaptedDichotomyNorm_le`, `Dynamics.adaptedDichotomyNorm_eq_add_proj`,
  `Dynamics.adaptedDichotomyNorm_evol_proj_le`, `Dynamics.adaptedDichotomyNorm_contEvolBack_le`:
  adapted Lyapunov norms and their norm equivalence, splitting, and contraction bounds.
- `Dynamics.lpFwdOp`, `Dynamics.lpBwdOp`, `Dynamics.continuousOn_forwardIntegral`,
  `Dynamics.continuousOn_backwardIntegral_Ioi`, `Dynamics.continuousOn_backwardIntegral_Iio_inter`,
  `Dynamics.continuousOn_backwardIntegral_Icc`: Lyapunov–Perron integral operators and their
  integrability and continuity infrastructure.
- `Dynamics.isPerturbedWholeLineEvol_expContractionEvol`,
  `Dynamics.adaptedDichotomyNorm_expContractionEvol`: non-vacuity witnesses on `[Nontrivial]`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace Dynamics

/-! ### 1. Perturbed evolution families and time rescaling -/

section PerturbedEvolution

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Variation-of-constants relation on $I \subseteq \mathbb{R}$: $T_B$ is a perturbation of $T$ by
$B$ if $T_B(t, s) v = T(t, s) v + \int_s^t T(t, r) B(r) T_B(r, s) v\,\mathrm{d}r$ for all
$s \le t$ in $I$ and $v \in X$. -/
def IsPerturbedEvolOn (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B : ℝ → X →L[ℝ] X)
    (T_B : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  ∀ t ∈ I, ∀ s ∈ I, s ≤ t → ∀ v : X, T_B t s v = T t s v + ∫ r in s..t, T t r (B r (T_B r s v))

lemma isPerturbedEvolOn_def (I : Set ℝ) (T B : _) (T_B : ℝ → ℝ → X →L[ℝ] X) :
    IsPerturbedEvolOn I T B T_B = (∀ t ∈ I, ∀ s ∈ I, s ≤ t → ∀ v : X,
      T_B t s v = T t s v + ∫ r in s..t, T t r (B r (T_B r s v))) := rfl

@[simp, grind =]
lemma isPerturbedEvolOn_iff {I : Set ℝ} {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X} :
    IsPerturbedEvolOn I T B T_B ↔ ∀ t ∈ I, ∀ s ∈ I, s ≤ t → ∀ v : X,
      T_B t s v = T t s v + ∫ r in s..t, T t r (B r (T_B r s v)) := Iff.rfl

lemma IsPerturbedEvolOn.eq_add_integral {I : Set ℝ} {T T_B : ℝ → ℝ → X →L[ℝ] X}
    {B : ℝ → X →L[ℝ] X} (h : IsPerturbedEvolOn I T B T_B)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hst : s ≤ t) (v : X) :
    T_B t s v = T t s v + ∫ r in s..t, T t r (B r (T_B r s v)) := h t ht s hs hst v

lemma IsPerturbedEvolOn.mono {I J : Set ℝ} {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X}
    (h : IsPerturbedEvolOn I T B T_B) (hJI : J ⊆ I) : IsPerturbedEvolOn J T B T_B :=
  fun t ht s hs hst v ↦ h t (hJI ht) s (hJI hs) hst v

/-- Variation-of-constants relation on the half-line $[0, \infty)$. -/
def IsPerturbedHalfLineEvol (T : ℝ → ℝ → X →L[ℝ] X) (B : ℝ → X →L[ℝ] X)
    (T_B : ℝ → ℝ → X →L[ℝ] X) : Prop := IsPerturbedEvolOn (Ici 0) T B T_B

lemma isPerturbedHalfLineEvol_def (T T_B : ℝ → ℝ → X →L[ℝ] X) (B : ℝ → X →L[ℝ] X) :
    IsPerturbedHalfLineEvol T B T_B = IsPerturbedEvolOn (Ici 0) T B T_B := rfl

@[simp, grind =]
lemma isPerturbedHalfLineEvol_iff {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X} :
    IsPerturbedHalfLineEvol T B T_B ↔ IsPerturbedEvolOn (Ici 0) T B T_B := Iff.rfl

lemma IsPerturbedHalfLineEvol.eq_add_integral {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X}
    (h : IsPerturbedHalfLineEvol T B T_B) {t s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (v : X) :
    T_B t s v = T t s v + ∫ r in s..t, T t r (B r (T_B r s v)) := h t (hs.trans hst) s hs hst v

/-- Variation-of-constants relation on the whole line $\mathbb{R}$. -/
def IsPerturbedWholeLineEvol (T : ℝ → ℝ → X →L[ℝ] X) (B : ℝ → X →L[ℝ] X)
    (T_B : ℝ → ℝ → X →L[ℝ] X) : Prop := IsPerturbedEvolOn univ T B T_B

lemma isPerturbedWholeLineEvol_def (T T_B : ℝ → ℝ → X →L[ℝ] X) (B : ℝ → X →L[ℝ] X) :
    IsPerturbedWholeLineEvol T B T_B = IsPerturbedEvolOn univ T B T_B := rfl

@[simp, grind =]
lemma isPerturbedWholeLineEvol_iff {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X} :
    IsPerturbedWholeLineEvol T B T_B ↔ IsPerturbedEvolOn univ T B T_B := Iff.rfl

lemma IsPerturbedWholeLineEvol.eq_add_integral {T T_B : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X}
    (h : IsPerturbedWholeLineEvol T B T_B) {t s : ℝ} (hst : s ≤ t) (v : X) :
    T_B t s v = T t s v + ∫ r in s..t, T t r (B r (T_B r s v)) :=
  h t (mem_univ t) s (mem_univ s) hst v

lemma IsPerturbedWholeLineEvol.isPerturbedHalfLineEvol {T T_B : ℝ → ℝ → X →L[ℝ] X}
    {B : ℝ → X →L[ℝ] X} (h : IsPerturbedWholeLineEvol T B T_B) : IsPerturbedHalfLineEvol T B T_B :=
  h.mono (subset_univ _)

/-- Time-rescaled perturbation $\widetilde B(z) = \frac{e^z}{\mu'(\mu^{-1}(e^z))} B(\mu^{-1}(e^z))$
on $[0, \infty)$ for a half-line growth rate $\mu$. -/
noncomputable def rescaledHalfLinePert (B : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (z : ℝ) : X →L[ℝ] X :=
  (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
    B (halfLineTimeChangeFromExp μ z)

lemma rescaledHalfLinePert_def (B : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (z : ℝ) :
    rescaledHalfLinePert B μ z =
      (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
        B (halfLineTimeChangeFromExp μ z) := rfl

@[simp, grind =]
lemma rescaledHalfLinePert_apply (B : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (z : ℝ) (v : X) :
    rescaledHalfLinePert B μ z v =
      (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
        B (halfLineTimeChangeFromExp μ z) v := rfl

/-- Time-rescaled perturbation $\widetilde B(z) = \frac{e^z}{\mu'(\mu^{-1}(e^z))} B(\mu^{-1}(e^z))$
on $\mathbb{R}$ for a whole-line growth rate $\mu$. -/
noncomputable def rescaledWholeLinePert (B : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (z : ℝ) : X →L[ℝ] X :=
  (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) • B (wholeLineTimeChangeFromExp μ z)

lemma rescaledWholeLinePert_def (B : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (z : ℝ) :
    rescaledWholeLinePert B μ z = (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) •
      B (wholeLineTimeChangeFromExp μ z) := rfl

@[simp, grind =]
lemma rescaledWholeLinePert_apply (B : ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (z : ℝ) (v : X) :
    rescaledWholeLinePert B μ z v = (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) •
      B (wholeLineTimeChangeFromExp μ z) v := rfl

lemma continuousOn_rescaledHalfLinePert {B : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hc1 : ContDiffOn ℝ 1 μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (rescaledHalfLinePert B μ) (Ici 0) := by
  obtain ⟨_, hcont_deriv⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hc1
  have hφ := continuousOn_halfLineTimeChangeFromExp hμ
  have hmap : MapsTo (halfLineTimeChangeFromExp μ) (Ici 0) (Ici 0) :=
    fun _ hz ↦ nonneg_halfLineTimeChangeFromExp hμ hz
  exact ContinuousOn.smul (Real.continuous_exp.continuousOn.div
    (hcont_deriv.comp hφ hmap) fun z hz ↦ (hpos _ (hmap hz)).ne') (hB.comp hφ hmap)

lemma continuous_rescaledWholeLinePert {B : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ)
    (hpos : ∀ t, 0 < deriv μ t) (hB : Continuous B) :
    Continuous (rescaledWholeLinePert B μ) := by
  obtain ⟨_, hcont_deriv⟩ := contDiff_one_iff_deriv.mp hc1
  have hφ := continuous_wholeLineTimeChangeFromExp hμ
  exact (Real.continuous_exp.div (hcont_deriv.comp hφ) fun z ↦ (hpos _).ne').smul (hB.comp hφ)

private lemma rescaled_pert_norm_aux {Bval : X →L[ℝ] X} {d μval c ε z : ℝ}
    (hd : 0 < d) (hμval : μval = Real.exp z) (hB : ‖Bval‖ ≤ c * d / μval ^ (1 + ε)) :
    ‖(Real.exp z / d) • Bval‖ ≤ c * Real.exp (-ε * z) := by
  have hrpow : Real.exp z ^ (1 + ε) = Real.exp z * Real.exp (ε * z) := by
    rw [Real.rpow_add (Real.exp_pos z), Real.rpow_one, Real.rpow_def_of_pos (Real.exp_pos z),
      Real.log_exp, mul_comm z ε]
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos z).le hd.le)]
  refine (mul_le_mul_of_nonneg_left hB (div_nonneg (Real.exp_pos z).le hd.le)).trans_eq ?_
  rw [hμval, hrpow, show -ε * z = -(ε * z) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos z).ne', (Real.exp_pos (ε * z)).ne', hd.ne']

lemma norm_rescaledHalfLinePert_le {B : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {c ε : ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t)
    (hB : ∀ t ≥ 0, ‖B t‖ ≤ c * derivWithin μ (Ici 0) t / μ t ^ (1 + ε)) {z : ℝ} (hz : 0 ≤ z) :
    ‖rescaledHalfLinePert B μ z‖ ≤ c * Real.exp (-ε * z) :=
  rescaled_pert_norm_aux (hpos _ (nonneg_halfLineTimeChangeFromExp hμ hz))
    (apply_halfLineTimeChangeFromExp hμ hz) (hB _ (nonneg_halfLineTimeChangeFromExp hμ hz))

lemma norm_rescaledWholeLinePert_le {B : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {c ε : ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hpos : ∀ t, 0 < deriv μ t)
    (hB : ∀ t, ‖B t‖ ≤ c * deriv μ t / (μ t * (max (μ t) (μ t)⁻¹) ^ ε)) (z : ℝ) :
    ‖rescaledWholeLinePert B μ z‖ ≤ c * Real.exp (-ε * |z|) := by
  have hd := hpos (wholeLineTimeChangeFromExp μ z)
  have hμval := apply_wholeLineTimeChangeFromExp hμ z
  rw [rescaledWholeLinePert, norm_smul,
    Real.norm_of_nonneg (div_nonneg (Real.exp_pos z).le hd.le)]
  refine (mul_le_mul_of_nonneg_left (hB _) (div_nonneg (Real.exp_pos z).le hd.le)).trans_eq ?_
  rw [hμval, max_exp_inv_exp_rpow, show -ε * |z| = -(ε * |z|) by ring, Real.exp_neg]
  field_simp [(Real.exp_pos z).ne', (Real.exp_pos (ε * |z|)).ne', hd.ne']

/-- Time-rescaling from growth rate $\mu$ to $\exp$ preserves the variation-of-constants equation
on $[0, \infty)$ without requiring continuity in the second argument of $T$. -/
theorem IsPerturbedHalfLineEvol.rescaled {T : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X}
    {T_B : ℝ → ℝ → X →L[ℝ] X} (hpert : IsPerturbedHalfLineEvol T B T_B)
    {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) (hdiff : DifferentiableOn ℝ μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) :
    IsPerturbedHalfLineEvol (rescaledHalfLineEvol T μ Real.exp)
      (rescaledHalfLinePert B μ) (rescaledHalfLineEvol T_B μ Real.exp) := by
  intro t ht s hs hst v
  have hφ_mono := (strictMonoOn_halfLineTimeChangeFromExp hμ).monotoneOn hs ht hst
  have heq := hpert.eq_add_integral (nonneg_halfLineTimeChangeFromExp hμ hs) hφ_mono v
  simp only [rescaledHalfLineEvol_apply, ← halfLineTimeChangeFromExp_apply]
  rw [heq]; congr 1
  have hcont : ContinuousOn (halfLineTimeChangeFromExp μ) (uIcc s t) :=
    (continuousOn_halfLineTimeChangeFromExp hμ).mono
      (by rw [uIcc_of_le hst]; exact fun _ hz ↦ hs.trans hz.1)
  have hderiv : ∀ z ∈ Ioo (min s t) (max s t), HasDerivAt (halfLineTimeChangeFromExp μ)
      (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) z := fun z hz ↦ by
    rw [min_eq_left hst, max_eq_right hst] at hz
    exact hasDerivAt_halfLineTimeChangeFromExp hμ hdiff hpos (hs.trans_lt hz.1)
  have hnn : ∀ z ∈ Ioo (min s t) (max s t),
      0 ≤ Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z) := fun z hz ↦ by
    rw [min_eq_left hst, max_eq_right hst] at hz
    exact div_nonneg (Real.exp_pos z).le
      (hpos _ (nonneg_halfLineTimeChangeFromExp hμ (hs.trans hz.1.le))).le
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hcont hderiv hnn]
  exact intervalIntegral.integral_congr fun z _ ↦ by
    simp only [Function.comp_apply, rescaledHalfLinePert_apply, map_smul]

/-- Time-rescaling from growth rate $\mu$ to $\exp$ preserves the variation-of-constants equation
on $\mathbb{R}$ without requiring continuity in the second argument of $T$. -/
theorem IsPerturbedWholeLineEvol.rescaled {T : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X}
    {T_B : ℝ → ℝ → X →L[ℝ] X} (hpert : IsPerturbedWholeLineEvol T B T_B)
    {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (hdiff : Differentiable ℝ μ)
    (hpos : ∀ t, 0 < deriv μ t) :
    IsPerturbedWholeLineEvol (rescaledWholeLineEvol T μ Real.exp)
      (rescaledWholeLinePert B μ) (rescaledWholeLineEvol T_B μ Real.exp) := by
  intro t _ s _ hst v
  have heq := hpert.eq_add_integral ((strictMono_wholeLineTimeChangeFromExp hμ).monotone hst) v
  simp only [rescaledWholeLineEvol_apply, ← wholeLineTimeChangeFromExp_apply]
  rw [heq]; congr 1
  rw [← intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (continuous_wholeLineTimeChangeFromExp hμ).continuousOn
    (fun z _ ↦ hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff hpos z)
    (fun z _ ↦ div_nonneg (Real.exp_pos z).le (hpos _).le)]
  exact intervalIntegral.integral_congr fun z _ ↦ by
    simp only [Function.comp_apply, rescaledWholeLinePert_apply, map_smul]

end PerturbedEvolution

/-! ### 2. Adapted Lyapunov norm for nonuniform exponential dichotomies -/

section AdaptedNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma exp_dichotomy_fwd_bound {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hst : s ≤ t) :
    ‖(T t s).comp (P s)‖ ≤ N * Real.exp (-ν * (t - s)) * Real.exp (ε * |s|) := by
  have hb := hdich.2.2.2.2.2.2.1 t ht s hs hst
  rw [← Real.exp_sub, ← Real.exp_mul, max_exp_inv_exp_rpow] at hb
  simpa only [mul_comm _ (-ν)] using hb

lemma exp_dichotomy_bwd_bound {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hts : t ≤ s) :
    ‖contEvolBack T P t s‖ ≤ N * Real.exp (-ν * (s - t)) * Real.exp (ε * |s|) := by
  have hb := hdich.2.2.2.2.2.2.2 t ht s hs hts
  rw [contEvolBack_comp_id_sub_proj, ← Real.exp_sub, ← Real.exp_mul, max_exp_inv_exp_rpow] at hb
  simpa only [mul_comm _ (-ν)] using hb

private lemma exp_dichotomy_norm_le_const {ν ε N d r t₁ : ℝ} (hν : 0 < ν) (hε : 0 ≤ ε)
    (hN : 0 ≤ N) (hd : 0 ≤ d) (ht₁ : |r| ≤ t₁) :
    N * Real.exp (-ν * d) * Real.exp (ε * |r|) ≤ N * Real.exp (ε * t₁) :=
  (mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hN)
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₁ hε)) (Real.exp_nonneg _)
    (mul_nonneg hN zero_le_one)).trans_eq (by ring)

lemma exp_dichotomy_fwd_apply_le {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t r t₁ : ℝ} (ht : t ∈ I) (hr : r ∈ I) (hrt : r ≤ t) (ht₁ : |r| ≤ t₁) (v : X) :
    ‖T t r (P r v)‖ ≤ N * Real.exp (ε * t₁) * ‖v‖ :=
  ((ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) v).trans (mul_le_mul_of_nonneg_right
    (exp_dichotomy_fwd_bound hdich ht hr hrt) (norm_nonneg v))).trans
    (mul_le_mul_of_nonneg_right (exp_dichotomy_norm_le_const hdich.1 hdich.2.1
      (zero_le_one.trans hdich.2.2.1) (sub_nonneg.mpr hrt) ht₁) (norm_nonneg v))

lemma exp_dichotomy_bwd_apply_le {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t r t₁ : ℝ} (ht : t ∈ I) (hr : r ∈ I) (htr : t ≤ r) (ht₁ : |r| ≤ t₁) (v : X) :
    ‖contEvolBack T P t r v‖ ≤ N * Real.exp (ε * t₁) * ‖v‖ :=
  ((ContinuousLinearMap.le_opNorm (contEvolBack T P t r) v).trans (mul_le_mul_of_nonneg_right
    (exp_dichotomy_bwd_bound hdich ht hr htr) (norm_nonneg v))).trans
    (mul_le_mul_of_nonneg_right (exp_dichotomy_norm_le_const hdich.1 hdich.2.1
      (zero_le_one.trans hdich.2.2.1) (sub_nonneg.mpr htr) ht₁) (norm_nonneg v))

lemma exp_dichotomy_id_sub_proj_comm {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hst : s ≤ t) :
    (T t s).comp (ContinuousLinearMap.id ℝ X - P s) =
      (ContinuousLinearMap.id ℝ X - P t).comp (T t s) := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.id_comp, hdich.2.2.2.2.1 t ht s hs hst]

lemma exp_dichotomy_proj_apply_proj {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (x : X) : P t (P t x) = P t x := by
  simpa only [mul_apply_eq_comp] using DFunLike.congr_fun (hdich.2.2.2.1 t ht).eq x

/-- Adapted Lyapunov norm $\|x\|_t$ on $I \subseteq \mathbb{R}$ associated with a nonuniform
exponential dichotomy $(T, P, \nu)$:
$$
  \|x\|_t \coloneqq
    \sup_{\tau \ge t} \bigl(e^{\nu(\tau - t)} \|T(\tau, t) P(t) x\|\bigr)
    + \sup_{\tau \in I \cap (-\infty, t]} \bigl(e^{\nu(t - \tau)}
      \|T_{\mathrm{back}}(\tau, t) x\|\bigr).
$$ -/
noncomputable def adaptedDichotomyNorm (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X)
    (P : ℝ → X →L[ℝ] X) (ν t : ℝ) (x : X) : ℝ :=
  sSup ((fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖) '' Ici t) +
    sSup ((fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖) '' (I ∩ Iic t))

lemma adaptedDichotomyNorm_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (ν t : ℝ) (x : X) :
    adaptedDichotomyNorm I T P ν t x =
      sSup ((fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖) '' Ici t) +
        sSup ((fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖) ''
          (I ∩ Iic t)) := rfl

private lemma adapted_exp_cancel {ν d ε t N n : ℝ} :
    Real.exp (ν * d) * (N * Real.exp (-ν * d) * Real.exp (ε * t) * n) =
      N * Real.exp (ε * t) * n := by
  rw [show Real.exp (ν * d) * (N * Real.exp (-ν * d) * Real.exp (ε * t) * n) =
    N * (Real.exp (ν * d) * Real.exp (-ν * d)) * Real.exp (ε * t) * n by ring,
    ← Real.exp_add, show ν * d + -ν * d = 0 by ring, Real.exp_zero, mul_one]

private lemma adapted_fwd_term_le {I : Set ℝ} (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t τ : ℝ} (ht : t ∈ I) (hτ : t ≤ τ) (x : X) :
    Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖ ≤ N * Real.exp (ε * |t|) * ‖x‖ :=
  (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm ((T τ t).comp (P t)) x).trans
    (mul_le_mul_of_nonneg_right (exp_dichotomy_fwd_bound hdich (hI_up hτ ht) ht hτ)
      (norm_nonneg x))) (Real.exp_nonneg _)).trans_eq adapted_exp_cancel

private lemma adapted_bwd_term_le {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t τ : ℝ}
    (ht : t ∈ I) (hτ : τ ∈ I) (hτt : τ ≤ t) (x : X) :
    Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖ ≤ N * Real.exp (ε * |t|) * ‖x‖ :=
  (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm (contEvolBack T P τ t) x).trans
    (mul_le_mul_of_nonneg_right (exp_dichotomy_bwd_bound hdich hτ ht hτt) (norm_nonneg x)))
    (Real.exp_nonneg _)).trans_eq adapted_exp_cancel

private lemma bddAbove_adapted_fwd {I : Set ℝ} (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (x : X) :
    BddAbove ((fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖) '' Ici t) :=
  ⟨N * Real.exp (ε * |t|) * ‖x‖, by
    rintro _ ⟨τ, hτ, rfl⟩; exact adapted_fwd_term_le hI_up hdich ht hτ x⟩

private lemma bddAbove_adapted_bwd {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (x : X) :
    BddAbove ((fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖) '' (I ∩ Iic t)) :=
  ⟨N * Real.exp (ε * |t|) * ‖x‖, by
    rintro _ ⟨τ, hτ, rfl⟩; exact adapted_bwd_term_le hdich ht hτ.1 hτ.2 x⟩

private lemma csSup_image_zero {S : Set ℝ} (hS : S.Nonempty) {f : ℝ → ℝ}
    (hf : ∀ τ ∈ S, f τ = 0) : sSup (f '' S) = 0 := by
  rw [show f '' S = {0} from Set.ext fun y ↦ ⟨by rintro ⟨τ, hτ, rfl⟩; exact hf τ hτ,
    by rintro rfl; obtain ⟨τ, hτ⟩ := hS; exact ⟨τ, hτ, hf τ hτ⟩⟩, csSup_singleton]

@[simp]
lemma adaptedDichotomyNorm_zero (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (ν : ℝ) {t : ℝ} (ht : t ∈ I) : adaptedDichotomyNorm I T P ν t 0 = 0 := by
  rw [adaptedDichotomyNorm_def, csSup_image_zero (S := Ici t) ⟨t, le_rfl⟩ (fun _ _ ↦ by simp),
    csSup_image_zero (S := I ∩ Iic t) ⟨t, ⟨ht, le_rfl⟩⟩ (fun _ _ ↦ by simp), add_zero]

/-- Lower bound $\|x\| \le \|x\|_t$ for the adapted Lyapunov norm. -/
theorem norm_le_adaptedDichotomyNorm {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (x : X) : ‖x‖ ≤ adaptedDichotomyNorm I T P ν t x := by
  rw [adaptedDichotomyNorm_def]
  have h1 : ‖P t x‖ ≤ sSup ((fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖) '' Ici t) := by
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul, hT.diag ht,
      ContinuousLinearMap.id_apply] using
        le_csSup (bddAbove_adapted_fwd hI_up hdich ht x) ⟨t, le_rfl, rfl⟩
  have h2 : ‖(ContinuousLinearMap.id ℝ X - P t) x‖ ≤
      sSup ((fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖) '' (I ∩ Iic t)) := by
    simpa only [sub_self, mul_zero, Real.exp_zero, one_mul,
      contEvolBack_self (hT.diag ht) (hdich.2.2.2.1 t ht)] using
        le_csSup (bddAbove_adapted_bwd hdich ht x) ⟨t, ⟨ht, le_rfl⟩, rfl⟩
  exact ((show ‖x‖ = ‖P t x + (ContinuousLinearMap.id ℝ X - P t) x‖ by simp).le.trans
    (norm_add_le _ _)).trans (add_le_add h1 h2)

/-- Nonnegativity of the adapted Lyapunov norm. -/
lemma adaptedDichotomyNorm_nonneg {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (x : X) : 0 ≤ adaptedDichotomyNorm I T P ν t x :=
  (norm_nonneg x).trans (norm_le_adaptedDichotomyNorm hI_up hT hdich ht x)

/-- Upper bound $\|x\|_t \le 2 N e^{\varepsilon |t|} \|x\|$ for the adapted Lyapunov norm. -/
theorem adaptedDichotomyNorm_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t : ℝ} (ht : t ∈ I) (x : X) :
    adaptedDichotomyNorm I T P ν t x ≤ 2 * N * Real.exp (ε * |t|) * ‖x‖ := by
  rw [adaptedDichotomyNorm_def]
  have h1 := csSup_le (s := (fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖) '' Ici t)
    ⟨_, ⟨t, le_rfl, rfl⟩⟩ (by rintro _ ⟨τ, hτ, rfl⟩; exact adapted_fwd_term_le hI_up hdich ht hτ x)
  have h2 := csSup_le
    (s := (fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖) '' (I ∩ Iic t))
    ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩
    (by rintro _ ⟨τ, hτ, rfl⟩; exact adapted_bwd_term_le hdich ht hτ.1 hτ.2 x)
  linarith

/-- Triangle inequality for the adapted Lyapunov norm. -/
theorem adaptedDichotomyNorm_add_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t : ℝ} (ht : t ∈ I) (x y : X) :
    adaptedDichotomyNorm I T P ν t (x + y) ≤
      adaptedDichotomyNorm I T P ν t x + adaptedDichotomyNorm I T P ν t y := by
  have hsub : ∀ (S : Set ℝ), S.Nonempty → ∀ (L : ℝ → X →L[ℝ] X) (w : ℝ → ℝ),
      BddAbove ((fun τ ↦ Real.exp (w τ) * ‖L τ x‖) '' S) →
      BddAbove ((fun τ ↦ Real.exp (w τ) * ‖L τ y‖) '' S) →
      sSup ((fun τ ↦ Real.exp (w τ) * ‖L τ (x + y)‖) '' S) ≤
        sSup ((fun τ ↦ Real.exp (w τ) * ‖L τ x‖) '' S) +
          sSup ((fun τ ↦ Real.exp (w τ) * ‖L τ y‖) '' S) := fun S hS L w hbx hby ↦
    csSup_le (hS.image _) <| by
      rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [map_add]
      exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_nonneg _)).trans_eq
        (mul_add _ _ _)).trans (add_le_add (le_csSup hbx ⟨τ, hτ, rfl⟩) (le_csSup hby ⟨τ, hτ, rfl⟩))
  rw [adaptedDichotomyNorm_def, adaptedDichotomyNorm_def, adaptedDichotomyNorm_def]
  have h1 := hsub (Ici t) ⟨t, le_rfl⟩ (fun τ ↦ (T τ t).comp (P t)) (fun τ ↦ ν * (τ - t))
    (bddAbove_adapted_fwd hI_up hdich ht x) (bddAbove_adapted_fwd hI_up hdich ht y)
  simp only [ContinuousLinearMap.comp_apply] at h1
  have h2 := hsub (I ∩ Iic t) ⟨t, ⟨ht, le_rfl⟩⟩ (fun τ ↦ contEvolBack T P τ t)
    (fun τ ↦ ν * (t - τ)) (bddAbove_adapted_bwd hdich ht x) (bddAbove_adapted_bwd hdich ht y)
  linarith

private lemma csSup_smul_eq (S : Set ℝ) (hS : S.Nonempty) {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : BddAbove (f '' S)) (hg : BddAbove (g '' S)) (hfg : ∀ τ ∈ S, g τ = a * f τ) :
    sSup (g '' S) = a * sSup (f '' S) := by
  refine le_antisymm (csSup_le (hS.image g) ?_) ((le_div_iff₀' ha).mp <| csSup_le (hS.image f) ?_)
  · rintro _ ⟨τ, hτ, rfl⟩; rw [hfg τ hτ]
    exact mul_le_mul_of_nonneg_left (le_csSup hf ⟨τ, hτ, rfl⟩) ha.le
  · rintro _ ⟨τ, hτ, rfl⟩; rw [le_div_iff₀' ha, ← hfg τ hτ]; exact le_csSup hg ⟨τ, hτ, rfl⟩

/-- Positive homogeneity of the adapted Lyapunov norm. -/
theorem adaptedDichotomyNorm_smul {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (a : ℝ) (x : X) :
    adaptedDichotomyNorm I T P ν t (a • x) = |a| * adaptedDichotomyNorm I T P ν t x := by
  by_cases ha : a = 0
  · simp [ha, adaptedDichotomyNorm_zero I T P ν ht]
  · have ha_pos : 0 < |a| := abs_pos.mpr ha
    rw [adaptedDichotomyNorm_def, adaptedDichotomyNorm_def, mul_add]
    congr 1
    · exact csSup_smul_eq (Ici t) ⟨t, le_rfl⟩ ha_pos (bddAbove_adapted_fwd hI_up hdich ht x)
        (bddAbove_adapted_fwd hI_up hdich ht (a • x)) fun τ _ ↦ by
          rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]; ring
    · exact csSup_smul_eq (I ∩ Iic t) ⟨t, ⟨ht, le_rfl⟩⟩ ha_pos (bddAbove_adapted_bwd hdich ht x)
        (bddAbove_adapted_bwd hdich ht (a • x)) fun τ _ ↦ by
          rw [map_smul, norm_smul, Real.norm_eq_abs]; ring

/-- Negation invariance of the adapted Lyapunov norm. -/
lemma adaptedDichotomyNorm_neg {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t : ℝ} (ht : t ∈ I) (x : X) :
    adaptedDichotomyNorm I T P ν t (-x) = adaptedDichotomyNorm I T P ν t x := by
  simpa using adaptedDichotomyNorm_smul hI_up hdich ht (-1) x

/-- Exact projection splitting $\|x\|_t = \|P(t) x\|_t + \|(\mathrm{Id} - P(t)) x\|_t$. -/
theorem adaptedDichotomyNorm_eq_add_proj {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) (x : X) :
    adaptedDichotomyNorm I T P ν t x = adaptedDichotomyNorm I T P ν t (P t x) +
      adaptedDichotomyNorm I T P ν t ((ContinuousLinearMap.id ℝ X - P t) x) := by
  have hid := exp_dichotomy_proj_apply_proj hdich ht x
  have hbwd_P : ∀ τ, contEvolBack T P τ t (P t x) = 0 := fun τ ↦ by
    simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
      DFunLike.congr_fun (contEvolBack_comp_proj (T := T) (P := P) (t := τ) (s := t)) x
  have hbwd_Q : ∀ τ, contEvolBack T P τ t ((ContinuousLinearMap.id ℝ X - P t) x) =
      contEvolBack T P τ t x := fun τ ↦ by
    simpa only [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (contEvolBack_comp_id_sub_proj T P τ t) x
  have hzero1 := csSup_image_zero (S := I ∩ Iic t) ⟨t, ⟨ht, le_rfl⟩⟩
    (f := fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t (P t x)‖)
    fun _ _ ↦ by simp [hbwd_P]
  have hzero2 := csSup_image_zero (S := Ici t) ⟨t, le_rfl⟩
    (f := fun τ : ℝ ↦ Real.exp (ν * (τ - t)) *
      ‖T τ t (P t ((ContinuousLinearMap.id ℝ X - P t) x))‖) fun _ _ ↦ by simp [hid]
  rw [adaptedDichotomyNorm_def, adaptedDichotomyNorm_def, adaptedDichotomyNorm_def, hzero1, hzero2,
    add_zero, zero_add]
  simp only [hid, hbwd_Q]

/-- Forward contraction estimate $\|T(t, s) P(s) x\|_t \le e^{-\nu(t - s)} \|x\|_s$ for
$s \le t$ in $I$. -/
theorem adaptedDichotomyNorm_evol_proj_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t s : ℝ} (hs : s ∈ I) (hst : s ≤ t) (x : X) :
    adaptedDichotomyNorm I T P ν t (T t s (P s x)) ≤
      Real.exp (-ν * (t - s)) * adaptedDichotomyNorm I T P ν s x := by
  have ht : t ∈ I := hI_up hst hs
  have hcomm : T t s (P s x) = P t (T t s x) :=
    DFunLike.congr_fun (hdich.2.2.2.2.1 t ht s hs hst) x
  have hPt : P t (T t s (P s x)) = T t s (P s x) := by
    rw [hcomm, exp_dichotomy_proj_apply_proj hdich ht]
  have hbwd0 := csSup_image_zero (S := I ∩ Iic t) ⟨t, ⟨ht, le_rfl⟩⟩
    (f := fun τ : ℝ ↦ Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t (T t s (P s x))‖)
    fun τ _ ↦ by
      have h0 : contEvolBack T P τ t (T t s (P s x)) = 0 := by
        rw [hcomm]; simpa only [ContinuousLinearMap.comp_apply, zero_apply] using
          DFunLike.congr_fun (contEvolBack_comp_proj (T := T) (P := P) (t := τ) (s := t)) (T t s x)
      simp [h0]
  have hbwd_nn : 0 ≤ sSup ((fun τ : ℝ ↦ Real.exp (ν * (s - τ)) *
      ‖contEvolBack T P τ s x‖) '' (I ∩ Iic s)) := le_trans (mul_nonneg (Real.exp_nonneg _)
    (norm_nonneg _)) (le_csSup (bddAbove_adapted_bwd hdich hs x) ⟨s, ⟨hs, le_rfl⟩, rfl⟩)
  rw [adaptedDichotomyNorm_def, adaptedDichotomyNorm_def, hbwd0, add_zero]
  refine le_trans (csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ ?_) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hbwd_nn) (Real.exp_nonneg _))
  rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [hPt, hT.comp_apply (hI_up hτ ht) ht hs hst hτ]
  exact (show Real.exp (ν * (τ - t)) * ‖T τ s (P s x)‖ =
      Real.exp (-ν * (t - s)) * (Real.exp (ν * (τ - s)) * ‖T τ s (P s x)‖) by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring).le.trans (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_adapted_fwd hI_up hdich hs x) ⟨τ, hst.trans hτ, rfl⟩)
      (Real.exp_nonneg _))

/-- Backward contraction estimate $\|T_{\mathrm{back}}(t, s) x\|_t \le e^{-\nu(s - t)} \|x\|_s$
for $t \le s$ in $I$. -/
theorem adaptedDichotomyNorm_contEvolBack_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t s : ℝ} (ht : t ∈ I) (hts : t ≤ s) (x : X) :
    adaptedDichotomyNorm I T P ν t (contEvolBack T P t s x) ≤
      Real.exp (-ν * (s - t)) * adaptedDichotomyNorm I T P ν s x := by
  have hs : s ∈ I := hI_up hts ht
  have hfwd0 := csSup_image_zero (S := Ici t) ⟨t, le_rfl⟩
    (f := fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t (contEvolBack T P t s x))‖)
    fun _ _ ↦ by simp [proj_apply_contEvolBack]
  have hfwd_nn : 0 ≤ sSup ((fun τ : ℝ ↦ Real.exp (ν * (τ - s)) * ‖T τ s (P s x)‖) '' Ici s) :=
    le_trans (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (le_csSup (bddAbove_adapted_fwd hI_up hdich hs x) ⟨s, le_rfl, rfl⟩)
  rw [adaptedDichotomyNorm_def, adaptedDichotomyNorm_def, hfwd0, zero_add]
  refine le_trans (csSup_le ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩ ?_) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hfwd_nn) (Real.exp_nonneg _))
  rintro _ ⟨τ, hτ, rfl⟩; dsimp only
  have hcomp : contEvolBack T P τ t (contEvolBack T P t s x) = contEvolBack T P τ s x := by
    simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun
      (contEvolBack_comp (hT.comp hs ht hτ.1 hτ.2 hts) (hdich.2.2.2.1 t ht) (hdich.2.2.2.1 s hs)
        (hdich.2.2.2.2.2.1 t ht τ hτ.1 hτ.2) (hdich.2.2.2.2.2.1 s hs t ht hts)) x
  rw [hcomp]
  exact (show Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ s x‖ =
      Real.exp (-ν * (s - t)) * (Real.exp (ν * (s - τ)) * ‖contEvolBack T P τ s x‖) by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring).le.trans (mul_le_mul_of_nonneg_left
      (le_csSup (bddAbove_adapted_bwd hdich hs x) ⟨τ, ⟨hτ.1, hτ.2.trans hts⟩, rfl⟩)
      (Real.exp_nonneg _))

lemma adaptedDichotomyNorm_integral_le [CompleteSpace X] {I : Set ℝ}
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν t : ℝ} (ht : t ∈ I) {μm : Measure ℝ}
    {f : ℝ → X} (hf : Integrable f μm) {g₁ g₂ : ℝ → ℝ} (hg₁ : Integrable g₁ μm)
    (hg₂ : Integrable g₂ μm)
    (h1 : ∀ τ ≥ t, ∀ᵐ r ∂μm, Real.exp (ν * (τ - t)) * ‖T τ t (P t (f r))‖ ≤ g₁ r)
    (h2 : ∀ τ ∈ I ∩ Iic t, ∀ᵐ r ∂μm,
      Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t (f r)‖ ≤ g₂ r) :
    adaptedDichotomyNorm I T P ν t (∫ r, f r ∂μm) ≤ (∫ r, g₁ r ∂μm) + ∫ r, g₂ r ∂μm := by
  have hstep : ∀ (L : X →L[ℝ] X) (w : ℝ) (g : ℝ → ℝ), Integrable g μm →
      (∀ᵐ r ∂μm, Real.exp w * ‖L (f r)‖ ≤ g r) →
      Real.exp w * ‖L (∫ r, f r ∂μm)‖ ≤ ∫ r, g r ∂μm := fun L w g hg hle ↦ by
    rw [(L.integral_comp_comm hf).symm]
    exact ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (Real.exp_nonneg _)).trans_eq (integral_const_mul _ _).symm).trans
        (integral_mono_ae (((L.integrable_comp hf).norm).const_mul _) hg hle)
  rw [adaptedDichotomyNorm_def]
  exact add_le_add
    (csSup_le ⟨_, ⟨t, le_rfl, rfl⟩⟩ <| by
      rintro _ ⟨τ, hτ, rfl⟩; exact hstep ((T τ t).comp (P t)) _ g₁ hg₁ (h1 τ hτ))
    (csSup_le ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩ <| by
      rintro _ ⟨τ, hτ, rfl⟩; exact hstep (contEvolBack T P τ t) _ g₂ hg₂ (h2 τ hτ))

lemma adaptedDichotomyNorm_tsum_le [CompleteSpace X] {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t : ℝ} (ht : t ∈ I)
    {f : ℕ → X} {u : ℕ → ℝ} (hf_sum : Summable fun k ↦ ‖f k‖) (hu_sum : Summable u)
    (hfu : ∀ k, adaptedDichotomyNorm I T P ν t (f k) ≤ u k) :
    adaptedDichotomyNorm I T P ν t (∑' k, f k) ≤ ∑' k, u k := by
  rw [adaptedDichotomyNorm_def]
  have hf_nn : ∀ k, 0 ≤ sSup ((fun τ : ℝ ↦ Real.exp (ν * (τ - t)) * ‖T τ t (P t (f k))‖) ''
      Ici t) := fun k ↦ le_trans (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (le_csSup (bddAbove_adapted_fwd hI_up hdich ht _) ⟨t, le_rfl, rfl⟩)
  have hb_nn : ∀ k, 0 ≤ sSup ((fun τ : ℝ ↦ Real.exp (ν * (t - τ)) *
      ‖contEvolBack T P τ t (f k)‖) '' (I ∩ Iic t)) := fun k ↦ le_trans
    (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (le_csSup (bddAbove_adapted_bwd hdich ht _) ⟨t, ⟨ht, le_rfl⟩, rfl⟩)
  have hu1 := Summable.of_nonneg_of_le hf_nn
    (fun k ↦ (le_add_of_nonneg_right (hb_nn k)).trans (hfu k)) hu_sum
  have hu2 := Summable.of_nonneg_of_le hb_nn
    (fun k ↦ (le_add_of_nonneg_left (hf_nn k)).trans (hfu k)) hu_sum
  have hstep : ∀ (L : X →L[ℝ] X) (w : ℝ) {v : ℕ → ℝ}, Summable v →
      (∀ k, Real.exp w * ‖L (f k)‖ ≤ v k) →
      Real.exp w * ‖L (∑' k, f k)‖ ≤ ∑' k, v k := fun L w _ hv hle ↦ by
    have hg : Summable fun k ↦ ‖L (f k)‖ := Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun k ↦ ContinuousLinearMap.le_opNorm _ _) (hf_sum.mul_left _)
    rw [L.map_tsum hf_sum.of_norm]
    exact ((mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hg)
      (Real.exp_nonneg _)).trans_eq (tsum_mul_left).symm).trans
        ((hg.mul_left _).tsum_le_tsum hle hv)
  refine (add_le_add (csSup_le (s := (fun τ : ℝ ↦ Real.exp (ν * (τ - t)) *
      ‖T τ t (P t (∑' k, f k))‖) '' Ici t) ⟨_, ⟨t, le_rfl, rfl⟩⟩ ?_)
    (csSup_le (s := (fun τ : ℝ ↦ Real.exp (ν * (t - τ)) *
      ‖contEvolBack T P τ t (∑' k, f k)‖) '' (I ∩ Iic t)) ⟨_, ⟨t, ⟨ht, le_rfl⟩, rfl⟩⟩ ?_))
    |>.trans ((hu1.tsum_add hu2).symm.le.trans ((hu1.add hu2).tsum_le_tsum hfu hu_sum))
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hstep ((T τ t).comp (P t)) _ hu1 fun k ↦
      le_csSup (bddAbove_adapted_fwd hI_up hdich ht (f k)) ⟨τ, hτ, rfl⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hstep (contEvolBack T P τ t) _ hu2 fun k ↦
      le_csSup (bddAbove_adapted_bwd hdich ht (f k)) ⟨τ, hτ, rfl⟩

lemma adaptedDichotomyNorm_pert_le {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {B : ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N c : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    (hB_bound : ∀ r ∈ I, ‖B r‖ ≤ c * Real.exp (-ε * |r|)) {r : ℝ} (hr : r ∈ I) (x : X) :
    adaptedDichotomyNorm I T P ν r (B r x) ≤ 2 * c * N * adaptedDichotomyNorm I T P ν r x := by
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  have hc : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg (B r)).trans (hB_bound r hr)) (Real.exp_pos _)
  calc adaptedDichotomyNorm I T P ν r (B r x)
      ≤ 2 * N * Real.exp (ε * |r|) * ‖B r x‖ := adaptedDichotomyNorm_le hI_up hdich hr (B r x)
    _ ≤ 2 * N * Real.exp (ε * |r|) * (c * Real.exp (-ε * |r|) * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hB_bound r hr) (norm_nonneg x))) (by positivity)
    _ = 2 * c * N * ‖x‖ := by
        rw [show 2 * N * Real.exp (ε * |r|) * (c * Real.exp (-ε * |r|) * ‖x‖) =
          2 * c * N * (Real.exp (ε * |r|) * Real.exp (-ε * |r|)) * ‖x‖ by ring,
          ← Real.exp_add, show ε * |r| + -ε * |r| = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ 2 * c * N * adaptedDichotomyNorm I T P ν r x :=
        mul_le_mul_of_nonneg_left (norm_le_adaptedDichotomyNorm hI_up hT hdich hr x) (by positivity)

lemma le_adaptedDichotomyNorm_fwd {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t τ : ℝ} (ht : t ∈ I)
    (hτ : t ≤ τ) (x : X) :
    Real.exp (ν * (τ - t)) * ‖T τ t (P t x)‖ ≤ adaptedDichotomyNorm I T P ν t x := by
  rw [adaptedDichotomyNorm_def]
  exact le_add_of_le_of_nonneg (le_csSup (bddAbove_adapted_fwd hI_up hdich ht x) ⟨τ, hτ, rfl⟩)
    (le_trans (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (le_csSup (bddAbove_adapted_bwd hdich ht x) ⟨t, ⟨ht, le_rfl⟩, rfl⟩))

lemma le_adaptedDichotomyNorm_bwd {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N) {t τ : ℝ} (ht : t ∈ I)
    (hτ : τ ∈ I) (hτt : τ ≤ t) (x : X) :
    Real.exp (ν * (t - τ)) * ‖contEvolBack T P τ t x‖ ≤ adaptedDichotomyNorm I T P ν t x := by
  rw [adaptedDichotomyNorm_def]
  exact le_add_of_nonneg_of_le (le_trans (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
    (le_csSup (bddAbove_adapted_fwd hI_up hdich ht x) ⟨t, le_rfl, rfl⟩))
    (le_csSup (bddAbove_adapted_bwd hdich ht x) ⟨τ, ⟨hτ, hτt⟩, rfl⟩)

end AdaptedNorm

/-! ### 3. Right-continuity, Bochner integrability, and continuity -/

section AnalyticHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
lemma aestronglyMeasurable_of_rightContinuous {f : ℝ → X} {S : Set ℝ}
    (hS : MeasurableSet S) (hrc : ∀ r ∈ S, ContinuousWithinAt f (Ici r) r) :
    AEStronglyMeasurable f (volume.restrict S) := by
  let approx : ℕ → ℝ → X := fun n r ↦ f ((⌈(2 : ℝ) ^ n * r⌉ : ℝ) / (2 : ℝ) ^ n)
  have hmeas : ∀ n, AEStronglyMeasurable (approx n) (volume.restrict S) := fun n ↦
    ((StronglyMeasurable.of_discrete
      (f := fun k : ℤ ↦ f ((k : ℝ) / (2 : ℝ) ^ n))).comp_measurable
      ((measurable_const.mul measurable_id).ceil)).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas ?_
  filter_upwards [ae_restrict_mem hS] with r hr
  have hpos : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n ↦ by positivity
  have hge : ∀ n : ℕ, r ≤ (⌈(2 : ℝ) ^ n * r⌉ : ℝ) / (2 : ℝ) ^ n := fun n ↦ by
    rw [le_div_iff₀ (hpos n), mul_comm]; exact Int.le_ceil _
  have hlt : ∀ n : ℕ, (⌈(2 : ℝ) ^ n * r⌉ : ℝ) / (2 : ℝ) ^ n < r + 1 / (2 : ℝ) ^ n := fun n ↦
    (div_lt_div_of_pos_right (Int.ceil_lt_add_one _) (hpos n)).trans_eq
      (by field_simp [(hpos n).ne'])
  have hhalf : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).congr fun n ↦ by rw [inv_pow, one_div]
  refine (hrc r hr).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hge⟩)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hhalf) hge (fun n ↦ (hlt n).le)

lemma exists_opNorm_bound_evol [CompleteSpace X] {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsEvolutionFamilyOn I T) {s₀ t₁ : ℝ} (hs₀ : s₀ ∈ I) :
    ∃ M ≥ 0, ∀ t ∈ Icc s₀ t₁, ‖T t s₀‖ ≤ M := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun t : Icc s₀ t₁ ↦ T t.1 s₀) fun x ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hT.continuousOn hs₀ x).mono fun t (ht : t ∈ Icc s₀ t₁) ↦ ⟨hI_up ht.1 hs₀, ht.1⟩)
    exact ⟨M, fun t ↦ hM t.1 t.2⟩
  exact ⟨max C 0, le_max_right C 0, fun t ht ↦ (hC ⟨t, ht⟩).trans (le_max_left C 0)⟩

lemma continuousOn_evol_apply [CompleteSpace X] {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsEvolutionFamilyOn I T) {s₀ t₁ : ℝ} (hs₀ : s₀ ∈ I)
    {S : Set ℝ} (hS : S ⊆ Icc s₀ t₁) {h : ℝ → X} (hh : ContinuousOn h S) :
    ContinuousOn (fun t ↦ T t s₀ (h t)) S := by
  obtain ⟨M, _, hM⟩ := exists_opNorm_bound_evol hI_up hT hs₀ (t₁ := t₁)
  intro t₀ ht₀; rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht1 : Tendsto (fun t ↦ M * ‖h t - h t₀‖) (𝓝[S] t₀) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp (hh t₀ ht₀)).const_mul M
  have ht2 : Tendsto (fun t ↦ ‖T t s₀ (h t₀) - T t₀ s₀ (h t₀)‖) (𝓝[S] t₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ((hT.continuousOn hs₀ (h t₀)).mono
      (fun t ht ↦ ⟨hI_up (hS ht).1 hs₀, (hS ht).1⟩) t₀ ht₀)
  refine squeeze_zero_norm' ?_ (by simpa only [add_zero] using ht1.add ht2)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _),
    show T t s₀ (h t) - T t₀ s₀ (h t₀) =
      T t s₀ (h t - h t₀) + (T t s₀ (h t₀) - T t₀ s₀ (h t₀)) by rw [map_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hM t (hS ht)) (norm_nonneg _))) le_rfl)

private lemma tendsto_sub_evol_nhdsGE {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} (hT : IsEvolutionFamilyOn I T) {r₀ : ℝ} (hr₀ : r₀ ∈ I) {g : ℝ → X}
    (hg : ContinuousWithinAt g (Ici r₀) r₀) :
    Tendsto (fun r ↦ g r - T r r₀ (g r₀)) (𝓝[Ici r₀] r₀) (𝓝 0) := by
  have h2 : Tendsto (fun r ↦ T r r₀ (g r₀)) (𝓝[Ici r₀] r₀) (𝓝 (g r₀)) := by
    simpa only [hT.diag hr₀, ContinuousLinearMap.id_apply] using
      ((hT.continuousOn hr₀ (g r₀)).mono
        (fun r (hr : r ∈ Ici r₀) ↦ ⟨hI_up hr hr₀, hr⟩) r₀ le_rfl).tendsto
  simpa only [sub_self] using hg.tendsto.sub h2

private lemma abs_le_max_abs_of_mem_Icc {a b r : ℝ} (h1 : a ≤ r) (h2 : r ≤ b) :
    |r| ≤ max |a| |b| :=
  abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

lemma rightContinuous_evol_proj_comp {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s t : ℝ} (hs : s ∈ I) {g : ℝ → X} (hg : ContinuousOn g (Icc s t))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ico s t) :
    ContinuousWithinAt (fun r ↦ T t r (P r (g r))) (Ici r₀) r₀ := by
  have hr₀_mem : r₀ ∈ I := hI_up hr₀.1 hs
  have ht_mem : t ∈ I := hI_up hr₀.2.le hr₀_mem
  have hmem : Icc r₀ t ∈ 𝓝[Ici r₀] r₀ := Icc_mem_nhdsGE hr₀.2
  have hg_at : ContinuousWithinAt g (Ici r₀) r₀ :=
    (hg.mono (Icc_subset_Icc_left hr₀.1) r₀ ⟨le_rfl, hr₀.2.le⟩).mono_of_mem_nhdsWithin hmem
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    simpa only [norm_zero, mul_zero] using
      ((tendsto_sub_evol_nhdsGE hI_up hT hr₀_mem hg_at).norm).const_mul
        (N * Real.exp (ε * max |r₀| |t|)))
  filter_upwards [hmem] with r hr
  have hr_mem : r ∈ I := hI_up hr.1 hr₀_mem
  have hcomm := DFunLike.congr_fun (hdich.2.2.2.2.1 r hr_mem r₀ hr₀_mem hr.1) (g r₀)
  rw [Real.norm_of_nonneg (norm_nonneg _), show T t r (P r (g r)) - T t r₀ (P r₀ (g r₀)) =
      T t r (P r (g r - T r r₀ (g r₀))) by
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    rw [map_sub, map_sub, sub_right_inj, ← hcomm, hT.comp_apply ht_mem hr_mem hr₀_mem hr.1 hr.2]]
  exact exp_dichotomy_fwd_apply_le hdich ht_mem hr_mem hr.2
    (abs_le_max_abs_of_mem_Icc hr.1 hr.2) _

lemma rightContinuous_contEvolBack_comp {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t : ℝ} (ht : t ∈ I) {g : ℝ → X} (hg : ContinuousOn g (Ici t))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ici t) :
    ContinuousWithinAt (fun r ↦ contEvolBack T P t r (g r)) (Ici r₀) r₀ := by
  have hr₀_mem : r₀ ∈ I := hI_up hr₀ ht
  have hg_at : ContinuousWithinAt g (Ici r₀) r₀ := hg.mono (Ici_subset_Ici.mpr hr₀) r₀ le_rfl
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (by
    simpa only [norm_zero, mul_zero] using
      ((tendsto_sub_evol_nhdsGE hI_up hT hr₀_mem hg_at).norm).const_mul
        (N * Real.exp (ε * max |r₀| |r₀ + 1|)))
  filter_upwards [Icc_mem_nhdsGE (lt_add_one r₀)] with r hr
  have hr_mem : r ∈ I := hI_up hr.1 hr₀_mem
  have hcomp := DFunLike.congr_fun
    (contEvolBack_comp (hT.comp hr_mem hr₀_mem ht hr₀ hr.1) (hdich.2.2.2.1 r₀ hr₀_mem)
      (hdich.2.2.2.1 r hr_mem) (hdich.2.2.2.2.2.1 r₀ hr₀_mem t ht hr₀)
      (hdich.2.2.2.2.2.1 r hr_mem r₀ hr₀_mem hr.1)) (T r r₀ (g r₀))
  have hQ : (ContinuousLinearMap.id ℝ X - P r₀) (g r₀) ∈ LinearMap.ker (P r₀ : X →ₗ[ℝ] X) := by
    simp [exp_dichotomy_proj_apply_proj hdich hr₀_mem]
  have hback_r : contEvolBack T P r₀ r (T r r₀ (g r₀)) =
      (ContinuousLinearMap.id ℝ X - P r₀) (g r₀) :=
    (eq_contEvolBack_of_mem_ker (hdich.2.2.2.1 r hr_mem)
      (hdich.2.2.2.2.2.1 r hr_mem r₀ hr₀_mem hr.1) hQ
      (DFunLike.congr_fun (exp_dichotomy_id_sub_proj_comm hdich hr_mem hr₀_mem hr.1) (g r₀))).symm
  rw [Real.norm_of_nonneg (norm_nonneg _), show contEvolBack T P t r (g r) -
      contEvolBack T P t r₀ (g r₀) = contEvolBack T P t r (g r - T r r₀ (g r₀)) by
    simp only [ContinuousLinearMap.comp_apply] at hcomp; rw [map_sub, sub_right_inj, ← hcomp,
      hback_r]; exact (DFunLike.congr_fun (contEvolBack_comp_id_sub_proj T P t r₀) (g r₀)).symm]
  exact exp_dichotomy_bwd_apply_le hdich ht hr_mem (hr₀.trans hr.1)
    (abs_le_max_abs_of_mem_Icc hr.1 hr.2) _

lemma intervalIntegrable_evol_proj_comp {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s t : ℝ} (hs : s ∈ I) (hst : s ≤ t) {g : ℝ → X} (hg : ContinuousOn g (Icc s t)) :
    IntervalIntegrable (fun r ↦ T t r (P r (g r))) volume s t := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (integrableOn_const (C := N * Real.exp (ε * max |s| |t|) * max M 0)
    (hs := measure_Ioo_lt_top.ne)).mono'
    (aestronglyMeasurable_of_rightContinuous measurableSet_Ioo fun r hr ↦
      rightContinuous_evol_proj_comp hI_up hT hdich hs hg ⟨hr.1.le, hr.2⟩) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (exp_dichotomy_fwd_apply_le hdich (hI_up hst hs) (hI_up hr.1.le hs) hr.2.le
    (abs_le_max_abs_of_mem_Icc hr.1.le hr.2.le) (g r)).trans
    (mul_le_mul_of_nonneg_left ((hM r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left M 0))
      (mul_nonneg (zero_le_one.trans hdich.2.2.1) (Real.exp_nonneg _)))

lemma intervalIntegrable_contEvolBack_comp {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t s : ℝ} (ht : t ∈ I) (hts : t ≤ s) {g : ℝ → X} (hg : ContinuousOn g (Icc t s)) :
    IntervalIntegrable (fun r ↦ contEvolBack T P t r (g r)) volume t s := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hts]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hgext : ContinuousOn (fun r ↦ g (min r s)) (Ici t) :=
    hg.comp (continuous_id.min continuous_const).continuousOn fun r hr ↦
      ⟨le_min hr hts, min_le_right r s⟩
  have hmeas : AEStronglyMeasurable (fun r ↦ contEvolBack T P t r (g r))
      (volume.restrict (Ioo t s)) :=
    (aestronglyMeasurable_of_rightContinuous measurableSet_Ioo fun r hr ↦
      rightContinuous_contEvolBack_comp hI_up hT hdich ht hgext hr.1.le).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr; simp [min_eq_left hr.2.le]
  refine (integrableOn_const (C := N * Real.exp (ε * max |t| |s|) * max M 0)
    (hs := measure_Ioo_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  exact (exp_dichotomy_bwd_apply_le hdich ht (hI_up hr.1.le ht) hr.1.le
    (abs_le_max_abs_of_mem_Icc hr.1.le hr.2.le) (g r)).trans
    (mul_le_mul_of_nonneg_left ((hM r ⟨hr.1.le, hr.2.le⟩).trans (le_max_left M 0))
      (mul_nonneg (zero_le_one.trans hdich.2.2.1) (Real.exp_nonneg _)))

private lemma exp_eps_cancel_aux {N C a b ε r : ℝ} :
    N * Real.exp (a + b) * Real.exp (ε * r) * (C * Real.exp (-ε * r)) =
      N * C * Real.exp a * Real.exp b := by
  rw [Real.exp_add, show N * (Real.exp a * Real.exp b) * Real.exp (ε * r) *
      (C * Real.exp (-ε * r)) = N * C * Real.exp a * Real.exp b *
      (Real.exp (ε * r) * Real.exp (-ε * r)) by ring,
    ← Real.exp_add, show ε * r + -ε * r = 0 by ring, Real.exp_zero, mul_one]

lemma integrableOn_Ioi_contEvolBack_comp {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t C : ℝ} (ht : t ∈ I) {g : ℝ → X} (hg : ContinuousOn g (Ici t))
    (hg_bound : ∀ r ≥ t, ‖g r‖ ≤ C * Real.exp (-ε * |r|)) :
    IntegrableOn (fun r ↦ contEvolBack T P t r (g r)) (Ioi t) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hdich.1) t).const_mul
    (N * C * Real.exp (ν * t))).mono'
    (aestronglyMeasurable_of_rightContinuous measurableSet_Ioi fun r hr ↦
      rightContinuous_contEvolBack_comp hI_up hT hdich ht hg hr.le) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  refine (((ContinuousLinearMap.le_opNorm (contEvolBack T P t r) (g r)).trans
    (mul_le_mul_of_nonneg_right (exp_dichotomy_bwd_bound hdich ht (hI_up hr.le ht) hr.le)
      (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hg_bound r hr.le) (by positivity))).trans_eq ?_
  rw [show -ν * (r - t) = ν * t + -ν * r by ring]; exact exp_eps_cancel_aux

lemma integrableOn_Iio_inter_evol_proj_comp {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {t C : ℝ} (ht : t ∈ I) {g : ℝ → X} (hg : ContinuousOn g (I ∩ Iic t))
    (hg_bound : ∀ r ∈ I ∩ Iic t, ‖g r‖ ≤ C * Real.exp (-ε * |r|)) :
    IntegrableOn (fun r ↦ T t r (P r (g r))) (I ∩ Iio t) := by
  have hmeas := aestronglyMeasurable_of_rightContinuous (hI_meas.inter measurableSet_Iio)
    fun r hr ↦ rightContinuous_evol_proj_comp hI_up hT hdich hr.1
      (hg.mono fun u (hu : u ∈ Icc r t) ↦ ⟨hI_up hu.1 hr.1, hu.2⟩) ⟨le_rfl, hr.2⟩
  refine (((integrableOn_exp_mul_Iic hdich.1 t).mono_set
    (fun (_ : ℝ) (hr : _ ∈ I ∩ Iio t) ↦ hr.2.le)).const_mul
    (N * C * Real.exp (-ν * t))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (hI_meas.inter measurableSet_Iio)] with r hr
  have hN : 0 ≤ N := zero_le_one.trans hdich.2.2.1
  refine (((ContinuousLinearMap.le_opNorm ((T t r).comp (P r)) (g r)).trans
    (mul_le_mul_of_nonneg_right (exp_dichotomy_fwd_bound hdich ht hr.1 hr.2.le)
      (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (hg_bound r ⟨hr.1, hr.2.le⟩) (by positivity))).trans_eq ?_
  rw [show -ν * (t - r) = -ν * t + ν * r by ring]; exact exp_eps_cancel_aux

lemma continuousOn_forwardIntegral {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s : ℝ} (hs : s ∈ I) {g : ℝ → X} (hg : ContinuousOn g (Ici s)) :
    ContinuousOn (fun t ↦ ∫ r in s..t, T t r (P r (g r))) (Ici s) := by
  intro t₀ ht₀
  have hIcc_mem : Icc s (t₀ + 1) ∈ 𝓝[Ici s] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun t ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (Icc_subset_Ici_self : Icc s (t₀ + 1) ⊆ Ici s))
  set K := N * Real.exp (ε * max |s| |t₀ + 1|) * max M 0
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (zero_le_one.trans hdich.2.2.1) (Real.exp_nonneg _))
    (le_max_right M 0)
  have hrew : ∀ t ∈ Icc s (t₀ + 1), (∫ r in s..t, T t r (P r (g r))) =
      ∫ r in Ioc s (t₀ + 1), (Ioc s t).indicator (fun r ↦ T t r (P r (g r))) r := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    congr 1; ext r; by_cases hr : r ∈ Ioc s t
    · simp [hr, Ioc_subset_Ioc_right ht.2 hr]
    · simp only [indicator_of_notMem hr]; by_cases hr' : r ∈ Ioc s (t₀ + 1) <;> simp [hr, hr']
  rw [ContinuousWithinAt]
  refine (tendsto_congr' (by filter_upwards [hIcc_mem] with t ht; exact (hrew t ht).symm)).mp ?_
  rw [hrew t₀ ⟨ht₀, (lt_add_one t₀).le⟩]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K) ?_ ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
  · filter_upwards [hIcc_mem] with t ht
    have hint := intervalIntegrable_evol_proj_comp hI_up hT hdich hs ht.1
      (hg.mono (Icc_subset_Ici_self : Icc s t ⊆ Ici s))
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Ioc_right ht.2)]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1 |>.mp hint).aestronglyMeasurable
  · filter_upwards [hIcc_mem] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    by_cases hrt : r ∈ Ioc s t
    · rw [indicator_of_mem hrt]
      exact (exp_dichotomy_fwd_apply_le hdich (hI_up ht.1 hs) (hI_up hrt.1.le hs) hrt.2
        (abs_le_max_abs_of_mem_Icc hr.1.le hr.2) (g r)).trans
        (mul_le_mul_of_nonneg_left ((hM r ⟨hr.1.le, hr.2⟩).trans (le_max_left M 0))
          (mul_nonneg (zero_le_one.trans hdich.2.2.1) (Real.exp_nonneg _)))
    · rw [indicator_of_notMem hrt, norm_zero]; exact hK
  · have hne : ∀ᵐ r ∂volume.restrict (Ioc s (t₀ + 1)), r ≠ t₀ := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact (by simp [ae_iff, measure_singleton] : ∀ᵐ r : ℝ, r ≠ t₀).mono fun _ h _ ↦ h
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with r hr hrt₀
    rcases lt_or_gt_of_ne hrt₀ with hlt | hgt
    · rw [indicator_of_mem (⟨hr.1, hlt.le⟩ : r ∈ Ioc s t₀)]
      refine Tendsto.congr' (by
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with t ht
        exact (indicator_of_mem (⟨hr.1, ht.le⟩ : r ∈ Ioc s t) _).symm) ?_
      have hr_mem : r ∈ I := hI_up hr.1.le hs
      exact ((hT.continuousOn hr_mem (P r (g r))).continuousAt
        (inter_mem (Filter.mem_of_superset (Ici_mem_nhds hlt) fun _ hu ↦ hI_up hu hr_mem)
          (Ici_mem_nhds hlt))).tendsto.mono_left nhdsWithin_le_nhds
    · rw [indicator_of_notMem (fun (h : r ∈ Ioc s t₀) ↦ not_lt_of_ge h.2 hgt)]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hgt)] with t ht
        exact (indicator_of_notMem (fun (h : r ∈ Ioc s t) ↦ not_lt_of_ge h.2 ht) _).symm)

lemma evol_apply_contEvolBack {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hT : IsEvolutionFamilyOn I T)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {a t r : ℝ} (ha : a ∈ I) (ht : t ∈ I) (hr : r ∈ I) (hat : a ≤ t) (htr : t ≤ r) (v : X) :
    T t a (contEvolBack T P a r v) = contEvolBack T P t r v := by
  have hcomp := DFunLike.congr_fun
    (contEvolBack_comp (hT.comp hr ht ha hat htr) (hdich.2.2.2.1 t ht) (hdich.2.2.2.1 r hr)
      (hdich.2.2.2.2.2.1 t ht a ha hat) (hdich.2.2.2.2.2.1 r hr t ht htr)) v
  simp only [ContinuousLinearMap.comp_apply] at hcomp
  rw [← hcomp, apply_contEvolBack (hdich.2.2.2.1 t ht) (hdich.2.2.2.2.2.1 t ht a ha hat)]
  simp [proj_apply_contEvolBack]

lemma backwardIntegral_Ioi_eq_evol [CompleteSpace X] {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s₀ t C : ℝ} (hs₀ : s₀ ∈ I) (hst : s₀ ≤ t) {g : ℝ → X}
    (hg : ContinuousOn g (Ici s₀)) (hg_bound : ∀ r ≥ s₀, ‖g r‖ ≤ C * Real.exp (-ε * |r|)) :
    (∫ r in Ioi t, contEvolBack T P t r (g r)) =
      T t s₀ ((∫ r in Ioi s₀, contEvolBack T P s₀ r (g r)) -
        ∫ r in s₀..t, contEvolBack T P s₀ r (g r)) := by
  have ht : t ∈ I := hI_up hst hs₀
  have hint_s₀ := integrableOn_Ioi_contEvolBack_comp hI_up hT hdich hs₀ hg hg_bound
  have hsplit : (∫ r in Ioi s₀, contEvolBack T P s₀ r (g r)) -
      (∫ r in s₀..t, contEvolBack T P s₀ r (g r)) = ∫ r in Ioi t, contEvolBack T P s₀ r (g r) := by
    rw [intervalIntegral.integral_of_le hst]
    have h1 := setIntegral_union (Ioc_disjoint_Ioi_same (a := s₀) (b := t)) measurableSet_Ioi
      (hint_s₀.mono_set Ioc_subset_Ioi_self) (hint_s₀.mono_set (Ioi_subset_Ioi hst))
    rw [Ioc_union_Ioi_eq_Ioi hst] at h1; rw [h1, add_sub_cancel_left]
  rw [hsplit, ← (T t s₀).integral_comp_comm (hint_s₀.mono_set (Ioi_subset_Ioi hst))]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
    (evol_apply_contEvolBack hT hdich hs₀ ht (hI_up hr.le ht) hst hr.le (g r)).symm

lemma continuousOn_backwardIntegral_Ioi [CompleteSpace X] {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s C : ℝ} (hs : s ∈ I) {g : ℝ → X}
    (hg : ContinuousOn g (Ici s)) (hg_bound : ∀ r ≥ s, ‖g r‖ ≤ C * Real.exp (-ε * |r|)) :
    ContinuousOn (fun t ↦ ∫ r in Ioi t, contEvolBack T P t r (g r)) (Ici s) := by
  intro t₀ ht₀
  have hIcc_mem : Icc s (t₀ + 1) ∈ 𝓝[Ici s] t₀ :=
    mem_nhdsWithin.mpr ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun t ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  let h : ℝ → X := fun t ↦ (∫ r in Ioi s, contEvolBack T P s r (g r)) -
    ∫ r in s..t, contEvolBack T P s r (g r)
  have heq : ∀ t ∈ Icc s (t₀ + 1), (∫ r in Ioi t, contEvolBack T P t r (g r)) = T t s (h t) :=
    fun t ht ↦ backwardIntegral_Ioi_eq_evol hI_up hT hdich hs ht.1 hg hg_bound
  have hh_cont : ContinuousOn h (Icc s (t₀ + 1)) := by
    have hint := intervalIntegrable_contEvolBack_comp hI_up hT hdich hs
      (ht₀.trans (lt_add_one t₀).le) (hg.mono (Icc_subset_Ici_self : Icc s (t₀ + 1) ⊆ Ici s))
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le (ht₀.trans (lt_add_one t₀).le)] at hprim; exact continuousOn_const.sub hprim
  exact ((continuousOn_evol_apply hI_up hT hs Subset.rfl hh_cont).congr heq t₀
    ⟨ht₀, (lt_add_one t₀).le⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr hIcc_mem))

lemma exists_lower_nhdsWithin {I : Set ℝ} (hI_up : IsUpperSet I) {s t₀ : ℝ}
    (ht₀ : t₀ ∈ I ∩ Iic s) : ∃ a ∈ I, a ≤ t₀ ∧ Icc a s ∈ 𝓝[I ∩ Iic s] t₀ := by
  by_cases hlt : ∃ a ∈ I, a < t₀
  · obtain ⟨a, ha, hat₀⟩ := hlt
    exact ⟨a, ha, hat₀.le, mem_nhdsWithin.mpr
      ⟨Ioi a, isOpen_Ioi, hat₀, fun _ hr ↦ ⟨hr.1.le, hr.2.2⟩⟩⟩
  · refine ⟨t₀, ht₀.1, le_rfl, ?_⟩
    rw [show I ∩ Iic s = Icc t₀ s from Set.ext fun r ↦
      ⟨fun ⟨hrI, hrs⟩ ↦ ⟨by by_contra hcon; exact hlt ⟨r, hrI, not_le.mp hcon⟩, hrs⟩,
       fun ⟨ht₀r, hrs⟩ ↦ ⟨hI_up ht₀r ht₀.1, hrs⟩⟩]
    exact self_mem_nhdsWithin

lemma continuousOn_backwardIntegral_Iio_inter [CompleteSpace X] {I : Set ℝ}
    (hI_meas : MeasurableSet I) (hI_up : IsUpperSet I) {T : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ} (hT : IsEvolutionFamilyOn I T)
    (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s C : ℝ} {g : ℝ → X} (hg : ContinuousOn g (I ∩ Iic s))
    (hg_bound : ∀ r ∈ I ∩ Iic s, ‖g r‖ ≤ C * Real.exp (-ε * |r|)) :
    ContinuousOn (fun t ↦ ∫ r in I ∩ Iio t, T t r (P r (g r))) (I ∩ Iic s) := by
  intro t₀ ht₀
  obtain ⟨a, ha, hat₀, hmem⟩ := exists_lower_nhdsWithin hI_up ht₀
  have has : a ≤ s := hat₀.trans ht₀.2
  have hint_all : ∀ t ∈ Icc a s,
      IntegrableOn (fun r ↦ T t r (P r (g r))) (I ∩ Iio t) := fun t ht ↦
    integrableOn_Iio_inter_evol_proj_comp hI_meas hI_up hT hdich (hI_up ht.1 ha)
      (hg.mono fun _ (hr : _ ∈ I ∩ Iic t) ↦ ⟨hr.1, hr.2.trans ht.2⟩)
      (fun r hr ↦ hg_bound r ⟨hr.1, hr.2.trans ht.2⟩)
  have heq : ∀ t ∈ Icc a s, (∫ r in I ∩ Iio t, T t r (P r (g r))) =
      T t a (∫ r in I ∩ Iio a, T a r (P r (g r))) + ∫ r in a..t, T t r (P r (g r)) := fun t ht ↦ by
    have hset : I ∩ Iio t = (I ∩ Iio a) ∪ Ico a t := Set.ext fun r ↦
      ⟨fun ⟨hrI, hrt⟩ ↦ (lt_or_ge r a).imp (fun h ↦ ⟨hrI, h⟩) (fun h ↦ ⟨h, hrt⟩),
       fun h ↦ h.elim (fun ⟨hrI, hra⟩ ↦ ⟨hrI, hra.trans_le ht.1⟩)
         (fun ⟨har, hrt⟩ ↦ ⟨hI_up har ha, hrt⟩)⟩
    have h1 : (∫ r in I ∩ Iio a, T t r (P r (g r))) =
        T t a (∫ r in I ∩ Iio a, T a r (P r (g r))) := by
      rw [← (T t a).integral_comp_comm (hint_all a ⟨le_rfl, has⟩)]
      exact setIntegral_congr_fun (hI_meas.inter measurableSet_Iio) fun r hr ↦
        (hT.comp_apply (hI_up ht.1 ha) ha hr.1 hr.2.le ht.1 (P r (g r))).symm
    have hdisj : Disjoint (I ∩ Iio a) (Ico a t) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
    rw [hset, setIntegral_union hdisj measurableSet_Ico
      ((hint_all t ht).mono_set (hset ▸ subset_union_left))
      ((hint_all t ht).mono_set (hset ▸ subset_union_right)), h1,
      intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ico_ae_eq_Ioc]
  have hgext : ContinuousOn (fun r ↦ g (min r s)) (Ici a) :=
    hg.comp (continuous_id.min continuous_const).continuousOn fun r hr ↦
      ⟨hI_up (le_min hr has) ha, min_le_right r s⟩
  have hcont1 : ContinuousOn (fun t ↦ T t a (∫ r in I ∩ Iio a, T a r (P r (g r))))
      (Icc a s) := (hT.continuousOn ha _).mono fun _ (ht : _ ∈ Icc a s) ↦ ⟨hI_up ht.1 ha, ht.1⟩
  have hcont2 : ContinuousOn (fun t ↦ ∫ r in a..t, T t r (P r (g r))) (Icc a s) :=
    ((continuousOn_forwardIntegral hI_up hT hdich ha hgext).mono
      (Icc_subset_Ici_self : Icc a s ⊆ Ici a)).congr fun t ht ↦ intervalIntegral.integral_congr
        fun r hr ↦ by rw [uIcc_of_le ht.1] at hr; simp [min_eq_left (hr.2.trans ht.2)]
  exact ((hcont1.add hcont2).congr heq t₀ ⟨hat₀, ht₀.2⟩).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))

lemma continuousOn_backwardIntegral_Icc [CompleteSpace X] {I : Set ℝ} (hI_up : IsUpperSet I)
    {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {ν ε N : ℝ}
    (hT : IsEvolutionFamilyOn I T) (hdich : HasContMuDichotomyOnWith I T P Real.exp ν ε N)
    {s : ℝ} {g : ℝ → X} (hg : ContinuousOn g (I ∩ Iic s)) :
    ContinuousOn (fun t ↦ ∫ r in t..s, contEvolBack T P t r (g r)) (I ∩ Iic s) := by
  intro t₀ ht₀
  obtain ⟨a, ha, hat₀, hmem⟩ := exists_lower_nhdsWithin hI_up ht₀
  have has : a ≤ s := hat₀.trans ht₀.2
  have hint0 := intervalIntegrable_contEvolBack_comp hI_up hT hdich ha has
    (hg.mono fun _ (hr : _ ∈ Icc a s) ↦ ⟨hI_up hr.1 ha, hr.2⟩)
  let h : ℝ → X := fun t ↦ ∫ r in t..s, contEvolBack T P a r (g r)
  have heq : ∀ t ∈ Icc a s, (∫ r in t..s, contEvolBack T P t r (g r)) = T t a (h t) := fun t ht ↦ by
    have hint_t := hint0.mono_set (by
      rw [uIcc_of_le ht.2, uIcc_of_le has]; exact Icc_subset_Icc_left ht.1)
    rw [show h t = ∫ r in t..s, contEvolBack T P a r (g r) from rfl,
      ← (T t a).intervalIntegral_comp_comm hint_t,
      intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦
      (evol_apply_contEvolBack hT hdich ha (hI_up ht.1 ha) (hI_up (ht.1.trans hr.1.le) ha)
        ht.1 hr.1.le (g r)).symm
  have hh_cont : ContinuousOn h (Icc a s) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval' hint0 right_mem_uIcc
    rw [uIcc_of_le has] at hprim
    exact hprim.neg.congr fun t _ ↦ by
      simp only [h, Pi.neg_apply, intervalIntegral.integral_symm s t]
  exact ((continuousOn_evol_apply hI_up hT ha Subset.rfl hh_cont).congr heq t₀
    ⟨hat₀, ht₀.2⟩).tendsto.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hmem))

/-- Forward Lyapunov–Perron integral operator on $[s, \infty)$. -/
noncomputable def lpFwdOp (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ)
    (g : ℝ → X) (t : ℝ) : X :=
  (∫ r in s..t, T t r (P r (B r (g r)))) - ∫ r in Ioi t, contEvolBack T P t r (B r (g r))

lemma lpFwdOp_def (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ) (g : ℝ → X) (t : ℝ) :
    lpFwdOp T B P s g t = (∫ r in s..t, T t r (P r (B r (g r)))) -
      ∫ r in Ioi t, contEvolBack T P t r (B r (g r)) := rfl

/-- Backward Lyapunov–Perron integral operator on $I \cap (-\infty, s]$. -/
noncomputable def lpBwdOp (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ)
    (g : ℝ → X) (t : ℝ) : X :=
  (∫ r in I ∩ Iio t, T t r (P r (B r (g r)))) - ∫ r in t..s, contEvolBack T P t r (B r (g r))

lemma lpBwdOp_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (B P : ℝ → X →L[ℝ] X) (s : ℝ)
    (g : ℝ → X) (t : ℝ) :
    lpBwdOp I T B P s g t = (∫ r in I ∩ Iio t, T t r (P r (B r (g r)))) -
      ∫ r in t..s, contEvolBack T P t r (B r (g r)) := rfl

end AnalyticHelpers

/-! ### 4. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section AdaptedNormWitnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Perturbing `expContractionEvol` by `a • Id` satisfies `IsPerturbedWholeLineEvol`. -/
theorem isPerturbedWholeLineEvol_expContractionEvol [CompleteSpace X] (a : ℝ) :
    IsPerturbedWholeLineEvol (expContractionEvol (X := X))
      (fun _ ↦ a • ContinuousLinearMap.id ℝ X)
      (fun t s ↦ Real.exp (-(1 - a) * (t - s)) • ContinuousLinearMap.id ℝ X) := by
  intro t _ s _ hst v
  let F : ℝ → X := fun r ↦ Real.exp (a * r + (-t + (1 - a) * s)) • v
  have hd : ∀ r ∈ uIcc s t, HasDerivAt F
      (Real.exp (-(t - r)) • (a • Real.exp (-(1 - a) * (r - s)) • v)) r := fun r _ ↦ by
    refine ((((hasDerivAt_id r).const_mul a).add_const (-t + (1 - a) * s)).exp.smul_const
      v).congr_deriv ?_
    rw [smul_smul, smul_smul]; congr 1
    rw [mul_one, show Real.exp (-(t - r)) * a * Real.exp (-(1 - a) * (r - s)) =
      (Real.exp (-(t - r)) * Real.exp (-(1 - a) * (r - s))) * a by ring, ← Real.exp_add]
    congr 2; simp only [id_eq]; ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) s t)
  simp only [smul_apply, ContinuousLinearMap.id_apply, expContractionEvol_apply]
  rw [heq]; dsimp only [F]; rw [show a * t + (-t + (1 - a) * s) = -(1 - a) * (t - s) by ring,
    show a * s + (-t + (1 - a) * s) = -(t - s) by ring, add_sub_cancel]

/-- Explicit `adaptedDichotomyNorm` on `expContractionEvol` with `P = Id` and `ν = 1`. -/
theorem adaptedDichotomyNorm_expContractionEvol (I : Set ℝ) {t : ℝ} (ht : t ∈ I) (x : X) :
    adaptedDichotomyNorm I (expContractionEvol (X := X))
      (fun _ ↦ ContinuousLinearMap.id ℝ X) 1 t x = ‖x‖ := by
  rw [adaptedDichotomyNorm_def]
  have heq : (fun τ : ℝ ↦ Real.exp (1 * (τ - t)) *
      ‖expContractionEvol τ t (ContinuousLinearMap.id ℝ X x)‖) '' Ici t = {‖x‖} := Set.ext fun y ↦
    ⟨by rintro ⟨τ, _, rfl⟩; dsimp only; rw [ContinuousLinearMap.id_apply, expContractionEvol_apply,
          norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, ← Real.exp_add]; simp,
     by rintro rfl; refine ⟨t, le_rfl, ?_⟩; simp [expContractionEvol_apply]⟩
  have h2 := csSup_image_zero (S := I ∩ Iic t) ⟨t, ⟨ht, le_rfl⟩⟩
    (f := fun τ : ℝ ↦ Real.exp (1 * (t - τ)) *
      ‖contEvolBack (expContractionEvol (X := X)) (fun _ ↦ ContinuousLinearMap.id ℝ X) τ t x‖)
    fun τ _ ↦ by
      have hid := DFunLike.congr_fun (contEvolBack_comp_proj (T := expContractionEvol (X := X))
        (P := fun _ ↦ ContinuousLinearMap.id ℝ X) (t := τ) (s := t)) x
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_apply] at hid
      simp [hid]
  rw [heq, csSup_singleton, h2, add_zero]

end AdaptedNormWitnesses
end Dynamics
