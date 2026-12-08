module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.AntiWickTaylor
public import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Weyl Operators and Exact Weyl Products

This module develops the exact algebraic identities of Weyl quantization needed for the
Fefferman–Phong lower bound:

1. **Heisenberg–Weyl operator `weylOp`**: for a Schwartz symbol `f : 𝓢(CoordinateSpace (n + n), ℂ)`
   and `u : 𝓢(CoordinateSpace n, ℂ)`,
   `(weylOp f u) w = ∫ p, 𝓕 f p * 𝐞 ⟪w + (1/2) y_p, η_p⟫ * u (w + y_p)`
   is a Schwartz function satisfying `∫ x, weylOp f u x * conj(v x) = quadTau (1/2) f u v`.
2. **Exact Weyl products & sandwiches**: `weylProdLeft`, `weylProdRight`, and `weylSandwich`
   defined as absolutely convergent Bochner integrals for any Schwartz cutoffs `h₁, h₂` and any
   polynomially bounded measurable symbol `a`, satisfying
   `quadTau (1/2) a (weylOp f u) (weylOp g v) =`
   `  quadTau (1/2) (weylSandwich (schwartzConj g) a f) u v`
   and the equivalent position-space formula
   `weylSandwich h₁ a h₂ z = 2^(2n) ∬ h₁ y₁ * h₂ y₂ * a (y₁ + y₂ - z) * 𝐞(2 σ(y₁ - z, y₂ - z))`.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric Set Filter
open scoped ContDiff RealInnerProductSpace InnerProductSpace SchwartzMap ENNReal Topology

namespace TauCeti.Symbol

section Helpers

/-- Elementary Peetre inequality `(1 + ‖x‖) ^ k ≤ (1 + ‖x + y‖) ^ k * (1 + ‖y‖) ^ k`. -/
theorem one_add_norm_pow_le_mul_add {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) (k : ℕ) :
    (1 + ‖x‖) ^ k ≤ (1 + ‖x + y‖) ^ k * (1 + ‖y‖) ^ k := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    simpa [add_sub_cancel_right] using norm_sub_le (x + y) y
  nlinarith [norm_nonneg (x + y), norm_nonneg y]

/-- Elementary Peetre inequality `(1 + ‖x + y‖) ^ k ≤ (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k`. -/
theorem one_add_norm_add_pow_le {E : Type*} [SeminormedAddCommGroup E]
    (x y : E) (k : ℕ) :
    (1 + ‖x + y‖) ^ k ≤ (1 + ‖x‖) ^ k * (1 + ‖y‖) ^ k := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  nlinarith [norm_add_le x y, norm_nonneg x, norm_nonneg y]

/-- `sympJ` is skew-adjoint: `⟪sympJ n z, w⟫ = -⟪z, sympJ n w⟫`. -/
theorem inner_sympJ_left {n : ℕ} (z w : CoordinateSpace (n + n)) :
    ⟪sympJ n z, w⟫ = -⟪z, sympJ n w⟫ := by
  rw [phaseJoin_inner (sympJ n z) w, phaseJoin_inner z (sympJ n w),
    phaseFst_sympJ, phaseSnd_sympJ, phaseFst_sympJ, phaseSnd_sympJ,
    inner_neg_left, inner_neg_right]; ring

/-- `⟪sympJ n z, z⟫ = 0`. -/
@[simp] theorem inner_sympJ_self {n : ℕ} (z : CoordinateSpace (n + n)) :
    ⟪sympJ n z, z⟫ = 0 := by
  linarith [inner_sympJ_left z z, real_inner_comm (sympJ n z) z]

/-- `⟪z, sympJ n z⟫ = 0`. -/
@[simp] theorem inner_self_sympJ {n : ℕ} (z : CoordinateSpace (n + n)) :
    ⟪z, sympJ n z⟫ = 0 := by
  rw [real_inner_comm, inner_sympJ_self]

/-- Complex conjugation of a Schwartz function. -/
def schwartzConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

@[simp] theorem schwartzConj_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : 𝓢(E, ℂ)) (x : E) :
    schwartzConj f x = starRingEnd ℂ (f x) := by
  simp [schwartzConj]

/-- Fourier transform of the complex conjugate of a Schwartz function. -/
theorem fourier_schwartzConj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    (f : 𝓢(E, ℂ)) (w : E) :
    𝓕 (schwartzConj f) w = starRingEnd ℂ (𝓕 f (-w)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  simp only [schwartzConj_apply, Circle.smul_def, smul_eq_mul, map_mul,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg]

/-- Derivative bound for the phase factor `x ↦ 𝐞 ⟪x, η⟫`. -/
theorem norm_iteratedFDeriv_fourierChar_inner_le {n : ℕ} (η : CoordinateSpace n) :
    ∀ (k : ℕ) (w : CoordinateSpace n),
      ‖iteratedFDeriv ℝ k (fun x : CoordinateSpace n ↦ (𝐞 (⟪x, η⟫) : ℂ)) w‖ ≤
        (2 * π * ‖η‖) ^ k := by
  let g : CoordinateSpace n → ℂ := fun x ↦ (𝐞 (⟪x, η⟫) : ℂ)
  let L : CoordinateSpace n →L[ℝ] ℂ :=
    ((2 * π : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ η))
  have hg_eq : ∀ x, g x = Complex.exp (L x) := fun x ↦ by
    simp only [g, L, Real.fourierChar_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      real_inner_comm η x, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; ring
  have hg_cd : ContDiff ℝ ∞ g := by
    have : g = fun x ↦ Complex.exp (L x) := funext hg_eq
    rw [this]
    exact L.contDiff.cexp
  have hL_norm : ‖L‖ ≤ 2 * π * ‖η‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hcoeff : ‖(2 : ℂ) * π * Complex.I‖ = 2 * π := by
      rw [show (2 : ℂ) * π * Complex.I = ((2 * π : ℝ) : ℂ) * Complex.I by push_cast; ring,
        norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le]
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, norm_mul, hcoeff,
      Complex.norm_real, Real.norm_eq_abs]
    calc 2 * π * |⟪η, x⟫| ≤ 2 * π * (‖η‖ * ‖x‖) := by
          gcongr; exact abs_real_inner_le_norm η x
      _ = 2 * π * ‖η‖ * ‖x‖ := by ring
  have hfderiv_g : fderiv ℝ g = fun x ↦ g x • L := by
    funext x
    have h1 := ((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
    have h2 : HasFDerivAt g (g x • L) x := by
      have h3 : g x • L =
          (ContinuousLinearMap.restrictScalars ℝ
            (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L x)))).comp L := by
        ext y
        simp [hg_eq x, smul_eq_mul, mul_comm]
      rw [h3, show g = Complex.exp ∘ L from funext hg_eq]
      exact h1
    exact h2.fderiv
  let M : ℂ →L[ℝ] (CoordinateSpace n →L[ℝ] ℂ) :=
    LinearMap.mkContinuous
      { toFun := fun c ↦ c • L
        map_add' := fun a b ↦ add_smul a b L
        map_smul' := fun r a ↦ by
          ext y
          simp only [RingHom.id_apply, smul_apply, smul_eq_mul, Complex.real_smul]
          ring }
      ‖L‖ fun c ↦ by
        change ‖c • L‖ ≤ ‖L‖ * ‖c‖
        rw [norm_smul, mul_comm]
  have hM_norm : ‖M‖ ≤ 2 * π * ‖η‖ :=
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _).trans hL_norm
  intro k
  induction k with
  | zero =>
    intro w
    simp
  | succ k ih =>
    intro w
    rw [← norm_iteratedFDeriv_fderiv, hfderiv_g]
    have hcomp : (fun x ↦ g x • L) = M ∘ g := rfl
    rw [hcomp]
    calc ‖iteratedFDeriv ℝ k (M ∘ g) w‖
        ≤ ‖M‖ * ‖iteratedFDeriv ℝ k g w‖ :=
          M.norm_iteratedFDeriv_comp_left hg_cd.contDiffAt (by simp)
      _ ≤ (2 * π * ‖η‖) * (2 * π * ‖η‖) ^ k :=
          mul_le_mul hM_norm (ih w) (norm_nonneg _) (by positivity)
      _ = (2 * π * ‖η‖) ^ (k + 1) := by rw [pow_succ']

/-- Uniform bound `(1 + ‖x‖)^k * ‖D^i f x‖ ≤ C` with `0 ≤ C` for any Schwartz function `f`. -/
theorem exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (k i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤ C := by
  obtain ⟨C0, hC0⟩ := f.decay' 0 i
  obtain ⟨Ck, hCk⟩ := f.decay' k i
  refine ⟨(2 : ℝ) ^ k * (max C0 0 + max Ck 0), by positivity, fun x ↦ ?_⟩
  have h0 : ‖iteratedFDeriv ℝ i f x‖ ≤ max C0 0 := by
    have := hC0 x; simp only [pow_zero, one_mul] at this; exact this.trans (le_max_left _ _)
  have hk : ‖x‖ ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤ max Ck 0 := (hCk x).trans (le_max_left _ _)
  have hpow : (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total 1 ‖x‖ with h | h
    · calc (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * ‖x‖ ^ k := mul_pow _ _ _
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by gcongr; linarith
    · calc (1 + ‖x‖) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k) := by
            have : (1 : ℝ) ≤ 1 + ‖x‖ ^ k := by linarith [pow_nonneg (norm_nonneg x) k]
            nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) k]
  calc (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ i f x‖
      ≤ ((2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) * ‖iteratedFDeriv ℝ i f x‖ := by gcongr
    _ = (2 : ℝ) ^ k * (‖iteratedFDeriv ℝ i f x‖ + ‖x‖ ^ k * ‖iteratedFDeriv ℝ i f x‖) := by ring
    _ ≤ (2 : ℝ) ^ k * (max C0 0 + max Ck 0) := by gcongr

/-- `L¹` integrability of `(1 + ‖z‖)^N * ‖f z‖` for any Schwartz function `f`. -/
theorem integrable_one_add_norm_pow_mul_schwartz {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(E, F)) (N : ℕ) :
    Integrable (fun z : E ↦ (1 + ‖z‖) ^ N * ‖f z‖) volume := by
  let p : ℕ := Module.finrank ℝ E + 1
  have hint : Integrable (fun z : E ↦ (1 + ‖z‖) ^ (-(p : ℝ))) volume :=
    integrable_one_add_norm (E := E) (r := (p : ℝ)) (by exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨C, _, hC⟩ := exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le f (N + p) 0
  refine (hint.const_mul C).mono'
    ((by fun_prop : Continuous fun z : E ↦ (1 + ‖z‖) ^ N * ‖f z‖).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖z‖) ^ (N + p) * ‖f z‖ ≤ C := by
    simpa [norm_iteratedFDeriv_zero] using hC z
  have hpos : 0 < (1 + ‖z‖) ^ (p : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos, Real.rpow_natCast]
  calc (1 + ‖z‖) ^ N * ‖f z‖ * (1 + ‖z‖) ^ p
      = (1 + ‖z‖) ^ (N + p) * ‖f z‖ := by rw [pow_add]; ring
    _ ≤ C := h1

/-- Integrability of `a z * f z` for measurable `a` bounded by `C * (1 + ‖z‖)^M` times
a Schwartz function `f`. -/
theorem integrable_mul_of_poly_bound_schwartz {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {a : E → ℂ} {C : ℝ} {M : ℕ} (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M) (f : 𝓢(E, ℂ)) :
    Integrable (fun z : E ↦ a z * f z) volume := by
  have hC0 : 0 ≤ C := by
    have h0 := ha_bd 0
    simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  refine ((integrable_one_add_norm_pow_mul_schwartz f M).const_mul C).mono'
    (ha_meas.mul f.continuous.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [norm_mul]
  calc ‖a z‖ * ‖f z‖ ≤ (C * (1 + ‖z‖) ^ M) * ‖f z‖ :=
        mul_le_mul_of_nonneg_right (ha_bd z) (norm_nonneg _)
    _ = C * ((1 + ‖z‖) ^ M * ‖f z‖) := by ring

end Helpers

section WeylOperator

/-- Pointwise formula for the Heisenberg–Weyl operator
`Op^W(f) u (w) = ∫ p, 𝓕 f p * 𝐞 ⟪w + (1/2) y_p, η_p⟫ * u (w + y_p)`. -/
def weylOpFun {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u : 𝓢(CoordinateSpace n, ℂ)) (w : CoordinateSpace n) : ℂ :=
  ∫ p : CoordinateSpace (n + n),
    𝓕 f p * (𝐞 (⟪w + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) * u (w + phaseSnd p)

private lemma weylOp_integrand_eq {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u : 𝓢(CoordinateSpace n, ℂ)) (p : CoordinateSpace (n + n)) (w : CoordinateSpace n) :
    𝓕 f p * (𝐞 (⟪w + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) * u (w + phaseSnd p) =
      (𝓕 f p * (𝐞 ((1 / 2 : ℝ) * ⟪phaseSnd p, phaseFst p⟫) : ℂ)) *
        ((𝐞 (⟪w, phaseFst p⟫) : ℂ) * u (w + phaseSnd p)) := by
  rw [inner_add_left, inner_smul_left, AddChar.map_add_eq_mul, Circle.coe_mul]
  simp only [RCLike.conj_to_real]
  ring

private lemma weylOp_integrand_deriv_bound {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u : 𝓢(CoordinateSpace n, ℂ)) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : CoordinateSpace (n + n)) (w : CoordinateSpace n),
      (1 + ‖w‖) ^ k *
        ‖iteratedFDeriv ℝ m
          (fun x ↦ 𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
            u (x + phaseSnd p)) w‖ ≤
        C * ((1 + ‖p‖) ^ (k + m) * ‖𝓕 f p‖) := by
  have hSu : ∀ i, ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ x : CoordinateSpace n,
      (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ i u x‖ ≤ Cu :=
    fun i ↦ exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le u k i
  choose Cu hCu0 hCu using hSu
  refine ⟨∑ i ∈ range (m + 1), (m.choose i : ℝ) * (2 * π) ^ i * Cu (m - i),
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      (hCu0 (m - i)),
    fun p w ↦ ?_⟩
  let c : ℂ := 𝓕 f p * (𝐞 ((1 / 2 : ℝ) * ⟪phaseSnd p, phaseFst p⟫) : ℂ)
  have hc_norm : ‖c‖ = ‖𝓕 f p‖ := by
    rw [norm_mul, Circle.norm_coe, mul_one]
  let g₁ : CoordinateSpace n → ℂ := fun x ↦ (𝐞 (⟪x, phaseFst p⟫) : ℂ)
  let g₂ : CoordinateSpace n → ℂ := fun x ↦ u (x + phaseSnd p)
  have hfun : (fun x ↦ 𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
      u (x + phaseSnd p)) = fun x ↦ c • (g₁ x * g₂ x) := by
    funext x; rw [weylOp_integrand_eq]; simp [c, g₁, g₂, smul_eq_mul]
  rw [hfun]
  have hg₁_cd : ContDiff ℝ ∞ g₁ := by
    let L : CoordinateSpace n →L[ℝ] ℂ :=
      ((2 * π : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (phaseFst p)))
    have hEq : g₁ = fun x ↦ Complex.exp (L x) := by
      funext x
      simp only [g₁, L, Real.fourierChar_apply, smul_apply,
        ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
        real_inner_comm (phaseFst p) x, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1; ring
    rw [hEq]
    exact L.contDiff.cexp
  have hg₂_cd : ContDiff ℝ ∞ g₂ := u.smooth'.comp (contDiff_id.add contDiff_const)
  rw [iteratedFDeriv_const_smul_apply' ((hg₁_cd.mul hg₂_cd).contDiffAt.of_le (by simp)),
    norm_smul, hc_norm]
  have hleib := norm_iteratedFDeriv_mul_le (n := m) hg₁_cd hg₂_cd w (by simp)
  have hg₂_deriv : ∀ i, ‖iteratedFDeriv ℝ i g₂ w‖ = ‖iteratedFDeriv ℝ i u (w + phaseSnd p)‖ := by
    intro i
    change ‖iteratedFDeriv ℝ i (fun x ↦ u (x + phaseSnd p)) w‖ = _
    rw [iteratedFDeriv_comp_add_right]
  have hpeetre : (1 + ‖w‖) ^ k ≤ (1 + ‖w + phaseSnd p‖) ^ k * (1 + ‖p‖) ^ k :=
    (one_add_norm_pow_le_mul_add w (phaseSnd p) k).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith [norm_phaseSnd_le p]) k) (by positivity))
  have h1p : (1 : ℝ) ≤ 1 + ‖p‖ := by linarith [norm_nonneg p]
  calc (1 + ‖w‖) ^ k * (‖𝓕 f p‖ * ‖iteratedFDeriv ℝ m (fun y ↦ g₁ y * g₂ y) w‖)
      ≤ (1 + ‖w‖) ^ k * (‖𝓕 f p‖ * ∑ i ∈ range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g₁ w‖ * ‖iteratedFDeriv ℝ (m - i) g₂ w‖) := by
        gcongr
    _ = ∑ i ∈ range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g₁ w‖ *
          ((1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ (m - i) g₂ w‖) * ‖𝓕 f p‖ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ ∑ i ∈ range (m + 1),
          ((m.choose i : ℝ) * (2 * π) ^ i * Cu (m - i)) *
            ((1 + ‖p‖) ^ (k + m) * ‖𝓕 f p‖) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        have h1 : ‖iteratedFDeriv ℝ i g₁ w‖ ≤ (2 * π) ^ i * (1 + ‖p‖) ^ m := by
          calc ‖iteratedFDeriv ℝ i g₁ w‖
              ≤ (2 * π * ‖phaseFst p‖) ^ i :=
                norm_iteratedFDeriv_fourierChar_inner_le (phaseFst p) i w
            _ = (2 * π) ^ i * ‖phaseFst p‖ ^ i := mul_pow _ _ _
            _ ≤ (2 * π) ^ i * (1 + ‖p‖) ^ i := by
                gcongr; linarith [norm_phaseFst_le p]
            _ ≤ (2 * π) ^ i * (1 + ‖p‖) ^ m := by
                gcongr
        have h2 : (1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ (m - i) g₂ w‖ ≤
            Cu (m - i) * (1 + ‖p‖) ^ k := by
          rw [hg₂_deriv (m - i)]
          calc (1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ (m - i) u (w + phaseSnd p)‖
              ≤ ((1 + ‖w + phaseSnd p‖) ^ k * (1 + ‖p‖) ^ k) *
                  ‖iteratedFDeriv ℝ (m - i) u (w + phaseSnd p)‖ := by gcongr
            _ = ((1 + ‖w + phaseSnd p‖) ^ k * ‖iteratedFDeriv ℝ (m - i) u (w + phaseSnd p)‖) *
                  (1 + ‖p‖) ^ k := by ring
            _ ≤ Cu (m - i) * (1 + ‖p‖) ^ k := by gcongr; exact hCu (m - i) _
        have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
        calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i g₁ w‖ *
              ((1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ (m - i) g₂ w‖) * ‖𝓕 f p‖
            ≤ (m.choose i : ℝ) * ((2 * π) ^ i * (1 + ‖p‖) ^ m *
                (Cu (m - i) * (1 + ‖p‖) ^ k)) * ‖𝓕 f p‖ := by
              rw [mul_assoc (m.choose i : ℝ)]; gcongr
          _ = ((m.choose i : ℝ) * (2 * π) ^ i * Cu (m - i)) *
                ((1 + ‖p‖) ^ (k + m) * ‖𝓕 f p‖) := by rw [pow_add]; ring
    _ = (∑ i ∈ range (m + 1), (m.choose i : ℝ) * (2 * π) ^ i * Cu (m - i)) *
          ((1 + ‖p‖) ^ (k + m) * ‖𝓕 f p‖) := by rw [Finset.sum_mul]

private lemma weylOpFun_contDiff_and_deriv {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u : 𝓢(CoordinateSpace n, ℂ)) (N : ℕ) :
    ContDiff ℝ (N : ℕ∞) (weylOpFun f u) ∧
      ∀ m ≤ N, ∀ w, iteratedFDeriv ℝ m (weylOpFun f u) w =
        ∫ p : CoordinateSpace (n + n), iteratedFDeriv ℝ m
          (fun x ↦ 𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
            u (x + phaseSnd p)) w := by
  let F : CoordinateSpace (n + n) → CoordinateSpace n → ℂ := fun p x ↦
    𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) * u (x + phaseSnd p)
  have hF_cd : ∀ p, ContDiff ℝ (N : ℕ∞) (F p) := fun p ↦ by
    let L : CoordinateSpace n →L[ℝ] ℂ :=
      ((2 * π : ℂ) * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ (phaseFst p)))
    have heq : F p = fun x ↦ (𝓕 f p * (𝐞 ((1 / 2 : ℝ) * ⟪phaseSnd p, phaseFst p⟫) : ℂ)) *
        (Complex.exp (L x) * u (x + phaseSnd p)) := by
      funext x
      rw [show F p x = _ from weylOp_integrand_eq f u p x]
      congr 2
      simp only [L, Real.fourierChar_apply, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm (phaseFst p) x,
        smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      congr 1; ring
    rw [heq]
    have hexp : ContDiff ℝ (N : ℕ∞) (fun x ↦ Complex.exp (L x)) := L.contDiff.cexp
    exact contDiff_const.mul (hexp.mul
      ((u.smooth'.comp (contDiff_id.add contDiff_const)).of_le (by simp)))
  have hbd : ∀ m, ∃ C : ℝ, 0 ≤ C ∧ ∀ p w,
      ‖iteratedFDeriv ℝ m (F p) w‖ ≤ C * ((1 + ‖p‖) ^ m * ‖𝓕 f p‖) := fun m ↦ by
    obtain ⟨C, hC0, hC⟩ := weylOp_integrand_deriv_bound f u 0 m
    exact ⟨C, hC0, fun p w ↦ by
      have h := hC p w
      simp only [pow_zero, one_mul, zero_add] at h
      exact h⟩
  choose C hC0 hC using hbd
  have hmeas : ∀ m ≤ N, ∀ w, AEStronglyMeasurable (fun p ↦ iteratedFDeriv ℝ m (F p) w) volume := by
    intro m hm w
    let G : CoordinateSpace (n + n) × CoordinateSpace n → ℂ := fun q ↦ F q.1 q.2
    have hG_cd : ContDiff ℝ (N : ℕ∞) G := by
      have heq : G = fun q ↦ 𝓕 f q.1 *
          Complex.exp (((2 * π * ⟪q.2 + (1 / 2 : ℝ) • phaseSnd q.1, phaseFst q.1⟫ : ℝ) : ℂ) *
            Complex.I) * u (q.2 + phaseSnd q.1) := by
        funext q; simp [G, F, Real.fourierChar_apply]
      rw [heq]
      refine ((((𝓕 f).smooth'.comp contDiff_fst).mul ?_).mul
        (u.smooth'.comp (contDiff_snd.add (contDiff_phaseSnd.comp contDiff_fst)))).of_le (by simp)
      have hinner : ContDiff ℝ ∞ (fun q : CoordinateSpace (n + n) × CoordinateSpace n ↦
          ⟪q.2 + (1 / 2 : ℝ) • phaseSnd q.1, phaseFst q.1⟫) :=
        ContDiff.inner ℝ
          (contDiff_snd.add ((contDiff_phaseSnd.comp contDiff_fst).const_smul (1 / 2 : ℝ)))
          (contDiff_phaseFst.comp contDiff_fst)
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hinner)).mul contDiff_const).cexp
    have hcont : Continuous (fun p ↦ iteratedFDeriv ℝ m (F p) w) := by
      let inr := ContinuousLinearMap.inr ℝ (CoordinateSpace (n + n)) (CoordinateSpace n)
      have heq : (fun p ↦ iteratedFDeriv ℝ m (F p) w) = fun p ↦
          ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ) (fun _ : Fin m ↦ inr)
            (iteratedFDeriv ℝ m G (p, w)) := by
        funext p
        have hcomp : F p = (fun q ↦ G ((p, (0 : CoordinateSpace n)) + q)) ∘ inr := by
          funext x
          change F p x = F (p + 0) (0 + x)
          rw [add_zero, zero_add]
        rw [hcomp]
        have h1 := inr.iteratedFDeriv_comp_right
          (f := fun q ↦ G ((p, (0 : CoordinateSpace n)) + q))
          (hG_cd.comp (contDiff_const.add contDiff_id)) w (by exact_mod_cast hm)
        have h2 : iteratedFDeriv ℝ m (fun q ↦ G ((p, (0 : CoordinateSpace n)) + q)) (inr w) =
            iteratedFDeriv ℝ m G (p, w) := by
          have := iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) m
            (p, (0 : CoordinateSpace n)) (0, w)
          simpa [inr] using this
        ext v
        have h3 := congrArg (fun M ↦ M v) h1
        simpa [h2] using h3
      rw [heq]
      have hcdG : Continuous fun p : CoordinateSpace (n + n) ↦ iteratedFDeriv ℝ m G (p, w) :=
        (hG_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).comp
          (continuous_id.prodMk continuous_const)
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℂ)
        (fun _ : Fin m ↦ inr)).continuous.comp hcdG
    exact hcont.aestronglyMeasurable
  have hb : ∀ m ≤ N, Integrable (fun p ↦ C m * ((1 + ‖p‖) ^ m * ‖𝓕 f p‖)) volume := fun m _ ↦
    (integrable_one_add_norm_pow_mul_schwartz (𝓕 f) m).const_mul (C m)
  refine ⟨contDiff_integral (.of_forall hF_cd) hmeas hb (fun m _ ↦ .of_forall (hC m)),
    fun m hm w ↦ ?_⟩
  exact congrFun (iteratedFDeriv_integral (.of_forall hF_cd) hmeas hb (fun j _ ↦ .of_forall (hC j))
    hm) w

/-- The Heisenberg–Weyl operator `Op^W(f)` acting on Schwartz space `𝓢(CoordinateSpace n, ℂ)`. -/
def weylOp {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u : 𝓢(CoordinateSpace n, ℂ)) : 𝓢(CoordinateSpace n, ℂ) where
  toFun := weylOpFun f u
  smooth' := contDiff_infty.2 fun N ↦ (weylOpFun_contDiff_and_deriv f u N).1
  decay' := fun k m ↦ by
    obtain ⟨C, hC0, hC⟩ := weylOp_integrand_deriv_bound f u k m
    let I := ∫ p : CoordinateSpace (n + n), (1 + ‖p‖) ^ (k + m) * ‖𝓕 f p‖
    refine ⟨C * I, fun w ↦ ?_⟩
    rw [(weylOpFun_contDiff_and_deriv f u m).2 m le_rfl w]
    have hnorm : ‖w‖ ^ k ≤ (1 + ‖w‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg w) (by linarith) k
    calc ‖w‖ ^ k * ‖∫ p, iteratedFDeriv ℝ m
            (fun x ↦ 𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
              u (x + phaseSnd p)) w‖
        ≤ (1 + ‖w‖) ^ k * ∫ p, ‖iteratedFDeriv ℝ m
            (fun x ↦ 𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
              u (x + phaseSnd p)) w‖ := by
          gcongr
          exact norm_integral_le_integral_norm _
      _ = ∫ p, (1 + ‖w‖) ^ k * ‖iteratedFDeriv ℝ m
            (fun x ↦ 𝓕 f p * (𝐞 (⟪x + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
              u (x + phaseSnd p)) w‖ := (integral_const_mul _ _).symm
      _ ≤ ∫ p, C * ((1 + ‖p‖) ^ (k + m) * ‖𝓕 f p‖) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            ((integrable_one_add_norm_pow_mul_schwartz (𝓕 f) (k + m)).const_mul C)
            (.of_forall fun p ↦ hC p w)
      _ = C * I := integral_const_mul _ _

@[simp] theorem weylOp_apply {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u : 𝓢(CoordinateSpace n, ℂ)) (w : CoordinateSpace n) :
    weylOp f u w = ∫ p : CoordinateSpace (n + n),
      𝓕 f p * (𝐞 (⟪w + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) * u (w + phaseSnd p) := by
  rfl

/-- Exact Wigner shift identity for `weylOp f u` in the left slot. -/
theorem wignerHalf_weylOp_left {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u v : 𝓢(CoordinateSpace n, ℂ)) (z : CoordinateSpace (n + n)) :
    wignerTau (1 / 2) (weylOp f u) v z =
      ∫ p : CoordinateSpace (n + n),
        𝓕 f p * (𝐞 (⟪z, p⟫) : ℂ) * wignerTau (1 / 2) u v (z - (1 / 2 : ℝ) • sympJ n p) := by
  rw [wignerTau_def]
  have heq : (fun t : CoordinateSpace n ↦ (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
      (weylOp f u (phaseFst z + (1 / 2 : ℝ) • t) *
        starRingEnd ℂ (v (phaseFst z - (1 - 1 / 2 : ℝ) • t)))) =
      fun t ↦ ∫ p : CoordinateSpace (n + n),
        (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
          (𝓕 f p * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • phaseSnd p,
            phaseFst p⟫) : ℂ) * u (phaseFst z + (1 / 2 : ℝ) • t + phaseSnd p)) *
          starRingEnd ℂ (v (phaseFst z - (1 / 2 : ℝ) • t)) := by
    funext t
    rw [weylOp_apply, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    norm_num; ring
  rw [heq]
  have hint_prod : Integrable
      (Function.uncurry fun (t : CoordinateSpace n) (p : CoordinateSpace (n + n)) ↦
        (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
          (𝓕 f p * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • phaseSnd p,
            phaseFst p⟫) : ℂ) * u (phaseFst z + (1 / 2 : ℝ) • t + phaseSnd p)) *
          starRingEnd ℂ (v (phaseFst z - (1 / 2 : ℝ) • t)))
      (volume.prod volume) := by
    obtain ⟨Cu, hCu0, hCu⟩ := exists_one_add_norm_pow_mul_norm_iteratedFDeriv_le u 0 0
    have hv_int : Integrable (fun t : CoordinateSpace n ↦
        ‖v (phaseFst z - (1 / 2 : ℝ) • t)‖) volume := by
      have h1 : Integrable (fun y : CoordinateSpace n ↦ ‖v y‖) volume :=
        v.integrable.norm
      have hsub : Integrable (fun t : CoordinateSpace n ↦ ‖v (-(1 / 2 : ℝ) • t + phaseFst z)‖)
          volume := by
        have h2 := h1.comp_add_right (phaseFst z)
        have h3 := h2.comp_smul (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
        simpa [neg_smul] using h3
      exact hsub.congr (.of_forall fun t ↦ by
        dsimp only
        rw [show -(1 / 2 : ℝ) • t + phaseFst z = phaseFst z - (1 / 2 : ℝ) • t by module])
    have hprod_bd : Integrable
        (fun q : CoordinateSpace n × CoordinateSpace (n + n) ↦
          (Cu * ‖v (phaseFst z - (1 / 2 : ℝ) • q.1)‖) * ‖𝓕 f q.2‖)
        (volume.prod volume) :=
      (hv_int.const_mul Cu).mul_prod (𝓕 f).integrable.norm
    refine hprod_bd.mono' ?_ (.of_forall fun ⟨t, p⟩ ↦ ?_)
    · have hcont : Continuous
          (fun q : CoordinateSpace n × CoordinateSpace (n + n) ↦
            (𝐞 (-⟪q.1, phaseSnd z⟫) : ℂ) *
              (𝓕 f q.2 * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • q.1 + (1 / 2 : ℝ) • phaseSnd q.2,
                phaseFst q.2⟫) : ℂ) * u (phaseFst z + (1 / 2 : ℝ) • q.1 + phaseSnd q.2)) *
              starRingEnd ℂ (v (phaseFst z - (1 / 2 : ℝ) • q.1))) := by
        fun_prop
      exact hcont.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Circle.norm_coe, one_mul, mul_one,
        RCLike.norm_conj]
      have hu_le : ‖u (phaseFst z + (1 / 2 : ℝ) • t + phaseSnd p)‖ ≤ Cu := by
        simpa [norm_iteratedFDeriv_zero] using hCu (phaseFst z + (1 / 2 : ℝ) • t + phaseSnd p)
      calc ‖𝓕 f p‖ * ‖u (phaseFst z + (1 / 2 : ℝ) • t + phaseSnd p)‖ *
            ‖v (phaseFst z - (1 / 2 : ℝ) • t)‖
          ≤ ‖𝓕 f p‖ * Cu * ‖v (phaseFst z - (1 / 2 : ℝ) • t)‖ := by gcongr
        _ = Cu * ‖v (phaseFst z - (1 / 2 : ℝ) • t)‖ * ‖𝓕 f p‖ := by ring
  rw [integral_integral_swap hint_prod]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [wignerTau_def, ← integral_const_mul]
  have hshift := integral_add_right_eq_self (μ := (volume : Measure (CoordinateSpace n)))
    (fun s : CoordinateSpace n ↦
      (𝐞 (-⟪s - phaseSnd p, phaseSnd z⟫) : ℂ) *
        (𝓕 f p * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + (1 / 2 : ℝ) • phaseSnd p,
          phaseFst p⟫) : ℂ) * u (phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + phaseSnd p)) *
        starRingEnd ℂ (v (phaseFst z - (1 / 2 : ℝ) • (s - phaseSnd p))))
    (phaseSnd p)
  have hsimp : (fun t : CoordinateSpace n ↦
      (𝐞 (-⟪t, phaseSnd z⟫) : ℂ) *
        (𝓕 f p * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • t + (1 / 2 : ℝ) • phaseSnd p,
          phaseFst p⟫) : ℂ) * u (phaseFst z + (1 / 2 : ℝ) • t + phaseSnd p)) *
        starRingEnd ℂ (v (phaseFst z - (1 / 2 : ℝ) • t))) =
      fun t ↦ (𝐞 (-⟪(t + phaseSnd p) - phaseSnd p, phaseSnd z⟫) : ℂ) *
        (𝓕 f p * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • ((t + phaseSnd p) - phaseSnd p) +
          (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫) : ℂ) *
          u (phaseFst z + (1 / 2 : ℝ) • ((t + phaseSnd p) - phaseSnd p) + phaseSnd p)) *
        starRingEnd ℂ (v (phaseFst z - (1 / 2 : ℝ) • ((t + phaseSnd p) - phaseSnd p))) := by
    funext t; simp only [add_sub_cancel_right]
  rw [hsimp, hshift]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have hu_arg : phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + phaseSnd p =
      phaseFst (z - (1 / 2 : ℝ) • sympJ n p) + (1 / 2 : ℝ) • s := by
    simp only [phaseFst_sub, phaseFst_smul, phaseFst_sympJ]; module
  have hv_arg : phaseFst z - (1 / 2 : ℝ) • (s - phaseSnd p) =
      phaseFst (z - (1 / 2 : ℝ) • sympJ n p) - (1 - 1 / 2 : ℝ) • s := by
    simp only [phaseFst_sub, phaseFst_smul, phaseFst_sympJ]; module
  have hphase : -⟪s - phaseSnd p, phaseSnd z⟫ +
      ⟪phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + (1 / 2 : ℝ) • phaseSnd p, phaseFst p⟫ =
      ⟪z, p⟫ + (-⟪s, phaseSnd (z - (1 / 2 : ℝ) • sympJ n p)⟫) := by
    have h1 : phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + (1 / 2 : ℝ) • phaseSnd p =
        phaseFst z + (1 / 2 : ℝ) • s := by module
    rw [h1, phaseSnd_sub, phaseSnd_smul, phaseSnd_sympJ, phaseJoin_inner z p,
      inner_sub_left, inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right,
      real_inner_comm (phaseSnd p) (phaseSnd z)]
    simp only [RCLike.conj_to_real]; ring
  rw [hu_arg, hv_arg]
  have hchar : (𝐞 (-⟪s - phaseSnd p, phaseSnd z⟫) : ℂ) *
      (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + (1 / 2 : ℝ) • phaseSnd p,
        phaseFst p⟫) : ℂ) =
      (𝐞 (⟪z, p⟫) : ℂ) * (𝐞 (-⟪s, phaseSnd (z - (1 / 2 : ℝ) • sympJ n p)⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      hphase]
  calc (𝐞 (-⟪s - phaseSnd p, phaseSnd z⟫) : ℂ) *
        (𝓕 f p * (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + (1 / 2 : ℝ) • phaseSnd p,
          phaseFst p⟫) : ℂ) * u (phaseFst (z - (1 / 2 : ℝ) • sympJ n p) + (1 / 2 : ℝ) • s)) *
        starRingEnd ℂ (v (phaseFst (z - (1 / 2 : ℝ) • sympJ n p) - (1 - 1 / 2 : ℝ) • s))
      = 𝓕 f p * ((𝐞 (-⟪s - phaseSnd p, phaseSnd z⟫) : ℂ) *
          (𝐞 (⟪phaseFst z + (1 / 2 : ℝ) • (s - phaseSnd p) + (1 / 2 : ℝ) • phaseSnd p,
            phaseFst p⟫) : ℂ)) *
          (u (phaseFst (z - (1 / 2 : ℝ) • sympJ n p) + (1 / 2 : ℝ) • s) *
            starRingEnd ℂ (v (phaseFst (z - (1 / 2 : ℝ) • sympJ n p) - (1 - 1 / 2 : ℝ) • s))) := by
        ring
    _ = 𝓕 f p * (𝐞 (⟪z, p⟫) : ℂ) * ((𝐞 (-⟪s, phaseSnd (z - (1 / 2 : ℝ) • sympJ n p)⟫) : ℂ) *
          (u (phaseFst (z - (1 / 2 : ℝ) • sympJ n p) + (1 / 2 : ℝ) • s) *
            starRingEnd ℂ (v (phaseFst (z - (1 / 2 : ℝ) • sympJ n p) - (1 - 1 / 2 : ℝ) • s)))) := by
        rw [hchar]; ring

end WeylOperator

section WeylProductDefs

/-- Left Weyl product `(h #_W a) z = ∫ w, 𝐞 ⟪z, w⟫ * 𝓕 h w * a (z - (1/2) J w)` for Schwartz
`h` and arbitrary symbol `a`. -/
@[expose] def weylProdLeft {n : ℕ} (h : 𝓢(CoordinateSpace (n + n), ℂ))
    (a : CoordinateSpace (n + n) → ℂ) (z : CoordinateSpace (n + n)) : ℂ :=
  ∫ w : CoordinateSpace (n + n),
    (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z - (1 / 2 : ℝ) • sympJ n w)

/-- Right Weyl product `(a #_W h) z = ∫ w, 𝐞 ⟪z, w⟫ * 𝓕 h w * a (z + (1/2) J w)` for Schwartz
`h` and arbitrary symbol `a`. -/
@[expose] def weylProdRight {n : ℕ} (a : CoordinateSpace (n + n) → ℂ)
    (h : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) : ℂ :=
  ∫ w : CoordinateSpace (n + n),
    (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z + (1 / 2 : ℝ) • sympJ n w)

/-- Weyl sandwich `(h₁ #_W a #_W h₂) z` in Fourier representation. -/
@[expose] def weylSandwich {n : ℕ} (h₁ : 𝓢(CoordinateSpace (n + n), ℂ))
    (a : CoordinateSpace (n + n) → ℂ) (h₂ : 𝓢(CoordinateSpace (n + n), ℂ))
    (z : CoordinateSpace (n + n)) : ℂ :=
  ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
    (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) *
      𝓕 h₁ w₁ * 𝓕 h₂ w₂ * a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁))

theorem weylProdLeft_eq {n : ℕ} (h : 𝓢(CoordinateSpace (n + n), ℂ))
    (a : CoordinateSpace (n + n) → ℂ) (z : CoordinateSpace (n + n)) :
    weylProdLeft h a z =
      ∫ w : CoordinateSpace (n + n),
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z - (1 / 2 : ℝ) • sympJ n w) :=
  rfl

theorem weylProdRight_eq {n : ℕ} (a : CoordinateSpace (n + n) → ℂ)
    (h : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylProdRight a h z =
      ∫ w : CoordinateSpace (n + n),
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z + (1 / 2 : ℝ) • sympJ n w) :=
  rfl

theorem weylSandwich_eq {n : ℕ} (h₁ : 𝓢(CoordinateSpace (n + n), ℂ))
    (a : CoordinateSpace (n + n) → ℂ) (h₂ : 𝓢(CoordinateSpace (n + n), ℂ))
    (z : CoordinateSpace (n + n)) :
    weylSandwich h₁ a h₂ z =
      ∫ w₁ : CoordinateSpace (n + n), ∫ w₂ : CoordinateSpace (n + n),
        (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) *
          𝓕 h₁ w₁ * 𝓕 h₂ w₂ * a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁)) :=
  rfl

@[simp] theorem weylProdLeft_one {n : ℕ} (h : 𝓢(CoordinateSpace (n + n), ℂ))
    (z : CoordinateSpace (n + n)) :
    weylProdLeft h (fun _ ↦ 1) z = h z := by
  simp only [weylProdLeft, mul_one]
  have hinv := congrArg (fun g : 𝓢(CoordinateSpace (n + n), ℂ) ↦ g z)
    (fourierInv_fourier_eq (E := 𝓢(CoordinateSpace (n + n), ℂ))
      (F := 𝓢(CoordinateSpace (n + n), ℂ)) h)
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at hinv
  simpa only [Circle.smul_def, smul_eq_mul, real_inner_comm] using hinv

@[simp] theorem weylProdRight_one {n : ℕ} (h : 𝓢(CoordinateSpace (n + n), ℂ))
    (z : CoordinateSpace (n + n)) :
    weylProdRight (fun _ ↦ 1) h z = h z := by
  simpa only [weylProdRight, weylProdLeft, mul_one] using weylProdLeft_one h z

/-- Polynomial bound for `weylProdRight a h` when `a` is polynomially bounded. -/
theorem exists_poly_bound_weylProdRight {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    {C : ℝ} {M : ℕ} (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (h : 𝓢(CoordinateSpace (n + n), ℂ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z, ‖weylProdRight a h z‖ ≤ C' * (1 + ‖z‖) ^ M := by
  have hC0 : 0 ≤ C := by
    have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let I := ∫ w : CoordinateSpace (n + n), (1 + ‖w‖) ^ M * ‖𝓕 h w‖
  refine ⟨C * I, mul_nonneg hC0 (integral_nonneg fun _ ↦ by positivity), fun z ↦ ?_⟩
  calc ‖weylProdRight a h z‖
      ≤ ∫ w, ‖(𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z + (1 / 2 : ℝ) • sympJ n w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w, C * (1 + ‖z‖) ^ M * ((1 + ‖w‖) ^ M * ‖𝓕 h w‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          ((integrable_one_add_norm_pow_mul_schwartz (𝓕 h) M).const_mul _) (.of_forall fun w ↦ ?_)
        dsimp only
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
        have hstep : ‖(1 / 2 : ℝ) • sympJ n w‖ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
          linarith [norm_nonneg w]
        have hpeet : (1 + ‖z + (1 / 2 : ℝ) • sympJ n w‖) ^ M ≤
            (1 + ‖z‖) ^ M * (1 + ‖w‖) ^ M :=
          (one_add_norm_add_pow_le z _ M).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M)
              (by positivity))
        calc ‖𝓕 h w‖ * ‖a (z + (1 / 2 : ℝ) • sympJ n w)‖
            ≤ ‖𝓕 h w‖ * (C * (1 + ‖z + (1 / 2 : ℝ) • sympJ n w‖) ^ M) := by
              gcongr; exact ha_bd _
          _ ≤ ‖𝓕 h w‖ * (C * ((1 + ‖z‖) ^ M * (1 + ‖w‖) ^ M)) := by gcongr
          _ = C * (1 + ‖z‖) ^ M * ((1 + ‖w‖) ^ M * ‖𝓕 h w‖) := by ring
    _ = C * I * (1 + ‖z‖) ^ M := by rw [integral_const_mul]; ring

/-- A measurable horizontal shear `(z, w) ↦ (z + g w, w)` preserves `volume.prod volume`. -/
theorem measurePreserving_prod_add_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]
    {g : F → E} (hg : Continuous g) :
    MeasurePreserving (fun q : E × F ↦ (q.1 + g q.2, q.2))
      (volume.prod volume) (volume.prod volume) := by
  let shear : E × F → E × F := fun q ↦ (q.1 + g q.2, q.2)
  have hcont : Continuous shear :=
    (continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,
    ← lintegral_indicator_one (hs.preimage hcont.measurable),
    ← lintegral_indicator_one hs,
    MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator
      (hs.preimage hcont.measurable)).aemeasurable,
    MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun w ↦ ?_
  have hshift := MeasureTheory.lintegral_add_right_eq_self
    (μ := (volume : Measure E))
    (fun z : E ↦ s.indicator (1 : E × F → ℝ≥0∞) (z, w)) (g w)
  refine (lintegral_congr fun z ↦ ?_).trans hshift
  simp only [Set.indicator, Pi.one_apply, shear]
  rfl

/-- Measurability of `weylProdRight a h` when `a` is measurable. -/
theorem aestronglyMeasurable_weylProdRight {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    (ha_meas : AEStronglyMeasurable a volume) (h : 𝓢(CoordinateSpace (n + n), ℂ)) :
    AEStronglyMeasurable (weylProdRight a h) volume := by
  have hshear := measurePreserving_prod_add_left
    (E := CoordinateSpace (n + n)) (F := CoordinateSpace (n + n))
    (g := fun w : CoordinateSpace (n + n) ↦ (1 / 2 : ℝ) • sympJ n w) (by fun_prop)
  have h1 : Continuous fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 (⟪q.1, q.2⟫) : ℂ) * 𝓕 h q.2 := by fun_prop
  exact (h1.aestronglyMeasurable.mul
    (ha_meas.comp_fst.comp_measurePreserving hshear)).integral_prod_right'

/-- Exact left Weyl operator composition in `quadTau (1/2)`:
`quadTau (1/2) a (weylOp f u) v = quadTau (1/2) (weylProdRight a f) u v`. -/
theorem quadHalf_weylOp_left {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    {C : ℝ} {M : ℕ} (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (f : 𝓢(CoordinateSpace (n + n), ℂ)) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) a (weylOp f u) v = quadTau (1 / 2) (weylProdRight a f) u v := by
  have hC0 : 0 ≤ C := by
    have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  rw [quadTau_def, quadTau_def]
  have hlhs : (fun z : CoordinateSpace (n + n) ↦ a z * wignerTau (1 / 2) (weylOp f u) v z) =
      fun z ↦ ∫ p : CoordinateSpace (n + n),
        a z * (𝓕 f p * (𝐞 (⟪z, p⟫) : ℂ) *
          wignerTau (1 / 2) u v (z - (1 / 2 : ℝ) • sympJ n p)) := by
    funext z; rw [wignerHalf_weylOp_left, ← integral_const_mul]
  rw [hlhs]
  have hshear := measurePreserving_prod_add_left
    (E := CoordinateSpace (n + n)) (F := CoordinateSpace (n + n))
    (g := fun p : CoordinateSpace (n + n) ↦ -(1 / 2 : ℝ) • sympJ n p) (by fun_prop)
  have hprod_int : Integrable
      (Function.uncurry fun (z p : CoordinateSpace (n + n)) ↦
        a z * (𝓕 f p * (𝐞 (⟪z, p⟫) : ℂ) *
          wignerTau (1 / 2) u v (z - (1 / 2 : ℝ) • sympJ n p)))
      (volume.prod volume) := by
    let q : ℕ := Module.finrank ℝ (CoordinateSpace (n + n)) + 1
    obtain ⟨Cw, hCw0, hCw⟩ := exists_one_add_norm_pow_mul_norm_wignerTau_le (1 / 2) u v (M + q)
    have h1w : ∀ y, ‖wignerTau (1 / 2) u v y‖ ≤ Cw * (1 + ‖y‖) ^ (-(M + q : ℝ)) := fun y ↦ by
      have h := hCw y
      have hpos : 0 < (1 + ‖y‖) ^ ((M : ℝ) + (q : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hpos,
        ← Nat.cast_add, Real.rpow_natCast, mul_comm]
      exact h
    have hdom_z : Integrable (fun y : CoordinateSpace (n + n) ↦ (1 + ‖y‖) ^ (-(q : ℝ))) volume :=
      integrable_one_add_norm (E := CoordinateSpace (n + n)) (r := (q : ℝ))
        (by exact_mod_cast Nat.lt_succ_self _)
    have hdom_prod : Integrable
        (fun x : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
          (C * Cw) * ((1 + ‖x.1‖) ^ (-(q : ℝ)) * ((1 + ‖x.2‖) ^ M * ‖𝓕 f x.2‖)))
        (volume.prod volume) :=
      (hdom_z.mul_prod (integrable_one_add_norm_pow_mul_schwartz (𝓕 f) M)).const_mul (C * Cw)
    have hdom_shift : Integrable
        (fun x : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
          (C * Cw) * ((1 + ‖x.1 - (1 / 2 : ℝ) • sympJ n x.2‖) ^ (-(q : ℝ)) *
            ((1 + ‖x.2‖) ^ M * ‖𝓕 f x.2‖)))
        (volume.prod volume) := by
      have h := hshear.integrable_comp_of_integrable hdom_prod
      exact h.congr (.of_forall fun ⟨z, p⟩ ↦ by
        simp only [Function.comp_apply, neg_smul, ← sub_eq_add_neg])
    refine hdom_shift.mono' ?_ (.of_forall fun ⟨z, p⟩ ↦ ?_)
    · have hcont : Continuous
          (fun x : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            𝓕 f x.2 * (𝐞 (⟪x.1, x.2⟫) : ℂ) *
              wignerTau (1 / 2) u v (x.1 - (1 / 2 : ℝ) • sympJ n x.2)) := by
        refine (((𝓕 f).continuous.comp continuous_snd).mul (by fun_prop)).mul ?_
        exact (continuous_wignerTau (1 / 2) u v).comp (by fun_prop)
      exact ha_meas.comp_fst.mul hcont.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Circle.norm_coe, mul_one]
      set y := z - (1 / 2 : ℝ) • sympJ n p
      have hstep : ‖(1 / 2 : ℝ) • sympJ n p‖ ≤ ‖p‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
        linarith [norm_nonneg p]
      have hpeet : (1 + ‖z‖) ^ M ≤ (1 + ‖y‖) ^ M * (1 + ‖p‖) ^ M := by
        have hzy : z = y + (1 / 2 : ℝ) • sympJ n p := by simp [y]
        rw [hzy]
        exact (one_add_norm_add_pow_le y _ M).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M)
            (by positivity))
      have hpow : (1 + ‖y‖) ^ M * (1 + ‖y‖) ^ (-(M + q : ℝ)) = (1 + ‖y‖) ^ (-(q : ℝ)) := by
        rw [← Real.rpow_natCast (1 + ‖y‖) M, ← Real.rpow_add (by positivity)]
        congr 1; ring
      calc ‖a z‖ * (‖𝓕 f p‖ * ‖wignerTau (1 / 2) u v y‖)
          ≤ (C * (1 + ‖z‖) ^ M) * (‖𝓕 f p‖ * (Cw * (1 + ‖y‖) ^ (-(M + q : ℝ)))) := by
            gcongr
            · exact ha_bd z
            · exact h1w y
        _ ≤ (C * ((1 + ‖y‖) ^ M * (1 + ‖p‖) ^ M)) *
              (‖𝓕 f p‖ * (Cw * (1 + ‖y‖) ^ (-(M + q : ℝ)))) := by gcongr
        _ = (C * Cw) * (((1 + ‖y‖) ^ M * (1 + ‖y‖) ^ (-(M + q : ℝ))) *
              ((1 + ‖p‖) ^ M * ‖𝓕 f p‖)) := by ring
        _ = (C * Cw) * ((1 + ‖y‖) ^ (-(q : ℝ)) * ((1 + ‖p‖) ^ M * ‖𝓕 f p‖)) := by rw [hpow]
  rw [integral_integral_swap hprod_int]
  have hstep1 : ∀ p : CoordinateSpace (n + n),
      (∫ z : CoordinateSpace (n + n),
        a z * (𝓕 f p * (𝐞 (⟪z, p⟫) : ℂ) *
          wignerTau (1 / 2) u v (z - (1 / 2 : ℝ) • sympJ n p))) =
      ∫ y : CoordinateSpace (n + n),
        ((𝐞 (⟪y, p⟫) : ℂ) * 𝓕 f p * a (y + (1 / 2 : ℝ) • sympJ n p)) *
          wignerTau (1 / 2) u v y := fun p ↦ by
    have hshift := integral_add_right_eq_self (μ := (volume : Measure (CoordinateSpace (n + n))))
      (fun y : CoordinateSpace (n + n) ↦
        ((𝐞 (⟪y, p⟫) : ℂ) * 𝓕 f p * a (y + (1 / 2 : ℝ) • sympJ n p)) *
          wignerTau (1 / 2) u v y)
      (-(1 / 2 : ℝ) • sympJ n p)
    rw [← hshift]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    have h1 : z + -(1 / 2 : ℝ) • sympJ n p + (1 / 2 : ℝ) • sympJ n p = z := by module
    have h2 : z + -(1 / 2 : ℝ) • sympJ n p = z - (1 / 2 : ℝ) • sympJ n p := by module
    have h3 : ⟪z - (1 / 2 : ℝ) • sympJ n p, p⟫ = ⟪z, p⟫ := by
      rw [inner_sub_left, inner_smul_left, inner_sympJ_self, mul_zero, sub_zero]
    rw [h1, h2, h3]; ring
  rw [integral_congr_ae (.of_forall hstep1)]
  have hprod_int2 : Integrable
      (Function.uncurry fun (p y : CoordinateSpace (n + n)) ↦
        ((𝐞 (⟪y, p⟫) : ℂ) * 𝓕 f p * a (y + (1 / 2 : ℝ) • sympJ n p)) *
          wignerTau (1 / 2) u v y)
      (volume.prod volume) := by
    have hshear2 := measurePreserving_prod_add_left
      (E := CoordinateSpace (n + n)) (F := CoordinateSpace (n + n))
      (g := fun p : CoordinateSpace (n + n) ↦ (1 / 2 : ℝ) • sympJ n p) (by fun_prop)
    have h1 := (hshear2.integrable_comp_of_integrable hprod_int).swap
    refine h1.congr (.of_forall fun ⟨p, y⟩ ↦ ?_)
    simp only [Function.uncurry, Function.comp_apply, Prod.swap]
    have h2 : y + (1 / 2 : ℝ) • sympJ n p - (1 / 2 : ℝ) • sympJ n p = y := by module
    have h3 : ⟪y + (1 / 2 : ℝ) • sympJ n p, p⟫ = ⟪y, p⟫ := by
      rw [inner_add_left, inner_smul_left, inner_sympJ_self, mul_zero, add_zero]
    rw [h2, h3]; ring
  rw [integral_integral_swap hprod_int2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [weylProdRight, integral_mul_const]

/-- Exact right Weyl operator composition in `quadTau (1/2)`:
`quadTau (1/2) a u (weylOp g v) = quadTau (1/2) (weylProdLeft (schwartzConj g) a) u v`. -/
theorem quadHalf_weylOp_right {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    {C : ℝ} {M : ℕ} (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (g : 𝓢(CoordinateSpace (n + n), ℂ)) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) a u (weylOp g v) =
      quadTau (1 / 2) (weylProdLeft (schwartzConj g) a) u v := by
  have ha_conj_meas : AEStronglyMeasurable (fun z ↦ starRingEnd ℂ (a z)) volume :=
    Complex.conjCLE.continuous.comp_aestronglyMeasurable ha_meas
  have ha_conj_bd : ∀ z, ‖starRingEnd ℂ (a z)‖ ≤ C * (1 + ‖z‖) ^ M := fun z ↦ by
    simpa [RCLike.norm_conj] using ha_bd z
  have hleft := quadHalf_weylOp_left ha_conj_meas ha_conj_bd g v u
  have hlhs : starRingEnd ℂ (quadTau (1 / 2) (fun z ↦ starRingEnd ℂ (a z)) (weylOp g v) u) =
      quadTau (1 / 2) a u (weylOp g v) := by
    rw [quadTau_def, quadTau_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [map_mul, starRingEnd_self_apply, starRingEnd_wignerHalf]
  have hrhs : starRingEnd ℂ (quadTau (1 / 2) (weylProdRight (fun z ↦ starRingEnd ℂ (a z)) g) v u) =
      quadTau (1 / 2) (weylProdLeft (schwartzConj g) a) u v := by
    rw [quadTau_def, quadTau_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [map_mul, starRingEnd_wignerHalf]
    congr 1
    rw [weylProdRight, weylProdLeft, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    simp only [map_mul, starRingEnd_self_apply, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv, inner_neg_right, neg_neg, map_neg, smul_neg,
      ← sub_eq_add_neg, fourier_schwartzConj]
  rw [← hlhs, hleft, hrhs]

/-- Associativity `weylProdLeft h₁ (weylProdRight a h₂) = weylSandwich h₁ a h₂`. -/
theorem weylProdLeft_weylProdRight {n : ℕ} (a : CoordinateSpace (n + n) → ℂ)
    (h₁ h₂ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylProdLeft h₁ (weylProdRight a h₂) z = weylSandwich h₁ a h₂ z := by
  rw [weylProdLeft, weylSandwich]
  refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
  dsimp only
  rw [weylProdRight, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w₂ ↦ ?_)
  dsimp only
  have harg : z - (1 / 2 : ℝ) • sympJ n w₁ + (1 / 2 : ℝ) • sympJ n w₂ =
      z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁) := by
    rw [map_sub, smul_sub]; module
  have hphase : ⟪z, w₁⟫ + ⟪z - (1 / 2 : ℝ) • sympJ n w₁, w₂⟫ =
      ⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫ := by
    rw [inner_sub_left, inner_smul_left, inner_add_right]
    simp only [RCLike.conj_to_real]; ring
  rw [harg]
  have hchar : (𝐞 (⟪z, w₁⟫) : ℂ) * (𝐞 (⟪z - (1 / 2 : ℝ) • sympJ n w₁, w₂⟫) : ℂ) =
      (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, hphase]
  calc (𝐞 (⟪z, w₁⟫) : ℂ) * 𝓕 h₁ w₁ *
        ((𝐞 (⟪z - (1 / 2 : ℝ) • sympJ n w₁, w₂⟫) : ℂ) * 𝓕 h₂ w₂ *
          a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁)))
      = ((𝐞 (⟪z, w₁⟫) : ℂ) * (𝐞 (⟪z - (1 / 2 : ℝ) • sympJ n w₁, w₂⟫) : ℂ)) *
          𝓕 h₁ w₁ * 𝓕 h₂ w₂ * a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁)) := by ring
    _ = _ := by rw [hchar]

/-- Exact two-sided Weyl sandwich identity:
`quadTau (1/2) a (weylOp f u) (weylOp g v) = quadTau (1/2) (weylSandwich (schwartzConj g) a f) u v`.
-/
theorem quadHalf_weylOp_both {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    {C : ℝ} {M : ℕ} (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (f g : 𝓢(CoordinateSpace (n + n), ℂ)) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau (1 / 2) a (weylOp f u) (weylOp g v) =
      quadTau (1 / 2) (weylSandwich (schwartzConj g) a f) u v := by
  obtain ⟨C', _, hC'⟩ := exists_poly_bound_weylProdRight ha_bd f
  rw [quadHalf_weylOp_left ha_meas ha_bd f u (weylOp g v),
    quadHalf_weylOp_right (aestronglyMeasurable_weylProdRight ha_meas f) hC' g u v]
  have heq : weylProdLeft (schwartzConj g) (weylProdRight a f) =
      weylSandwich (schwartzConj g) a f :=
    funext fun z ↦ weylProdLeft_weylProdRight a (schwartzConj g) f z
  rw [heq]

/-- Inner-product identity `∫ x, weylOp f u x * conj(v x) = quadTau (1/2) f u v`. -/
theorem quadTau_half_weylOp_inner {n : ℕ} (f : 𝓢(CoordinateSpace (n + n), ℂ))
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    ∫ x : CoordinateSpace n, weylOp f u x * starRingEnd ℂ (v x) =
      quadTau (1 / 2) f u v := by
  rw [← quadTau_half_one (weylOp f u) v]
  have h := quadHalf_weylOp_left (a := fun _ ↦ (1 : ℂ)) (C := 1) (M := 0)
    aestronglyMeasurable_const (fun _ ↦ by simp) f u v
  rw [h]
  have heq : weylProdRight (fun _ ↦ (1 : ℂ)) f = (f : CoordinateSpace (n + n) → ℂ) :=
    funext fun z ↦ weylProdRight_one f z
  rw [heq]

/-- Position-space representation of `weylSandwich h₁ a h₂`:
`(h₁ #_W a #_W h₂) z = 2^(2n) ∬ h₁ y₁ * h₂ y₂ * a (y₁ + y₂ - z) * 𝐞(2 σ(y₁ - z, y₂ - z))`. -/
theorem weylSandwich_eq_pos {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    {C : ℝ} {M : ℕ} (ha_meas : AEStronglyMeasurable a volume)
    (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (h₁ h₂ : 𝓢(CoordinateSpace (n + n), ℂ)) (z : CoordinateSpace (n + n)) :
    weylSandwich h₁ a h₂ z =
      ((2 : ℝ) ^ (2 * n) : ℂ) * ∫ y₁ : CoordinateSpace (n + n), ∫ y₂ : CoordinateSpace (n + n),
        h₁ y₁ * h₂ y₂ * a (y₁ + y₂ - z) * (𝐞 (2 * sympForm (y₁ - z) (y₂ - z)) : ℂ) := by
  -- Step 1: Change `(y₁, y₂) ↦ (r, s)` with `y₁ = z + r`, `y₂ = z + s - r`.
  have hrhs1 : (∫ y₁ : CoordinateSpace (n + n), ∫ y₂ : CoordinateSpace (n + n),
      h₁ y₁ * h₂ y₂ * a (y₁ + y₂ - z) * (𝐞 (2 * sympForm (y₁ - z) (y₂ - z)) : ℂ)) =
      ∫ s : CoordinateSpace (n + n), a (z + s) *
        ∫ r : CoordinateSpace (n + n),
          (𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) : ℂ) * (h₁ (z + r) * h₂ (z + s - r)) := by
    have hshift1 : (∫ y₁ : CoordinateSpace (n + n), ∫ y₂ : CoordinateSpace (n + n),
        h₁ y₁ * h₂ y₂ * a (y₁ + y₂ - z) * (𝐞 (2 * sympForm (y₁ - z) (y₂ - z)) : ℂ)) =
        ∫ r : CoordinateSpace (n + n), ∫ s : CoordinateSpace (n + n),
          h₁ (z + r) * h₂ (z + s - r) * a (z + s) * (𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) : ℂ) := by
      have houter := integral_add_left_eq_self (μ := (volume : Measure (CoordinateSpace (n + n))))
        (fun y₁ : CoordinateSpace (n + n) ↦ ∫ y₂ : CoordinateSpace (n + n),
          h₁ y₁ * h₂ y₂ * a (y₁ + y₂ - z) * (𝐞 (2 * sympForm (y₁ - z) (y₂ - z)) : ℂ)) z
      rw [← houter]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      have hinner := integral_add_right_eq_self (μ := (volume : Measure (CoordinateSpace (n + n))))
        (fun s : CoordinateSpace (n + n) ↦
          h₁ (z + r) * h₂ (z + s - r) * a (z + s) * (𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) : ℂ))
        (r - z)
      rw [← hinner]
      refine integral_congr_ae (.of_forall fun y₂ ↦ ?_)
      dsimp only
      have h1 : z + (y₂ + (r - z)) - r = y₂ := by module
      have h2 : z + (y₂ + (r - z)) = z + r + y₂ - z := by module
      have h3 : 2 * sympForm (z + r - z) (y₂ - z) = -⟪r, (2 : ℝ) • sympJ n (y₂ + (r - z))⟫ := by
        have hsf : sympForm r (y₂ - z) = ⟪sympJ n r, y₂ - z⟫ := by
          rw [sympForm_eq, phaseJoin_inner (sympJ n r) (y₂ - z),
            phaseFst_sympJ, phaseSnd_sympJ, inner_neg_left]; ring
        rw [add_sub_cancel_left, hsf, inner_sympJ_left, inner_smul_right,
          show y₂ + (r - z) = (y₂ - z) + r by module, map_add, inner_add_right,
          inner_self_sympJ, add_zero]
        ring
      rw [h1, h2, h3]
    rw [hshift1]
    have hC0 : 0 ≤ C := by
      have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
      exact (norm_nonneg _).trans h0
    have hprod : Integrable
        (Function.uncurry fun r s : CoordinateSpace (n + n) ↦
          h₁ (z + r) * h₂ (z + s - r) * a (z + s) * (𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) : ℂ))
        (volume.prod volume) := by
      have hshear := measurePreserving_prod_add_left
        (E := CoordinateSpace (n + n)) (F := CoordinateSpace (n + n))
        (g := fun r : CoordinateSpace (n + n) ↦ -r) (by fun_prop)
      have hdom1 : Integrable (fun r : CoordinateSpace (n + n) ↦
          (1 + ‖r‖) ^ M * ‖h₁ (z + r)‖) volume := by
        have h := integrable_one_add_norm_pow_mul_schwartz h₁ M
        have h2 := h.comp_add_left z
        refine (h2.const_mul ((1 + ‖z‖) ^ M)).mono'
          ((by fun_prop : Continuous fun r ↦ (1 + ‖r‖) ^ M * ‖h₁ (z + r)‖).aestronglyMeasurable)
          (.of_forall fun r ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hp : (1 + ‖r‖) ^ M ≤ (1 + ‖z + r‖) ^ M * (1 + ‖z‖) ^ M := by
          simpa [add_comm] using one_add_norm_pow_le_mul_add r z M
        calc (1 + ‖r‖) ^ M * ‖h₁ (z + r)‖
            ≤ ((1 + ‖z + r‖) ^ M * (1 + ‖z‖) ^ M) * ‖h₁ (z + r)‖ := by gcongr
          _ = (1 + ‖z‖) ^ M * ((1 + ‖z + r‖) ^ M * ‖h₁ (z + r)‖) := by ring
      have hdom2 : Integrable (fun u : CoordinateSpace (n + n) ↦
          (1 + ‖u‖) ^ M * ‖h₂ (z + u)‖) volume := by
        have h := integrable_one_add_norm_pow_mul_schwartz h₂ M
        have h2 := h.comp_add_left z
        refine (h2.const_mul ((1 + ‖z‖) ^ M)).mono'
          ((by fun_prop : Continuous fun u ↦ (1 + ‖u‖) ^ M * ‖h₂ (z + u)‖).aestronglyMeasurable)
          (.of_forall fun u ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hp : (1 + ‖u‖) ^ M ≤ (1 + ‖z + u‖) ^ M * (1 + ‖z‖) ^ M := by
          simpa [add_comm] using one_add_norm_pow_le_mul_add u z M
        calc (1 + ‖u‖) ^ M * ‖h₂ (z + u)‖
            ≤ ((1 + ‖z + u‖) ^ M * (1 + ‖z‖) ^ M) * ‖h₂ (z + u)‖ := by gcongr
          _ = (1 + ‖z‖) ^ M * ((1 + ‖z + u‖) ^ M * ‖h₂ (z + u)‖) := by ring
      have hdom_prod : Integrable
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            (C * (1 + ‖z‖) ^ M) *
              (((1 + ‖q.1‖) ^ M * ‖h₁ (z + q.1)‖) * ((1 + ‖q.2 - q.1‖) ^ M * ‖h₂ (z + q.2 - q.1)‖)))
          (volume.prod volume) := by
        have h := hshear.integrable_comp_of_integrable (hdom2.mul_prod hdom1)
        have hsw := h.swap.const_mul (C * (1 + ‖z‖) ^ M)
        refine hsw.congr (.of_forall fun ⟨r, s⟩ ↦ ?_)
        simp only [Function.comp_apply, Prod.swap, ← sub_eq_add_neg, add_sub_assoc]
        ring
      refine hdom_prod.mono' ?_ (.of_forall fun ⟨r, s⟩ ↦ ?_)
      · have hcont : Continuous
            (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
              h₁ (z + q.1) * h₂ (z + q.2 - q.1) * (𝐞 (-⟪q.1, (2 : ℝ) • sympJ n q.2⟫) : ℂ)) := by
          fun_prop
        have ha_s : AEStronglyMeasurable
            (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ a (z + q.2))
            (volume.prod volume) :=
          (ha_meas.comp_measurePreserving (measurePreserving_add_left volume z)).comp_snd
        exact (hcont.aestronglyMeasurable.mul ha_s).congr (.of_forall fun ⟨r, s⟩ ↦ by
          simp only [Function.uncurry, Pi.mul_apply]; ring)
      · simp only [Function.uncurry, norm_mul, Circle.norm_coe, mul_one]
        have hp1 : (1 + ‖z + s‖) ^ M ≤ (1 + ‖z‖) ^ M * (1 + ‖s‖) ^ M :=
          one_add_norm_add_pow_le z s M
        have hp2 : (1 + ‖s‖) ^ M ≤ (1 + ‖r‖) ^ M * (1 + ‖s - r‖) ^ M := by
          have hs : s = r + (s - r) := by abel
          conv_lhs => rw [hs]
          exact one_add_norm_add_pow_le r (s - r) M
        calc ‖h₁ (z + r)‖ * ‖h₂ (z + s - r)‖ * ‖a (z + s)‖
            ≤ ‖h₁ (z + r)‖ * ‖h₂ (z + s - r)‖ * (C * (1 + ‖z + s‖) ^ M) := by
              gcongr; exact ha_bd _
          _ ≤ ‖h₁ (z + r)‖ * ‖h₂ (z + s - r)‖ *
                (C * ((1 + ‖z‖) ^ M * ((1 + ‖r‖) ^ M * (1 + ‖s - r‖) ^ M))) := by
              gcongr; exact hp1.trans (mul_le_mul_of_nonneg_left hp2 (by positivity))
          _ = (C * (1 + ‖z‖) ^ M) *
                (((1 + ‖r‖) ^ M * ‖h₁ (z + r)‖) * ((1 + ‖s - r‖) ^ M * ‖h₂ (z + s - r)‖)) := by
              ring
    rw [integral_integral_swap hprod]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun r ↦ by ring)
  rw [hrhs1]
  -- Step 2: Evaluate the inner `r`-integral as the Fourier transform of a Schwartz product.
  have hinner_eval : ∀ s : CoordinateSpace (n + n),
      (∫ r : CoordinateSpace (n + n),
        (𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) : ℂ) * (h₁ (z + r) * h₂ (z + s - r))) =
      ∫ w₁ : CoordinateSpace (n + n),
        (𝐞 (⟪z, w₁⟫ + ⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫) : ℂ) *
          𝓕 h₁ w₁ * 𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s) := fun s ↦ by
    let φ₁ : 𝓢(CoordinateSpace (n + n), ℂ) :=
      SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun r ↦ z + r) (by fun_prop)
        (Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm]).antilipschitzWith h₁
    let φ₂ : 𝓢(CoordinateSpace (n + n), ℂ) :=
      SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun r ↦ z + s - r) (by fun_prop)
        (Isometry.of_dist_eq fun a b ↦ by
          rw [dist_eq_norm, dist_eq_norm,
            show (z + s - a) - (z + s - b) = -(a - b) by module, norm_neg]).antilipschitzWith h₂
    have hφ₁_app : ∀ r, φ₁ r = h₁ (z + r) := fun _ ↦ rfl
    have hφ₂_app : ∀ r, φ₂ r = h₂ (z + s - r) := fun _ ↦ rfl
    have hF1 : ∀ w, 𝓕 φ₁ w = (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h₁ w := fun w ↦ by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
        Real.fourier_eq, ← integral_const_mul]
      simp_rw [Circle.smul_def, smul_eq_mul]
      have hsh := integral_add_left_eq_self (μ := (volume : Measure (CoordinateSpace (n + n))))
        (fun y : CoordinateSpace (n + n) ↦ (𝐞 (⟪z, w⟫) : ℂ) * ((𝐞 (-⟪y, w⟫) : ℂ) * h₁ y)) z
      rw [← hsh]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      rw [hφ₁_app, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_add_left]
      ring_nf
    have hF2 : ∀ w, 𝓕 φ₂ w = (𝐞 (-⟪z + s, w⟫) : ℂ) * 𝓕 h₂ (-w) := fun w ↦ by
      rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
        Real.fourier_eq, ← integral_const_mul]
      simp_rw [Circle.smul_def, smul_eq_mul]
      have hsh := integral_sub_left_eq_self
        (fun y : CoordinateSpace (n + n) ↦
          (𝐞 (-⟪z + s, w⟫) : ℂ) * ((𝐞 (-⟪y, -w⟫) : ℂ) * h₂ y)) volume (z + s)
      rw [← hsh]
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      rw [hφ₂_app, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_right,
        neg_neg, inner_sub_left]
      ring_nf
    have hconv := SchwartzMap.fourier_smulLeftCLM_apply φ₁ φ₂ ((2 : ℝ) • sympJ n s)
    rw [SchwartzMap.fourier_coe, Real.fourier_eq] at hconv
    have hlhs_eq : (∫ r, (𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) : ℂ) * (h₁ (z + r) * h₂ (z + s - r))) =
        ∫ r, 𝐞 (-⟪r, (2 : ℝ) • sympJ n s⟫) •
          (SchwartzMap.smulLeftCLM ℂ (φ₁ : _ → ℂ) φ₂) r := by
      refine integral_congr_ae (.of_forall fun r ↦ ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply φ₁.hasTemperateGrowth, Circle.smul_def,
        smul_eq_mul, smul_eq_mul, hφ₁_app, hφ₂_app]
    rw [hlhs_eq, hconv]
    refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hF1, hF2, show -((2 : ℝ) • sympJ n s - w₁) = w₁ - (2 : ℝ) • sympJ n s by
      module]
    rw [show -⟪z + s, (2 : ℝ) • sympJ n s - w₁⟫ = ⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫ by
      rw [← inner_neg_right]; congr 1; module]
    calc (𝐞 (⟪z, w₁⟫) : ℂ) * 𝓕 h₁ w₁ *
          ((𝐞 (⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫) : ℂ) * 𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s))
        = ((𝐞 (⟪z, w₁⟫) : ℂ) * (𝐞 (⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫) : ℂ)) *
            𝓕 h₁ w₁ * 𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s) := by ring
      _ = _ := by rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
  simp_rw [hinner_eval]
  -- Step 3: Swap `(s, w₁)` and change variables `w₂ = w₁ - 2 J s` (so `s = (1/2) J (w₂ - w₁)`).
  have hC0 : 0 ≤ C := by
    have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hvol_jac : ∀ (w₁ : CoordinateSpace (n + n)) (G : CoordinateSpace (n + n) → ℂ),
      ((2 : ℝ) ^ (2 * n) : ℂ) * ∫ s : CoordinateSpace (n + n),
        G (w₁ - (2 : ℝ) • sympJ n s) = ∫ w₂ : CoordinateSpace (n + n), G w₂ := fun w₁ G ↦ by
    have hJ : MeasurePreserving (sympJ n) volume volume := (sympJ n).measurePreserving
    have h1 : ∫ s : CoordinateSpace (n + n), G (w₁ - (2 : ℝ) • sympJ n s) =
        ∫ u : CoordinateSpace (n + n), G (w₁ + (-(2 : ℝ)) • u) := by
      rw [← hJ.integral_comp (sympJ n).toHomeomorph.measurableEmbedding
        (fun u ↦ G (w₁ + (-(2 : ℝ)) • u))]
      refine integral_congr_ae (.of_forall fun s ↦ by simp [neg_smul, ← sub_eq_add_neg])
    rw [h1]
    have h2 : ∫ u : CoordinateSpace (n + n), G (w₁ + (-(2 : ℝ)) • u) =
        (|(-(2 : ℝ)) ^ (Module.finrank ℝ (CoordinateSpace (n + n)))|⁻¹ : ℝ) •
          ∫ v : CoordinateSpace (n + n), G (w₁ + v) := by
      simpa using Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace (n + n))))
        (fun v : CoordinateSpace (n + n) ↦ G (w₁ + v)) (-(2 : ℝ))
    rw [h2, integral_add_left_eq_self G w₁]
    have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = 2 * n := by
      rw [finrank_euclideanSpace_fin]; omega
    rw [hfin, abs_pow, abs_neg, abs_of_pos two_pos, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by norm_cast; positivity), one_mul]
  -- Swap `∫ s` and `∫ w₁` via Fubini
  have hFub2 : Integrable
      (Function.uncurry fun (s w₁ : CoordinateSpace (n + n)) ↦
        a (z + s) * ((𝐞 (⟪z, w₁⟫ + ⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫) : ℂ) *
          𝓕 h₁ w₁ * 𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)))
      (volume.prod volume) := by
    let D : CoordinateSpace (n + n) × CoordinateSpace (n + n) → ℝ := fun q ↦
      (C * (1 + ‖z‖) ^ M) *
        (((1 + ‖q.2‖) ^ M * ‖𝓕 h₁ q.2‖) *
          ((1 + ‖q.2 - (2 : ℝ) • sympJ n q.1‖) ^ M * ‖𝓕 h₂ (q.2 - (2 : ℝ) • sympJ n q.1)‖))
    have hD_int : Integrable D (volume.prod volume) := by
      rw [integrable_prod_iff' (by fun_prop : Continuous D).aestronglyMeasurable]
      have hslice : ∀ w₁ : CoordinateSpace (n + n),
          Integrable (fun s : CoordinateSpace (n + n) ↦
            (1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖) volume := by
        intro w₁
        have h0 := (integrable_one_add_norm_pow_mul_schwartz (𝓕 h₂) M).comp_add_left w₁
        have h1 := h0.comp_smul (show (-(2 : ℝ)) ≠ 0 by norm_num)
        have h2 := (sympJ n).measurePreserving.integrable_comp_of_integrable h1
        exact h2.congr (.of_forall fun s ↦ by
          simp only [Function.comp_apply, neg_smul, ← sub_eq_add_neg])
      refine ⟨.of_forall fun w₁ ↦
        ((hslice w₁).const_mul ((1 + ‖w₁‖) ^ M * ‖𝓕 h₁ w₁‖)).const_mul (C * (1 + ‖z‖) ^ M), ?_⟩
      have hconst : ∀ w₁ : CoordinateSpace (n + n),
          ∫ s : CoordinateSpace (n + n), ‖D (s, w₁)‖ =
            ((C * (1 + ‖z‖) ^ M) *
              (((2 : ℝ) ^ (2 * n))⁻¹ *
                ∫ w₂ : CoordinateSpace (n + n), (1 + ‖w₂‖) ^ M * ‖𝓕 h₂ w₂‖)) *
              ((1 + ‖w₁‖) ^ M * ‖𝓕 h₁ w₁‖) := fun w₁ ↦ by
        have hnn : ∀ s, ‖D (s, w₁)‖ =
            ((C * (1 + ‖z‖) ^ M) * ((1 + ‖w₁‖) ^ M * ‖𝓕 h₁ w₁‖)) *
              ((1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖) :=
          fun s ↦ by
            dsimp only [D]
            rw [Real.norm_of_nonneg (by positivity)]; ring
        simp_rw [hnn, integral_const_mul]
        have hval : ∫ s : CoordinateSpace (n + n),
            (1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖ =
            ((2 : ℝ) ^ (2 * n))⁻¹ *
              ∫ w₂ : CoordinateSpace (n + n), (1 + ‖w₂‖) ^ M * ‖𝓕 h₂ w₂‖ := by
          have hJ : MeasurePreserving (sympJ n) volume volume := (sympJ n).measurePreserving
          have h1 : ∫ s : CoordinateSpace (n + n),
              (1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖ =
              ∫ u : CoordinateSpace (n + n),
                (1 + ‖w₁ + (-(2 : ℝ)) • u‖) ^ M * ‖𝓕 h₂ (w₁ + (-(2 : ℝ)) • u)‖ := by
            rw [← hJ.integral_comp (sympJ n).toHomeomorph.measurableEmbedding
              (fun u ↦ (1 + ‖w₁ + (-(2 : ℝ)) • u‖) ^ M * ‖𝓕 h₂ (w₁ + (-(2 : ℝ)) • u)‖)]
            refine integral_congr_ae (.of_forall fun s ↦ by simp [neg_smul, ← sub_eq_add_neg])
          rw [h1]
          have h2 := Measure.integral_comp_smul (μ := (volume : Measure (CoordinateSpace (n + n))))
            (fun v : CoordinateSpace (n + n) ↦ (1 + ‖w₁ + v‖) ^ M * ‖𝓕 h₂ (w₁ + v)‖) (-(2 : ℝ))
          rw [h2, integral_add_left_eq_self (fun v ↦ (1 + ‖v‖) ^ M * ‖𝓕 h₂ v‖) w₁]
          have hfin : Module.finrank ℝ (CoordinateSpace (n + n)) = 2 * n := by
            rw [finrank_euclideanSpace_fin]; omega
          rw [hfin, abs_inv, abs_pow, abs_neg, abs_of_pos two_pos, smul_eq_mul]
        rw [hval]; ring
      simp_rw [hconst]
      exact (integrable_one_add_norm_pow_mul_schwartz (𝓕 h₁) M).const_mul _
    refine hD_int.mono' ?_ (.of_forall fun ⟨s, w₁⟩ ↦ ?_)
    · have hcont : Continuous
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
            (𝐞 (⟪z, q.2⟫ + ⟪z + q.1, q.2 - (2 : ℝ) • sympJ n q.1⟫) : ℂ) *
              𝓕 h₁ q.2 * 𝓕 h₂ (q.2 - (2 : ℝ) • sympJ n q.1)) := by fun_prop
      have ha_s : AEStronglyMeasurable
          (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦ a (z + q.1))
          (volume.prod volume) :=
        (ha_meas.comp_measurePreserving (measurePreserving_add_left volume z)).comp_fst
      exact ha_s.mul hcont.aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, Circle.norm_coe, one_mul, D]
      have hs_le : ‖s‖ ≤ ‖w₁‖ + ‖w₁ - (2 : ℝ) • sympJ n s‖ := by
        have h2s : 2 * ‖s‖ = ‖(2 : ℝ) • sympJ n s‖ := by
          rw [norm_smul, Real.norm_of_nonneg two_pos.le, LinearIsometryEquiv.norm_map]
        have htri : ‖(2 : ℝ) • sympJ n s‖ ≤ ‖w₁‖ + ‖w₁ - (2 : ℝ) • sympJ n s‖ := by
          have : (2 : ℝ) • sympJ n s = w₁ - (w₁ - (2 : ℝ) • sympJ n s) := by module
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        linarith [norm_nonneg s]
      have hpeet : (1 + ‖z + s‖) ^ M ≤
          (1 + ‖z‖) ^ M * ((1 + ‖w₁‖) ^ M * (1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M) := by
        refine (one_add_norm_add_pow_le z s M).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ M
        nlinarith [norm_nonneg w₁, norm_nonneg (w₁ - (2 : ℝ) • sympJ n s)]
      calc ‖a (z + s)‖ * (‖𝓕 h₁ w₁‖ * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖)
          ≤ (C * (1 + ‖z + s‖) ^ M) * (‖𝓕 h₁ w₁‖ * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖) := by
            gcongr; exact ha_bd _
        _ ≤ (C * ((1 + ‖z‖) ^ M * ((1 + ‖w₁‖) ^ M * (1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M))) *
              (‖𝓕 h₁ w₁‖ * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖) := by gcongr
        _ = (C * (1 + ‖z‖) ^ M) * (((1 + ‖w₁‖) ^ M * ‖𝓕 h₁ w₁‖) *
              ((1 + ‖w₁ - (2 : ℝ) • sympJ n s‖) ^ M * ‖𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)‖)) := by
            ring
  have houter_mul : ∫ s : CoordinateSpace (n + n),
      a (z + s) * ∫ w₁ : CoordinateSpace (n + n),
        (𝐞 (⟪z, w₁⟫ + ⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫) : ℂ) *
          𝓕 h₁ w₁ * 𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s) =
      ∫ s : CoordinateSpace (n + n), ∫ w₁ : CoordinateSpace (n + n),
        a (z + s) * ((𝐞 (⟪z, w₁⟫ + ⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫) : ℂ) *
          𝓕 h₁ w₁ * 𝓕 h₂ (w₁ - (2 : ℝ) • sympJ n s)) := by
    refine integral_congr_ae (.of_forall fun s ↦ (integral_const_mul _ _).symm)
  rw [houter_mul, integral_integral_swap hFub2, weylSandwich, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun w₁ ↦ ?_)
  dsimp only
  have hjac := hvol_jac w₁ (fun w₂ ↦
    (𝐞 (⟪z, w₁ + w₂⟫ - (1 / 2 : ℝ) * ⟪sympJ n w₁, w₂⟫) : ℂ) *
      𝓕 h₁ w₁ * 𝓕 h₂ w₂ * a (z + (1 / 2 : ℝ) • sympJ n (w₂ - w₁)))
  rw [← hjac]
  congr 1
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  dsimp only
  have hw2 : (1 / 2 : ℝ) • sympJ n (w₁ - (2 : ℝ) • sympJ n s - w₁) = s := by
    rw [show w₁ - (2 : ℝ) • sympJ n s - w₁ = -((2 : ℝ) • sympJ n s) by module,
      map_neg, map_smul, sympJ_sympJ]
    module
  have hph : ⟪z, w₁ + (w₁ - (2 : ℝ) • sympJ n s)⟫ -
      (1 / 2 : ℝ) * ⟪sympJ n w₁, w₁ - (2 : ℝ) • sympJ n s⟫ =
      ⟪z, w₁⟫ + ⟪z + s, w₁ - (2 : ℝ) • sympJ n s⟫ := by
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_right,
      inner_sympJ_self, inner_self_sympJ, (sympJ n).inner_map_map, real_inner_comm w₁ s]
    ring
  rw [hw2, hph]; ring

end WeylProductDefs

end TauCeti.Symbol
