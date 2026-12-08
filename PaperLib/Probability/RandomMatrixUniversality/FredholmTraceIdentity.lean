module

public import PaperLib.Probability.RandomMatrixUniversality.FredholmMinorSeries

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fredholm Exponential Trace Identity via Iterated Kernels

This module defines the pointwise iterated kernels `iterKernel K n` and diagonal traces
`kernelTracePow K n` on `(0, ∞)` for a continuous symmetric exponentially decaying kernel `K`,
proves the spectral-radius trace bound via $L^2$ inner products, and establishes Fredholm's
exponential trace identity on the spectral disk $|z| \cdot \|T_K\| < 1$.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real Complex InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

open PaperLib.Probability.RandomMatrixUniversality

private lemma integral_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * x) = a⁻¹ := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  rw [h, mul_zero, Real.exp_zero, div_neg, neg_div, neg_neg, one_div]

private lemma integrableOn_exp_neg_mul_Ioi_zero {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Set.Ioi (0 : ℝ)) volume :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma aestronglyMeasurable_tsum_of_ae_summable {f : ℕ → ℝ → ℂ} {μ : Measure ℝ}
    (hf : ∀ k : ℕ, AEStronglyMeasurable (f k) μ)
    (hsum : ∀ᵐ x ∂μ, Summable fun k : ℕ ↦ f k x) :
    AEStronglyMeasurable (fun x ↦ ∑' k : ℕ, f k x) μ := by
  refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (f := fun N x ↦ ∑ k ∈ Finset.range N, f k x)
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ hf k) ?_
  filter_upwards [hsum] with x hx
  exact hx.hasSum.tendsto_sum_nat

/-- The `(n + 1)`-fold pointwise iterated kernel on `(0, ∞)`:
`iterKernel K 0 = K` and
`iterKernel K (n + 1) (x, y) = ∫ u > 0, iterKernel K n (x, u) * K (u, y)`. -/
@[expose] def iterKernel (K : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => K
  | n + 1 => fun p ↦ ∫ u in Set.Ioi (0 : ℝ), iterKernel K n (p.1, u) * K (u, p.2)

/-- Base case `iterKernel K 0 = K`. -/
@[simp]
theorem iterKernel_zero (K : ℝ × ℝ → ℝ) : iterKernel K 0 = K := rfl

/-- Recursive step of `iterKernel`. -/
theorem iterKernel_succ (K : ℝ × ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) :
    iterKernel K (n + 1) p =
      ∫ u in Set.Ioi (0 : ℝ), iterKernel K n (p.1, u) * K (u, p.2) := rfl

/-- The diagonal trace $\mathrm{tr}(K^{n+1}) = \int_0^\infty K^{\star(n+1)}(x, x)\,dx$. -/
@[expose] def kernelTracePow (K : ℝ × ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), iterKernel K n (x, x)

/-- Definitional unfolding of `kernelTracePow`. -/
theorem kernelTracePow_def (K : ℝ × ℝ → ℝ) (n : ℕ) :
    kernelTracePow K n = ∫ x in Set.Ioi (0 : ℝ), iterKernel K n (x, x) := rfl


/-! ### Iterated kernels, trace bounds via $L^2$ inner products, and exponential identity -/

/-- Pointwise exponential decay of `iterKernel K n` on `[0, ∞)^2`. -/
theorem abs_iterKernel_le {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (n : ℕ) :
    (∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
        |iterKernel K n (x, y)| ≤ M * (M / (2 * c)) ^ n * Real.exp (-c * (x + y))) ∧
      ContinuousOn (iterKernel K n) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  induction n with
  | zero =>
    refine ⟨fun x hx y hy ↦ by simpa using hbound x hx y hy, hcont.continuousOn⟩
  | succ n ih =>
    obtain ⟨hbn, hcn⟩ := ih
    have hbd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y →
        |iterKernel K (n + 1) (x, y)| ≤
          M * (M / (2 * c)) ^ (n + 1) * Real.exp (-c * (x + y)) := fun x hx y hy ↦ by
      rw [iterKernel_succ]
      have hmeas : AEStronglyMeasurable (fun u ↦ iterKernel K n (x, u) * K (u, y))
          airyPosMeasure := by
        have h1 : ContinuousOn (fun u ↦ iterKernel K n (x, u)) (Set.Ioi 0) :=
          hcn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦
            ⟨hx, (Set.mem_Ioi.mp hu).le⟩
        have h2 : ContinuousOn (fun u ↦ K (u, y)) (Set.Ioi 0) :=
          (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
        exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
      have hint_dom : Integrable (fun u : ℝ ↦
          (M * (M / (2 * c)) ^ n * M * Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * u))
          airyPosMeasure :=
        (integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
      have hint_f : Integrable (fun u ↦ iterKernel K n (x, u) * K (u, y)) airyPosMeasure := by
        refine hint_dom.mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [Real.norm_eq_abs, abs_mul]
        calc |iterKernel K n (x, u)| * |K (u, y)|
            ≤ (M * (M / (2 * c)) ^ n * Real.exp (-c * (x + u))) *
                (M * Real.exp (-c * (u + y))) :=
              mul_le_mul (hbn x hx u hu0) (hbound u hu0 y hy) (abs_nonneg _) (by positivity)
          _ = (M * (M / (2 * c)) ^ n * M * Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * u) := by
              have hexp : Real.exp (-c * (x + u)) * Real.exp (-c * (u + y)) =
                  Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * u) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc (M * (M / (2 * c)) ^ n * Real.exp (-c * (x + u))) *
                    (M * Real.exp (-c * (u + y)))
                  = (M * (M / (2 * c)) ^ n * M) *
                      (Real.exp (-c * (x + u)) * Real.exp (-c * (u + y))) := by ring
                _ = _ := by rw [hexp]; ring
      calc |∫ u in Set.Ioi (0 : ℝ), iterKernel K n (x, u) * K (u, y)|
          ≤ ∫ u in Set.Ioi (0 : ℝ), |iterKernel K n (x, u) * K (u, y)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ u in Set.Ioi (0 : ℝ),
              (M * (M / (2 * c)) ^ n * M * Real.exp (-c * (x + y))) * Real.exp (-(2 * c) * u) := by
            refine integral_mono_ae hint_f.abs hint_dom ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
            rw [abs_mul]
            calc |iterKernel K n (x, u)| * |K (u, y)|
                ≤ (M * (M / (2 * c)) ^ n * Real.exp (-c * (x + u))) *
                    (M * Real.exp (-c * (u + y))) :=
                  mul_le_mul (hbn x hx u hu0) (hbound u hu0 y hy) (abs_nonneg _) (by positivity)
              _ = _ := by
                  have hexp : Real.exp (-c * (x + u)) * Real.exp (-c * (u + y)) =
                      Real.exp (-c * (x + y)) * Real.exp (-(2 * c) * u) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc (M * (M / (2 * c)) ^ n * Real.exp (-c * (x + u))) *
                        (M * Real.exp (-c * (u + y)))
                      = (M * (M / (2 * c)) ^ n * M) *
                          (Real.exp (-c * (x + u)) * Real.exp (-c * (u + y))) := by ring
                    _ = _ := by rw [hexp]; ring
        _ = M * (M / (2 * c)) ^ (n + 1) * Real.exp (-c * (x + y)) := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c),
              pow_succ,
              div_eq_mul_inv]
            ring
    refine ⟨hbd, ?_⟩
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine continuous_of_dominated (μ := airyPosMeasure)
      (F := fun p : ↥(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦
        fun u : ℝ ↦ iterKernel K n (p.1.1, u) * K (u, p.1.2))
      (bound := fun u : ℝ ↦ (M * (M / (2 * c)) ^ n * M) * Real.exp (-(2 * c) * u)) ?_ ?_ ?_ ?_
    · intro p
      have h1 : ContinuousOn (fun u ↦ iterKernel K n (p.1.1, u)) (Set.Ioi 0) :=
        hcn.comp (continuousOn_const.prodMk continuousOn_id) fun u hu ↦
          ⟨p.2.1, (Set.mem_Ioi.mp hu).le⟩
      have h2 : ContinuousOn (fun u ↦ K (u, p.1.2)) (Set.Ioi 0) :=
        (hcont.comp (continuous_id.prodMk continuous_const)).continuousOn
      exact (h1.mul h2).aestronglyMeasurable measurableSet_Ioi
    · intro p
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have hp1 : 0 ≤ p.1.1 := p.2.1
      have hp2 : 0 ≤ p.1.2 := p.2.2
      rw [Real.norm_eq_abs, abs_mul]
      have hexp_le : Real.exp (-c * (p.1.1 + p.1.2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      calc |iterKernel K n (p.1.1, u)| * |K (u, p.1.2)|
          ≤ (M * (M / (2 * c)) ^ n * Real.exp (-c * (p.1.1 + u))) *
              (M * Real.exp (-c * (u + p.1.2))) :=
            mul_le_mul (hbn _ hp1 _ hu0) (hbound _ hu0 _ hp2) (abs_nonneg _) (by positivity)
        _ = (M * (M / (2 * c)) ^ n * M) * Real.exp (-c * (p.1.1 + p.1.2)) *
              Real.exp (-(2 * c) * u) := by
            have hexp : Real.exp (-c * (p.1.1 + u)) * Real.exp (-c * (u + p.1.2)) =
                Real.exp (-c * (p.1.1 + p.1.2)) * Real.exp (-(2 * c) * u) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (M * (M / (2 * c)) ^ n * Real.exp (-c * (p.1.1 + u))) *
                  (M * Real.exp (-c * (u + p.1.2)))
                = (M * (M / (2 * c)) ^ n * M) *
                    (Real.exp (-c * (p.1.1 + u)) * Real.exp (-c * (u + p.1.2))) := by ring
              _ = _ := by rw [hexp]; ring
        _ ≤ (M * (M / (2 * c)) ^ n * M) * 1 * Real.exp (-(2 * c) * u) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (Real.exp_pos _).le
        _ = _ := by ring
    · exact (integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      have h1 : Continuous fun p : ↥(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦
          iterKernel K n (p.1.1, u) :=
        hcn.comp_continuous ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
          fun p ↦ ⟨p.2.1, hu0⟩
      have h2 : Continuous fun p : ↥(Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) ↦ K (u, p.1.2) :=
        hcont.comp (continuous_const.prodMk (continuous_snd.comp continuous_subtype_val))
      exact h1.mul h2

/-- Inner-product representation of `iterKernel K (n + 1)` for a symmetric exponentially decaying
kernel `K` with Hilbert–Schmidt operator `T`. -/
theorem iterKernel_succ_eq_inner {K : ℝ × ℝ → ℝ}
    (hsymm : ∀ x y, K (x, y) = K (y, x))
    (hKL2 : MemLp K 2 (airyPosMeasure.prod airyPosMeasure))
    (kvec : ℝ → AirySpace) (hkvec : ∀ x, 0 ≤ x → kvec x =ᵐ[airyPosMeasure] fun u ↦ K (x, u))
    (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    iterKernel K (n + 1) (x, y) =
      ⟪((hilbertSchmidtIntegralCLM (hKL2.toLp K)) ^ n) (kvec x), kvec y⟫_ℝ := by
  let T : AirySpace →L[ℝ] AirySpace := hilbertSchmidtIntegralCLM (hKL2.toLp K)
  have hpow : ∀ m : ℕ, (T ^ m) (kvec x) =ᵐ[airyPosMeasure] fun u ↦ iterKernel K m (x, u) := by
    intro m
    induction m with
    | zero => simpa [T] using hkvec x hx
    | succ m ih =>
      rw [pow_succ']
      change T ((T ^ m) (kvec x)) =ᵐ[airyPosMeasure] _
      filter_upwards [coeFn_hilbertSchmidtIntegralCLM (hKL2.toLp K) ((T ^ m) (kvec x)),
        Measure.ae_ae_of_ae_prod hKL2.coeFn_toLp] with u hu hku
      rw [hu, iterKernel_succ]
      refine integral_congr_ae ?_
      filter_upwards [hku, ih] with w hkw hmw
      rw [hkw, hmw, hsymm u w, mul_comm]
  rw [iterKernel_succ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hpow n, hkvec y hy] with u hu hyu
  rw [hu, hyu, RCLike.inner_apply, conj_trivial, hsymm y u, mul_comm]

/-- Spectral-radius trace bound for a symmetric exponentially decaying kernel:
`|kernelTracePow K (n + 1)| ≤ ‖T‖ ^ n * ‖K_L2‖ ^ 2`. -/
theorem abs_kernelTracePow_succ_le {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (hsymm : ∀ x y, K (x, y) = K (y, x))
    (hKL2 : MemLp K 2 (airyPosMeasure.prod airyPosMeasure)) (n : ℕ) :
    |kernelTracePow K (n + 1)| ≤
      ‖hilbertSchmidtIntegralCLM (hKL2.toLp K)‖ ^ n * ‖hKL2.toLp K‖ ^ 2 := by
  let T : AirySpace →L[ℝ] AirySpace := hilbertSchmidtIntegralCLM (hKL2.toLp K)
  let kvec : ℝ → AirySpace := fun x ↦
    if hx : 0 ≤ x then
      (memLp_of_abs_le_exp_Ioi
        (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hc
        (C := M * Real.exp (-c * x)) fun u hu ↦ by
          calc |K (x, u)| ≤ M * Real.exp (-c * (x + u)) := hbound x hx u (Set.mem_Ioi.mp hu).le
            _ = M * Real.exp (-c * x) * Real.exp (-c * u) := by
                rw [mul_assoc, ← Real.exp_add]; congr 2; ring).toLp (fun u ↦ K (x, u))
    else 0
  have hkvec : ∀ x, 0 ≤ x → kvec x =ᵐ[airyPosMeasure] fun u ↦ K (x, u) := fun x hx ↦ by
    dsimp only [kvec]
    rw [dite_eq_left hx]
    exact MemLp.coeFn_toLp _
  have hK_sq_int : Integrable (fun p : ℝ × ℝ ↦ K p ^ 2) (airyPosMeasure.prod airyPosMeasure) :=
    (hKL2.integrable_mul hKL2).congr (.of_forall fun _ ↦ by simp [sq])
  have hK_norm_sq : ‖hKL2.toLp K‖ ^ 2 =
      ∫ x in Set.Ioi (0 : ℝ), ∫ u in Set.Ioi (0 : ℝ), K (x, u) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_prod _ hK_sq_int]
    refine integral_congr_ae ?_
    filter_upwards [hKL2.coeFn_toLp] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial, sq]
  have hnorm_kx : ∀ x, 0 ≤ x → ‖kvec x‖ ^ 2 = ∫ u in Set.Ioi (0 : ℝ), K (x, u) ^ 2 := fun x hx ↦ by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hkvec x hx] with u hu
    rw [hu, RCLike.inner_apply, conj_trivial, sq]
  have hint_diag : Integrable (fun x : ℝ ↦ iterKernel K (n + 1) (x, x)) airyPosMeasure := by
    obtain ⟨hbd, hcn⟩ := abs_iterKernel_le hcont hM hc hbound (n + 1)
    have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ iterKernel K (n + 1) (x, x)) airyPosMeasure :=
      (hcn.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦
        ⟨(Set.mem_Ioi.mp hx).le, (Set.mem_Ioi.mp hx).le⟩).aestronglyMeasurable measurableSet_Ioi
    refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
      (M * (M / (2 * c)) ^ (n + 1))).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
    rw [Real.norm_eq_abs, show -(2 * c) * x = -c * (x + x) by ring]
    exact hbd x hx0 x hx0
  rw [kernelTracePow_def, hK_norm_sq, ← integral_const_mul]
  calc |∫ x in Set.Ioi (0 : ℝ), iterKernel K (n + 1) (x, x)|
      ≤ ∫ x in Set.Ioi (0 : ℝ), |iterKernel K (n + 1) (x, x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), ‖T‖ ^ n * ∫ u in Set.Ioi (0 : ℝ), K (x, u) ^ 2 := by
        refine integral_mono_ae hint_diag.abs (hK_sq_int.integral_prod_left.const_mul _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
        rw [iterKernel_succ_eq_inner hsymm hKL2 kvec hkvec n hx0 hx0,
          ← hnorm_kx x hx0]
        have hpow_le : ‖T ^ n‖ ≤ ‖T‖ ^ n := by
          cases n with
          | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
          | succ k => exact norm_pow_le' T (Nat.succ_pos k)
        calc |⟪(T ^ n) (kvec x), kvec x⟫_ℝ|
            ≤ ‖(T ^ n) (kvec x)‖ * ‖kvec x‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖T ^ n‖ * ‖kvec x‖) * ‖kvec x‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (‖T‖ ^ n * ‖kvec x‖) * ‖kvec x‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
                (norm_nonneg _)
          _ = ‖T‖ ^ n * ‖kvec x‖ ^ 2 := by ring

private lemma fredholmMinorC_eq_neumann_small {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    {z : ℂ} (hz : ‖z‖ * (M / (2 * c)) < 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fredholmMinorC K z x y =
      fredholmDetC K z * ∑' n : ℕ, z ^ n * (iterKernel K n (x, y) : ℂ) := by
  let q : ℝ := ‖z‖ * (M / (2 * c))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := hz
  have hS_sum : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      Summable fun n : ℕ ↦ z ^ n * (iterKernel K n (a, b) : ℂ) := fun a ha b hb ↦ by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (M * Real.exp (-c * (a + b))) * q ^ n)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left _) fun n ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    calc ‖z‖ ^ n * |iterKernel K n (a, b)|
        ≤ ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + b))) :=
          mul_le_mul_of_nonneg_left ((abs_iterKernel_le hcont hM hc hbound n).1 a ha b hb)
            (by positivity)
      _ = (M * Real.exp (-c * (a + b))) * (‖z‖ ^ n * (M / (2 * c)) ^ n) := by ring
  let S : ℝ → ℝ → ℂ := fun a b ↦ ∑' n : ℕ, z ^ n * (iterKernel K n (a, b) : ℂ)
  have hS_eq : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      S a b = (K (a, b) : ℂ) + z * ∫ u in Set.Ioi (0 : ℝ), S a u * (K (u, b) : ℂ) := by
    intro a ha b hb
    have hF_int : ∀ n : ℕ, Integrable
        (fun u : ℝ ↦ (z ^ n * (iterKernel K n (a, u) : ℂ)) * (K (u, b) : ℂ)) airyPosMeasure :=
      fun n ↦ by
        have h1 : ContinuousOn (fun u ↦ (iterKernel K n (a, u) : ℂ)) (Set.Ioi 0) :=
          (Complex.continuous_ofReal.comp_continuousOn
            ((abs_iterKernel_le hcont hM hc hbound n).2.comp
              (continuousOn_const.prodMk continuousOn_id) fun u hu ↦
              ⟨ha, (Set.mem_Ioi.mp hu).le⟩))
        have h2 : ContinuousOn (fun u ↦ (K (u, b) : ℂ)) (Set.Ioi 0) :=
          (Complex.continuous_ofReal.comp
            (hcont.comp (continuous_id.prodMk continuous_const))).continuousOn
        have hmeas : AEStronglyMeasurable
            (fun u : ℝ ↦ (z ^ n * (iterKernel K n (a, u) : ℂ)) * (K (u, b) : ℂ))
            airyPosMeasure :=
          ((continuousOn_const.mul h1).mul h2).aestronglyMeasurable measurableSet_Ioi
        refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
          (M * M * Real.exp (-c * (a + b)) * q ^ n)).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
        calc ‖z‖ ^ n * |iterKernel K n (a, u)| * |K (u, b)|
            ≤ ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + u))) *
                (M * Real.exp (-c * (u + b))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                ((abs_iterKernel_le hcont hM hc hbound n).1 a ha u hu0) (by positivity))
                (hbound u hu0 b hb) (abs_nonneg _) (by positivity)
          _ = M * M * Real.exp (-c * (a + b)) * (‖z‖ ^ n * (M / (2 * c)) ^ n) *
                Real.exp (-(2 * c) * u) := by
              have hexp : Real.exp (-c * (a + u)) * Real.exp (-c * (u + b)) =
                  Real.exp (-c * (a + b)) * Real.exp (-(2 * c) * u) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + u))) *
                    (M * Real.exp (-c * (u + b)))
                  = M * M * (‖z‖ ^ n * (M / (2 * c)) ^ n) *
                      (Real.exp (-c * (a + u)) * Real.exp (-c * (u + b))) := by ring
                _ = _ := by rw [hexp]; ring
    have hF_sum : Summable fun n : ℕ ↦
        ∫ u in Set.Ioi (0 : ℝ), ‖(z ^ n * (iterKernel K n (a, u) : ℂ)) * (K (u, b) : ℂ)‖ := by
      refine ((summable_geometric_of_lt_one hq0 hq1).mul_left
        (M * M * Real.exp (-c * (a + b)) * (2 * c)⁻¹)).of_nonneg_of_le
        (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      calc ∫ u in Set.Ioi (0 : ℝ), ‖(z ^ n * (iterKernel K n (a, u) : ℂ)) * (K (u, b) : ℂ)‖
          ≤ ∫ u in Set.Ioi (0 : ℝ),
              (M * M * Real.exp (-c * (a + b)) * q ^ n) * Real.exp (-(2 * c) * u) := by
            refine integral_mono_ae (hF_int n).norm
              ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
            calc ‖z‖ ^ n * |iterKernel K n (a, u)| * |K (u, b)|
                ≤ ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + u))) *
                    (M * Real.exp (-c * (u + b))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left
                    ((abs_iterKernel_le hcont hM hc hbound n).1 a ha u hu0) (by positivity))
                    (hbound u hu0 b hb) (abs_nonneg _) (by positivity)
              _ = _ := by
                  have hexp : Real.exp (-c * (a + u)) * Real.exp (-c * (u + b)) =
                      Real.exp (-c * (a + b)) * Real.exp (-(2 * c) * u) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + u))) *
                        (M * Real.exp (-c * (u + b)))
                      = M * M * (‖z‖ ^ n * (M / (2 * c)) ^ n) *
                          (Real.exp (-c * (a + u)) * Real.exp (-c * (u + b))) := by ring
                    _ = _ := by rw [hexp]; ring
        _ = M * M * Real.exp (-c * (a + b)) * (2 * c)⁻¹ * q ^ n := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)]; ring
    have hswap : (∫ u in Set.Ioi (0 : ℝ), S a u * (K (u, b) : ℂ)) =
        ∑' n : ℕ, z ^ n * (iterKernel K (n + 1) (a, b) : ℂ) := by
      have h1 : (∫ u in Set.Ioi (0 : ℝ), S a u * (K (u, b) : ℂ)) =
          ∫ u in Set.Ioi (0 : ℝ),
            ∑' n : ℕ, (z ^ n * (iterKernel K n (a, u) : ℂ)) * (K (u, b) : ℂ) := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only [S]
        rw [tsum_mul_right]
      rw [h1, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
      refine tsum_congr fun n ↦ ?_
      simp_rw [mul_assoc, integral_const_mul, ← Complex.ofReal_mul]
      rw [integral_complex_ofReal, iterKernel_succ]
    dsimp only [S]
    rw [(hS_sum a ha b hb).tsum_eq_zero_add, pow_zero, one_mul, iterKernel_zero, hswap,
      ← tsum_mul_left]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [pow_succ']; ring
  let g : ℝ → ℝ → ℂ := fun a b ↦ fredholmMinorC K z a b - fredholmDetC K z * S a b
  have hg_eq : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      g a b = z * ∫ u in Set.Ioi (0 : ℝ), g a u * (K (u, b) : ℂ) := fun a ha b hb ↦ by
    dsimp only [g]
    rw [fredholmMinorC_eq hcont hM hc hbound z ha hb, hS_eq a ha b hb]
    have hint1 : Integrable (fun u ↦ fredholmMinorC K z a u * (K (u, b) : ℂ)) airyPosMeasure := by
      have hmeas : AEStronglyMeasurable (fun u ↦ fredholmMinorC K z a u * (K (u, b) : ℂ))
          airyPosMeasure := by
        have hsum_ae : AEStronglyMeasurable (fun u ↦ fredholmMinorC K z a u) airyPosMeasure := by
          simp_rw [fredholmMinorC_def]
          refine aestronglyMeasurable_tsum_of_ae_summable (fun k ↦ ?_) ?_
          · have h1 : ContinuousOn (fun u ↦ (borderedMinor K k a u : ℂ)) (Set.Ioi 0) :=
              (Complex.continuous_ofReal.comp_continuousOn
                (continuousOn_borderedMinor_snd hcont hM hc hbound k ha)).mono
                Set.Ioi_subset_Ici_self
            exact (continuousOn_const.mul h1).aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact summable_fredholmMinorC_terms hcont hM hc hbound z ha (Set.mem_Ioi.mp hu).le
        exact hsum_ae.mul
          (Complex.continuous_ofReal.comp
            (hcont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
        ((M * ∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) * M *
          Real.exp (-c * (a + b)))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖fredholmMinorC K z a u‖ * |K (u, b)|
          ≤ ((M * ∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
              Real.exp (-c * (a + u))) * (M * Real.exp (-c * (u + b))) :=
            mul_le_mul (norm_fredholmMinorC_le hcont hM hc hbound z ha hu0)
              (hbound u hu0 b hb) (abs_nonneg _) (by positivity)
        _ = _ := by
            have hexp : Real.exp (-c * (a + u)) * Real.exp (-c * (u + b)) =
                Real.exp (-c * (a + b)) * Real.exp (-(2 * c) * u) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc ((M * ∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
                  Real.exp (-c * (a + u))) * (M * Real.exp (-c * (u + b)))
                = ((M * ∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
                    M) * (Real.exp (-c * (a + u)) * Real.exp (-c * (u + b))) := by ring
              _ = _ := by rw [hexp]; ring
    have hint2 : Integrable (fun u ↦ (fredholmDetC K z * S a u) * (K (u, b) : ℂ))
        airyPosMeasure := by
      have hmeas : AEStronglyMeasurable (fun u ↦ (fredholmDetC K z * S a u) * (K (u, b) : ℂ))
          airyPosMeasure := by
        have hS_meas : AEStronglyMeasurable (fun u ↦ S a u) airyPosMeasure := by
          dsimp only [S]
          refine aestronglyMeasurable_tsum_of_ae_summable (fun n ↦ ?_) ?_
          · have h1 : ContinuousOn (fun u ↦ (iterKernel K n (a, u) : ℂ)) (Set.Ioi 0) :=
              Complex.continuous_ofReal.comp_continuousOn
                ((abs_iterKernel_le hcont hM hc hbound n).2.comp
                  (continuousOn_const.prodMk continuousOn_id) fun u hu ↦
                  ⟨ha, (Set.mem_Ioi.mp hu).le⟩)
            exact (continuousOn_const.mul h1).aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact hS_sum a ha u (Set.mem_Ioi.mp hu).le
        exact (aestronglyMeasurable_const.mul hS_meas).mul
          (Complex.continuous_ofReal.comp
            (hcont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
      have hS_bd : ∀ u, 0 ≤ u → ‖S a u‖ ≤ M * (1 - q)⁻¹ * Real.exp (-c * (a + u)) := fun u hu0 ↦ by
        have hsum := hS_sum a ha u hu0
        calc ‖S a u‖ ≤ ∑' n : ℕ, ‖z ^ n * (iterKernel K n (a, u) : ℂ)‖ :=
              norm_tsum_le_tsum_norm hsum.norm
          _ ≤ ∑' n : ℕ, (M * Real.exp (-c * (a + u))) * q ^ n := by
              refine hsum.norm.tsum_le_tsum (fun n ↦ ?_)
                ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
              calc ‖z‖ ^ n * |iterKernel K n (a, u)|
                  ≤ ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + u))) :=
                    mul_le_mul_of_nonneg_left
                      ((abs_iterKernel_le hcont hM hc hbound n).1 a ha u hu0) (by positivity)
                _ = (M * Real.exp (-c * (a + u))) * (‖z‖ ^ n * (M / (2 * c)) ^ n) := by ring
          _ = M * (1 - q)⁻¹ * Real.exp (-c * (a + u)) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
      refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
        (‖fredholmDetC K z‖ * (M * (1 - q)⁻¹) * M * Real.exp (-c * (a + b)))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖fredholmDetC K z‖ * ‖S a u‖ * |K (u, b)|
          ≤ ‖fredholmDetC K z‖ * (M * (1 - q)⁻¹ * Real.exp (-c * (a + u))) *
              (M * Real.exp (-c * (u + b))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hS_bd u hu0) (norm_nonneg _))
              (hbound u hu0 b hb) (abs_nonneg _) (by positivity)
        _ = _ := by
            have hexp : Real.exp (-c * (a + u)) * Real.exp (-c * (u + b)) =
                Real.exp (-c * (a + b)) * Real.exp (-(2 * c) * u) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc ‖fredholmDetC K z‖ * (M * (1 - q)⁻¹ * Real.exp (-c * (a + u))) *
                  (M * Real.exp (-c * (u + b)))
                = (‖fredholmDetC K z‖ * (M * (1 - q)⁻¹) * M) *
                    (Real.exp (-c * (a + u)) * Real.exp (-c * (u + b))) := by ring
              _ = _ := by rw [hexp]; ring
    have hsub_int : (∫ u in Set.Ioi (0 : ℝ),
        (fredholmMinorC K z a u - fredholmDetC K z * S a u) * (K (u, b) : ℂ)) =
        (∫ u in Set.Ioi (0 : ℝ), fredholmMinorC K z a u * (K (u, b) : ℂ)) -
          fredholmDetC K z * (∫ u in Set.Ioi (0 : ℝ), S a u * (K (u, b) : ℂ)) := by
      simp_rw [sub_mul]
      rw [integral_sub hint1 hint2]
      congr 1
      simp_rw [mul_assoc, integral_const_mul]
    rw [hsub_int]; ring
  let A : ℝ := M * (∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) +
    ‖fredholmDetC K z‖ * (M * (1 - q)⁻¹)
  have hA0 : 0 ≤ A := by
    have : 0 ≤ 1 - q := by linarith
    have hsum_nn : 0 ≤ ∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ) :=
      tsum_nonneg fun k ↦ by positivity
    positivity
  have hiter : ∀ m : ℕ, ∀ a, 0 ≤ a → ∀ b, 0 ≤ b →
      ‖g a b‖ ≤ A * q ^ m * Real.exp (-c * (a + b)) := by
    intro m
    induction m with
    | zero =>
      intro a ha b hb
      rw [pow_zero, mul_one]
      have hS_bd : ‖S a b‖ ≤ M * (1 - q)⁻¹ * Real.exp (-c * (a + b)) := by
        have hsum := hS_sum a ha b hb
        calc ‖S a b‖ ≤ ∑' n : ℕ, ‖z ^ n * (iterKernel K n (a, b) : ℂ)‖ :=
              norm_tsum_le_tsum_norm hsum.norm
          _ ≤ ∑' n : ℕ, (M * Real.exp (-c * (a + b))) * q ^ n := by
              refine hsum.norm.tsum_le_tsum (fun n ↦ ?_)
                ((summable_geometric_of_lt_one hq0 hq1).mul_left _)
              rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
              calc ‖z‖ ^ n * |iterKernel K n (a, b)|
                  ≤ ‖z‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (a + b))) :=
                    mul_le_mul_of_nonneg_left
                      ((abs_iterKernel_le hcont hM hc hbound n).1 a ha b hb) (by positivity)
                _ = (M * Real.exp (-c * (a + b))) * (‖z‖ ^ n * (M / (2 * c)) ^ n) := by ring
          _ = M * (1 - q)⁻¹ * Real.exp (-c * (a + b)) := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]; ring
      calc ‖fredholmMinorC K z a b - fredholmDetC K z * S a b‖
          ≤ ‖fredholmMinorC K z a b‖ + ‖fredholmDetC K z‖ * ‖S a b‖ := by
            simpa [norm_mul] using norm_sub_le (fredholmMinorC K z a b) (fredholmDetC K z * S a b)
        _ ≤ (M * ∑' k : ℕ, q ^ k * Real.sqrt (k + 1 : ℝ) ^ (k + 1) / (k.factorial : ℝ)) *
              Real.exp (-c * (a + b)) +
            ‖fredholmDetC K z‖ * (M * (1 - q)⁻¹ * Real.exp (-c * (a + b))) :=
            add_le_add (norm_fredholmMinorC_le hcont hM hc hbound z ha hb)
              (mul_le_mul_of_nonneg_left hS_bd (norm_nonneg _))
        _ = A * Real.exp (-c * (a + b)) := by simp [A]; ring
    | succ m ih =>
      intro a ha b hb
      rw [hg_eq a ha b hb, norm_mul]
      have hdom : Integrable (fun u : ℝ ↦
          (A * q ^ m * M * Real.exp (-c * (a + b))) * Real.exp (-(2 * c) * u)) airyPosMeasure :=
        (integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _
      have hint_g : Integrable (fun u ↦ ‖g a u * (K (u, b) : ℂ)‖) airyPosMeasure := by
        have hmeas : AEStronglyMeasurable (fun u ↦ g a u * (K (u, b) : ℂ)) airyPosMeasure := by
          have h1 : AEStronglyMeasurable (fun u ↦ fredholmMinorC K z a u) airyPosMeasure := by
            simp_rw [fredholmMinorC_def]
            refine aestronglyMeasurable_tsum_of_ae_summable (fun k ↦ ?_) ?_
            · exact (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn
                (continuousOn_borderedMinor_snd hcont hM hc hbound k ha)).mono
                  Set.Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact summable_fredholmMinorC_terms hcont hM hc hbound z ha (Set.mem_Ioi.mp hu).le
          have h2 : AEStronglyMeasurable (fun u ↦ S a u) airyPosMeasure := by
            dsimp only [S]
            refine aestronglyMeasurable_tsum_of_ae_summable (fun n ↦ ?_) ?_
            · exact (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
                ((abs_iterKernel_le hcont hM hc hbound n).2.comp
                  (continuousOn_const.prodMk continuousOn_id) fun u hu ↦
                  ⟨ha, (Set.mem_Ioi.mp hu).le⟩))).aestronglyMeasurable measurableSet_Ioi
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              exact hS_sum a ha u (Set.mem_Ioi.mp hu).le
          exact (h1.sub (aestronglyMeasurable_const.mul h2)).mul
            (Complex.continuous_ofReal.comp
              (hcont.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
        refine (hdom.mono' hmeas ?_).norm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖g a u‖ * |K (u, b)|
            ≤ (A * q ^ m * Real.exp (-c * (a + u))) * (M * Real.exp (-c * (u + b))) :=
              mul_le_mul (ih a ha u hu0) (hbound u hu0 b hb) (abs_nonneg _) (by positivity)
          _ = _ := by
              have hexp : Real.exp (-c * (a + u)) * Real.exp (-c * (u + b)) =
                  Real.exp (-c * (a + b)) * Real.exp (-(2 * c) * u) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              calc (A * q ^ m * Real.exp (-c * (a + u))) * (M * Real.exp (-c * (u + b)))
                  = (A * q ^ m * M) * (Real.exp (-c * (a + u)) * Real.exp (-c * (u + b))) := by ring
                _ = _ := by rw [hexp]; ring
      calc ‖z‖ * ‖∫ u in Set.Ioi (0 : ℝ), g a u * (K (u, b) : ℂ)‖
          ≤ ‖z‖ * ∫ u in Set.Ioi (0 : ℝ), ‖g a u * (K (u, b) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
        _ ≤ ‖z‖ * ∫ u in Set.Ioi (0 : ℝ),
              (A * q ^ m * M * Real.exp (-c * (a + b))) * Real.exp (-(2 * c) * u) := by
            refine mul_le_mul_of_nonneg_left (integral_mono_ae hint_g hdom ?_) (norm_nonneg _)
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            have hu0 : 0 ≤ u := (Set.mem_Ioi.mp hu).le
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc ‖g a u‖ * |K (u, b)|
                ≤ (A * q ^ m * Real.exp (-c * (a + u))) * (M * Real.exp (-c * (u + b))) :=
                  mul_le_mul (ih a ha u hu0) (hbound u hu0 b hb) (abs_nonneg _) (by positivity)
              _ = _ := by
                  have hexp : Real.exp (-c * (a + u)) * Real.exp (-c * (u + b)) =
                      Real.exp (-c * (a + b)) * Real.exp (-(2 * c) * u) := by
                    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
                  calc (A * q ^ m * Real.exp (-c * (a + u))) * (M * Real.exp (-c * (u + b)))
                      = (A * q ^ m * M) *
                          (Real.exp (-c * (a + u)) * Real.exp (-c * (u + b))) := by ring
                    _ = _ := by rw [hexp]; ring
        _ = A * q ^ (m + 1) * Real.exp (-c * (a + b)) := by
            rw [integral_const_mul, integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c),
              pow_succ]
            dsimp only [q]; rw [div_eq_mul_inv]; ring
  have hlim : Tendsto (fun m : ℕ ↦ A * q ^ m * Real.exp (-c * (x + y))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul A).mul_const
      (Real.exp (-c * (x + y)))
  have hzero : ‖g x y‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun m ↦ hiter m x hx y hy
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- **Fredholm's exponential trace identity** for a continuous symmetric exponentially decaying
kernel `K` on `(0, ∞)^2`: for every `z : ℂ` with `‖z‖ * ‖T_K‖ < 1`,
$$D_K(z) = \exp\!\left(-\sum_{n=0}^\infty \frac{z^{n+1}}{n+1} \mathrm{tr}(K^{n+1})\right).$$
-/
theorem fredholmDetC_eq_exp_neg_tsum_trace {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (hsymm : ∀ x y, K (x, y) = K (y, x))
    (hKL2 : MemLp K 2 (airyPosMeasure.prod airyPosMeasure))
    {z : ℂ} (hz : ‖z‖ * ‖hilbertSchmidtIntegralCLM (hKL2.toLp K)‖ < 1) :
    fredholmDetC K z =
      Complex.exp (-∑' n : ℕ, z ^ (n + 1) / ((n + 1 : ℕ) : ℂ) * (kernelTracePow K n : ℂ)) := by
  let T : AirySpace →L[ℝ] AirySpace := hilbertSchmidtIntegralCLM (hKL2.toLp K)
  let L : ℂ → ℂ := fun w ↦ ∑' n : ℕ, w ^ (n + 1) / ((n + 1 : ℕ) : ℂ) * (kernelTracePow K n : ℂ)
  -- Choose an open ball around 0 containing z on which w ↦ ‖w‖ * ‖T‖ < 1.
  let R : ℝ := if ‖T‖ = 0 then ‖z‖ + 1 else (‖z‖ + ‖T‖⁻¹) / 2
  have hR_pos : 0 < R := by
    by_cases hT : ‖T‖ = 0
    · simp only [R, hT, ↓reduceIte]; positivity
    · simp only [R, hT, ↓reduceIte]
      have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hT)
      have : 0 < ‖T‖⁻¹ := inv_pos.mpr hTpos
      linarith [norm_nonneg z]
  have hz_mem : z ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    by_cases hT : ‖T‖ = 0
    · simp only [R, hT, ↓reduceIte]; linarith
    · simp only [R, hT, ↓reduceIte]
      have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hT)
      have hzlt : ‖z‖ < ‖T‖⁻¹ := by
        calc ‖z‖ = ‖z‖ * ‖T‖ * ‖T‖⁻¹ := by field_simp [hTpos.ne']
          _ < 1 * ‖T‖⁻¹ := mul_lt_mul_of_pos_right hz (inv_pos.mpr hTpos)
          _ = ‖T‖⁻¹ := one_mul _
      linarith
  have hRT : R * ‖T‖ < 1 := by
    by_cases hT : ‖T‖ = 0
    · simp [hT]
    · simp only [R, hT, ↓reduceIte]
      have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hT)
      calc (‖z‖ + ‖T‖⁻¹) / 2 * ‖T‖
          = (‖z‖ * ‖T‖ + 1) / 2 := by field_simp [hTpos.ne']
        _ < (1 + 1) / 2 := by linarith
        _ = 1 := by norm_num
  have hL_deriv : ∀ w ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt L (∑' n : ℕ, w ^ n * (kernelTracePow K n : ℂ)) w := fun w hw ↦ by
    let u : ℕ → ℝ := fun n ↦
      match n with
      | 0 => |kernelTracePow K 0|
      | m + 1 => (R * ‖T‖) ^ m * (R * ‖hKL2.toLp K‖ ^ 2)
    have hu_sum : Summable u := by
      rw [← summable_nat_add_iff 1]
      exact (summable_geometric_of_lt_one (by positivity) hRT).mul_right _
    have hterm_deriv : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) R,
        HasDerivAt (fun v : ℂ ↦ v ^ (n + 1) / ((n + 1 : ℕ) : ℂ) * (kernelTracePow K n : ℂ))
          (y ^ n * (kernelTracePow K n : ℂ)) y := fun n y _ ↦ by
      have h1 := ((hasDerivAt_pow (n + 1) y).div_const ((n + 1 : ℕ) : ℂ)).mul_const
        (kernelTracePow K n : ℂ)
      refine h1.congr_deriv ?_
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      simp only [Nat.add_sub_cancel]
      field_simp [hn1]
    have hterm_bd : ∀ n : ℕ, ∀ y ∈ Metric.ball (0 : ℂ) R,
        ‖y ^ n * (kernelTracePow K n : ℂ)‖ ≤ u n := fun n y hy ↦ by
      have hyR : ‖y‖ ≤ R := (mem_ball_zero_iff.mp hy).le
      cases n with
      | zero => simp [u, Complex.norm_real, Real.norm_eq_abs]
      | succ m =>
        simp only [u, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        calc ‖y‖ ^ (m + 1) * |kernelTracePow K (m + 1)|
            ≤ R ^ (m + 1) * (‖T‖ ^ m * ‖hKL2.toLp K‖ ^ 2) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hyR (m + 1))
                (abs_kernelTracePow_succ_le hcont hM hc hbound hsymm hKL2 m)
                (abs_nonneg _) (by positivity)
          _ = R ^ m * ‖T‖ ^ m * (R * ‖hKL2.toLp K‖ ^ 2) := by rw [pow_succ]; ring
    exact hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected hterm_deriv hterm_bd
      (Metric.mem_ball_self hR_pos) (by simp) hw
  have hD_diff : DifferentiableOn ℂ (fredholmDetC K) (Metric.ball (0 : ℂ) R) :=
    fun w _ ↦ (hasDerivAt_fredholmDetC hcont hM hc hbound w).differentiableAt.differentiableWithinAt
  have hD_an : AnalyticOnNhd ℂ (fredholmDetC K) (Metric.ball (0 : ℂ) R) :=
    hD_diff.analyticOnNhd Metric.isOpen_ball
  have hE_diff : DifferentiableOn ℂ (fun w ↦ Complex.exp (-L w)) (Metric.ball (0 : ℂ) R) :=
    fun w hw ↦ ((hL_deriv w hw).neg.cexp).differentiableAt.differentiableWithinAt
  have hE_an : AnalyticOnNhd ℂ (fun w ↦ Complex.exp (-L w)) (Metric.ball (0 : ℂ) R) :=
    hE_diff.analyticOnNhd Metric.isOpen_ball
  -- Prove agreement on a small ball `r₀` where Neumann iteration holds.
  let r₀ : ℝ := min R (c / (M + 1))
  have hr₀_pos : 0 < r₀ := lt_min hR_pos (div_pos hc (by linarith))
  have hr₀_small : ∀ w ∈ Metric.ball (0 : ℂ) r₀, ‖w‖ * (M / (2 * c)) < 1 := fun w hw ↦ by
    have hw1 : ‖w‖ < c / (M + 1) := (mem_ball_zero_iff.mp hw).trans_le (min_le_right _ _)
    calc ‖w‖ * (M / (2 * c))
        ≤ (c / (M + 1)) * (M / (2 * c)) :=
          mul_le_mul_of_nonneg_right hw1.le (by positivity)
      _ = M / (2 * (M + 1)) := by field_simp [hc.ne']
      _ < 1 := by
          rw [div_lt_one (by linarith)]
          linarith
  have hprod_const : ∀ w ∈ Metric.ball (0 : ℂ) r₀, fredholmDetC K w * Complex.exp (L w) = 1 := by
    have hderiv_zero : ∀ w ∈ Metric.ball (0 : ℂ) r₀,
        HasDerivAt (fun v ↦ fredholmDetC K v * Complex.exp (L v)) 0 w := fun w hw ↦ by
      have hwR : w ∈ Metric.ball (0 : ℂ) R :=
        Metric.ball_subset_ball (min_le_left _ _) hw
      have hD' := hasDerivAt_fredholmDetC hcont hM hc hbound w
      have hL' := hL_deriv w hwR
      have hN_int : (∫ x in Set.Ioi (0 : ℝ), fredholmMinorC K w x x) =
          fredholmDetC K w * ∑' n : ℕ, w ^ n * (kernelTracePow K n : ℂ) := by
        have hF_int : ∀ n : ℕ, Integrable (fun x : ℝ ↦ w ^ n * (iterKernel K n (x, x) : ℂ))
            airyPosMeasure := fun n ↦ by
          obtain ⟨hbd, hcn⟩ := abs_iterKernel_le hcont hM hc hbound n
          have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ w ^ n * (iterKernel K n (x, x) : ℂ))
              airyPosMeasure :=
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
              (hcn.comp (continuousOn_id.prodMk continuousOn_id) fun x hx ↦
                ⟨(Set.mem_Ioi.mp hx).le, (Set.mem_Ioi.mp hx).le⟩))).aestronglyMeasurable
              measurableSet_Ioi
          refine ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul
            (M * (‖w‖ * (M / (2 * c))) ^ n)).mono' hmeas ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
          calc ‖w‖ ^ n * |iterKernel K n (x, x)|
              ≤ ‖w‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (x + x))) :=
                mul_le_mul_of_nonneg_left (hbd x hx0 x hx0) (by positivity)
            _ = _ := by rw [show -c * (x + x) = -(2 * c) * x by ring]; ring
        have hF_sum : Summable fun n : ℕ ↦
            ∫ x in Set.Ioi (0 : ℝ), ‖w ^ n * (iterKernel K n (x, x) : ℂ)‖ := by
          refine ((summable_geometric_of_lt_one (by positivity) (hr₀_small w hw)).mul_left
            (M * (2 * c)⁻¹)).of_nonneg_of_le
            (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
          obtain ⟨hbd, _⟩ := abs_iterKernel_le hcont hM hc hbound n
          calc ∫ x in Set.Ioi (0 : ℝ), ‖w ^ n * (iterKernel K n (x, x) : ℂ)‖
              ≤ ∫ x in Set.Ioi (0 : ℝ),
                  (M * (‖w‖ * (M / (2 * c))) ^ n) * Real.exp (-(2 * c) * x) := by
                refine integral_mono_ae (hF_int n).norm
                  ((integrableOn_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)).const_mul _) ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
                rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow]
                calc ‖w‖ ^ n * |iterKernel K n (x, x)|
                    ≤ ‖w‖ ^ n * (M * (M / (2 * c)) ^ n * Real.exp (-c * (x + x))) :=
                      mul_le_mul_of_nonneg_left (hbd x hx0 x hx0) (by positivity)
                  _ = _ := by rw [show -c * (x + x) = -(2 * c) * x by ring]; ring
            _ = M * (2 * c)⁻¹ * (‖w‖ * (M / (2 * c))) ^ n := by
                rw [integral_const_mul,
                  integral_exp_neg_mul_Ioi_zero (by linarith : 0 < 2 * c)]; ring
        have hpt : (∫ x in Set.Ioi (0 : ℝ), fredholmMinorC K w x x) =
            ∫ x in Set.Ioi (0 : ℝ),
              fredholmDetC K w * ∑' n : ℕ, w ^ n * (iterKernel K n (x, x) : ℂ) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 ≤ x := (Set.mem_Ioi.mp hx).le
          exact fredholmMinorC_eq_neumann_small hcont hM hc hbound (hr₀_small w hw) hx0 hx0
        rw [hpt, integral_const_mul, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [integral_const_mul, integral_complex_ofReal, kernelTracePow_def]
      refine (hD'.mul hL'.cexp).congr_deriv ?_
      rw [hN_int]; ring
    intro w hw
    have hconst := (convex_ball (0 : ℂ) r₀).is_const_of_fderivWithin_eq_zero
      (f := fun v ↦ fredholmDetC K v * Complex.exp (L v))
      (fun v hv ↦ (hderiv_zero v hv).differentiableAt.differentiableWithinAt)
      (fun v hv ↦ by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hv,
          (hderiv_zero v hv).hasFDerivAt.fderiv]
        ext; simp)
      hw (Metric.mem_ball_self hr₀_pos)
    have h0 : fredholmDetC K 0 * Complex.exp (L 0) = 1 := by
      have hD0 : fredholmDetC K 0 = 1 := by
        rw [fredholmDetC_def,
          (summable_fredholmDetC_terms hcont hM hc hbound 0).tsum_eq_zero_add]
        simp
      have hL0 : L 0 = 0 := by simp [L]
      rw [hD0, hL0, Complex.exp_zero, mul_one]
    exact hconst.trans h0
  have hev_eq : fredholmDetC K =ᶠ[𝓝 (0 : ℂ)] fun w ↦ Complex.exp (-L w) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀_pos] with w hw
    have h1 := hprod_const w hw
    calc fredholmDetC K w = fredholmDetC K w * Complex.exp (L w) * Complex.exp (-L w) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = Complex.exp (-L w) := by rw [h1, one_mul]
  exact hD_an.eqOn_of_preconnected_of_eventuallyEq hE_an
    (convex_ball (0 : ℂ) R).isPreconnected (Metric.mem_ball_self hR_pos) hev_eq hz_mem

/-- Real-valued Fredholm exponential trace identity for every `lam : ℝ` with
`|lam| * ‖T_K‖ < 1`. -/
theorem fredholmDet_real_eq_exp_neg_tsum_trace {K : ℝ × ℝ → ℝ} {M c : ℝ} (hcont : Continuous K)
    (hM : 0 ≤ M) (hc : 0 < c)
    (hbound : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → |K (x, y)| ≤ M * Real.exp (-c * (x + y)))
    (hsymm : ∀ x y, K (x, y) = K (y, x))
    (hKL2 : MemLp K 2 (airyPosMeasure.prod airyPosMeasure))
    {lam : ℝ} (hlam : |lam| * ‖hilbertSchmidtIntegralCLM (hKL2.toLp K)‖ < 1) :
    (∑' k : ℕ, (-lam) ^ k / (k.factorial : ℝ) * fredholmTerm K k) =
      Real.exp (-∑' n : ℕ, lam ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * kernelTracePow K n) := by
  have hz : ‖(lam : ℂ)‖ * ‖hilbertSchmidtIntegralCLM (hKL2.toLp K)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hlam
  have hC := fredholmDetC_eq_exp_neg_tsum_trace hcont hM hc hbound hsymm hKL2 hz
  have hre := congrArg Complex.re hC
  have hlhs : (fredholmDetC K (lam : ℂ)).re =
      ∑' k : ℕ, (-lam) ^ k / (k.factorial : ℝ) * fredholmTerm K k := by
    rw [fredholmDetC_def]
    have hsum := summable_fredholmDetC_terms hcont hM hc hbound (lam : ℂ)
    have hterm : ∀ k : ℕ,
        ((-(lam : ℂ)) ^ k / (k.factorial : ℂ) * (fredholmTerm K k : ℂ)) =
          (((-lam) ^ k / (k.factorial : ℝ) * fredholmTerm K k : ℝ) : ℂ) := fun k ↦ by
      push_cast; ring
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs : (Complex.exp (-∑' n : ℕ,
      (lam : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) * (kernelTracePow K n : ℂ))).re =
      Real.exp (-∑' n : ℕ, lam ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * kernelTracePow K n) := by
    have hterm : ∀ n : ℕ,
        (lam : ℂ) ^ (n + 1) / ((n + 1 : ℕ) : ℂ) * (kernelTracePow K n : ℂ) =
          ((lam ^ (n + 1) / ((n + 1 : ℕ) : ℝ) * kernelTracePow K n : ℝ) : ℂ) := fun n ↦ by
      push_cast; ring
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  exact hre

end ProbabilityTheory
