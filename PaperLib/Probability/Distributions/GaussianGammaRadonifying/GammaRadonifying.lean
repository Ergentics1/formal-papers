/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.GammaRadonifying
public import PaperLib.Probability.Distributions.GaussianGammaRadonifying.RadonProduct
public import Mathlib.Probability.Martingale.Convergence

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Martingale.Convergence

/-!
# Banach-Valued Lévy Upward Convergence and Exact Gaussian $\gamma$-Radonifying Theorem

Banach-valued $L^p$ Lévy upward martingale convergence for `1 ≤ p < ∞` and the exact Gaussian
$\gamma$-radonifying theorem for centered inner-regular Gaussian measures on arbitrary real Banach
spaces: for every bounded linear operator `L : X →L[ℝ] Y`, the composition
`L ∘L covarianceRKHSEmb γ` is $\gamma$-radonifying with exact squared norm
`‖L ∘L covarianceRKHSEmb γ‖_{γ(H_γ, Y)} ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ`.

## Main declarations

* `MeasureTheory.MemLp.tendsto_eLpNorm_condExp_banach`: Banach-valued $L^p$ Lévy upward theorem
  for `1 ≤ p < ∞`.
* `ProbabilityTheory.IsGaussian.toGammaRadonifyingOp`,
  `ProbabilityTheory.IsGaussian.toContinuousLinearMap_toGammaRadonifyingOp`,
  `ProbabilityTheory.IsGaussian.sq_norm_toGammaRadonifyingOp`,
  `ProbabilityTheory.IsGaussian.norm_toGammaRadonifyingOp`,
  `ProbabilityTheory.IsGaussian.covarianceRKHSEmbGamma`,
  `ProbabilityTheory.IsGaussian.toContinuousLinearMap_covarianceRKHSEmbGamma`,
  `ProbabilityTheory.IsGaussian.sq_norm_covarianceRKHSEmbGamma`,
  `ProbabilityTheory.IsGaussian.toGammaRadonifyingOp_zero`,
  `ProbabilityTheory.IsGaussian.toGammaRadonifyingOp_add`,
  `ProbabilityTheory.IsGaussian.toGammaRadonifyingOp_smul`,
  `ProbabilityTheory.IsGaussian.toGammaRadonifyingOp_compLeft`: exact Gaussian $\gamma$-radonifying
  theorem and algebraic API on arbitrary real Banach spaces.
-/

public section

open Filter MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace Topology

/-! ### Section 1: Banach-Valued $L^p$ Lévy Upward Convergence -/

namespace MeasureTheory

/-- **Banach-valued $L^p$ Lévy upward theorem**: for a finite measure `μ`, a filtration `ℱ`, a real
Banach space `E`, and `1 ≤ p < ∞`, `μ[f | ℱ n]` converges to `μ[f | ⨆ k, ℱ k]` in `L^p(μ, E)` for
every `f ∈ L^p(μ, E)`. -/
theorem MemLp.tendsto_eLpNorm_condExp_banach {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {f : Ω → E} (hf : MemLp f p μ) :
    Tendsto (fun n ↦ eLpNorm (μ[f | ℱ n] - μ[f | ⨆ k, ℱ k]) p μ) atTop (𝓝 0) := by
  have hsimple : ∀ g : SimpleFunc Ω E,
      Tendsto (fun n ↦ eLpNorm (μ[⇑g | ℱ n] - μ[⇑g | ⨆ k, ℱ k]) p μ) atTop (𝓝 0) := by
    intro g
    induction g using SimpleFunc.induction with
    | @const y s hs =>
      let φ : Ω → ℝ := s.indicator (fun _ ↦ (1 : ℝ))
      have hφ_mem : MemLp φ p μ := (memLp_const (1 : ℝ)).indicator hs.nullMeasurableSet
      have hφ_int : Integrable φ μ := hφ_mem.integrable hp1
      let T : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight y
      have hT_eq : (SimpleFunc.piecewise s hs (SimpleFunc.const Ω y) (SimpleFunc.const Ω 0) :
          Ω → E) = T ∘ φ := by
        ext ω; by_cases hω : ω ∈ s <;> simp [φ, T, hω]
      have h_le : ∀ n, eLpNorm (μ[T ∘ φ | ℱ n] - μ[T ∘ φ | ⨆ k, ℱ k]) p μ ≤
          ‖y‖ₑ * eLpNorm (μ[φ | ℱ n] - μ[φ | ⨆ k, ℱ k]) p μ := fun n ↦ by
        have hdiff : μ[T ∘ φ | ℱ n] - μ[T ∘ φ | ⨆ k, ℱ k] =ᵐ[μ]
            fun ω ↦ (μ[φ | ℱ n] - μ[φ | ⨆ k, ℱ k]) ω • y := by
          filter_upwards [T.comp_condExp_comm (m := ℱ n) hφ_int,
            T.comp_condExp_comm (m := ⨆ k, ℱ k) hφ_int] with ω ha hb
          simp only [Pi.sub_apply, Function.comp_apply, T, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.id_apply] at ha hb ⊢
          rw [← ha, ← hb, sub_smul]
        rw [eLpNorm_congr_ae hdiff]
        have hsm : AEStronglyMeasurable (μ[φ | ℱ n] - μ[φ | ⨆ k, ℱ k]) μ :=
          (integrable_condExp.sub integrable_condExp).aestronglyMeasurable
        refine le_of_eq ?_
        calc eLpNorm (fun ω ↦ (μ[φ | ℱ n] - μ[φ | ⨆ k, ℱ k]) ω • y) p μ
            = eLpNorm (‖y‖ • (μ[φ | ℱ n] - μ[φ | ⨆ k, ℱ k])) p μ :=
              eLpNorm_congr_norm_ae (hsm.smul_const y) (hsm.const_smul ‖y‖)
                (ae_of_all _ fun ω ↦ by
                  simp only [Pi.smul_apply, norm_smul, norm_norm, mul_comm])
          _ = ‖y‖ₑ * eLpNorm (μ[φ | ℱ n] - μ[φ | ⨆ k, ℱ k]) p μ := by
              rw [eLpNorm_const_smul, eNorm_norm]
      have hlim := ENNReal.Tendsto.const_mul (hφ_mem.tendsto_eLpNorm_condExp (ℱ := ℱ) hp)
        (Or.inr (eNorm_ne_top (x := y)))
      rw [mul_zero] at hlim
      rw [hT_eq]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) h_le
    | @add g₁ g₂ _ ih₁ ih₂ =>
      have hg₁ : Integrable g₁ μ := (g₁.memLp_of_isFiniteMeasure p μ).integrable hp1
      have hg₂ : Integrable g₂ μ := (g₂.memLp_of_isFiniteMeasure p μ).integrable hp1
      have h_le : ∀ n, eLpNorm (μ[⇑(g₁ + g₂) | ℱ n] - μ[⇑(g₁ + g₂) | ⨆ k, ℱ k]) p μ ≤
          eLpNorm (μ[⇑g₁ | ℱ n] - μ[⇑g₁ | ⨆ k, ℱ k]) p μ +
            eLpNorm (μ[⇑g₂ | ℱ n] - μ[⇑g₂ | ⨆ k, ℱ k]) p μ := fun n ↦ by
        have hsplit : μ[⇑(g₁ + g₂) | ℱ n] - μ[⇑(g₁ + g₂) | ⨆ k, ℱ k] =ᵐ[μ]
            (μ[⇑g₁ | ℱ n] - μ[⇑g₁ | ⨆ k, ℱ k]) + (μ[⇑g₂ | ℱ n] - μ[⇑g₂ | ⨆ k, ℱ k]) := by
          filter_upwards [condExp_add hg₁ hg₂ (ℱ n), condExp_add hg₁ hg₂ (⨆ k, ℱ k)] with ω h1 h2
          simp only [FunLike.coe_add, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢; rw [h1, h2]; abel
        rw [eLpNorm_congr_ae hsplit]; exact eLpNorm_add_le hp1
      have hlim := ih₁.add ih₂; rw [add_zero] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) h_le
  have hfi : Integrable f μ := hf.integrable hp1
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨g, hfg, hg⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt hp hε3.ne'
  have hgi : Integrable g μ := hg.integrable hp1
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hsimple g) (ε / 3) hε3] with n hn
  have hsplit : μ[f | ℱ n] - μ[f | ⨆ k, ℱ k] =ᵐ[μ]
      (μ[⇑g | ℱ n] - μ[⇑g | ⨆ k, ℱ k]) + (μ[f - ⇑g | ℱ n] - μ[f - ⇑g | ⨆ k, ℱ k]) := by
    filter_upwards [condExp_sub hfi hgi (ℱ n), condExp_sub hfi hgi (⨆ k, ℱ k)] with ω h1 h2
    simp only [Pi.add_apply, Pi.sub_apply, h1, h2]; abel
  have h_fg : ∀ m' : MeasurableSpace Ω, eLpNorm (μ[f - ⇑g | m']) p μ ≤ ε / 3 := fun m' ↦
    (eLpNorm_condExp_le_eLpNorm _ hp1).trans hfg.le
  calc eLpNorm (μ[f | ℱ n] - μ[f | ⨆ k, ℱ k]) p μ
      ≤ eLpNorm (μ[⇑g | ℱ n] - μ[⇑g | ⨆ k, ℱ k]) p μ +
          (eLpNorm (μ[f - ⇑g | ℱ n]) p μ + eLpNorm (μ[f - ⇑g | ⨆ k, ℱ k]) p μ) := by
        rw [eLpNorm_congr_ae hsplit]
        exact (eLpNorm_add_le hp1).trans (add_le_add_right (eLpNorm_sub_le hp1) _)
    _ ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr <;> apply h_fg
    _ = ε := by rw [← add_assoc, ENNReal.add_thirds]

end MeasureTheory

/-! ### Section 2: Exact Gaussian $\gamma$-Radonifying Theorem -/

namespace ProbabilityTheory

private lemma aestronglyMeasurable_sub_of_tendsto_ae {α Y : Type*}
    [NormedAddCommGroup Y] [CompleteSpace Y]
    {m m₀ : MeasurableSpace α} {γ : Measure[m₀] α} {f : ℕ → α → Y} {g : α → Y}
    (hf : ∀ k, StronglyMeasurable[m] (f k))
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k ↦ f k x) atTop (𝓝 (g x))) :
    AEStronglyMeasurable[m] g γ := by
  classical
  let C : Set α := ⋂ N : ℕ, ⋃ K : ℕ, ⋂ p ≥ K, ⋂ q ≥ K,
    {x : α | ‖f p x - f q x‖ < ((N + 1 : ℕ) : ℝ)⁻¹}
  have hC_meas : MeasurableSet[m] C :=
    MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun K ↦
      MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
        MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦
          StronglyMeasurable.measurableSet_lt ((hf p).sub (hf q)).norm stronglyMeasurable_const
  have hC_cauchy : ∀ x ∈ C, CauchySeq (fun k ↦ f k x) := fun x hx ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hxN := Set.mem_iInter.mp hx N
    rcases Set.mem_iUnion.mp hxN with ⟨K, hxK⟩
    refine ⟨K, fun p hp q hq ↦ ?_⟩
    have hlt : ‖f p x - f q x‖ < ((N + 1 : ℕ) : ℝ)⁻¹ :=
      Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hxK p) hp) q) hq
    rw [dist_eq_norm]
    exact hlt.trans (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hN)
  let hseq : ℕ → α → Y := fun k ↦ C.piecewise (f k) (fun _ ↦ 0)
  have hhseq_meas : ∀ k, StronglyMeasurable[m] (hseq k) := fun k ↦
    StronglyMeasurable.piecewise hC_meas (hf k) stronglyMeasurable_const
  have hhseq_conv : ∀ x : α, ∃ l : Y, Tendsto (fun k ↦ hseq k x) atTop (𝓝 l) := fun x ↦ by
    by_cases hx : x ∈ C
    · obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hC_cauchy x hx)
      exact ⟨l, hl.congr fun k ↦ (Set.piecewise_eq_of_mem C (f k) (fun _ ↦ 0) hx).symm⟩
    · exact ⟨0, tendsto_const_nhds.congr fun k ↦
        (Set.piecewise_eq_of_notMem C (f k) (fun _ ↦ 0) hx).symm⟩
  let g' : α → Y := fun x ↦ (hhseq_conv x).choose
  have hg'_meas : StronglyMeasurable[m] g' :=
    stronglyMeasurable_of_tendsto (m := m) atTop hhseq_meas
      (tendsto_pi_nhds.mpr fun x ↦ (hhseq_conv x).choose_spec)
  exact ⟨g', hg'_meas, hlim.mono fun x hx ↦ by
    have hxC : x ∈ C := by
      refine Set.mem_iInter.mpr fun N ↦ Set.mem_iUnion.mpr ?_
      obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (((N + 1 : ℕ) : ℝ)⁻¹)
        (inv_pos.mpr (by positivity))
      exact ⟨K, Set.mem_iInter.mpr fun p ↦ Set.mem_iInter.mpr fun hp ↦
        Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun hq ↦ by
          simpa [dist_eq_norm] using hK p hp q hq⟩
    have hlim' : Tendsto (fun k ↦ f k x) atTop (𝓝 (g' x)) :=
      ((hhseq_conv x).choose_spec).congr fun k ↦ Set.piecewise_eq_of_mem C (f k) (fun _ ↦ 0) hxC
    exact tendsto_nhds_unique hx hlim'⟩

private lemma norm_exp_ofReal_mul_I_sub_le (x y : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ ≤ 2 * |x - y| := by
  have h1 : Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I) =
      ↑(Real.cos x - Real.cos y) + ↑(Real.sin x - Real.sin y) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; ring
  rw [h1]
  calc ‖(↑(Real.cos x - Real.cos y) : ℂ) + ↑(Real.sin x - Real.sin y) * Complex.I‖
      ≤ ‖(↑(Real.cos x - Real.cos y) : ℂ)‖ + ‖↑(Real.sin x - Real.sin y) * Complex.I‖ :=
        norm_add_le _ _
    _ = |Real.cos x - Real.cos y| + |Real.sin x - Real.sin y| := by
        rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |x - y| + |x - y| := add_le_add (Real.abs_cos_sub_cos_le x y) (Real.abs_sin_sub_sin_le x y)
    _ = 2 * |x - y| := (two_mul _).symm

private lemma integral_abs_lp_sub_le {X : Type*} [MeasurableSpace X]
    {γ : Measure X} [IsProbabilityMeasure γ] (u v : Lp ℝ 2 γ) :
    ∫ h, |u h - v h| ∂γ ≤ ‖u - v‖ := by
  have hmem := Lp.memLp (u - v)
  have hsub := Lp.coeFn_sub u v
  have hcongr : ∫ h, |u h - v h| ∂γ = ∫ h, ‖(u - v : Lp ℝ 2 γ) h‖ ∂γ :=
    integral_congr_ae (hsub.symm.mono fun h hh ↦ by simpa [Real.norm_eq_abs] using congrArg norm hh)
  rw [hcongr, integral_norm_eq_lintegral_eNorm hmem.aestronglyMeasurable,
    ← eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hmem.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2) one_le_two)).trans_eq (Lp.norm_def _).symm

private lemma lp_linearComb_ae {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {γ : Measure X} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → CovarianceRKHS γ) :
    ((∑ i ∈ s, c i • f i : CovarianceRKHS γ) : Lp ℝ 2 γ) =ᵐ[γ]
      fun h ↦ ∑ i ∈ s, c i * (f i : Lp ℝ 2 γ) h := by
  have h1 : ((∑ i ∈ s, c i • f i : CovarianceRKHS γ) : Lp ℝ 2 γ) =
      ∑ i ∈ s, c i • (f i : Lp ℝ 2 γ) := by simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [h1]
  have hsmul : ∀ i ∈ s, (c i • (f i : Lp ℝ 2 γ)) =ᵐ[γ] fun h ↦ c i * (f i : Lp ℝ 2 γ) h :=
    fun i _ ↦ (Lp.coeFn_smul (c i) (f i : Lp ℝ 2 γ)).mono fun h hh ↦ by simpa using hh
  filter_upwards [Lp.coeFn_finsetSum s (fun i ↦ c i • (f i : Lp ℝ 2 γ)),
    (ae_ball_iff s.countable_toSet).mpr hsmul] with h hsum hsm
  rw [hsum, Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hsm i hi

private lemma norm_eq_iSup_abs_norming_dual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : ℕ → X} (hu : DenseRange u) {φ : ℕ → StrongDual ℝ X}
    (hφ_norm : ∀ n, ‖φ n‖ ≤ 1) (hφ_eq : ∀ n, φ n (u n) = ‖u n‖) (x : X) :
    ‖x‖ = ⨆ n : ℕ, |φ n x| := by
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ |φ n x|) := ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    exact ((φ n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hφ_norm n))⟩
  refine le_antisymm ?_ (ciSup_le fun n ↦
    ((φ n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) (hφ_norm n)))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu x) (ε / 2) (half_pos hε)
  have hdist : ‖x - u n‖ < ε / 2 := by rwa [dist_eq_norm] at hn
  have hdist' : ‖u n - x‖ < ε / 2 := by rwa [norm_sub_rev]
  have h1 : ‖x‖ - ‖u n‖ ≤ ‖x - u n‖ := (le_abs_self _).trans (abs_norm_sub_norm_le x (u n))
  have h2 : |φ n (u n) - φ n x| ≤ ‖u n - x‖ := by
    rw [← map_sub]
    exact ((φ n).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm n))
  have h3 : ‖u n‖ - |φ n x| ≤ ‖u n - x‖ := by
    rw [← hφ_eq n]
    exact (by linarith [le_abs_self (φ n x), le_abs_self (-(φ n x)),
      le_abs_self (φ n (u n) - φ n x), neg_le_abs (φ n (u n) - φ n x)] :
      φ n (u n) - |φ n x| ≤ |φ n (u n) - φ n x|).trans h2
  linarith [le_ciSup hbdd n]

private lemma sq_toReal_eLpNorm_two_eq_integral {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] {γ : Measure X} {f : X → Y} (hf : MemLp f 2 γ) :
    (eLpNorm f 2 γ).toReal ^ 2 = ∫ h, ‖f h‖ ^ 2 ∂γ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  norm_num
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    (hf.integrable_norm_pow two_ne_zero).aestronglyMeasurable]
  exact congrArg ENNReal.toReal (lintegral_congr fun h ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])

section GaussianGammaCore

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

private lemma integral_covarianceRKHS_eq_zero {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    ∫ h, (f : Lp ℝ 2 γ) h ∂γ = 0 := by
  have h_approx : ∀ ε > 0, |∫ h, (f : Lp ℝ 2 γ) h ∂γ| ≤ ε := fun ε hε ↦ by
    obtain ⟨xStar, hx⟩ := Metric.mem_closure_range_iff.mp (denseRange_toCovarianceRKHS γ f) ε hε
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hx_int : ∫ h, (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h ∂γ = 0 := by
      have hae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
        rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]; exact (xStar.comp_memLp' hν).coeFn_toLp
      rw [integral_congr_ae hae, IsGaussian.integral_dual, hγ0, map_zero]
    rw [← sub_zero (∫ h, _ ∂γ), ← hx_int,
      ← integral_sub ((Lp.memLp _).integrable one_le_two) ((Lp.memLp _).integrable one_le_two)]
    calc |∫ h, ((f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) ∂γ|
        ≤ ∫ h, |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun h ↦ (f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h)
      _ ≤ ‖(f : Lp ℝ 2 γ) - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ)‖ :=
          integral_abs_lp_sub_le _ _
      _ = dist f (toCovarianceRKHS γ xStar) := (dist_eq_norm _ _).symm
      _ ≤ ε := hx.le
  by_contra hne
  have hpos : 0 < |∫ h, (f : Lp ℝ 2 γ) h ∂γ| := abs_pos.mpr hne
  have hle := h_approx (|∫ h, (f : Lp ℝ 2 γ) h ∂γ| / 2) (half_pos hpos)
  linarith

private lemma charFun_covarianceRKHS_eq {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) (f : CovarianceRKHS γ) :
    ∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ =
      Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2) := by
  have h_approx : ∀ ε > 0,
      ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
        Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ ≤ ε := fun ε hε ↦ by
    have hcont : Continuous (fun r : ℝ ↦ Complex.exp (-(↑(r ^ 2) : ℂ) / 2)) := by fun_prop
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := ‖f‖))
      (ε / 2) (half_pos hε)
    obtain ⟨xStar, hx⟩ := Metric.mem_closure_range_iff.mp (denseRange_toCovarianceRKHS γ f)
      (min (ε / 4) δ) (lt_min (by positivity) hδ_pos)
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hcf_dual : ∫ h, Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I) ∂γ =
        Complex.exp (-(‖toCovarianceRKHS γ xStar‖ ^ 2 : ℂ) / 2) := by
      have hae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
        rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]; exact (xStar.comp_memLp' hν).coeFn_toLp
      rw [integral_congr_ae (hae.mono fun h hh ↦ by rw [hh])]
      have hcd := IsGaussian.charFunDual_eq_of_integral_eq_zero (μ := γ) hγ0 xStar
      rw [charFunDual_apply] at hcd
      have hvar : Var[xStar; γ] = ‖toCovarianceRKHS γ xStar‖ ^ 2 := by
        rw [variance_eq_integral xStar.continuous.aemeasurable, IsGaussian.integral_dual, hγ0,
          map_zero, norm_sq_toCovarianceRKHS hν]; simp
      rw [hvar] at hcd; simpa only [Complex.ofReal_pow] using hcd
    have hint_exp : ∀ u : Lp ℝ 2 γ,
        Integrable (fun h ↦ Complex.exp (↑(u h) * Complex.I)) γ := fun u ↦
      Integrable.of_bound (Complex.continuous_exp.comp_aestronglyMeasurable
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).mul_const
          Complex.I)) 1 (ae_of_all _ fun h ↦ by simp [Complex.norm_exp_ofReal_mul_I])
    have hterm1 : ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
        ∫ h, Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I) ∂γ‖ ≤
        2 * dist f (toCovarianceRKHS γ xStar) := by
      rw [← integral_sub (hint_exp _) (hint_exp _)]
      have habs : ∫ h, |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ ≤
          dist f (toCovarianceRKHS γ xStar) :=
        (integral_abs_lp_sub_le (f : Lp ℝ 2 γ) (toCovarianceRKHS γ xStar : Lp ℝ 2 γ)).trans_eq
          (show ‖(f : Lp ℝ 2 γ) - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ)‖ =
            dist f (toCovarianceRKHS γ xStar) from (dist_eq_norm _ _).symm)
      calc ‖∫ h, (Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) -
              Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I)) ∂γ‖
          ≤ ∫ h, ‖Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) -
              Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I)‖ ∂γ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ h, 2 * |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((((Lp.memLp _).integrable one_le_two).sub
                ((Lp.memLp _).integrable one_le_two)).abs.const_mul 2)
              (ae_of_all _ fun h ↦ norm_exp_ofReal_mul_I_sub_le _ _)
        _ = 2 * ∫ h, |(f : Lp ℝ 2 γ) h - (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h| ∂γ :=
            integral_const_mul _ _
        _ ≤ 2 * dist f (toCovarianceRKHS γ xStar) := mul_le_mul_of_nonneg_left habs zero_le_two
    have hterm2 : ‖Complex.exp (-(‖toCovarianceRKHS γ xStar‖ ^ 2 : ℂ) / 2) -
        Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ < ε / 2 := by
      have hdist_norm : dist ‖toCovarianceRKHS γ xStar‖ ‖f‖ < δ := by
        rw [Real.dist_eq, abs_sub_comm]
        exact (abs_norm_sub_norm_le f (toCovarianceRKHS γ xStar)).trans_lt (by
          rw [← dist_eq_norm]; exact hx.trans_le (min_le_right _ _))
      simpa only [Complex.ofReal_pow, dist_eq_norm] using hδ hdist_norm
    calc ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
            Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖
        ≤ ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
            ∫ h, Complex.exp (↑((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) h) * Complex.I) ∂γ‖ +
          ‖Complex.exp (-(‖toCovarianceRKHS γ xStar‖ ^ 2 : ℂ) / 2) -
            Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ := by
          rw [← hcf_dual]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (ε / 4) + ε / 2 := by
          gcongr
          exact hterm1.trans (mul_le_mul_of_nonneg_left (hx.le.trans (min_le_left _ _)) zero_le_two)
      _ = ε := by ring
  by_contra hne
  have hpos : 0 < ‖(∫ h, Complex.exp (↑((f : Lp ℝ 2 γ) h) * Complex.I) ∂γ) -
      Complex.exp (-(‖f‖ ^ 2 : ℂ) / 2)‖ := norm_sub_pos_iff.mpr hne
  have hle := h_approx _ (half_pos hpos)
  linarith

private lemma hasGaussianLaw_fin_covarianceRKHS {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {k : ℕ} (f : Fin k → CovarianceRKHS γ) :
    HasGaussianLaw (fun h (i : Fin k) ↦ (f i : Lp ℝ 2 γ) h) γ := by
  have hmeas : AEMeasurable (fun h (i : Fin k) ↦ (f i : Lp ℝ 2 γ) h) γ :=
    AEMeasurable.of_eval fun i ↦ (Lp.aestronglyMeasurable (f i : Lp ℝ 2 γ)).aemeasurable
  let B : StrongDual ℝ (Fin k → ℝ) →L[ℝ] StrongDual ℝ (Fin k → ℝ) →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℝ
        (fun L₁ L₂ ↦
          ⟪∑ i : Fin k, L₁ (Pi.single i 1) • f i, ∑ j : Fin k, L₂ (Pi.single j 1) • f j⟫_ℝ)
        (fun x y z ↦ by simp [add_smul, Finset.sum_add_distrib, inner_add_left])
        (fun c x y ↦ by simp [mul_smul, ← Finset.smul_sum, inner_smul_left])
        (fun x y z ↦ by simp [add_smul, Finset.sum_add_distrib, inner_add_right])
        (fun c x y ↦ by simp [mul_smul, ← Finset.smul_sum, inner_smul_right]))
      ((∑ i : Fin k, ‖f i‖) ^ 2)
      (fun L₁ L₂ ↦ by
        simp only [LinearMap.mk₂_apply]
        have hbd : ∀ L : StrongDual ℝ (Fin k → ℝ),
            ‖∑ i : Fin k, L (Pi.single i 1) • f i‖ ≤ ‖L‖ * ∑ i : Fin k, ‖f i‖ := fun L ↦ by
          rw [Finset.mul_sum]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : ‖Pi.single (M := fun _ : Fin k ↦ ℝ) i (1 : ℝ)‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro b; by_cases h : b = i <;> simp [h]
          exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left h1 (norm_nonneg L))
        calc |⟪∑ i : Fin k, L₁ (Pi.single i 1) • f i, ∑ j : Fin k, L₂ (Pi.single j 1) • f j⟫_ℝ|
            ≤ ‖∑ i : Fin k, L₁ (Pi.single i 1) • f i‖ *
                ‖∑ j : Fin k, L₂ (Pi.single j 1) • f j‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖L₁‖ * ∑ i : Fin k, ‖f i‖) * (‖L₂‖ * ∑ i : Fin k, ‖f i‖) :=
              mul_le_mul (hbd L₁) (hbd L₂) (norm_nonneg _) (by positivity)
          _ = (∑ i : Fin k, ‖f i‖) ^ 2 * ‖L₁‖ * ‖L₂‖ := by ring)
  have hpsd : B.toBilinForm.IsPosSemidef :=
    { eq := fun x y ↦ by
        change ⟪∑ i : Fin k, x (Pi.single i 1) • f i, ∑ j : Fin k, y (Pi.single j 1) • f j⟫_ℝ = _
        exact real_inner_comm _ _
      nonneg := fun x ↦ by
        change 0 ≤ ⟪∑ i : Fin k, x (Pi.single i 1) • f i, ∑ j : Fin k, x (Pi.single j 1) • f j⟫_ℝ
        exact real_inner_self_nonneg }
  refine ⟨hmeas, (isGaussian_iff_gaussian_charFunDual (μ := γ.map
    (fun h (i : Fin k) ↦ (f i : Lp ℝ 2 γ) h))).mpr ⟨0, B, hpsd, fun L ↦ ?_⟩⟩
  rw [charFunDual_apply, integral_map hmeas (by fun_prop)]
  let g : CovarianceRKHS γ := ∑ i : Fin k, L (Pi.single i 1) • f i
  have hsum_ae : (fun h ↦ L (fun i : Fin k ↦ (f i : Lp ℝ 2 γ) h)) =ᵐ[γ]
      fun h ↦ (g : Lp ℝ 2 γ) h := by
    have hdecomp : ∀ x : Fin k → ℝ, L x = ∑ i : Fin k, x i * L (Pi.single i 1) := fun x ↦ by
      conv_lhs => rw [show x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, smul_eq_mul]
    filter_upwards [lp_linearComb_ae Finset.univ (fun i ↦ L (Pi.single i 1)) f] with h hh
    rw [hdecomp, hh]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [integral_congr_ae (hsum_ae.mono fun h hh ↦ congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I))
    hh), charFun_covarianceRKHS_eq hγ0 g]
  simp [B, g, neg_div]

private lemma map_orthonormal_covarianceRKHS_eq_stdGaussian {γ : Measure X} [IsGaussian γ]
    (hγ0 : ∫ h, h ∂γ = 0) {N : ℕ} {e : Fin N → CovarianceRKHS γ} (he : Orthonormal ℝ e) :
    γ.map (fun h ↦ WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) =
      stdGaussian (EuclideanSpace ℝ (Fin N)) := by
  have hmeas : AEMeasurable (fun h ↦ WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) γ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun k ↦ (Lp.aestronglyMeasurable (e k : Lp ℝ 2 γ)).aemeasurable)
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply, integral_map hmeas (by fun_prop), charFun_stdGaussian]
  let g : CovarianceRKHS γ := ∑ k : Fin N, t k • e k
  have hinner_ae : (fun h ↦ ⟪WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h), t⟫_ℝ) =ᵐ[γ]
      fun h ↦ (g : Lp ℝ 2 γ) h := by
    filter_upwards [lp_linearComb_ae Finset.univ (fun k ↦ t k) e] with h hh
    rw [hh, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
  have hnorm_g : ‖g‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
    simp only [g, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp he k k]; simp [sq]
    · intro j _ hjk; rw [orthonormal_iff_ite.mp he j k]; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hcf_eq : ∫ h, Complex.exp (↑⟪WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h), t⟫_ℝ *
      Complex.I) ∂γ = ∫ h, Complex.exp (↑((g : Lp ℝ 2 γ) h) * Complex.I) ∂γ :=
    integral_congr_ae (hinner_ae.mono fun h hh ↦ congrArg (fun r : ℝ ↦ Complex.exp (↑r * Complex.I))
      hh)
  rw [hcf_eq, charFun_covarianceRKHS_eq hγ0 g, ← Complex.ofReal_pow, hnorm_g, Complex.ofReal_pow]

private lemma gaussianSecondMoment_orthonormal_eq {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y)
    {N : ℕ} {e : Fin N → CovarianceRKHS γ} (he : Orthonormal ℝ e) :
    TauCeti.gaussianSecondMoment (fun k ↦ L (covarianceRKHSEmb γ (e k))) ^ 2 =
      ∫ h, ‖∑ k : Fin N, (e k : Lp ℝ 2 γ) h • L (covarianceRKHSEmb γ (e k))‖ ^ 2 ∂γ := by
  rw [TauCeti.gaussianSecondMoment_sq, ← map_orthonormal_covarianceRKHS_eq_stdGaussian hγ0 he]
  have hmeas : AEMeasurable (fun h ↦ WithLp.toLp 2 (fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) γ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun k ↦ (Lp.aestronglyMeasurable (e k : Lp ℝ 2 γ)).aemeasurable)
  have hcont : Continuous (fun g : EuclideanSpace ℝ (Fin N) ↦
      ‖∑ k : Fin N, g k • L (covarianceRKHSEmb γ (e k))‖ ^ 2) :=
    (continuous_finsetSum Finset.univ fun k _ ↦
      (EuclideanSpace.proj k).continuous.smul continuous_const).norm.pow 2
  rw [integral_map hmeas hcont.aestronglyMeasurable]

private lemma partialSum_ae_eq_condExp {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y)
    {N : ℕ} (e : Fin N → CovarianceRKHS γ) (he : Orthonormal ℝ e)
    (g : Fin N → X → ℝ) (hg_meas : ∀ k, Measurable (g k))
    (hg_ae : ∀ k, g k =ᵐ[γ] (e k : Lp ℝ 2 γ)) :
    (fun h ↦ ∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k))) =ᵐ[γ]
      γ[L | MeasurableSpace.comap (fun h (k : Fin N) ↦ g k h) inferInstance] := by
  have hmN : MeasurableSpace.comap (fun h (k : Fin N) ↦ g k h) inferInstance ≤
      (inferInstance : MeasurableSpace X) := (Measurable.of_eval hg_meas).comap_le
  have hL_int : Integrable L γ := L.integrable_comp IsGaussian.integrable_id
  have hS_meas : StronglyMeasurable[MeasurableSpace.comap (fun h (k : Fin N) ↦ g k h) inferInstance]
      (fun h ↦ ∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k))) := by
    have heq : (fun h ↦ ∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k))) =
        ∑ k : Fin N, (fun h ↦ g k h • L (covarianceRKHSEmb γ (e k))) := by
      ext h; simp [Finset.sum_apply]
    rw [heq]
    refine Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin N)) fun k _ ↦ ?_
    have hk : Measurable[MeasurableSpace.comap (fun h (j : Fin N) ↦ g j h) inferInstance] (g k) :=
      (measurable_pi_apply k).comp (comap_measurable (fun h (j : Fin N) ↦ g j h))
    exact hk.stronglyMeasurable.smul_const _
  have hS_int : Integrable (fun h ↦ ∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k))) γ :=
    integrable_finsetSum Finset.univ fun k _ ↦
      (((Lp.memLp (e k : Lp ℝ 2 γ)).integrable one_le_two).congr (hg_ae k).symm).smul_const _
  refine ae_eq_condExp_of_forall_setIntegral_eq hmN hL_int (fun s _ _ ↦ hS_int.integrableOn)
    (fun s hs _ ↦ ?_) hS_meas.aestronglyMeasurable
  suffices hdual : ∀ yStar : StrongDual ℝ Y,
      yStar (∫ h in s, ∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k)) ∂γ) =
        yStar (∫ h in s, L h ∂γ) by
    by_contra hne
    obtain ⟨yStar, -, hy⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : yStar ((∫ h in s, ∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k)) ∂γ) -
        ∫ h in s, L h ∂γ) = 0 := by rw [map_sub, hdual yStar, sub_self]
    rw [hy] at h0; exact (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)) h0
  intro yStar
  rw [← yStar.integral_comp_comm hS_int.integrableOn,
    ← yStar.integral_comp_comm hL_int.integrableOn]
  let xStar : StrongDual ℝ X := yStar.comp L
  let r : CovarianceRKHS γ := toCovarianceRKHS γ xStar -
    ∑ k : Fin N, ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k
  have hν := IsGaussian.memLp_two_id (μ := γ)
  have hr_ae : (r : Lp ℝ 2 γ) =ᵐ[γ]
      fun h ↦ xStar h - yStar (∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k))) := by
    have hx_ae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
      rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]; exact (xStar.comp_memLp' hν).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (toCovarianceRKHS γ xStar : Lp ℝ 2 γ)
      ((∑ k : Fin N, ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k : CovarianceRKHS γ) : Lp ℝ 2 γ),
      hx_ae, lp_linearComb_ae Finset.univ (fun k ↦ ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ) e,
      ae_all_iff.mpr hg_ae] with h h1 h2 h3 h4
    change ((toCovarianceRKHS γ xStar : Lp ℝ 2 γ) -
      ((∑ k : Fin N, ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k : CovarianceRKHS γ) : Lp ℝ 2 γ)) h = _
    rw [h1, Pi.sub_apply, h2, h3, map_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, h4 k, inner_toCovarianceRKHS_right, mul_comm]; rfl
  let fam : Fin (N + 1) → CovarianceRKHS γ := Fin.cons r e
  have hgauss_all : HasGaussianLaw (fun h (j : Fin (N + 1)) ↦ (fam j : Lp ℝ 2 γ) h) γ :=
    hasGaussianLaw_fin_covarianceRKHS hγ0 fam
  let splitCLM : (Fin (N + 1) → ℝ) →L[ℝ] (Fin 1 → ℝ) × (Fin N → ℝ) :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.proj (R := ℝ) (0 : Fin (N + 1)))
      (ContinuousLinearMap.pi fun k : Fin N ↦ ContinuousLinearMap.proj (R := ℝ) k.succ)
  have hgauss_pair : HasGaussianLaw (fun h ↦ (fun _ : Fin 1 ↦ (r : Lp ℝ 2 γ) h,
      fun k : Fin N ↦ (e k : Lp ℝ 2 γ) h)) γ :=
    (HasGaussianLaw.map_of_measurable splitCLM hgauss_all splitCLM.continuous.measurable).congr
      (ae_of_all _ fun h ↦ by ext <;> simp [splitCLM, fam])
  have hcov0 : ∀ (_ : Fin 1) (k : Fin N),
      cov[fun h ↦ (r : Lp ℝ 2 γ) h, fun h ↦ (e k : Lp ℝ 2 γ) h; γ] = 0 := fun _ k ↦ by
    rw [covariance_eq_sub (Lp.memLp (r : Lp ℝ 2 γ)) (Lp.memLp (e k : Lp ℝ 2 γ)),
      integral_covarianceRKHS_eq_zero hγ0 r, integral_covarianceRKHS_eq_zero hγ0 (e k),
      mul_zero, sub_zero]
    have hinner : ∫ h, ((fun x ↦ (r : Lp ℝ 2 γ) x) * (fun x ↦ (e k : Lp ℝ 2 γ) x)) h ∂γ =
        ⟪r, e k⟫_ℝ := by
      change _ = ⟪(r : Lp ℝ 2 γ), (e k : Lp ℝ 2 γ)⟫_ℝ
      rw [L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun h ↦ mul_comm _ _)
    rw [hinner]; simp only [r, inner_sub_left, sum_inner, real_inner_smul_left]
    rw [Finset.sum_eq_single k]
    · rw [orthonormal_iff_ite.mp he k k]; simp [real_inner_comm]
    · intro j _ hjk; rw [orthonormal_iff_ite.mp he j k]; simp [hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hindep_g : IndepFun (fun h ↦ (r : Lp ℝ 2 γ) h) (fun h (k : Fin N) ↦ g k h) γ :=
    ((hgauss_pair.indepFun_of_covariance_eval hcov0).comp (measurable_pi_apply (0 : Fin 1))
      measurable_id).congr EventuallyEq.rfl (by
        filter_upwards [ae_all_iff.mpr hg_ae] with h hh; ext k; exact (hh k).symm)
  rcases hs with ⟨B, hB, rfl⟩
  have hind_indep : IndepFun (fun h ↦ (r : Lp ℝ 2 γ) h)
      (fun h ↦ (B.indicator (fun _ ↦ (1 : ℝ))) (fun k : Fin N ↦ g k h)) γ :=
    hindep_g.comp measurable_id (measurable_const.indicator hB)
  have hzero : ∫ h in (fun h (k : Fin N) ↦ g k h) ⁻¹' B, (r : Lp ℝ 2 γ) h ∂γ = 0 := by
    have hset : ∫ h in (fun h (k : Fin N) ↦ g k h) ⁻¹' B, (r : Lp ℝ 2 γ) h ∂γ =
        ∫ h, (r : Lp ℝ 2 γ) h * (B.indicator (fun _ ↦ (1 : ℝ))) (fun k : Fin N ↦ g k h) ∂γ := by
      rw [← integral_indicator (hmN _ ⟨B, hB, rfl⟩)]
      refine integral_congr_ae (ae_of_all _ fun h ↦ by
        by_cases hh : (fun k : Fin N ↦ g k h) ∈ B <;> simp [hh])
    rw [hset, hind_indep.integral_fun_mul_eq_mul_integral
      (Lp.aestronglyMeasurable (r : Lp ℝ 2 γ))
      ((measurable_const.indicator hB).comp (Measurable.of_eval hg_meas)).aestronglyMeasurable,
      integral_covarianceRKHS_eq_zero hγ0 r, zero_mul]
  have hdiff_zero : ∫ h in (fun h (k : Fin N) ↦ g k h) ⁻¹' B,
      (xStar h - yStar (∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k)))) ∂γ = 0 := by
    rw [← integral_congr_ae (ae_restrict_of_ae hr_ae), hzero]
  have hx_int : Integrable (fun h : X ↦ xStar h) γ :=
    xStar.integrable_comp IsGaussian.integrable_id
  have hyS_int : Integrable (fun h : X ↦
      yStar (∑ k : Fin N, g k h • L (covarianceRKHSEmb γ (e k)))) γ :=
    yStar.integrable_comp hS_int
  rw [integral_sub hx_int.integrableOn hyS_int.integrableOn] at hdiff_zero
  exact (sub_eq_zero.mp hdiff_zero).symm

private lemma aestronglyMeasurable_dual_iSup_of_hilbertBasis {γ : Measure X} [IsGaussian γ]
    (b : HilbertBasis ℕ ℝ (CovarianceRKHS γ))
    (g : ℕ → X → ℝ) (hg_ae : ∀ k, g k =ᵐ[γ] (b k : Lp ℝ 2 γ)) (xStar : StrongDual ℝ X) :
    AEStronglyMeasurable[⨆ N : ℕ,
      MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] (xStar : X → ℝ) γ := by
  have hg_mInf : ∀ k : ℕ,
      Measurable[⨆ N : ℕ, MeasurableSpace.comap (fun h (j : Fin N) ↦ g j.1 h) inferInstance]
        (g k) := fun k ↦
    ((measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1))).comp
      (comap_measurable (fun h (j : Fin (k + 1)) ↦ g j.1 h))).mono
        (le_iSup (fun N ↦ MeasurableSpace.comap (fun h (j : Fin N) ↦ g j.1 h) inferInstance)
          (k + 1)) le_rfl
  let f : CovarianceRKHS γ := toCovarianceRKHS γ xStar
  let s : ℕ → X → ℝ := fun N h ↦ ∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ * g k h
  have hs_meas : ∀ N, StronglyMeasurable[⨆ M : ℕ,
      MeasurableSpace.comap (fun h (k : Fin M) ↦ g k.1 h) inferInstance] (s N) := fun N ↦ by
    have heq : s N = ∑ k ∈ Finset.range N, (fun h ↦ ⟪b k, f⟫_ℝ * g k h) := by
      ext h; simp [s, Finset.sum_apply]
    rw [heq]
    exact Finset.stronglyMeasurable_sum (Finset.range N) fun k _ ↦
      (measurable_const.mul (hg_mInf k)).stronglyMeasurable
  have hhasSum : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k) atTop (𝓝 f) := by
    simpa only [HilbertBasis.repr_apply_apply] using (b.hasSum_repr f).tendsto_sum_nat
  have htend_lp : Tendsto (fun N ↦ eLpNorm (s N - (xStar : X → ℝ)) 2 γ) atTop (𝓝 0) := by
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hx_ae : (f : Lp ℝ 2 γ) =ᵐ[γ] (xStar : X → ℝ) := by
      rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]; exact (xStar.comp_memLp' hν).coeFn_toLp
    have heq : ∀ N, eLpNorm (s N - (xStar : X → ℝ)) 2 γ =
        ‖(∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k) - f‖ₑ := fun N ↦ by
      have hdiff_ae : (s N - (xStar : X → ℝ)) =ᵐ[γ]
          (((∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k : CovarianceRKHS γ) : Lp ℝ 2 γ) -
            (f : Lp ℝ 2 γ) : Lp ℝ 2 γ) := by
        filter_upwards [Lp.coeFn_sub
          ((∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k : CovarianceRKHS γ) : Lp ℝ 2 γ)
          (f : Lp ℝ 2 γ),
          lp_linearComb_ae (Finset.range N) (fun k ↦ ⟪b k, f⟫_ℝ) b,
          ae_all_iff.mpr hg_ae, hx_ae] with h h1 h2 h3 h4
        rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h4]; dsimp only [s]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [h3 k]
      rw [eLpNorm_congr_ae hdiff_ae]
      exact (Lp.eNorm_def (((∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k : CovarianceRKHS γ) :
        Lp ℝ 2 γ) - (f : Lp ℝ 2 γ))).symm
    simp_rw [heq]
    have hsub : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, ⟪b k, f⟫_ℝ • b k) - f) atTop (𝓝 0) := by
      simpa using hhasSum.sub (tendsto_const_nhds (x := f))
    simpa [Function.comp_def] using continuous_eNorm.continuousAt.tendsto.comp hsub
  have htm := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) htend_lp
  obtain ⟨ns, -, hns_ae⟩ := htm.exists_seq_tendsto_ae
  exact aestronglyMeasurable_sub_of_tendsto_ae (γ := γ) (g := (xStar : X → ℝ))
    (fun k ↦ hs_meas (ns k)) hns_ae

private lemma stronglyMeasurable_find_approx {Ω α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α]
    (m : MeasurableSpace Ω) (u : ℕ → α) (P : ℕ → Set Ω) (hP_meas : ∀ n, MeasurableSet[m] (P n))
    [DecidablePred fun x : Ω ↦ ∃ n : ℕ, x ∈ P n] [∀ x : Ω, DecidablePred fun n : ℕ ↦ x ∈ P n] :
    StronglyMeasurable[m] (fun x : Ω ↦ if h : ∃ n : ℕ, x ∈ P n then u (Nat.find h) else u 0) := by
  classical
  refine Measurable.stronglyMeasurable (by
    refine measurable_of_isOpen fun U _ ↦ ?_
    have hpre : (fun x : Ω ↦ if h : ∃ n : ℕ, x ∈ P n then u (Nat.find h) else u 0) ⁻¹' U =
        (⋃ n : ℕ, if u n ∈ U then P n \ (⋃ j < n, P j) else ∅) ∪
          (if u 0 ∈ U then (⋃ n : ℕ, P n)ᶜ else ∅) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion]
      by_cases hex : ∃ n : ℕ, x ∈ P n
      · simp only [hex, ↓reduceDIte]
        constructor
        · intro hxU; left; refine ⟨Nat.find hex, ?_⟩
          simp only [hxU, ↓reduceIte, Set.mem_sdiff, Set.mem_iUnion, not_exists]
          exact ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
        · rintro (⟨n, hn⟩ | h2)
          · split_ifs at hn with hun
            · rw [Set.mem_sdiff] at hn
              have hne : n = Nat.find hex := le_antisymm
                (le_of_not_gt fun hlt ↦ hn.2 (Set.mem_iUnion.mpr ⟨Nat.find hex,
                  Set.mem_iUnion.mpr ⟨hlt, Nat.find_spec hex⟩⟩))
                (Nat.find_min' hex hn.1)
              rwa [← hne]
            · exact hn.elim
          · split_ifs at h2 with hu0
            · exact (h2 (Set.mem_iUnion.mpr hex)).elim
            · exact h2.elim
      · simp only [hex, ↓reduceDIte]
        constructor
        · intro hxU; right
          simp only [hxU, ↓reduceIte, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
          exact fun n hn ↦ hex ⟨n, hn⟩
        · rintro (⟨n, hn⟩ | h2)
          · split_ifs at hn
            · exact (hex ⟨n, hn.1⟩).elim
            · exact hn.elim
          · split_ifs at h2 with hu0
            · exact hu0
            · exact h2.elim
    rw [hpre]
    refine @MeasurableSet.union Ω m _ _ (@MeasurableSet.iUnion Ω _ m _ _ fun n ↦ ?_) ?_
    · split_ifs
      · exact (hP_meas n).diff (@MeasurableSet.iUnion Ω _ m _ _ fun j ↦
          @MeasurableSet.iUnion Ω _ m _ _ fun _ ↦ hP_meas j)
      · exact @MeasurableSet.empty Ω m
    · split_ifs
      · exact (@MeasurableSet.iUnion Ω _ m _ _ hP_meas).compl
      · exact @MeasurableSet.empty Ω m)

private lemma aestronglyMeasurable_id_iSup_of_hilbertBasis {γ : Measure X} [IsGaussian γ]
    (b : HilbertBasis ℕ ℝ (CovarianceRKHS γ))
    (g : ℕ → X → ℝ) (hg_ae : ∀ k, g k =ᵐ[γ] (b k : Lp ℝ 2 γ)) :
    AEStronglyMeasurable[⨆ N : ℕ,
      MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] (id : X → X) γ := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  choose φ hφ_norm hφ_eq using fun n : ℕ ↦ exists_dual_vector'' ℝ (u n)
  have hnorm_eq : ∀ x : X, ‖x‖ = ⨆ n : ℕ, |φ n x| :=
    norm_eq_iSup_abs_norming_dual hu hφ_norm hφ_eq
  have hrep : ∀ n : ℕ, ∃ ψ : X → ℝ,
      Measurable[⨆ N : ℕ, MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] ψ ∧
        ψ =ᵐ[γ] φ n := fun n ↦
    have hdual := aestronglyMeasurable_dual_iSup_of_hilbertBasis b g hg_ae (φ n)
    ⟨hdual.mk (φ n), hdual.stronglyMeasurable_mk.measurable, hdual.ae_eq_mk.symm⟩
  choose ψ hψ_meas hψ_ae using hrep
  classical
  let P : ℕ → ℕ → Set X := fun k n ↦ {x | (⨆ m : ℕ, |ψ m x - φ m (u n)|) < ((k + 1 : ℕ) : ℝ)⁻¹}
  have hP_meas : ∀ k n,
      MeasurableSet[⨆ N : ℕ, MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance]
        (P k n) := fun k n ↦
    measurableSet_lt (Measurable.iSup fun m ↦
      continuous_abs.measurable.comp ((hψ_meas m).sub measurable_const)) measurable_const
  let approx : ℕ → X → X := fun k x ↦ if h : ∃ n : ℕ, x ∈ P k n then u (Nat.find h) else u 0
  have happrox_meas : ∀ k : ℕ,
      StronglyMeasurable[⨆ N : ℕ,
        MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance] (approx k) := fun k ↦
    stronglyMeasurable_find_approx _ u (P k) (hP_meas k)
  refine aestronglyMeasurable_sub_of_tendsto_ae (γ := γ) (g := (id : X → X)) happrox_meas ?_
  filter_upwards [ae_all_iff.mpr hψ_ae] with x hx
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun k hk ↦ ?_⟩
  have hsup_eq : ∀ n : ℕ, (⨆ m : ℕ, |ψ m x - φ m (u n)|) = ‖x - u n‖ := fun n ↦ by
    rw [hnorm_eq (x - u n)]; exact congrArg iSup (funext fun m ↦ by rw [map_sub, hx m])
  have hex : ∃ n : ℕ, x ∈ P k n := by
    obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu x) (((k + 1 : ℕ) : ℝ)⁻¹)
      (inv_pos.mpr (by positivity))
    exact ⟨n, by simpa [P, hsup_eq n, ← dist_eq_norm] using hn⟩
  have hspec : ‖x - u (Nat.find hex)‖ < ((k + 1 : ℕ) : ℝ)⁻¹ := by
    simpa [P, hsup_eq] using Nat.find_spec hex
  simp only [approx, hex, ↓reduceDIte, id_eq]; rw [dist_comm, dist_eq_norm]
  calc ‖x - u (Nat.find hex)‖ < ((k + 1 : ℕ) : ℝ)⁻¹ := hspec
    _ ≤ ((K + 1 : ℕ) : ℝ)⁻¹ := by
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact_mod_cast Nat.add_le_add_right hk 1
    _ = 1 / ((K : ℝ) + 1) := by rw [one_div]; push_cast; rfl
    _ < ε := hK

private lemma toGammaRadonifyingOp_secondCountable_finite {Y ι : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Finite ι]
    (γ : Measure X) [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y)
    (b : HilbertBasis ι ℝ (CovarianceRKHS γ)) :
    ∃ T : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y,
      T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) ∧
      ‖T‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let eqv : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e : Fin (Fintype.card ι) → CovarianceRKHS γ := fun k ↦ b (eqv k)
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [e, eqv.apply_eq_iff_eq] using orthonormal_iff_ite.mp b.orthonormal (eqv i) (eqv j)
  let T : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y :=
    ∑ k : Fin (Fintype.card ι),
      TauCeti.GammaRadonifyingOp.rankOne (e k) (L (covarianceRKHSEmb γ (e k)))
  have hT_clm : T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) := by
    ext f
    have hspan : ∑ k : Fin (Fintype.card ι), ⟪e k, f⟫_ℝ • e k = f := by
      have hsum := (b.hasSum_repr f).tsum_eq
      rw [tsum_fintype, ← Equiv.sum_comp eqv] at hsum
      simpa [e, HilbertBasis.repr_apply_apply] using hsum
    have hT_sum : T.toContinuousLinearMap f =
        ∑ k : Fin (Fintype.card ι), ⟪e k, f⟫_ℝ • L (covarianceRKHSEmb γ (e k)) := by
      have h1 : T.toContinuousLinearMap =
          ∑ k : Fin (Fintype.card ι),
            (TauCeti.GammaRadonifyingOp.rankOne (e k)
              (L (covarianceRKHSEmb γ (e k)))).toContinuousLinearMap := by
        rw [← TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦
          TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply _
      rw [h1, sum_apply]
      simp [TauCeti.GammaRadonifyingOp.toContinuousLinearMap_rankOne]
    rw [hT_sum, ContinuousLinearMap.comp_apply]
    conv_rhs => rw [← hspan]
    simp [map_sum, map_smul]
  have hS_eq_L : (fun h ↦ ∑ k : Fin (Fintype.card ι),
      (e k : Lp ℝ 2 γ) h • L (covarianceRKHSEmb γ (e k))) =ᵐ[γ] L := by
    have hY₀ : TopologicalSpace.SeparableSpace
        (LinearMap.range L.toLinearMap).topologicalClosure :=
      (TopologicalSpace.isSeparable_range L.continuous).closure.separableSpace
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq
      (LinearMap.range L.toLinearMap).topologicalClosure
    choose yStar hy_norm hy_eq using fun n : ℕ ↦ exists_dual_vector'' ℝ (u n : Y)
    have hν := IsGaussian.memLp_two_id (μ := γ)
    have hdual_zero : ∀ n : ℕ, (fun h ↦ yStar n (L h - ∑ k : Fin (Fintype.card ι),
        (e k : Lp ℝ 2 γ) h • L (covarianceRKHSEmb γ (e k)))) =ᵐ[γ] 0 := fun n ↦ by
      let xStar : StrongDual ℝ X := (yStar n).comp L
      have hspan_x : ∑ k : Fin (Fintype.card ι), ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ • e k =
          toCovarianceRKHS γ xStar := by
        have hsum := (b.hasSum_repr (toCovarianceRKHS γ xStar)).tsum_eq
        rw [tsum_fintype, ← Equiv.sum_comp eqv] at hsum
        simpa [e, HilbertBasis.repr_apply_apply] using hsum
      have hx_ae : (toCovarianceRKHS γ xStar : Lp ℝ 2 γ) =ᵐ[γ] fun h ↦ xStar h := by
        rw [coe_toCovarianceRKHS, StrongDual.toLp_apply hν]
        exact (xStar.comp_memLp' hν).coeFn_toLp
      filter_upwards [hx_ae,
        lp_linearComb_ae Finset.univ (fun k ↦ ⟪e k, toCovarianceRKHS γ xStar⟫_ℝ) e] with h h1 h2
      rw [map_sub, map_sum, Pi.zero_apply, sub_eq_zero,
        show yStar n (L h) = xStar h from rfl, ← h1, ← hspan_x, h2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, inner_toCovarianceRKHS_right, mul_comm]; rfl
    filter_upwards [ae_all_iff.mpr hdual_zero] with h hh
    set d : Y := L h - ∑ k : Fin (Fintype.card ι),
      (e k : Lp ℝ 2 γ) h • L (covarianceRKHSEmb γ (e k))
    have hd_mem : d ∈ (LinearMap.range L.toLinearMap).topologicalClosure :=
      Submodule.sub_mem _ (Submodule.le_topologicalClosure _ ⟨h, rfl⟩)
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _
          (Submodule.le_topologicalClosure _ ⟨covarianceRKHSEmb γ (e k), rfl⟩))
    have hd0 : ‖d‖ = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg d)
      obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp (hu ⟨d, hd_mem⟩) (ε / 2) (half_pos hε)
      have hdist : ‖d - (u n : Y)‖ < ε / 2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hn
      have h1 : ‖d‖ - ‖(u n : Y)‖ ≤ ‖d - (u n : Y)‖ :=
        (le_abs_self _).trans (abs_norm_sub_norm_le d (u n : Y))
      have h2 : ‖(u n : Y)‖ ≤ ‖d - (u n : Y)‖ := by
        have hyn : yStar n d = 0 := hh n
        have hyu : yStar n (u n : Y) = ‖(u n : Y)‖ := by simpa using hy_eq n
        rw [← hyu, show yStar n (u n : Y) = yStar n ((u n : Y) - d) by
          rw [map_sub, hyn, sub_zero], ← norm_sub_rev]
        exact (le_abs_self _).trans (((yStar n).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hy_norm n)))
      linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp hd0)).symm
  have hnorm_sq : ‖T‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ := by
    have hker : ∀ f ∈ (Submodule.span ℝ (Set.range e))ᗮ, T.toContinuousLinearMap f = 0 := by
      intro f hf
      have hspan_top : Submodule.span ℝ (Set.range e) = ⊤ := by
        rw [eq_top_iff]; intro v _
        have hsum := (b.hasSum_repr v).tsum_eq
        rw [tsum_fintype, ← Equiv.sum_comp eqv] at hsum; rw [← hsum]
        exact Submodule.sum_mem _ fun k _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [hspan_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hf
      rw [hf, map_zero]
    have hgn := T.toContinuousLinearMap.gammaENorm_eq_of_orthonormal_span he hker
    rw [TauCeti.GammaRadonifyingOp.norm_eq_toReal_gammaENorm, hgn,
      ENNReal.toReal_ofReal (TauCeti.gaussianSecondMoment_nonneg _),
      show (fun k ↦ T.toContinuousLinearMap (e k)) = fun k ↦ L (covarianceRKHSEmb γ (e k)) from
        funext fun k ↦ by rw [hT_clm]; rfl,
      gaussianSecondMoment_orthonormal_eq hγ0 L he]
    exact integral_congr_ae (hS_eq_L.mono fun h hh ↦ congrArg (fun y : Y ↦ ‖y‖ ^ 2) hh)
  exact ⟨T, hT_clm, hnorm_sq⟩

private lemma norm_partialRankOne_sub_eq_eLpNorm {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {γ : Measure X} [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y)
    (eℕ : HilbertBasis ℕ ℝ (CovarianceRKHS γ)) (g : ℕ → X → ℝ)
    (hg_ae : ∀ k, g k =ᵐ[γ] (eℕ k : Lp ℝ 2 γ)) {N M : ℕ} (hNM : N ≤ M) :
    let Tseq : ℕ → TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y := fun K ↦
      ∑ k ∈ Finset.range K,
        TauCeti.GammaRadonifyingOp.rankOne (eℕ k) (L (covarianceRKHSEmb γ (eℕ k)))
    let S : ℕ → X → Y := fun K h ↦
      ∑ k : Fin K, g k.1 h • L (covarianceRKHSEmb γ (eℕ k.1))
    ‖Tseq M - Tseq N‖ = (eLpNorm (S M - S N) 2 γ).toReal := by
  intro Tseq S
  have hTseq_apply : ∀ (K : ℕ) (f : CovarianceRKHS γ),
      (Tseq K).toContinuousLinearMap f =
        ∑ k ∈ Finset.range K, ⟪eℕ k, f⟫_ℝ • L (covarianceRKHSEmb γ (eℕ k)) := fun K f ↦ by
    have h1 : (Tseq K).toContinuousLinearMap =
        ∑ k ∈ Finset.range K,
          (TauCeti.GammaRadonifyingOp.rankOne (eℕ k)
            (L (covarianceRKHSEmb γ (eℕ k)))).toContinuousLinearMap := by
      rw [← TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦
        TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply _
    rw [h1, sum_apply]; simp [TauCeti.GammaRadonifyingOp.toContinuousLinearMap_rankOne]
  have hS_mem : ∀ K, MemLp (S K) 2 γ := fun K ↦
    memLp_finsetSum Finset.univ fun k _ ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (L (covarianceRKHSEmb γ (eℕ k.1)))).comp_memLp'
        ((Lp.memLp (eℕ k.1 : Lp ℝ 2 γ)).ae_eq (hg_ae k.1).symm)
  let d := M - N
  let eD : Fin d → CovarianceRKHS γ := fun j ↦ eℕ (N + j.1)
  have heD : Orthonormal ℝ eD := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [eD, add_right_inj, Fin.ext_iff] using
      orthonormal_iff_ite.mp eℕ.orthonormal (N + i.1) (N + j.1)
  have hTdiff_clm : ∀ f : CovarianceRKHS γ, (Tseq M - Tseq N).toContinuousLinearMap f =
      ∑ j : Fin d, ⟪eD j, f⟫_ℝ • L (covarianceRKHSEmb γ (eD j)) := fun f ↦ by
    rw [TauCeti.GammaRadonifyingOp.toContinuousLinearMap_sub, sub_apply, hTseq_apply M,
      hTseq_apply N, show M = N + d from (Nat.add_sub_cancel' hNM).symm, Finset.sum_range_add,
      add_sub_cancel_left]
    exact (Fin.sum_univ_eq_sum_range (fun x ↦ ⟪eℕ (N + x), f⟫_ℝ •
      L (covarianceRKHSEmb γ (eℕ (N + x)))) d).symm
  have hker : ∀ f ∈ (Submodule.span ℝ (Set.range eD))ᗮ,
      (Tseq M - Tseq N).toContinuousLinearMap f = 0 := fun f hf ↦ by
    rw [hTdiff_clm f]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hf (eD j) (Submodule.subset_span ⟨j, rfl⟩), zero_smul]
  have hdiff_norm : ‖Tseq M - Tseq N‖ ^ 2 = ∫ h, ‖S M h - S N h‖ ^ 2 ∂γ := by
    have hgn := (Tseq M - Tseq N).toContinuousLinearMap.gammaENorm_eq_of_orthonormal_span heD hker
    rw [TauCeti.GammaRadonifyingOp.norm_eq_toReal_gammaENorm, hgn,
      ENNReal.toReal_ofReal (TauCeti.gaussianSecondMoment_nonneg _),
      show (fun j : Fin d ↦ (Tseq M - Tseq N).toContinuousLinearMap (eD j)) =
          fun j : Fin d ↦ L (covarianceRKHSEmb γ (eD j)) from funext fun j ↦ by
        rw [hTdiff_clm (eD j), Finset.sum_eq_single j]
        · rw [orthonormal_iff_ite.mp heD j j]; simp
        · intro k _ hkj; rw [orthonormal_iff_ite.mp heD k j]; simp [hkj]
        · intro hj; exact (hj (Finset.mem_univ j)).elim,
      gaussianSecondMoment_orthonormal_eq hγ0 L heD]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hg_ae] with h hh
    have hSMN : S M h - S N h =
        ∑ j : Fin d, g (N + j.1) h • L (covarianceRKHSEmb γ (eD j)) := by
      dsimp only [S]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ g k h • L (covarianceRKHSEmb γ (eℕ k))) M,
        Fin.sum_univ_eq_sum_range (fun k ↦ g k h • L (covarianceRKHSEmb γ (eℕ k))) N,
        show M = N + d from (Nat.add_sub_cancel' hNM).symm, Finset.sum_range_add,
        add_sub_cancel_left]
      exact (Fin.sum_univ_eq_sum_range
        (fun j ↦ g (N + j) h • L (covarianceRKHSEmb γ (eℕ (N + j)))) d).symm
    rw [hSMN]
    exact congrArg (fun v : Y ↦ ‖v‖ ^ 2)
      (Finset.sum_congr rfl fun j _ ↦ by rw [← hh (N + j.1)])
  exact (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp
    (hdiff_norm.trans (sq_toReal_eLpNorm_two_eq_integral ((hS_mem M).sub (hS_mem N))).symm)

private lemma toGammaRadonifyingOp_secondCountable_infinite {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (γ : Measure X) [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y)
    (eℕ : HilbertBasis ℕ ℝ (CovarianceRKHS γ)) :
    ∃ T : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y,
      T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) ∧
      ‖T‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ := by
  have hg_ex : ∀ k : ℕ, ∃ g : X → ℝ, Measurable g ∧ g =ᵐ[γ] (eℕ k : Lp ℝ 2 γ) := fun k ↦
    ⟨(Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).mk _,
      (Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).stronglyMeasurable_mk.measurable,
      (Lp.aestronglyMeasurable (eℕ k : Lp ℝ 2 γ)).ae_eq_mk.symm⟩
  choose g hg_meas hg_ae using hg_ex
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace X) :=
    { seq := fun N ↦ MeasurableSpace.comap (fun h (k : Fin N) ↦ g k.1 h) inferInstance
      mono' := fun N M hNM ↦ by
        change MeasurableSpace.comap
          ((fun (v : Fin M → ℝ) (k : Fin N) ↦ v (Fin.castLE hNM k)) ∘
            (fun h (j : Fin M) ↦ g j.1 h)) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          (Measurable.of_eval fun k ↦ measurable_pi_apply (Fin.castLE hNM k)).comap_le
      le' := fun N ↦ (Measurable.of_eval fun k : Fin N ↦ hg_meas k.1).comap_le }
  let S : ℕ → X → Y := fun N h ↦
    ∑ k : Fin N, g k.1 h • L (covarianceRKHSEmb γ (eℕ k.1))
  have hS_cond : ∀ N : ℕ, S N =ᵐ[γ] γ[L | ℱ N] := fun N ↦ by
    have heN : Orthonormal ℝ (fun k : Fin N ↦ eℕ k.1) := by
      rw [orthonormal_iff_ite]; intro i j
      simpa [Fin.ext_iff] using orthonormal_iff_ite.mp eℕ.orthonormal i.1 j.1
    exact partialSum_ae_eq_condExp hγ0 L (fun k : Fin N ↦ eℕ k.1) heN
      (fun k : Fin N ↦ g k.1) (fun k ↦ hg_meas k.1) (fun k ↦ hg_ae k.1)
  have hL_mInf : AEStronglyMeasurable[⨆ N : ℕ, ℱ N] (L : X → Y) γ :=
    L.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_id_iSup_of_hilbertBasis eℕ g hg_ae)
  have hcond_iSup : γ[L | ⨆ N : ℕ, ℱ N] =ᵐ[γ] (L : X → Y) :=
    condExp_of_aestronglyMeasurable' (iSup_le fun N ↦ ℱ.le N) hL_mInf
      (L.integrable_comp IsGaussian.integrable_id)
  have hL_memLp : MemLp (L : X → Y) 2 γ := L.comp_memLp' IsGaussian.memLp_two_id
  have hLevy : Tendsto (fun N ↦ eLpNorm (S N - (L : X → Y)) 2 γ) atTop (𝓝 0) :=
    (hL_memLp.tendsto_eLpNorm_condExp_banach (ℱ := ℱ) one_le_two ENNReal.ofNat_ne_top).congr
      fun N ↦ eLpNorm_congr_ae <| by
        filter_upwards [hS_cond N, hcond_iSup] with h h1 h2; simp only [Pi.sub_apply, h1, h2]
  let Tseq : ℕ → TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y := fun N ↦
    ∑ k ∈ Finset.range N,
      TauCeti.GammaRadonifyingOp.rankOne (eℕ k) (L (covarianceRKHSEmb γ (eℕ k)))
  have hS_mem : ∀ K, MemLp (S K) 2 γ := fun K ↦
    memLp_finsetSum Finset.univ fun k _ ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (L (covarianceRKHSEmb γ (eℕ k.1)))).comp_memLp'
        ((Lp.memLp (eℕ k.1 : Lp ℝ 2 γ)).ae_eq (hg_ae k.1).symm)
  have hnorm_eLp : ∀ N M : ℕ, N ≤ M → ‖Tseq M - Tseq N‖ = (eLpNorm (S M - S N) 2 γ).toReal :=
    fun _ _ hNM ↦ norm_partialRankOne_sub_eq_eLpNorm hγ0 L eℕ g hg_ae hNM
  have hLevyReal : Tendsto (fun N ↦ (eLpNorm (S N - (L : X → Y)) 2 γ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLevy
  have hCauchy : CauchySeq Tseq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hLevyReal (ε / 2) (half_pos hε)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    have hle : ∀ a b, N₀ ≤ a → N₀ ≤ b → a ≤ b → dist (Tseq b) (Tseq a) < ε := by
      intro a b ha hb hab
      rw [dist_eq_norm, hnorm_eLp a b hab]
      have htri : eLpNorm (S b - S a) 2 γ ≤
          eLpNorm (S b - (L : X → Y)) 2 γ + eLpNorm (S a - (L : X → Y)) 2 γ := by
        rw [show S b - S a = (S b - (L : X → Y)) - (S a - (L : X → Y)) by ext h; simp]
        exact eLpNorm_sub_le one_le_two
      have hbf := ((hS_mem b).sub hL_memLp).eLpNorm_ne_top
      have haf := ((hS_mem a).sub hL_memLp).eLpNorm_ne_top
      have h1 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hbf, haf⟩) htri).trans_eq
        (ENNReal.toReal_add hbf haf)
      have h2 := hN₀ b hb; have h3 := hN₀ a ha
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h2 h3; linarith
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact hle m n hm hn hmn
    · exact hle n m hn hm hnm
  obtain ⟨T, hT_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hT_clm : T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) := by
    have hclm_lim : Tendsto (fun N ↦ (Tseq N).toContinuousLinearMap) atTop
        (𝓝 T.toContinuousLinearMap) := by
      simpa [Function.comp_def] using (TauCeti.GammaRadonifyingOp.toContinuousLinearMapL
        (CovarianceRKHS γ) Y).continuous.tendsto T |>.comp hT_lim
    have hagree : ∀ k : ℕ, T.toContinuousLinearMap (eℕ k) =
        (L.comp (covarianceRKHSEmb γ)) (eℕ k) := fun k ↦ by
      have heval_lim : Tendsto (fun N ↦ (Tseq N).toContinuousLinearMap (eℕ k)) atTop
          (𝓝 (T.toContinuousLinearMap (eℕ k))) :=
        (ContinuousLinearMap.apply ℝ Y (eℕ k)).continuous.tendsto _ |>.comp hclm_lim
      have hevent : ∀ᶠ N in atTop, (Tseq N).toContinuousLinearMap (eℕ k) =
          L (covarianceRKHSEmb γ (eℕ k)) := by
        filter_upwards [eventually_gt_atTop k] with N hN
        have h1 : (Tseq N).toContinuousLinearMap = ∑ j ∈ Finset.range N,
            (TauCeti.GammaRadonifyingOp.rankOne (eℕ j)
              (L (covarianceRKHSEmb γ (eℕ j)))).toContinuousLinearMap := by
          rw [← TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply, map_sum]
          exact Finset.sum_congr rfl fun _ _ ↦
            TauCeti.GammaRadonifyingOp.toContinuousLinearMapL_apply _
        rw [h1, sum_apply, Finset.sum_eq_single k]
        · simp [TauCeti.GammaRadonifyingOp.toContinuousLinearMap_rankOne, eℕ.orthonormal.1 k]
        · intro j _ hjk; simp [TauCeti.GammaRadonifyingOp.toContinuousLinearMap_rankOne,
            orthonormal_iff_ite.mp eℕ.orthonormal j k, hjk]
        · intro hk; exact (hk (Finset.mem_range.mpr hN)).elim
      exact tendsto_nhds_unique heval_lim
        (tendsto_const_nhds.congr' (hevent.mono fun _ h ↦ h.symm))
    exact ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      eℕ.dense_span) fun f hf ↦ Submodule.span_induction
        (p := fun v _ ↦ T.toContinuousLinearMap v = (L.comp (covarianceRKHSEmb γ)) v)
        (fun _ hmem ↦ by rcases hmem with ⟨k, rfl⟩; exact hagree k) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
        (fun c _ _ hx ↦ by rw [map_smul, map_smul, hx]) (Submodule.subset_span hf)
  have hT_norm : ‖T‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ := by
    have h1 : Tendsto (fun N ↦ ‖Tseq N‖) atTop (𝓝 ‖T‖) :=
      continuous_norm.tendsto T |>.comp hT_lim
    have h2 : ∀ N, ‖Tseq N‖ = (eLpNorm (S N) 2 γ).toReal := fun N ↦ by
      have h := hnorm_eLp 0 N (Nat.zero_le N)
      have hT0 : Tseq 0 = 0 := by simp [Tseq]
      have hS0 : S 0 = 0 := by ext h; simp [S]
      rw [hT0, hS0, sub_zero, sub_zero] at h; exact h
    have h3 : Tendsto (fun N ↦ (eLpNorm (S N) 2 γ).toReal) atTop
        (𝓝 (eLpNorm (L : X → Y) 2 γ).toReal) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hLevyReal ε hε
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hfd := ((hS_mem N).sub hL_memLp).eLpNorm_ne_top
      have htri1 : eLpNorm (S N) 2 γ ≤
          eLpNorm (S N - (L : X → Y)) 2 γ + eLpNorm (L : X → Y) 2 γ := by
        simpa using eLpNorm_add_le (f := S N - (L : X → Y)) (g := (L : X → Y)) (p := 2) (μ := γ)
          one_le_two
      have htri2 : eLpNorm (L : X → Y) 2 γ ≤
          eLpNorm (S N - (L : X → Y)) 2 γ + eLpNorm (S N) 2 γ := by
        conv_lhs => rw [show (L : X → Y) = S N - (S N - (L : X → Y)) by ext h; simp]
        exact (eLpNorm_sub_le one_le_two).trans_eq (add_comm _ _)
      have hbd1 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfd, hL_memLp.eLpNorm_ne_top⟩)
        htri1).trans_eq (ENNReal.toReal_add hfd hL_memLp.eLpNorm_ne_top)
      have hbd2 := (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfd, (hS_mem N).eLpNorm_ne_top⟩)
        htri2).trans_eq (ENNReal.toReal_add hfd (hS_mem N).eLpNorm_ne_top)
      have hlt := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hlt
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have hlim : ‖T‖ = (eLpNorm (L : X → Y) 2 γ).toReal :=
      tendsto_nhds_unique (by simpa only [h2] using h1) h3
    rw [hlim]
    exact sq_toReal_eLpNorm_two_eq_integral hL_memLp
  exact ⟨T, hT_clm, hT_norm⟩

private lemma toGammaRadonifyingOp_secondCountable {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (γ : Measure X) [IsGaussian γ] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y) :
    ∃ T : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y,
      T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) ∧
      ‖T‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ (CovarianceRKHS γ)
  have hcount : Countable ι := by
    have hpair : Pairwise (fun i j : ι ↦ Disjoint (Metric.ball (b i) (1 / 2))
        (Metric.ball (b j) (1 / 2))) := fun i j hij ↦
      Metric.ball_disjoint_ball <| by
        rw [dist_eq_norm]
        have hsq : ‖b i - b j‖ ^ 2 = 2 := by
          rw [norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
          norm_num
        nlinarith [norm_nonneg (b i - b j)]
    exact hpair.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball)
      (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  by_cases hfin : Finite ι
  · exact toGammaRadonifyingOp_secondCountable_finite γ hγ0 L b
  · have hinf : Infinite ι := not_finite_iff_infinite.mp hfin
    let _ : Encodable ι := Encodable.ofCountable ι
    let _ : Denumerable ι := Denumerable.ofEncodableOfInfinite ι
    let eqv : ℕ ≃ ι := (Denumerable.eqv ι).symm
    let eℕ : HilbertBasis ℕ ℝ (CovarianceRKHS γ) :=
      HilbertBasis.mk (v := fun k ↦ b (eqv k))
        (by
          rw [orthonormal_iff_ite]; intro i j
          simpa [eqv.apply_eq_iff_eq] using orthonormal_iff_ite.mp b.orthonormal (eqv i) (eqv j))
        (by
          have hr : Set.range (fun k : ℕ ↦ b (eqv k)) = Set.range b := by
            ext x; exact ⟨fun ⟨k, hk⟩ ↦ ⟨eqv k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨eqv.symm i, by simpa using hi⟩⟩
          rw [hr]; exact b.dense_span.symm.le)
    exact toGammaRadonifyingOp_secondCountable_infinite γ hγ0 L eℕ

end GaussianGammaCore

section GaussianGammaGeneral

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma toGammaRadonifyingOp_exists (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y) :
    ∃ T : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y,
      T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) ∧
      ‖T‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ := by
  obtain ⟨X₀, hclosed, hsep, hnull⟩ := exists_separable_closed_submodule_ae_mem γ
  let γ₀ := γ.comap (Subtype.val : X₀ → X)
  have _ : CompleteSpace X₀ := hclosed.completeSpace_coe
  have _ : TopologicalSpace.SeparableSpace X₀ := hsep
  have _ : SecondCountableTopology X₀ := UniformSpace.secondCountable_of_separable X₀
  have _ : IsGaussian γ₀ := isGaussian_comap_subtypeVal γ hclosed hnull
  have hemb : MeasurableEmbedding (Subtype.val : X₀ → X) :=
    MeasurableEmbedding.subtype_coe hclosed.measurableSet
  have hmp : MeasurePreserving (Subtype.val : X₀ → X) γ₀ γ :=
    ⟨hemb.measurable, map_comap_subtypeVal_eq hclosed hnull⟩
  have hγ₀0 : ∫ x : X₀, x ∂γ₀ = 0 := by
    apply Subtype.ext
    have h1 : ∫ x : X₀, (x : X) ∂γ₀ = X₀.subtypeL (∫ x : X₀, x ∂γ₀) :=
      X₀.subtypeL.integral_comp_comm (IsGaussian.integrable_id (μ := γ₀))
    have h2 : ∫ x : X₀, (x : X) ∂γ₀ = ∫ h : X, h ∂γ := hmp.integral_comp hemb (id : X → X)
    change X₀.subtypeL (∫ x : X₀, x ∂γ₀) = 0; rw [← h1, h2, hγ0]
  obtain ⟨T₀, hT₀_clm, hT₀_norm⟩ :=
    toGammaRadonifyingOp_secondCountable γ₀ hγ₀0 (L.comp X₀.subtypeL)
  let e := covarianceRKHSComapEquiv γ hclosed hnull
  let T : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y :=
    TauCeti.GammaRadonifyingOp.compRight T₀ e.toLinearIsometry.toContinuousLinearMap
  have hT_clm : T.toContinuousLinearMap = L.comp (covarianceRKHSEmb γ) := by
    ext f
    simp only [T, TauCeti.GammaRadonifyingOp.toContinuousLinearMap_compRight,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hT₀_clm]
    exact congrArg L (subtypeL_comp_covarianceRKHSEmb_comapEquiv γ hclosed hnull f)
  have hnorm_eq : ‖T‖ = ‖T₀‖ := by
    have hle1 : ‖T‖ ≤ ‖T₀‖ :=
      (TauCeti.GammaRadonifyingOp.norm_compRight_le _ _).trans <|
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          fun _ ↦ by simp) (norm_nonneg _)).trans_eq (mul_one _)
    have hT₀_back : T₀ = TauCeti.GammaRadonifyingOp.compRight T
        e.symm.toLinearIsometry.toContinuousLinearMap := by
      ext f; simp [T, TauCeti.GammaRadonifyingOp.toContinuousLinearMap_compRight]
    have hle2 : ‖T₀‖ ≤ ‖T‖ := by
      rw [hT₀_back]
      exact (TauCeti.GammaRadonifyingOp.norm_compRight_le _ _).trans <|
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
          fun _ ↦ by simp) (norm_nonneg _)).trans_eq (mul_one _)
    exact le_antisymm hle1 hle2
  have hint_eq : ∫ x : X₀, ‖(L.comp X₀.subtypeL) x‖ ^ 2 ∂γ₀ = ∫ h : X, ‖L h‖ ^ 2 ∂γ :=
    hmp.integral_comp hemb (fun h : X ↦ ‖L h‖ ^ 2)
  exact ⟨T, hT_clm, by rw [hnorm_eq, hT₀_norm, hint_eq]⟩

/-- **Exact Gaussian $\gamma$-radonifying operator**: for any centered inner-regular Gaussian
measure `γ` on a real Banach space `X` and any bounded linear operator `L : X →L[ℝ] Y` into a real
Banach space `Y`, the composition `L ∘L covarianceRKHSEmb γ` belongs to
`TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y`. -/
noncomputable def IsGaussian.toGammaRadonifyingOp (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y) :
    TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) Y :=
  (toGammaRadonifyingOp_exists γ hγ0 L).choose

/-- The underlying bounded linear operator of `IsGaussian.toGammaRadonifyingOp γ hγ0 L` is
`L ∘L covarianceRKHSEmb γ`. -/
@[simp]
theorem IsGaussian.toContinuousLinearMap_toGammaRadonifyingOp (γ : Measure X) [IsGaussian γ]
    [γ.InnerRegular] (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y) :
    (IsGaussian.toGammaRadonifyingOp γ hγ0 L).toContinuousLinearMap =
      L.comp (covarianceRKHSEmb γ) :=
  (toGammaRadonifyingOp_exists γ hγ0 L).choose_spec.1

/-- **Exact Gaussian $\gamma$-radonifying squared-norm identity** (van Neerven, Prop. 8.6):
`‖IsGaussian.toGammaRadonifyingOp γ hγ0 L‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ`. -/
theorem IsGaussian.sq_norm_toGammaRadonifyingOp (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y) :
    ‖IsGaussian.toGammaRadonifyingOp γ hγ0 L‖ ^ 2 = ∫ h, ‖L h‖ ^ 2 ∂γ :=
  (toGammaRadonifyingOp_exists γ hγ0 L).choose_spec.2

/-- **Exact Gaussian $\gamma$-radonifying norm identity**:
`‖IsGaussian.toGammaRadonifyingOp γ hγ0 L‖ = √(∫ h, ‖L h‖ ^ 2 ∂γ)`. -/
theorem IsGaussian.norm_toGammaRadonifyingOp (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (L : X →L[ℝ] Y) :
    ‖IsGaussian.toGammaRadonifyingOp γ hγ0 L‖ = √(∫ h, ‖L h‖ ^ 2 ∂γ) := by
  rw [← IsGaussian.sq_norm_toGammaRadonifyingOp γ hγ0 L, Real.sqrt_sq (norm_nonneg _)]

/-- The canonical Cameron–Martin embedding `covarianceRKHSEmb γ : CovarianceRKHS γ →L[ℝ] X` itself
as an element of `TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) X`. -/
noncomputable def IsGaussian.covarianceRKHSEmbGamma (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) : TauCeti.GammaRadonifyingOp (CovarianceRKHS γ) X :=
  IsGaussian.toGammaRadonifyingOp γ hγ0 (ContinuousLinearMap.id ℝ X)

/-- The underlying bounded linear operator of `IsGaussian.covarianceRKHSEmbGamma γ hγ0` is
`covarianceRKHSEmb γ`. -/
@[simp]
theorem IsGaussian.toContinuousLinearMap_covarianceRKHSEmbGamma (γ : Measure X) [IsGaussian γ]
    [γ.InnerRegular] (hγ0 : ∫ h, h ∂γ = 0) :
    (IsGaussian.covarianceRKHSEmbGamma γ hγ0).toContinuousLinearMap = covarianceRKHSEmb γ := by
  simp [IsGaussian.covarianceRKHSEmbGamma]

/-- Squared $\gamma$-radonifying norm of the canonical Cameron–Martin embedding:
`‖IsGaussian.covarianceRKHSEmbGamma γ hγ0‖ ^ 2 = ∫ h, ‖h‖ ^ 2 ∂γ`. -/
theorem IsGaussian.sq_norm_covarianceRKHSEmbGamma (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) :
    ‖IsGaussian.covarianceRKHSEmbGamma γ hγ0‖ ^ 2 = ∫ h, ‖h‖ ^ 2 ∂γ := by
  simpa [IsGaussian.covarianceRKHSEmbGamma] using
    IsGaussian.sq_norm_toGammaRadonifyingOp γ hγ0 (ContinuousLinearMap.id ℝ X)

/-- `IsGaussian.toGammaRadonifyingOp` sends `0` to `0`. -/
@[simp]
theorem IsGaussian.toGammaRadonifyingOp_zero (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) :
    IsGaussian.toGammaRadonifyingOp γ hγ0 (0 : X →L[ℝ] Y) = 0 := by ext f; simp

/-- `IsGaussian.toGammaRadonifyingOp` is additive in `L`. -/
@[simp]
theorem IsGaussian.toGammaRadonifyingOp_add (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (L₁ L₂ : X →L[ℝ] Y) :
    IsGaussian.toGammaRadonifyingOp γ hγ0 (L₁ + L₂) =
      IsGaussian.toGammaRadonifyingOp γ hγ0 L₁ + IsGaussian.toGammaRadonifyingOp γ hγ0 L₂ := by
  ext f; simp

/-- `IsGaussian.toGammaRadonifyingOp` is homogeneous in `L`. -/
@[simp]
theorem IsGaussian.toGammaRadonifyingOp_smul (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (c : ℝ) (L : X →L[ℝ] Y) :
    IsGaussian.toGammaRadonifyingOp γ hγ0 (c • L) =
      c • IsGaussian.toGammaRadonifyingOp γ hγ0 L := by ext f; simp

/-- Left-ideal compatibility of `IsGaussian.toGammaRadonifyingOp` with bounded linear
post-composition. -/
theorem IsGaussian.toGammaRadonifyingOp_compLeft {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] (γ : Measure X) [IsGaussian γ] [γ.InnerRegular]
    (hγ0 : ∫ h, h ∂γ = 0) (A : Y →L[ℝ] Z) (L : X →L[ℝ] Y) :
    IsGaussian.toGammaRadonifyingOp γ hγ0 (A.comp L) =
      TauCeti.GammaRadonifyingOp.compLeft A (IsGaussian.toGammaRadonifyingOp γ hγ0 L) := by
  ext f; simp

end GaussianGammaGeneral

end ProbabilityTheory
