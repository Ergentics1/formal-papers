module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.RestrictedWeak

/-!
# Averaged Continuous Carleson Kernel and Scale-Truncated Operator

This module constructs the averaged physical-space Carleson kernel and scale-truncated continuous
Carleson operator by averaging over frequency shifts, dyadic scales `k ∈ [-K, K]`, and dilations
`a ∈ [1, 2]`, establishing:

* `phiAuto`, `carlesonPsi`, `avgBaseKernel`: the autocorrelation of `phi`, the nonnegative
  compactly supported frequency profile `carlesonPsi` supported in `[1/8, 7/8]`, and the
  physical-space base kernel `avgBaseKernel` with its Fourier representation
  `avgBaseKernel_eq_fourier`.
* `carlesonKernelK`, `carlesonOpK`, `carlesonMultK`, `carlesonConst`, `carlesonOp`: the
  scale-truncated averaged continuous Carleson operator `carlesonOpK K q f x`, its exact Fourier
  multiplier `carlesonMultK K (q - ξ)` (`carlesonOpK_eq_fourier`), and pointwise convergence
  `carlesonOpK K q f x → carlesonConst * carlesonOp q f x` as `K → ∞` whenever `f, 𝓕 f ∈ L¹(ℝ)`
  (`tendsto_carlesonOpK`).
* `integrable_carlesonOpK_integrand`, `norm_carlesonOpK_le_eLpNorm`: `L^p` integrability and
  uniform pointwise Hölder bounds for `carlesonOpK K q f` (`1 ≤ p ≤ ∞`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Autocorrelation `phiAuto`, Frequency Profile `carlesonPsi`, and Base Kernel -/

/-- The autocorrelation of the mother wave packet `φ`: `phiAuto z = ∫ w, φ(w) * conj(φ(w - z))`. -/
def phiAuto (z : ℝ) : ℂ :=
  ∫ w : ℝ, phi w * star (phi (w - z))

lemma norm_phiAuto_le (z : ℝ) :
    ‖phiAuto z‖ ≤ 2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by
  have h1 : ∀ w : ℝ, ‖phi w * star (phi (w - z))‖ ≤
      (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) *
        bumpWeight 2 0 z w := fun w => by
    rw [norm_mul, norm_star]
    have hp1 := norm_phi_le 2 w
    have hp2 := norm_phi_le 4 (w - z)
    have hbw_w : (1 + |w|) ^ (-(2 : ℕ) : ℝ) = bumpWeight 2 0 0 w := by
      simp [bumpWeight_def]
    have hbw_wz : (1 + |w - z|) ^ (-(4 : ℕ) : ℝ) = bumpWeight 2 0 z w * bumpWeight 2 0 z w := by
      have h4 : bumpWeight (2 + 2) 0 z w = bumpWeight 2 0 z w * bumpWeight 2 0 z w :=
        bumpWeight_mul_add 2 2 0 z w
      simpa [bumpWeight_def] using h4
    rw [hbw_w] at hp1
    rw [hbw_wz] at hp2
    have htri : bumpWeight 2 0 0 w * bumpWeight 2 0 z w ≤ bumpWeight 2 0 0 z := by
      have hcomm : bumpWeight 2 0 z 0 = bumpWeight 2 0 0 z := by
        simp [bumpWeight_def]
      simpa only [hcomm] using bumpWeight_triangle 2 (le_rfl : (0 : ℤ) ≤ 0) z 0 w
    have hnn1 : 0 ≤ phiDecayConst 2 * bumpWeight 2 0 0 w :=
      mul_nonneg (phiDecayConst_pos 2).le (bumpWeight_pos 2 0 0 w).le
    calc ‖phi w‖ * ‖phi (w - z)‖
        ≤ (phiDecayConst 2 * bumpWeight 2 0 0 w) *
            (phiDecayConst 4 * (bumpWeight 2 0 z w * bumpWeight 2 0 z w)) :=
          mul_le_mul hp1 hp2 (norm_nonneg _) hnn1
      _ = phiDecayConst 2 * phiDecayConst 4 *
            (bumpWeight 2 0 0 w * bumpWeight 2 0 z w) * bumpWeight 2 0 z w := by ring
      _ ≤ phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z * bumpWeight 2 0 z w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htri
              (mul_nonneg (phiDecayConst_pos 2).le (phiDecayConst_pos 4).le))
            (bumpWeight_pos 2 0 z w).le
  have hint_rhs : Integrable (fun w : ℝ =>
      (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) * bumpWeight 2 0 z w) volume :=
    (integrable_bumpWeight (N := 2) le_rfl 0 z).const_mul _
  have hcont : Continuous (fun w : ℝ => phi w * star (phi (w - z))) :=
    phi.continuous.mul
      (continuous_star.comp (phi.continuous.comp (continuous_id.sub continuous_const)))
  have hint_lhs : Integrable (fun w : ℝ => ‖phi w * star (phi (w - z))‖) volume :=
    hint_rhs.mono' hcont.norm.aestronglyMeasurable
      (.of_forall fun w => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h1 w)
  calc ‖phiAuto z‖
      ≤ ∫ w : ℝ, ‖phi w * star (phi (w - z))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ w : ℝ, (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) *
          bumpWeight 2 0 z w := integral_mono hint_lhs hint_rhs h1
    _ = (phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) * (2 * (2 : ℝ) ^ (0 : ℤ)) := by
          rw [integral_const_mul, integral_bumpWeight_two]
    _ = 2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by norm_num; ring

lemma phiAuto_eq_fourierInv (z : ℝ) :
    phiAuto z =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * z) * Complex.I) * ((carlesonBump ξ ^ 2 : ℝ) : ℂ) := by
  have hconj : ∀ w : ℝ, star (phi (w - z)) =
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * z) * Complex.I) *
        Complex.exp (↑(-2 * π * (w * ξ)) * Complex.I) * star (phiHat ξ) := fun w => by
    rw [phi_apply_eq_fourierInv (w - z), Complex.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    dsimp only
    rw [map_mul, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add]
    congr 2
    push_cast; ring
  have hfub : Integrable (Function.uncurry fun w ξ : ℝ =>
      phi w * (Complex.exp (↑(2 * π * ξ * z) * Complex.I) *
        Complex.exp (↑(-2 * π * (w * ξ)) * Complex.I) * star (phiHat ξ)))
      (volume.prod volume) := by
    have hprod : Integrable (Function.uncurry fun w ξ : ℝ => ‖phi w‖ * ‖phiHat ξ‖)
        (volume.prod volume) :=
      (phi.integrable.norm).mul_prod (phiHat.integrable.norm)
    have hcont : Continuous (Function.uncurry fun w ξ : ℝ =>
        phi w * (Complex.exp (↑(2 * π * ξ * z) * Complex.I) *
          Complex.exp (↑(-2 * π * (w * ξ)) * Complex.I) * star (phiHat ξ))) := by
      unfold Function.uncurry
      fun_prop
    refine hprod.mono' hcont.aestronglyMeasurable (.of_forall fun ⟨w, ξ⟩ => ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_star,
      mul_one, one_mul, le_rfl]
  calc phiAuto z
      = ∫ w : ℝ, ∫ ξ : ℝ, phi w * (Complex.exp (↑(2 * π * ξ * z) * Complex.I) *
          Complex.exp (↑(-2 * π * (w * ξ)) * Complex.I) * star (phiHat ξ)) := by
        rw [phiAuto]
        refine integral_congr_ae (.of_forall fun w => ?_)
        dsimp only
        rw [hconj w, ← integral_const_mul]
    _ = ∫ ξ : ℝ, ∫ w : ℝ, phi w * (Complex.exp (↑(2 * π * ξ * z) * Complex.I) *
          Complex.exp (↑(-2 * π * (w * ξ)) * Complex.I) * star (phiHat ξ)) :=
        integral_integral_swap hfub
    _ = ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * z) * Complex.I) * star (phiHat ξ) *
          𝓕 (phi : ℝ → ℂ) ξ := by
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        dsimp only
        rw [Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun w => ?_)
        dsimp only
        simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm w ξ]
        ring
    _ = ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * z) * Complex.I) * ((carlesonBump ξ ^ 2 : ℝ) : ℂ) := by
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        dsimp only
        rw [fourier_phi_apply, phiHat_apply, Complex.star_def, Complex.conj_ofReal, sq]
        push_cast; ring

lemma continuous_phiAuto : Continuous phiAuto := by
  have hEq : phiAuto = fun z : ℝ =>
      ∫ ξ : ℝ, Complex.exp (↑(2 * π * ξ * z) * Complex.I) * ((carlesonBump ξ ^ 2 : ℝ) : ℂ) :=
    funext phiAuto_eq_fourierInv
  rw [hEq]
  refine continuous_of_dominated (bound := fun ξ => ‖phiHat ξ‖) ?_ ?_ phiHat.integrable.norm ?_
  · intro z
    exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp (carlesonBump.continuous.pow 2))).aestronglyMeasurable
  · intro z
    refine .of_forall fun ξ => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), phiHat_apply, Complex.norm_real,
      Real.norm_of_nonneg carlesonBump.nonneg]
    nlinarith [carlesonBump.nonneg (x := ξ), carlesonBump.le_one (x := ξ)]
  · refine .of_forall fun ξ => ?_
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).mul continuous_const

lemma integrable_phiAuto : Integrable phiAuto volume := by
  refine ((integrable_bumpWeight (N := 2) le_rfl 0 0).const_mul
    (2 * phiDecayConst 2 * phiDecayConst 4)).mono' continuous_phiAuto.aestronglyMeasurable
    (.of_forall fun z => norm_phiAuto_le z)

/-- The nonnegative compactly supported frequency profile arising from averaging the frequency
shift `η` over one dyadic period. -/
def carlesonPsi (r : ℝ) : ℝ :=
  ∫ v in Set.Ico (1 / 2 : ℝ) 1, (carlesonBump (v - 1 / 4 - r)) ^ 2

lemma carlesonPsi_nonneg (r : ℝ) : 0 ≤ carlesonPsi r :=
  setIntegral_nonneg measurableSet_Ico fun _ _ => sq_nonneg _

lemma carlesonPsi_le_half (r : ℝ) : carlesonPsi r ≤ 1 / 2 := by
  have hint : IntegrableOn (fun v : ℝ => (carlesonBump (v - 1 / 4 - r)) ^ 2)
      (Set.Ico (1 / 2 : ℝ) 1) volume :=
    ((carlesonBump.continuous.comp ((continuous_id.sub continuous_const).sub
      continuous_const)).pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  calc carlesonPsi r
      ≤ ∫ _v in Set.Ico (1 / 2 : ℝ) 1, (1 : ℝ) := by
        refine setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ico
          fun v _ => ?_
        have h1 := carlesonBump.nonneg (x := v - 1 / 4 - r)
        have h2 := carlesonBump.le_one (x := v - 1 / 4 - r)
        nlinarith
    _ = 1 / 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num

lemma carlesonBump_eq_zero_of_abs_ge {ξ : ℝ} (hξ : 1 / 8 ≤ |ξ|) : carlesonBump ξ = 0 :=
  Complex.ofReal_eq_zero.mp (by rw [← phiHat_apply]; exact phiHat_eq_zero_of_abs_ge hξ)

lemma carlesonBump_eq_one_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 1 / 16) : carlesonBump ξ = 1 :=
  Complex.ofReal_eq_one.mp (by rw [← phiHat_apply]; exact phiHat_eq_one_of_abs_le hξ)

lemma carlesonPsi_eq_zero_of_le {r : ℝ} (hr : r ≤ 1 / 8) : carlesonPsi r = 0 := by
  rw [carlesonPsi]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hdist : 1 / 8 ≤ |v - 1 / 4 - r| := by
    rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.1]
  rw [carlesonBump_eq_zero_of_abs_ge hdist, zero_pow two_ne_zero]

lemma carlesonPsi_eq_zero_of_ge {r : ℝ} (hr : 7 / 8 ≤ r) : carlesonPsi r = 0 := by
  rw [carlesonPsi]
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hdist : 1 / 8 ≤ |v - 1 / 4 - r| := by
    rw [abs_of_neg (by linarith [hv.2])]; linarith [hv.2]
  rw [carlesonBump_eq_zero_of_abs_ge hdist, zero_pow two_ne_zero]

lemma carlesonPsi_ge_of_mem {r : ℝ} (hr1 : 3 / 8 ≤ r) (hr2 : r ≤ 5 / 8) :
    1 / 8 ≤ carlesonPsi r := by
  let J : Set ℝ := Set.Icc (r + 1 / 4 - 1 / 16) (r + 1 / 4 + 1 / 16)
  have hJ_sub : J ⊆ Set.Ico (1 / 2 : ℝ) 1 := fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hint : IntegrableOn (fun v : ℝ => (carlesonBump (v - 1 / 4 - r)) ^ 2)
      (Set.Ico (1 / 2 : ℝ) 1) volume :=
    ((carlesonBump.continuous.comp ((continuous_id.sub continuous_const).sub
      continuous_const)).pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hJ_eq : ∫ v in J, (carlesonBump (v - 1 / 4 - r)) ^ 2 = 1 / 8 := by
    have h1 : Set.EqOn (fun v : ℝ => (carlesonBump (v - 1 / 4 - r)) ^ 2) (fun _ => (1 : ℝ)) J := by
      intro v hv
      have hcb : carlesonBump (v - 1 / 4 - r) = 1 :=
        carlesonBump_eq_one_of_abs_le (abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      dsimp only
      rw [hcb, one_pow]
    rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← hJ_eq, carlesonPsi]
  exact setIntegral_mono_set hint (.of_forall fun _ => sq_nonneg _) hJ_sub.eventuallySubset

lemma continuous_carlesonPsi : Continuous carlesonPsi := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · intro r
    exact ((carlesonBump.continuous.comp ((continuous_id.sub continuous_const).sub
      continuous_const)).pow 2).aestronglyMeasurable
  · intro r
    refine .of_forall fun v => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := carlesonBump.nonneg (x := v - 1 / 4 - r)
    have h2 := carlesonBump.le_one (x := v - 1 / 4 - r)
    nlinarith
  · refine .of_forall fun v => ?_
    exact (carlesonBump.continuous.comp (continuous_const.sub continuous_id)).pow 2

lemma integrable_carlesonPsi : Integrable carlesonPsi volume := by
  have hsupp : Function.support carlesonPsi ⊆ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) := by
    intro r hr
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · exact hr (carlesonPsi_eq_zero_of_le h1.le)
    · exact hr (carlesonPsi_eq_zero_of_ge h2.le)
  exact continuous_carlesonPsi.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

/-- The physical-space base kernel obtained after spatial and frequency translation averaging. -/
def avgBaseKernel (z : ℝ) : ℂ :=
  (∫ v in Set.Ico (1 / 2 : ℝ) 1, Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I)) *
    phiAuto z

lemma continuous_avgBaseKernel : Continuous avgBaseKernel := by
  refine Continuous.mul ?_ continuous_phiAuto
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · intro z
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)).aestronglyMeasurable
  · intro z
    exact .of_forall fun v => by rw [Complex.norm_exp_ofReal_mul_I]
  · exact .of_forall fun v =>
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)

lemma norm_avgBaseKernel_le (z : ℝ) :
    ‖avgBaseKernel z‖ ≤ phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by
  rw [avgBaseKernel, norm_mul]
  have hint_exp : ‖∫ v in Set.Ico (1 / 2 : ℝ) 1,
      Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I)‖ ≤ 1 / 2 := by
    calc ‖∫ v in Set.Ico (1 / 2 : ℝ) 1,
            Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I)‖
        ≤ ∫ v in Set.Ico (1 / 2 : ℝ) 1,
            ‖Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ _v in Set.Ico (1 / 2 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ico fun v _ => ?_
          exact Complex.norm_exp_ofReal_mul_I _
      _ = 1 / 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ico,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
  calc ‖∫ v in Set.Ico (1 / 2 : ℝ) 1,
          Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I)‖ * ‖phiAuto z‖
      ≤ (1 / 2) * (2 * phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z) :=
        mul_le_mul hint_exp (norm_phiAuto_le z) (norm_nonneg _) (by norm_num)
    _ = phiDecayConst 2 * phiDecayConst 4 * bumpWeight 2 0 0 z := by ring

lemma integrable_avgBaseKernel : Integrable avgBaseKernel volume :=
  ((integrable_bumpWeight (N := 2) le_rfl 0 0).const_mul
    (phiDecayConst 2 * phiDecayConst 4)).mono' continuous_avgBaseKernel.aestronglyMeasurable
    (.of_forall norm_avgBaseKernel_le)

/-- Exact Fourier representation of `avgBaseKernel` in terms of `carlesonPsi`. -/
lemma avgBaseKernel_eq_fourier (z : ℝ) :
    avgBaseKernel z =
      ∫ s : ℝ, Complex.exp (↑(-2 * π * s * z) * Complex.I) * (carlesonPsi s : ℂ) := by
  have hfub : Integrable (Function.uncurry fun v s : ℝ =>
      Complex.exp (↑(-2 * π * s * z) * Complex.I) *
        (((carlesonBump (v - 1 / 4 - s)) ^ 2 : ℝ) : ℂ))
      ((volume.restrict (Set.Ico (1 / 2 : ℝ) 1)).prod volume) := by
    have hcont : Continuous (Function.uncurry fun v s : ℝ =>
        Complex.exp (↑(-2 * π * s * z) * Complex.I) *
          (((carlesonBump (v - 1 / 4 - s)) ^ 2 : ℝ) : ℂ)) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_snd).mul continuous_const)).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          ((carlesonBump.continuous.comp
            ((continuous_fst.sub continuous_const).sub continuous_snd)).pow 2))
    have hsupp : ∀ v ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ s : ℝ, s ∉ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) →
        carlesonBump (v - 1 / 4 - s) = 0 := fun v hv s hs => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      refine carlesonBump_eq_zero_of_abs_ge ?_
      rcases hs with h1 | h2
      · rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.1]
      · rw [abs_of_neg (by linarith [hv.2])]; linarith [hv.2]
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ico (1 / 2 : ℝ) 1)) :=
      integrableOn_const (by simp)
    have h2 : Integrable ((Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)))
        volume :=
      (integrableOn_const (by simp) :
        IntegrableOn (fun _ : ℝ => (1 : ℝ))
          (Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)) volume).integrable_indicator
        measurableSet_Icc
    have hdom : Integrable (Function.uncurry fun (_v s : ℝ) =>
        (Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)).indicator (fun _ => (1 : ℝ)) s)
        ((volume.restrict (Set.Ico (1 / 2 : ℝ) 1)).prod volume) := by
      convert h1.mul_prod h2 using 1
      ext ⟨v, s⟩
      simp [Function.uncurry]
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ico (1 / 2 : ℝ) 1)).prod volume),
        p.1 ∈ Set.Ico (1 / 2 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
    filter_upwards [hae] with ⟨v, s⟩ hv
    simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hs : s ∈ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)
    · simp only [Set.indicator_of_mem hs]
      have h1 := carlesonBump.nonneg (x := v - 1 / 4 - s)
      have h2 := carlesonBump.le_one (x := v - 1 / 4 - s)
      nlinarith
    · simp only [Set.indicator_of_notMem hs, hsupp v hv s hs, sq, mul_zero, le_rfl]
  have hinner : ∀ v : ℝ,
      Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I) * phiAuto z =
        ∫ s : ℝ, Complex.exp (↑(-2 * π * s * z) * Complex.I) *
          (((carlesonBump (v - 1 / 4 - s)) ^ 2 : ℝ) : ℂ) := fun v => by
    rw [phiAuto_eq_fourierInv z, ← integral_const_mul]
    have hsub := MeasureTheory.integral_sub_left_eq_self (μ := volume)
      (fun s : ℝ => Complex.exp (↑(-2 * π * s * z) * Complex.I) *
        (((carlesonBump (v - 1 / 4 - s)) ^ 2 : ℝ) : ℂ)) (v - 1 / 4)
    rw [← hsub]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    simp only [sub_sub_cancel]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  calc avgBaseKernel z
      = ∫ v in Set.Ico (1 / 2 : ℝ) 1,
          Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I) * phiAuto z := by
        rw [avgBaseKernel, ← integral_mul_const]
    _ = ∫ v in Set.Ico (1 / 2 : ℝ) 1, ∫ s : ℝ,
          Complex.exp (↑(-2 * π * s * z) * Complex.I) *
            (((carlesonBump (v - 1 / 4 - s)) ^ 2 : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ico fun v _ => hinner v
    _ = ∫ s : ℝ, ∫ v in Set.Ico (1 / 2 : ℝ) 1,
          Complex.exp (↑(-2 * π * s * z) * Complex.I) *
            (((carlesonBump (v - 1 / 4 - s)) ^ 2 : ℝ) : ℂ) :=
        integral_integral_swap hfub
    _ = ∫ s : ℝ, Complex.exp (↑(-2 * π * s * z) * Complex.I) * (carlesonPsi s : ℂ) := by
        refine integral_congr_ae (.of_forall fun s => ?_)
        dsimp only
        rw [integral_const_mul, carlesonPsi]
        congr 1
        exact integral_ofReal

/-! ### 2. Scale-Truncated Continuous Carleson Operator `carlesonOpK` and Its Fourier Limit -/

/-- The scale-truncated physical-space kernel obtained by averaging `avgBaseKernel` over dyadic
scales `k ∈ [-K, K]` and dilations `a ∈ [1, 2]`. -/
def carlesonKernelK (K : ℕ) (z : ℝ) : ℂ :=
  ∫ a in Set.Icc (1 : ℝ) 2,
    ((a⁻¹ : ℝ) : ℂ) *
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))

/-- Explicit decay constant for `carlesonKernelK K`. -/
def carlesonKernelConst (K : ℕ) : ℝ :=
  (2 * K + 1 : ℝ) * (2 : ℝ) ^ K * (2 * (2 : ℝ) ^ K) ^ 2 * phiDecayConst 2 * phiDecayConst 4

lemma carlesonKernelConst_pos (K : ℕ) : 0 < carlesonKernelConst K := by
  unfold carlesonKernelConst
  positivity [phiDecayConst_pos 2, phiDecayConst_pos 4]

lemma norm_carlesonKernelK_integrand_le (K : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (1 : ℝ) 2) (z : ℝ) :
    ‖((a⁻¹ : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖ ≤
      carlesonKernelConst K * bumpWeight 2 0 0 z := by
  have ha1 : 1 ≤ a := ha.1
  have ha2 : a ≤ 2 := ha.2
  have ha_pos : 0 < a := by linarith
  have hM_ge : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ K := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith
  have hterm : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ‖(((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖ ≤
        (2 : ℝ) ^ K * (2 * (2 : ℝ) ^ K) ^ 2 * phiDecayConst 2 * phiDecayConst 4 *
          bumpWeight 2 0 0 z := fun k hk => by
    rw [Finset.mem_Icc] at hk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
    have hs_pos : 0 < a * (2 : ℝ) ^ k := mul_pos ha_pos h2k_pos
    have hs_le : a * (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
      have hzk : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (K : ℤ) := zpow_le_zpow_right₀ one_le_two hk.2
      rw [zpow_natCast] at hzk
      nlinarith
    have hs_inv_le : (a * (2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ) ^ K := by
      have hzk : (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ k := zpow_le_zpow_right₀ one_le_two hk.1
      rw [zpow_neg, zpow_natCast] at hzk
      have hprod : ((2 : ℝ) ^ K)⁻¹ ≤ a * (2 : ℝ) ^ k := by nlinarith
      calc (a * (2 : ℝ) ^ k)⁻¹ ≤ (((2 : ℝ) ^ K)⁻¹)⁻¹ :=
            inv_anti₀ (by positivity) hprod
        _ = (2 : ℝ) ^ K := inv_inv _
    have hbw : bumpWeight 2 0 0 (z / (a * (2 : ℝ) ^ k)) ≤
        (2 * (2 : ℝ) ^ K) ^ 2 * bumpWeight 2 0 0 z := by
      simp only [bumpWeight_def, sub_zero, zpow_zero, div_one, Nat.cast_ofNat]
      rw [abs_div, abs_of_pos hs_pos]
      have h1 : (1 + |z|) / (2 * (2 : ℝ) ^ K) ≤ 1 + |z| / (a * (2 : ℝ) ^ k) := by
        have hdiv : |z| / (2 * (2 : ℝ) ^ K) ≤ |z| / (a * (2 : ℝ) ^ k) :=
          div_le_div_of_nonneg_left (abs_nonneg z) hs_pos hs_le
        have h1M : 1 / (2 * (2 : ℝ) ^ K) ≤ 1 := div_le_one_of_le₀ hM_ge (by positivity)
        rw [add_div]; linarith
      have hposL : 0 < (1 + |z|) / (2 * (2 : ℝ) ^ K) := by positivity
      have hr : (1 + |z| / (a * (2 : ℝ) ^ k)) ^ (-(2 : ℝ)) ≤
          ((1 + |z|) / (2 * (2 : ℝ) ^ K)) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hposL h1 (by norm_num)
      refine hr.trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_neg (by positivity), div_inv_eq_mul, mul_comm]
      norm_cast
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    calc (a * (2 : ℝ) ^ k)⁻¹ * ‖avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖
        ≤ (2 : ℝ) ^ K * (phiDecayConst 2 * phiDecayConst 4 *
            bumpWeight 2 0 0 (z / (a * (2 : ℝ) ^ k))) :=
          mul_le_mul hs_inv_le (norm_avgBaseKernel_le _) (norm_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ K * (phiDecayConst 2 * phiDecayConst 4 *
            ((2 * (2 : ℝ) ^ K) ^ 2 * bumpWeight 2 0 0 z)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hbw
              (mul_nonneg (phiDecayConst_pos 2).le (phiDecayConst_pos 4).le))
            (by positivity)
      _ = (2 : ℝ) ^ K * (2 * (2 : ℝ) ^ K) ^ 2 * phiDecayConst 2 * phiDecayConst 4 *
            bumpWeight 2 0 0 z := by ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
  have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  have hsum : ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖ ≤
      carlesonKernelConst K * bumpWeight 2 0 0 z := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    have hcard : (((K : ℤ) + 1 - -(K : ℤ)).toNat : ℝ) = (2 * K + 1 : ℝ) := by
      have h1 : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by omega
      rw [h1, Int.toNat_natCast]; push_cast; ring
    rw [hcard, carlesonKernelConst]; ring
  calc a⁻¹ * ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖
      ≤ 1 * (carlesonKernelConst K * bumpWeight 2 0 0 z) :=
        mul_le_mul ha_inv hsum (norm_nonneg _) zero_le_one
    _ = carlesonKernelConst K * bumpWeight 2 0 0 z := one_mul _

lemma norm_carlesonKernelK_le (K : ℕ) (z : ℝ) :
    ‖carlesonKernelK K z‖ ≤ carlesonKernelConst K * bumpWeight 2 0 0 z := by
  calc ‖carlesonKernelK K z‖
      ≤ ∫ a in Set.Icc (1 : ℝ) 2, ‖((a⁻¹ : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _a in Set.Icc (1 : ℝ) 2, (carlesonKernelConst K * bumpWeight 2 0 0 z) := by
        have hcont : ContinuousOn (fun a : ℝ => ‖((a⁻¹ : ℝ) : ℂ) *
            ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
              (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k))‖)
            (Set.Icc (1 : ℝ) 2) := by
          refine ContinuousOn.norm (ContinuousOn.mul ?_ (continuousOn_finsetSum _ fun k _ => ?_))
          · exact Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_inv₀.mono fun a ha => ne_of_gt (by linarith [ha.1]))
          · refine ContinuousOn.mul ?_ ?_
            · exact Complex.continuous_ofReal.comp_continuousOn
                ((continuousOn_id.mul continuousOn_const).inv₀ fun a ha =>
                  mul_ne_zero (by dsimp; linarith [ha.1]) (two_zpow_pos k).ne')
            · exact continuous_avgBaseKernel.comp_continuousOn
                (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun a ha =>
                  mul_ne_zero (by dsimp; linarith [ha.1]) (two_zpow_pos k).ne')
        exact setIntegral_mono_on hcont.integrableOn_Icc (integrableOn_const (by simp))
          measurableSet_Icc fun a ha => norm_carlesonKernelK_integrand_le K ha z
    _ = carlesonKernelConst K * bumpWeight 2 0 0 z := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by norm_num)]
        norm_num

lemma continuous_carlesonKernelK (K : ℕ) : Continuous (carlesonKernelK K) := by
  refine continuous_of_dominated (bound := fun _ : ℝ => carlesonKernelConst K) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · intro z
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    refine ContinuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_inv₀.mono fun a ha => ne_of_gt (by linarith [ha.1])))
      (continuousOn_finsetSum _ fun k _ => ContinuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuousOn_id.mul continuousOn_const).inv₀ fun a ha =>
            mul_ne_zero (by dsimp; linarith [ha.1]) (two_zpow_pos k).ne'))
        (continuous_avgBaseKernel.comp_continuousOn
          (continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun a ha =>
            mul_ne_zero (by dsimp; linarith [ha.1]) (two_zpow_pos k).ne')))
  · intro z
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    exact (norm_carlesonKernelK_integrand_le K ha z).trans
      (mul_le_of_le_one_right (carlesonKernelConst_pos K).le (bumpWeight_le_one 2 0 0 z))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    refine continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_avgBaseKernel.comp (continuous_id.div_const _)))

lemma integrable_carlesonKernelK (K : ℕ) : Integrable (carlesonKernelK K) volume :=
  ((integrable_bumpWeight (N := 2) le_rfl 0 0).const_mul (carlesonKernelConst K)).mono'
    (continuous_carlesonKernelK K).aestronglyMeasurable (.of_forall (norm_carlesonKernelK_le K))

lemma memLp_carlesonKernelK (K : ℕ) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    MemLp (carlesonKernelK K) q volume := by
  by_cases hq_top : q = ⊤
  · subst hq_top
    refine memLp_top_of_bound (continuous_carlesonKernelK K).aestronglyMeasurable
      (carlesonKernelConst K) (.of_forall fun z => ?_)
    exact (norm_carlesonKernelK_le K z).trans
      (mul_le_of_le_one_right (carlesonKernelConst_pos K).le (bumpWeight_le_one 2 0 0 z))
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hq_ge : 1 ≤ q.toReal := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hq_top hq
    have hq_pos : 0 < q.toReal := by linarith
    rw [memLp_iff,
      eLpNorm_eq_eLpNorm' hq0 hq_top (continuous_carlesonKernelK K).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    have hint_rpow : Integrable (fun z : ℝ => ‖carlesonKernelK K z‖ ^ q.toReal) volume := by
      refine ((integrable_bumpWeight (N := 2) le_rfl 0 0).const_mul
        ((carlesonKernelConst K) ^ q.toReal)).mono'
        ((continuous_carlesonKernelK K).norm.rpow_const fun _ =>
          Or.inr hq_pos.le).aestronglyMeasurable
        (.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖carlesonKernelK K z‖ ^ q.toReal
          ≤ (carlesonKernelConst K * bumpWeight 2 0 0 z) ^ q.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (norm_carlesonKernelK_le K z) hq_pos.le
        _ = (carlesonKernelConst K) ^ q.toReal * (bumpWeight 2 0 0 z) ^ q.toReal :=
            Real.mul_rpow (carlesonKernelConst_pos K).le (bumpWeight_pos 2 0 0 z).le
        _ ≤ (carlesonKernelConst K) ^ q.toReal * bumpWeight 2 0 0 z :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_self_of_le_one (bumpWeight_pos 2 0 0 z).le
                (bumpWeight_le_one 2 0 0 z) hq_ge)
              (Real.rpow_nonneg (carlesonKernelConst_pos K).le _)
    have hlin : (∫⁻ z : ℝ, ‖carlesonKernelK K z‖ₑ ^ q.toReal) =
        ∫⁻ z : ℝ, ENNReal.ofReal (‖carlesonKernelK K z‖ ^ q.toReal) := by
      refine lintegral_congr fun z => ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
    rw [hlin]
    exact (hasFiniteIntegral_iff_ofReal (.of_forall fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _)).mp hint_rpow.hasFiniteIntegral |>.ne

/-- The scale-truncated continuous Carleson operator at frequency `q : ℝ`. -/
def carlesonOpK (K : ℕ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t : ℝ, f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))

/-- The scale-truncated real Fourier multiplier `m_K(t)` for `carlesonOpK K q`. -/
def carlesonMultK (K : ℕ) (t : ℝ) : ℝ :=
  ∫ a in Set.Icc (1 : ℝ) 2, a⁻¹ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
    carlesonPsi (a * (2 : ℝ) ^ k * t)

/-- The strictly positive normalization constant of the averaged Carleson multiplier. -/
def carlesonConst : ℝ :=
  ∫ r in Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), carlesonPsi r * r⁻¹

/-- The continuous Carleson operator `C_q f(x) = ∫_{ξ ≤ q} e^{2π i ξ x} f̂(ξ) dξ`. -/
def carlesonOp (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ ξ in Set.Iic q, Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ

lemma carlesonConst_pos : 0 < carlesonConst := by
  have hcont : ContinuousOn (fun r : ℝ => carlesonPsi r * r⁻¹) (Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)) :=
    continuous_carlesonPsi.continuousOn.mul
      (continuousOn_inv₀.mono fun r hr => ne_of_gt (by linarith [hr.1]))
  have hsub : Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ) ⊆ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hlow : (1 / 28 : ℝ) ≤ ∫ r in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), carlesonPsi r * r⁻¹ := by
    calc (1 / 28 : ℝ)
        = ∫ _r in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), ((1 / 8 : ℝ) * (8 / 7 : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          norm_num
      _ ≤ ∫ r in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), carlesonPsi r * r⁻¹ := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (hcont.mono hsub).integrableOn_Icc measurableSet_Icc fun r hr => ?_
          have h1 : 1 / 8 ≤ carlesonPsi r := carlesonPsi_ge_of_mem hr.1 hr.2
          have h2 : 8 / 7 ≤ r⁻¹ := by
            rw [show (8 / 7 : ℝ) = (7 / 8 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ (by linarith [hr.1]) (by linarith [hr.2])
          exact mul_le_mul h1 h2 (by norm_num) (carlesonPsi_nonneg r)
  have hmono : ∫ r in Set.Icc (3 / 8 : ℝ) (5 / 8 : ℝ), carlesonPsi r * r⁻¹ ≤ carlesonConst :=
    setIntegral_mono_set hcont.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          exact mul_nonneg (carlesonPsi_nonneg r) (inv_nonneg.mpr (by linarith [hr.1])))
      hsub.eventuallySubset
  linarith

lemma carlesonMultK_nonneg (K : ℕ) (t : ℝ) : 0 ≤ carlesonMultK K t :=
  setIntegral_nonneg measurableSet_Icc fun a ha =>
    mul_nonneg (inv_nonneg.mpr (by linarith [ha.1]))
      (Finset.sum_nonneg fun _ _ => carlesonPsi_nonneg _)

lemma carlesonMultK_eq_zero_of_nonpos (K : ℕ) {t : ℝ} (ht : t ≤ 0) : carlesonMultK K t = 0 := by
  rw [carlesonMultK]
  refine setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
  have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * t) = 0 := by
    refine Finset.sum_eq_zero fun k _ => carlesonPsi_eq_zero_of_le ?_
    have hnonpos : a * (2 : ℝ) ^ k * t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [ha.1]) (two_zpow_pos k).le) ht
    linarith
  rw [hsum, mul_zero]

lemma carlesonMultK_eq_intervalIntegral_pos (K : ℕ) {t : ℝ} (ht : 0 < t) :
    carlesonMultK K t =
      ∫ r in ((2 : ℝ) ^ (-(K : ℤ)) * t)..((2 : ℝ) ^ ((K : ℤ) + 1) * t), carlesonPsi r * r⁻¹ := by
  have hterm_cont : ∀ k : ℤ, ContinuousOn (fun a : ℝ => a⁻¹ * carlesonPsi (a * (2 : ℝ) ^ k * t))
      (Set.Icc (1 : ℝ) 2) := fun k =>
    (continuousOn_inv₀.mono fun a ha => ne_of_gt (by linarith [ha.1])).mul
      (continuous_carlesonPsi.comp
        ((continuous_id.mul continuous_const).mul continuous_const)).continuousOn
  have hswap : carlesonMultK K t =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ∫ a in Set.Icc (1 : ℝ) 2, a⁻¹ * carlesonPsi (a * (2 : ℝ) ^ k * t) := by
    rw [carlesonMultK]
    have hmul : (fun a : ℝ => a⁻¹ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        carlesonPsi (a * (2 : ℝ) ^ k * t)) =
        fun a : ℝ => ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          a⁻¹ * carlesonPsi (a * (2 : ℝ) ^ k * t) := by
      ext a; rw [Finset.mul_sum]
    rw [hmul, integral_finsetSum _ fun k _ => (hterm_cont k).integrableOn_Icc]
  have hscale : ∀ k : ℤ,
      ∫ a in Set.Icc (1 : ℝ) 2, a⁻¹ * carlesonPsi (a * (2 : ℝ) ^ k * t) =
        ∫ r in ((2 : ℝ) ^ k * t)..((2 : ℝ) ^ (k + 1) * t), carlesonPsi r * r⁻¹ := fun k => by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    set c : ℝ := (2 : ℝ) ^ k * t
    have hc_pos : 0 < c := mul_pos (two_zpow_pos k) ht
    have hrew : (fun a : ℝ => a⁻¹ * carlesonPsi (a * (2 : ℝ) ^ k * t)) =
        fun a : ℝ => c * (carlesonPsi (c * a) * (c * a)⁻¹) := by
      ext a
      by_cases ha : a = 0
      · simp [ha]
      · have harg : a * (2 : ℝ) ^ k * t = c * a := by simp only [c]; ring
        rw [harg]
        field_simp [hc_pos.ne', ha]
    rw [hrew, intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_mul_left (f := fun r => carlesonPsi r * r⁻¹)]
    congr 1
    · rw [mul_one]
    · simp only [c]
      rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      ring
  rw [hswap]
  have hsum_eq : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ∫ a in Set.Icc (1 : ℝ) 2, a⁻¹ * carlesonPsi (a * (2 : ℝ) ^ k * t) =
      ∑ j ∈ Finset.range (2 * K + 1),
        ∫ r in ((2 : ℝ) ^ ((j : ℤ) - (K : ℤ)) * t)..((2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - (K : ℤ)) * t),
          carlesonPsi r * r⁻¹ := by
    refine Finset.sum_nbij (fun k => (k + (K : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; dsimp only at heq; omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨(j : ℤ) - (K : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr (by omega)), ?_⟩
      dsimp only; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [hscale k]
      have h1 : (((k + (K : ℤ)).toNat : ℤ) - (K : ℤ)) = k := by omega
      have h2 : ((((k + (K : ℤ)).toNat + 1 : ℕ) : ℤ) - (K : ℤ)) = k + 1 := by omega
      rw [h1, h2]
  rw [hsum_eq]
  have htele := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun r => carlesonPsi r * r⁻¹) (μ := volume)
    (a := fun j : ℕ => (2 : ℝ) ^ ((j : ℤ) - (K : ℤ)) * t) (n := 2 * K + 1) fun j _ => by
      have ha_pos : 0 < (2 : ℝ) ^ ((j : ℤ) - (K : ℤ)) * t := mul_pos (two_zpow_pos _) ht
      have hle : (2 : ℝ) ^ ((j : ℤ) - (K : ℤ)) * t ≤
          (2 : ℝ) ^ (((j + 1 : ℕ) : ℤ) - (K : ℤ)) * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht.le
        exact zpow_le_zpow_right₀ one_le_two (by omega)
      refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
      exact continuous_carlesonPsi.continuousOn.mul
        (continuousOn_inv₀.mono fun r hr => ne_of_gt (by linarith [hr.1]))
  rw [htele]
  congr 1
  · simp
  · congr 2; push_cast; ring

lemma carlesonMultK_le_carlesonConst (K : ℕ) (t : ℝ) : carlesonMultK K t ≤ carlesonConst := by
  by_cases ht : t ≤ 0
  · rw [carlesonMultK_eq_zero_of_nonpos K ht]; exact carlesonConst_pos.le
  · push Not at ht
    rw [carlesonMultK_eq_intervalIntegral_pos K ht]
    set a := (2 : ℝ) ^ (-(K : ℤ)) * t
    set b := (2 : ℝ) ^ ((K : ℤ) + 1) * t
    have hab : a ≤ b := mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ one_le_two (by omega)) ht.le
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have ha_pos : 0 < a := mul_pos (two_zpow_pos _) ht
    have hcont_ab : ContinuousOn (fun r : ℝ => carlesonPsi r * r⁻¹) (Set.Icc a b) :=
      continuous_carlesonPsi.continuousOn.mul
        (continuousOn_inv₀.mono fun r hr => ne_of_gt (by linarith [hr.1]))
    have hcont_c : ContinuousOn (fun r : ℝ => carlesonPsi r * r⁻¹)
        (Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)) :=
      continuous_carlesonPsi.continuousOn.mul
        (continuousOn_inv₀.mono fun r hr => ne_of_gt (by linarith [hr.1]))
    have hsupp : ∀ r, r ∉ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) → carlesonPsi r * r⁻¹ = 0 :=
      fun r hr => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hr
      rcases hr with h1 | h2
      · rw [carlesonPsi_eq_zero_of_le h1.le, zero_mul]
      · rw [carlesonPsi_eq_zero_of_ge h2.le, zero_mul]
    have hsplit : ∫ r in Set.Icc a b, carlesonPsi r * r⁻¹ =
        (∫ r in Set.Icc a b ∩ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), carlesonPsi r * r⁻¹) +
          ∫ r in Set.Icc a b \ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), carlesonPsi r * r⁻¹ := by
      have hdisj : Disjoint (Set.Icc a b ∩ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ))
          (Set.Icc a b \ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      rw [← setIntegral_union hdisj (measurableSet_Icc.diff measurableSet_Icc)
        (hcont_ab.integrableOn_Icc.mono_set Set.inter_subset_left)
        (hcont_ab.integrableOn_Icc.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
    rw [hsplit]
    have hdiff0 : ∫ r in Set.Icc a b \ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ),
        carlesonPsi r * r⁻¹ = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun r hr => hsupp r hr.2
    rw [hdiff0, add_zero, carlesonConst]
    exact setIntegral_mono_set hcont_c.integrableOn_Icc
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          exact mul_nonneg (carlesonPsi_nonneg r) (inv_nonneg.mpr (by linarith [hr.1])))
      Set.inter_subset_right.eventuallySubset

lemma carlesonMultK_eq_carlesonConst_of_large {K : ℕ} {t : ℝ} (ht : 0 < t)
    (h1 : (2 : ℝ) ^ (-(K : ℤ)) * t ≤ 1 / 8) (h2 : 7 / 8 ≤ (2 : ℝ) ^ ((K : ℤ) + 1) * t) :
    carlesonMultK K t = carlesonConst := by
  rw [carlesonMultK_eq_intervalIntegral_pos K ht]
  set a := (2 : ℝ) ^ (-(K : ℤ)) * t
  set b := (2 : ℝ) ^ ((K : ℤ) + 1) * t
  have ha_pos : 0 < a := mul_pos (two_zpow_pos _) ht
  have hab : a ≤ b := by linarith
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hcont_ab : ContinuousOn (fun r : ℝ => carlesonPsi r * r⁻¹) (Set.Icc a b) :=
    continuous_carlesonPsi.continuousOn.mul
      (continuousOn_inv₀.mono fun r hr => ne_of_gt (by linarith [hr.1]))
  have hsub : Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) ⊆ Set.Icc a b :=
    fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsplit : ∫ r in Set.Icc a b, carlesonPsi r * r⁻¹ =
      (∫ r in Set.Icc a b ∩ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), carlesonPsi r * r⁻¹) +
        ∫ r in Set.Icc a b \ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ), carlesonPsi r * r⁻¹ := by
    have hdisj : Disjoint (Set.Icc a b ∩ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ))
        (Set.Icc a b \ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ)) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    rw [← setIntegral_union hdisj (measurableSet_Icc.diff measurableSet_Icc)
      (hcont_ab.integrableOn_Icc.mono_set Set.inter_subset_left)
      (hcont_ab.integrableOn_Icc.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
  rw [hsplit, Set.inter_eq_right.mpr hsub]
  have hdiff0 : ∫ r in Set.Icc a b \ Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ),
      carlesonPsi r * r⁻¹ = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr => by
      have hnot := hr.2
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hl | hg
      · rw [carlesonPsi_eq_zero_of_le hl.le, zero_mul]
      · rw [carlesonPsi_eq_zero_of_ge hg.le, zero_mul]
  rw [hdiff0, add_zero, carlesonConst]

lemma tendsto_carlesonMultK_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun K : ℕ => carlesonMultK K t) atTop (𝓝 carlesonConst) := by
  refine tendsto_atTop_of_eventually_const
    (i₀ := Nat.ceil (max (8 * t) (7 / (8 * t)))) fun K hK => ?_
  have hK_real : max (8 * t) (7 / (8 * t)) ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hK)
  have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
    have := Nat.lt_two_pow_self (n := K)
    exact_mod_cast this.le
  have h1 : (2 : ℝ) ^ (-(K : ℤ)) * t ≤ 1 / 8 := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_le_iff₀ (by positivity)]
    have : 8 * t ≤ (2 : ℝ) ^ K := (le_max_left _ _).trans (hK_real.trans h2K)
    linarith
  have h2 : 7 / 8 ≤ (2 : ℝ) ^ ((K : ℤ) + 1) * t := by
    have : 7 / (8 * t) ≤ (2 : ℝ) ^ K := (le_max_right _ _).trans (hK_real.trans h2K)
    have hmul : 7 / 8 ≤ (2 : ℝ) ^ K * t := by
      have h' := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * t)).mp this
      linarith
    rw [zpow_add_one₀ two_ne_zero, zpow_natCast]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    nlinarith
  exact carlesonMultK_eq_carlesonConst_of_large ht h1 h2

lemma continuous_carlesonMultK (K : ℕ) : Continuous (carlesonMultK K) := by
  refine continuous_of_dominated (bound := fun _ : ℝ => ((2 * K + 1 : ℕ) : ℝ)) ?_ ?_
    (integrableOn_const (by simp)) ?_
  · intro t
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Icc
    exact (continuousOn_inv₀.mono fun a ha => ne_of_gt (by linarith [ha.1])).mul
      (continuousOn_finsetSum _ fun k _ =>
        (continuous_carlesonPsi.comp ((continuous_id.mul continuous_const).mul
          continuous_const)).continuousOn)
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Icc] with a ha
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [ha.1]))
      (Finset.sum_nonneg fun _ _ => carlesonPsi_nonneg _))]
    have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.1
    have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * t) ≤
        ((2 * K + 1 : ℕ) : ℝ) := by
      refine (Finset.sum_le_sum fun k _ =>
        (carlesonPsi_le_half _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq ?_
      rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
      have h1 : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by omega
      rw [h1, Int.toNat_natCast]
    calc a⁻¹ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * t)
        ≤ 1 * ((2 * K + 1 : ℕ) : ℝ) :=
          mul_le_mul ha_inv hsum (Finset.sum_nonneg fun _ _ => carlesonPsi_nonneg _) zero_le_one
      _ = ((2 * K + 1 : ℕ) : ℝ) := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with a _
    exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
      continuous_carlesonPsi.comp (continuous_const.mul continuous_id))

lemma carlesonMultK_eq_zero_of_gt (K : ℕ) {t : ℝ} (ht : (2 : ℝ) ^ K < t) :
    carlesonMultK K t = 0 := by
  rw [carlesonMultK]
  refine setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_
  have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * t) = 0 := by
    refine Finset.sum_eq_zero fun k hk => carlesonPsi_eq_zero_of_ge ?_
    rw [Finset.mem_Icc] at hk
    have hzk : ((2 : ℝ) ^ K)⁻¹ ≤ (2 : ℝ) ^ k := by
      rw [← zpow_natCast, ← zpow_neg]
      exact zpow_le_zpow_right₀ one_le_two hk.1
    have h1 : 1 < (2 : ℝ) ^ k * t := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      have hmul : ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K < (2 : ℝ) ^ k * t := by
        have hstep1 : ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right hzk hpos.le
        have hstep2 : (2 : ℝ) ^ k * (2 : ℝ) ^ K < (2 : ℝ) ^ k * t :=
          mul_lt_mul_of_pos_left ht (two_zpow_pos k)
        linarith
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
    nlinarith [ha.1]
  rw [hsum, mul_zero]

lemma integrable_carlesonMultK (K : ℕ) : Integrable (carlesonMultK K) volume := by
  have hsupp : Function.support (carlesonMultK K) ⊆ Set.Icc (0 : ℝ) ((2 : ℝ) ^ K) := by
    intro t ht
    by_contra hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · exact ht (carlesonMultK_eq_zero_of_nonpos K h1.le)
    · exact ht (carlesonMultK_eq_zero_of_gt K h2)
  exact (continuous_carlesonMultK K).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp)

/-- Exact Fourier representation of `carlesonKernelK K` in terms of `carlesonMultK K`. -/
lemma carlesonKernelK_eq_fourier (K : ℕ) (z : ℝ) :
    carlesonKernelK K z =
      ∫ r : ℝ, Complex.exp (↑(-2 * π * r * z) * Complex.I) * (carlesonMultK K r : ℂ) := by
  have hterm : ∀ a ∈ Set.Icc (1 : ℝ) 2, ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k)) =
        ∫ r : ℝ, Complex.exp (↑(-2 * π * r * z) * Complex.I) *
          (carlesonPsi (a * (2 : ℝ) ^ k * r) : ℂ) := fun a ha k _ => by
    set s : ℝ := a * (2 : ℝ) ^ k
    have hs_pos : 0 < s := mul_pos (by linarith [ha.1]) (two_zpow_pos k)
    rw [avgBaseKernel_eq_fourier (z / s)]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (↑(-2 * π * u * (z / s)) * Complex.I) * (carlesonPsi u : ℂ)) s
    rw [abs_of_pos (inv_pos.mpr hs_pos), Complex.real_smul] at hcomp
    rw [← hcomp]
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    congr 2
    congr 1
    field_simp [hs_pos.ne']
  have hfub : Integrable (Function.uncurry fun a r : ℝ =>
      ((a⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * r * z) * Complex.I) *
        ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ))
      ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ =>
        ((p.1⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * p.2 * z) * Complex.I) *
          ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            carlesonPsi (p.1 * (2 : ℝ) ^ k * p.2) : ℝ) : ℂ))
        (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) := by
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_inv₀.comp continuousOn_fst fun p hp => ne_of_gt (by linarith [hp.1.1]))
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_snd).mul continuous_const)).mul
            continuous_const)).continuousOn
      · exact Complex.continuous_ofReal.comp_continuousOn
          (continuousOn_finsetSum _ fun k _ =>
            (continuous_carlesonPsi.comp
              ((continuous_fst.mul continuous_const).mul continuous_snd)).continuousOn)
    have hmeas : AEStronglyMeasurable (Function.uncurry fun a r : ℝ =>
        ((a⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * r * z) * Complex.I) *
          ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ))
        ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
      have hprod_eq : (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume : Measure ℝ) =
          ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
            (Set.Icc (1 : ℝ) 2 ×ˢ Set.univ) := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      rw [hprod_eq]
      exact hcont.aestronglyMeasurable (measurableSet_Icc.prod MeasurableSet.univ)
    have h1 : Integrable (fun _ : ℝ => ((2 * K + 1 : ℕ) : ℝ))
        (volume.restrict (Set.Icc (1 : ℝ) 2)) := integrableOn_const (by simp)
    have h2 : Integrable ((Set.Icc (0 : ℝ) ((2 : ℝ) ^ K)).indicator (fun _ : ℝ => (1 : ℝ)))
        volume :=
      (integrableOn_const (by simp) :
        IntegrableOn (fun _ : ℝ => (1 : ℝ))
          (Set.Icc (0 : ℝ) ((2 : ℝ) ^ K)) volume).integrable_indicator
        measurableSet_Icc
    have hdom : Integrable (Function.uncurry fun (_a r : ℝ) =>
        ((2 * K + 1 : ℕ) : ℝ) *
          (Set.Icc (0 : ℝ) ((2 : ℝ) ^ K)).indicator (fun _ => (1 : ℝ)) r)
        ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) := by
      convert h1.mul_prod h2 using 1
      ext ⟨a, r⟩
      rfl
    refine hdom.mono' hmeas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume),
        p.1 ∈ Set.Icc (1 : ℝ) 2 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hae] with ⟨a, r⟩ ha
    simp only [Function.uncurry, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      mul_one, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [ha.1])),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => carlesonPsi_nonneg _)]
    by_cases hr : r ∈ Set.Icc (0 : ℝ) ((2 : ℝ) ^ K)
    · simp only [Set.indicator_of_mem hr, mul_one]
      have ha_inv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha.1
      have hsum : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) ≤
          ((2 * K + 1 : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum fun k _ =>
          (carlesonPsi_le_half _).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq ?_
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have h1 : (K : ℤ) + 1 - -(K : ℤ) = ((2 * K + 1 : ℕ) : ℤ) := by omega
        rw [h1, Int.toNat_natCast]
      calc a⁻¹ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r)
          ≤ 1 * ((2 * K + 1 : ℕ) : ℝ) :=
            mul_le_mul ha_inv hsum (Finset.sum_nonneg fun _ _ => carlesonPsi_nonneg _) zero_le_one
        _ = ((2 * K + 1 : ℕ) : ℝ) := one_mul _
    · simp only [Set.indicator_of_notMem hr, mul_zero]
      simp only [Set.mem_Icc, not_and_or, not_le] at hr
      have hsum0 : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rcases hr with hlt | hgt
        · refine carlesonPsi_eq_zero_of_le ?_
          have : a * (2 : ℝ) ^ k * r ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [ha.1]) (two_zpow_pos k).le)
              hlt.le
          linarith
        · refine carlesonPsi_eq_zero_of_ge ?_
          rw [Finset.mem_Icc] at hk
          have hzk : ((2 : ℝ) ^ K)⁻¹ ≤ (2 : ℝ) ^ k := by
            rw [← zpow_natCast, ← zpow_neg]
            exact zpow_le_zpow_right₀ one_le_two hk.1
          have h1 : 1 < (2 : ℝ) ^ k * r := by
            have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
            have hmul : ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K < (2 : ℝ) ^ k * r := by
              have hstep1 : ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ K :=
                mul_le_mul_of_nonneg_right hzk hpos.le
              have hstep2 : (2 : ℝ) ^ k * (2 : ℝ) ^ K < (2 : ℝ) ^ k * r :=
                mul_lt_mul_of_pos_left hgt (two_zpow_pos k)
              linarith
            rwa [inv_mul_cancel₀ hpos.ne'] at hmul
          nlinarith [ha.1]
      rw [hsum0, mul_zero]
  have hinner : ∀ a ∈ Set.Icc (1 : ℝ) 2,
      ((a⁻¹ : ℝ) : ℂ) *
          ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k)) =
        ∫ r : ℝ, ((a⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * r * z) * Complex.I) *
          ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ) :=
    fun a ha => by
      have hint_k : ∀ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Integrable (fun r : ℝ => Complex.exp (↑(-2 * π * r * z) * Complex.I) *
            (carlesonPsi (a * (2 : ℝ) ^ k * r) : ℂ)) volume := fun k _ => by
        have hcomp : Integrable (fun r : ℝ => carlesonPsi (a * (2 : ℝ) ^ k * r)) volume :=
          integrable_carlesonPsi.comp_mul_left'
            (mul_ne_zero (by linarith [ha.1]) (two_zpow_pos k).ne')
        refine hcomp.mono'
          ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_id).mul continuous_const)).mul
              continuous_const)).mul
            (Complex.continuous_ofReal.comp
              (continuous_carlesonPsi.comp
                (continuous_const.mul continuous_id)))).aestronglyMeasurable
          (.of_forall fun r => ?_)
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (carlesonPsi_nonneg _)]
      rw [Finset.sum_congr rfl (fun k hk => hterm a ha k hk), ← integral_finsetSum _ hint_k,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun r => ?_)
      dsimp only
      rw [← Finset.mul_sum, Complex.ofReal_sum, ← mul_assoc]
  calc carlesonKernelK K z
      = ∫ a in Set.Icc (1 : ℝ) 2, ∫ r : ℝ,
          ((a⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * r * z) * Complex.I) *
            ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Icc hinner
    _ = ∫ r : ℝ, ∫ a in Set.Icc (1 : ℝ) 2,
          ((a⁻¹ : ℝ) : ℂ) * Complex.exp (↑(-2 * π * r * z) * Complex.I) *
            ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ) :=
        integral_integral_swap hfub
    _ = ∫ r : ℝ, Complex.exp (↑(-2 * π * r * z) * Complex.I) * (carlesonMultK K r : ℂ) := by
        refine integral_congr_ae (.of_forall fun r => ?_)
        dsimp only
        have hrew : (fun a : ℝ => ((a⁻¹ : ℝ) : ℂ) *
            Complex.exp (↑(-2 * π * r * z) * Complex.I) *
              ((∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ)) =
            fun a : ℝ => Complex.exp (↑(-2 * π * r * z) * Complex.I) *
              ((a⁻¹ * ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
                carlesonPsi (a * (2 : ℝ) ^ k * r) : ℝ) : ℂ) := by
          ext a; push_cast; ring
        rw [hrew, integral_const_mul, carlesonMultK]
        congr 1
        exact integral_ofReal

/-- Exact Fourier-side formula for `carlesonOpK K q f` for every integrable `f : ℝ → ℂ`. -/
lemma carlesonOpK_eq_fourier (K : ℕ) (q : ℝ) {f : ℝ → ℂ} (hf : Integrable f volume) (x : ℝ) :
    carlesonOpK K q f x =
      ∫ ξ : ℝ, (carlesonMultK K (q - ξ) : ℂ) *
        Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ := by
  have hfub : Integrable (Function.uncurry fun t r : ℝ =>
      f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
        (Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I) * (carlesonMultK K r : ℂ))))
      (volume.prod volume) := by
    have hprod : Integrable (Function.uncurry fun t r : ℝ => ‖f t‖ * carlesonMultK K r)
        (volume.prod volume) :=
      hf.norm.mul_prod (integrable_carlesonMultK K)
    have hmeas_exp : Continuous (fun p : ℝ × ℝ =>
        Complex.exp (↑(2 * π * q * (x - p.1)) * Complex.I) *
          (Complex.exp (↑(-2 * π * p.2 * (x - p.1)) * Complex.I) *
            (carlesonMultK K p.2 : ℂ))) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_const.sub continuous_fst))).mul continuous_const)).mul
        ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_snd).mul (continuous_const.sub continuous_fst))).mul
            continuous_const)).mul
          (Complex.continuous_ofReal.comp ((continuous_carlesonMultK K).comp continuous_snd)))
    have hmeas : AEStronglyMeasurable (Function.uncurry fun t r : ℝ =>
        f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
          (Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I) * (carlesonMultK K r : ℂ))))
        (volume.prod volume) :=
      (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul hmeas_exp.aestronglyMeasurable
    refine hprod.mono' hmeas (.of_forall fun ⟨t, r⟩ => ?_)
    simp only [Function.uncurry, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (carlesonMultK_nonneg K r), le_rfl]
  calc carlesonOpK K q f x
      = ∫ t : ℝ, ∫ r : ℝ, f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
          (Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I) * (carlesonMultK K r : ℂ))) := by
        rw [carlesonOpK]
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only
        rw [carlesonKernelK_eq_fourier K (x - t), ← integral_const_mul, ← integral_const_mul]
    _ = ∫ r : ℝ, ∫ t : ℝ, f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
          (Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I) * (carlesonMultK K r : ℂ))) :=
        integral_integral_swap hfub
    _ = ∫ r : ℝ, (carlesonMultK K r : ℂ) *
          Complex.exp (↑(2 * π * (q - r) * x) * Complex.I) * 𝓕 f (q - r) := by
        refine integral_congr_ae (.of_forall fun r => ?_)
        dsimp only
        rw [Real.fourier_eq', ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t => ?_)
        dsimp only
        simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
        have hexp : Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
            Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I) =
            Complex.exp (↑(2 * π * (q - r) * x) * Complex.I) *
              Complex.exp (↑(-2 * π * ((q - r) * t)) * Complex.I) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
              (Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I) * (carlesonMultK K r : ℂ)))
            = (carlesonMultK K r : ℂ) * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
                Complex.exp (↑(-2 * π * r * (x - t)) * Complex.I)) * f t := by ring
          _ = (carlesonMultK K r : ℂ) * Complex.exp (↑(2 * π * (q - r) * x) * Complex.I) *
                (Complex.exp (↑(-2 * π * ((q - r) * t)) * Complex.I) * f t) := by
              rw [hexp]; ring
    _ = ∫ ξ : ℝ, (carlesonMultK K (q - ξ) : ℂ) *
          Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ := by
        have hsub := MeasureTheory.integral_sub_left_eq_self (μ := volume)
          (fun ξ : ℝ => (carlesonMultK K (q - ξ) : ℂ) *
            Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ) q
        rw [← hsub]
        refine integral_congr_ae (.of_forall fun r => ?_)
        dsimp only
        rw [sub_sub_cancel]

/-- Convergence of the scale-truncated operator `carlesonOpK K q f x` to
`carlesonConst * carlesonOp q f x` as `K → ∞` whenever `f, 𝓕 f ∈ L¹(ℝ)`. -/
lemma tendsto_carlesonOpK (q : ℝ) {f : ℝ → ℂ} (hf : Integrable f volume)
    (hf_hat : Integrable (𝓕 f) volume) (x : ℝ) :
    Tendsto (fun K : ℕ => carlesonOpK K q f x) atTop
      (𝓝 ((carlesonConst : ℂ) * carlesonOp q f x)) := by
  simp_rw [carlesonOpK_eq_fourier _ q hf x]
  have hlim_eq : (carlesonConst : ℂ) * carlesonOp q f x =
      ∫ ξ : ℝ, (Set.Iio q).indicator
        (fun ξ => (carlesonConst : ℂ) * Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ) ξ := by
    rw [carlesonOp, ← integral_const_mul,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic.symm,
      ← MeasureTheory.integral_indicator measurableSet_Iio]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    by_cases h : ξ ∈ Set.Iio q
    · simp only [Set.indicator_of_mem h]; ring
    · simp only [Set.indicator_of_notMem h]
  rw [hlim_eq]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun ξ => carlesonConst * ‖𝓕 f ξ‖) ?_ (hf_hat.norm.const_mul carlesonConst) ?_ ?_
  · intro K
    exact ((Complex.continuous_ofReal.comp
      ((continuous_carlesonMultK K).comp (continuous_const.sub continuous_id))).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const))).aestronglyMeasurable.mul hf_hat.aestronglyMeasurable
  · intro K
    refine .of_forall fun ξ => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (carlesonMultK_nonneg K _),
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (carlesonMultK_le_carlesonConst K _) (norm_nonneg _)
  · have hae : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ q := by
      rw [ae_iff]; simp
    filter_upwards [hae] with ξ hξ
    by_cases hlt : ξ < q
    · rw [Set.indicator_of_mem hlt]
      have ht := tendsto_carlesonMultK_pos (sub_pos.mpr hlt)
      exact ((Complex.continuous_ofReal.tendsto _).comp ht).mul_const _ |>.mul_const _
    · have hge : q ≤ ξ := le_of_not_gt hlt
      rw [Set.indicator_of_notMem (not_lt.mpr hge)]
      have h0 : ∀ K : ℕ, (carlesonMultK K (q - ξ) : ℂ) *
          Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ = 0 := fun K => by
        rw [carlesonMultK_eq_zero_of_nonpos K (sub_nonpos.mpr hge), Complex.ofReal_zero,
          zero_mul, zero_mul]
      simp_rw [h0]
      exact tendsto_const_nhds

private lemma continuous_modulated_carlesonKernelK (K : ℕ) (q x : ℝ) :
    Continuous (fun t : ℝ =>
      Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t)) :=
  (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul continuous_const)).mul
    ((continuous_carlesonKernelK K).comp (continuous_const.sub continuous_id))

/-- Hölder / `L^p` uniform pointwise bound and integrability of the `carlesonOpK` integrand for
every `f ∈ L^p(ℝ)` (`1 ≤ p ≤ ∞`). -/
lemma integrable_carlesonOpK_integrand (K : ℕ) (q : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f p volume) (x : ℝ) :
    Integrable (fun t : ℝ =>
      f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t)))
      volume := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hconj : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp
  have hconj_ge : 1 ≤ ENNReal.conjExponent p := hconj.symm.one_le
  have hker_mem : MemLp (fun t : ℝ =>
      Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))
      (ENNReal.conjExponent p) volume := by
    have htrans : MemLp (fun t : ℝ => carlesonKernelK K (x - t))
        (ENNReal.conjExponent p) volume :=
      (memLp_carlesonKernelK K hconj_ge).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)
    refine htrans.mono (continuous_modulated_carlesonKernelK K q x).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hf.integrable_mul hker_mem

lemma norm_carlesonOpK_le_eLpNorm (K : ℕ) (q : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : ℝ → ℂ} (hf : MemLp f p volume) (x : ℝ) :
    ‖carlesonOpK K q f x‖ ≤
      (eLpNorm (carlesonKernelK K) (ENNReal.conjExponent p) volume *
        eLpNorm f p volume).toReal := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hconj : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp
  have hconj_ge : 1 ≤ ENNReal.conjExponent p := hconj.symm.one_le
  have hker_mem : MemLp (fun t : ℝ =>
      Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))
      (ENNReal.conjExponent p) volume := by
    have h1 : MemLp (fun t : ℝ => carlesonKernelK K (x - t))
        (ENNReal.conjExponent p) volume :=
      (memLp_carlesonKernelK K hconj_ge).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)
    refine h1.mono (continuous_modulated_carlesonKernelK K q x).aestronglyMeasurable
      (.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hker_norm : eLpNorm (fun t : ℝ =>
      Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))
      (ENNReal.conjExponent p) volume =
      eLpNorm (carlesonKernelK K) (ENNReal.conjExponent p) volume := by
    calc eLpNorm (fun t : ℝ =>
            Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))
            (ENNReal.conjExponent p) volume
        = eLpNorm (fun t : ℝ => carlesonKernelK K (x - t))
            (ENNReal.conjExponent p) volume :=
          eLpNorm_congr_norm_ae hker_mem.aestronglyMeasurable
            ((continuous_carlesonKernelK K).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable
            (.of_forall fun t => by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      _ = eLpNorm (carlesonKernelK K) (ENNReal.conjExponent p) volume :=
          eLpNorm_comp_measurePreserving (continuous_carlesonKernelK K).aestronglyMeasurable
            (Measure.measurePreserving_sub_left volume x)
  have hholder : eLpNorm (fun t : ℝ => f t *
      (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))) 1 volume ≤
      eLpNorm (carlesonKernelK K) (ENNReal.conjExponent p) volume * eLpNorm f p volume := by
    have hsmul := MeasureTheory.eLpNorm_smul_le_mul_eLpNorm_of_pos (p := p)
      (q := ENNReal.conjExponent p) (r := 1) (μ := volume)
      (φ := f)
      (f := fun t : ℝ =>
        Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t))
      zero_lt_one
    rw [hker_norm, mul_comm (eLpNorm f p volume)] at hsmul
    exact hsmul
  have hint := integrable_carlesonOpK_integrand K q hp hf x
  have hl1 : ∫ t : ℝ, ‖f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
      carlesonKernelK K (x - t))‖ =
      (eLpNorm (fun t : ℝ => f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
        carlesonKernelK K (x - t))) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  calc ‖carlesonOpK K q f x‖
      ≤ ∫ t : ℝ, ‖f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
          carlesonKernelK K (x - t))‖ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun t : ℝ => f t * (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) *
          carlesonKernelK K (x - t))) 1 volume).toReal := hl1
    _ ≤ (eLpNorm (carlesonKernelK K) (ENNReal.conjExponent p) volume *
          eLpNorm f p volume).toReal :=
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top (memLp_carlesonKernelK K hconj_ge).eLpNorm_ne_top hf.eLpNorm_ne_top)
          hholder

@[simp]
lemma carlesonOpK_zero (K : ℕ) (q x : ℝ) : carlesonOpK K q 0 x = 0 := by
  simp [carlesonOpK]

@[simp]
lemma carlesonOp_zero (q x : ℝ) : carlesonOp q 0 x = 0 := by
  simp [carlesonOp, Real.fourier_eq']

lemma carlesonOpK_add (K : ℕ) (q : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : ℝ → ℂ} (hf : MemLp f p volume) (hg : MemLp g p volume) (x : ℝ) :
    carlesonOpK K q (f + g) x = carlesonOpK K q f x + carlesonOpK K q g x := by
  rw [carlesonOpK, carlesonOpK, carlesonOpK,
    ← integral_add (integrable_carlesonOpK_integrand K q hp hf x)
      (integrable_carlesonOpK_integrand K q hp hg x)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only [Pi.add_apply]; ring

lemma carlesonOpK_const_mul (K : ℕ) (q : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    carlesonOpK K q (fun t => c * f t) x = c * carlesonOpK K q f x := by
  rw [carlesonOpK, carlesonOpK, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only; ring

lemma continuous_carlesonOpK (K : ℕ) (q : ℝ) {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (carlesonOpK K q f) := by
  refine continuous_of_dominated (bound := fun t => ‖f t‖ * carlesonKernelConst K) ?_ ?_
    (hf.norm.mul_const (carlesonKernelConst K)) ?_
  · intro x
    exact hf.aestronglyMeasurable.mul
      (continuous_modulated_carlesonKernelK K q x).aestronglyMeasurable
  · intro x
    refine .of_forall fun t => ?_
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_carlesonKernelK_le K _).trans
        (mul_le_of_le_one_right (carlesonKernelConst_pos K).le (bumpWeight_le_one 2 0 0 _)))
      (norm_nonneg _)
  · refine .of_forall fun t => continuous_const.mul ?_
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const)).mul
      ((continuous_carlesonKernelK K).comp (continuous_id.sub continuous_const))

lemma phiAuto_def (z : ℝ) : phiAuto z = ∫ w : ℝ, phi w * star (phi (w - z)) := by rfl

lemma avgBaseKernel_def (z : ℝ) :
    avgBaseKernel z =
      (∫ v in Set.Ico (1 / 2 : ℝ) 1, Complex.exp (↑(-2 * π * (v - 1 / 4) * z) * Complex.I)) *
        phiAuto z := by rfl

lemma carlesonKernelK_def (K : ℕ) (z : ℝ) :
    carlesonKernelK K z =
      ∫ a in Set.Icc (1 : ℝ) 2, ((a⁻¹ : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          (((a * (2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * avgBaseKernel (z / (a * (2 : ℝ) ^ k)) := by rfl

lemma carlesonOpK_def (K : ℕ) (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    carlesonOpK K q f x =
      ∫ t : ℝ, f t *
        (Complex.exp (↑(2 * π * q * (x - t)) * Complex.I) * carlesonKernelK K (x - t)) := by rfl

lemma carlesonOp_def (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    carlesonOp q f x =
      ∫ ξ in Set.Iic q, Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 f ξ := by rfl

lemma carlesonOpK_congr_ae (K : ℕ) (q : ℝ) {f g : ℝ → ℂ} (hfg : f =ᵐ[volume] g) (x : ℝ) :
    carlesonOpK K q f x = carlesonOpK K q g x := by
  rw [carlesonOpK_def, carlesonOpK_def]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with t ht
  rw [ht]

end CarlesonHunt

end
