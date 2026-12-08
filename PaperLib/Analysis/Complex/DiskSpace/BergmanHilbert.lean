/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
public import Mathlib.Analysis.InnerProductSpace.Reproducing

import Mathlib.Analysis.Normed.Module.Connected

/-!
# Polarized Parseval Identity, Kernel Independence, and Open Restriction for $A^2(\mathbb{D})$

Extends the Hilbert-space and reproducing-kernel API of `Complex.DiskBergmanSpace 2` from
`PaperLib.Analysis.Complex.DiskSpace.BergmanProjection` with Schwarz-conjugation anti-unitarity,
polarized Taylor Parseval identities, exact evaluation operator norms, linear independence of
Bergman reproducing kernel sections over arbitrary subsets $U \subseteq \mathbb{D}$, and the
open-set restriction reproducing kernel Hilbert space `Complex.DiskBergmanSpace.RestrictedBergman U`
($A^2(\mathbb{D})|_U$) unitarily equivalent both to `DiskBergmanSpace 2` and to
`↥(vanishingSubmodule U)ᗮ` ($A^2(\mathbb{D}) \ominus I(U)$).

## Main declarations

* `Complex.DiskBergmanSpace.integrable_star_mul`,
  `Complex.DiskBergmanSpace.inner_conjInvolution`,
  `Complex.DiskBergmanSpace.inner_monomial_left`,
  `Complex.DiskBergmanSpace.inner_monomial_right`,
  `Complex.DiskBergmanSpace.orthonormalBasis_apply_of_mem`,
  `Complex.DiskBergmanSpace.hasSum_taylorCoeffCLM_smul_monomial`,
  `Complex.DiskBergmanSpace.hasSum_taylorCoeffCLM_inner`,
  `Complex.DiskBergmanSpace.hasSum_norm_taylorCoeffCLM_sq`:
  Schwarz-conjugation symmetry, monomial inner-product formulas, unconditional Taylor convergence,
  and polarized Taylor Parseval identities on `DiskBergmanSpace 2`.
* `Complex.DiskBergmanSpace.reproducingKernel_zero`,
  `Complex.DiskBergmanSpace.inner_reproducingKernel_right`,
  `Complex.DiskBergmanSpace.inner_reproducingKernel_reproducingKernel`,
  `Complex.DiskBergmanSpace.norm_reproducingKernel`,
  `Complex.DiskBergmanSpace.norm_evalCLM_two`,
  `Complex.DiskBergmanSpace.linearIndependent_reproducingKernel`:
  right-slot reproducing identity, exact kernel and evaluation norms, and linear independence of
  Bergman kernel sections.
* `Complex.DiskBergmanSpace.vanishingSubmodule`,
  `Complex.DiskBergmanSpace.vanishingSubmodule_eq_bot`,
  `Complex.DiskBergmanSpace.restrictMap`, `Complex.DiskBergmanSpace.RestrictedBergman`,
  `Complex.DiskBergmanSpace.IsOpenSubdisc`,
  `Complex.DiskBergmanSpace.restrictLinearEquiv`,
  `Complex.DiskBergmanSpace.restrictUnitary`,
  `Complex.DiskBergmanSpace.orthogonalVanishingUnitary`,
  `Complex.DiskBergmanSpace.instRKHSRestrictedBergman`,
  `Complex.DiskBergmanSpace.kerFun_restrictedBergman`,
  `Complex.DiskBergmanSpace.kernel_restrictedBergman`,
  `Complex.DiskBergmanSpace.linearIndependent_kerFun_restrictedBergman`:
  vanishing subspace $I(U)$, open-set restriction RKHS $A^2(\mathbb{D})|_U$, unitary restriction
  operators, and explicit restricted kernel formulas.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate InnerProductSpace

namespace Complex

namespace DiskBergmanSpace

/-! ### Section 1: Polarized Taylor Parseval Identities on `DiskBergmanSpace 2` -/

section HilbertSpaceTwo

/-- For `f, g : DiskBergmanSpace 2`, the pointwise product `z ↦ star (f z) * g z` is integrable
with respect to `Complex.diskAreaMeasure`. -/
theorem integrable_star_mul (f g : DiskBergmanSpace 2) :
    Integrable (fun z ↦ star (f z) * g z) diskAreaMeasure := by
  have hsm : AEStronglyMeasurable (fun z ↦ star (f z) * g z) diskAreaMeasure :=
    (continuous_star.comp_aestronglyMeasurable f.memLp.aestronglyMeasurable).mul
      g.memLp.aestronglyMeasurable
  have hdom : Integrable (fun z ↦ ‖f z‖ ^ (2 : ℝ) + ‖g z‖ ^ (2 : ℝ)) diskAreaMeasure :=
    f.integrable_norm_rpow.add g.integrable_norm_rpow
  refine hdom.mono' hsm (Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_star, Real.rpow_two, Real.rpow_two]
  nlinarith [sq_nonneg (‖f z‖ - ‖g z‖), norm_nonneg (f z), norm_nonneg (g z)]

/-- Schwarz conjugation `conjInvolution 2` reverses the inner product on `DiskBergmanSpace 2`. -/
theorem inner_conjInvolution (f g : DiskBergmanSpace 2) :
    ⟪conjInvolution 2 f, conjInvolution 2 g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [inner_eq_integral, inner_eq_integral]
  have hae : (fun z ↦ star (conjInvolution 2 f z) * conjInvolution 2 g z) =ᵐ[diskAreaMeasure]
      fun z ↦ (fun w ↦ star (g w) * f w) (star z) := by
    filter_upwards [ae_mem_ball_diskAreaMeasure] with z hz
    rw [conjInvolution_apply_of_mem f hz, conjInvolution_apply_of_mem g hz, star_star, mul_comm]
  rw [integral_congr_ae hae, integral_star_diskAreaMeasure (fun w ↦ star (g w) * f w)]

/-- Inner product against `monomial 2 n` on the left extracts the scaled `n`-th Taylor coefficient
`taylorCoeffCLM 2 n f / (n + 1)`. -/
theorem inner_monomial_left (n : ℕ) (f : DiskBergmanSpace 2) :
    ⟪monomial 2 n, f⟫_ℂ = taylorCoeffCLM 2 n f / (n + 1) := by
  rw [inner_monomial_eq_taylorCoeffCLM, div_eq_mul_inv, mul_comm]

/-- Inner product against `monomial 2 n` on the right extracts the conjugated scaled `n`-th Taylor
coefficient `star (taylorCoeffCLM 2 n f) / (n + 1)`. -/
theorem inner_monomial_right (f : DiskBergmanSpace 2) (n : ℕ) :
    ⟪f, monomial 2 n⟫_ℂ = star (taylorCoeffCLM 2 n f) / (n + 1) := by
  rw [← inner_conj_symm, inner_monomial_left]
  change star (taylorCoeffCLM 2 n f / (n + 1 : ℂ)) = _
  simp

/-- Pointwise formula for `orthonormalBasis n` on `Metric.ball (0 : ℂ) 1`. -/
theorem orthonormalBasis_apply_of_mem (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    orthonormalBasis n z = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * z ^ n := by
  rw [orthonormalBasis_apply, smul_apply, monomial_apply_of_mem 2 n hz]

/-- The Taylor series `∑ n, taylorCoeffCLM 2 n f • monomial 2 n` converges unconditionally to `f`
in `DiskBergmanSpace 2`. -/
theorem hasSum_taylorCoeffCLM_smul_monomial (f : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ taylorCoeffCLM 2 n f • monomial 2 n) f := by
  refine (orthonormalBasis.hasSum_repr f).congr_fun fun n ↦ ?_
  have hne : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [orthonormalBasis_repr_apply, orthonormalBasis_apply, smul_smul]
  congr 1
  field_simp [hne]

/-- **Polarized Taylor Parseval identity in $A^2(\mathbb{D})$**:
`⟪f, g⟫_ℂ = ∑' n, star (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g / (n + 1)`. -/
theorem hasSum_taylorCoeffCLM_inner (f g : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ star (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n g / (n + 1)) ⟪f, g⟫_ℂ := by
  refine (orthonormalBasis.hasSum_inner_mul_inner f g).congr_fun fun n ↦ ?_
  symm
  rw [← inner_conj_symm, ← orthonormalBasis.repr_apply_apply f n,
    ← orthonormalBasis.repr_apply_apply g n, orthonormalBasis_repr_apply,
    orthonormalBasis_repr_apply]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) =
      (n + 1 : ℂ) := by
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt hpos.le]
    push_cast; rfl
  have hne : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  simp only [map_mul, map_inv₀, Complex.conj_ofReal, ← RCLike.star_def]
  rw [← hsq]
  field_simp [hne]

/-- **Taylor Parseval identity in $A^2(\mathbb{D})$**:
`∑' n, ‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1) = ‖f‖ ^ 2`. -/
theorem hasSum_norm_taylorCoeffCLM_sq (f : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1)) (‖f‖ ^ 2) := by
  have hre := (hasSum_taylorCoeffCLM_inner f f).map Complex.reCLM Complex.reCLM.continuous
  have hnorm : Complex.reCLM ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm
  rw [hnorm] at hre
  refine hre.congr_fun fun n ↦ ?_
  symm
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  have hnum : star (taylorCoeffCLM 2 n f) * taylorCoeffCLM 2 n f =
      ((‖taylorCoeffCLM 2 n f‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hden : (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hnum, hden, ← Complex.ofReal_div, Complex.ofReal_re]

end HilbertSpaceTwo

/-! ### Section 2: Kernel Norms and Linear Independence on `DiskBergmanSpace 2` -/

section ReproducingKernel

/-- At the origin `0 ∈ ball (0 : ℂ) 1`, `reproducingKernel 0` equals the constant unit monomial
`monomial 2 0`. -/
@[simp]
theorem reproducingKernel_zero :
    reproducingKernel 0 (mem_ball_self zero_lt_one) = monomial 2 0 := by
  ext z hz
  simp [hz, diskBergmanKernel_def]

/-- **Reproducing property of the Bergman kernel (right version)**:
`⟪f, reproducingKernel w hw⟫_ℂ = star (f w)` for every `f : DiskBergmanSpace 2` and
`w ∈ ball 0 1`. -/
theorem inner_reproducingKernel_right {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : DiskBergmanSpace 2) :
    ⟪f, reproducingKernel w hw⟫_ℂ = star (f w) := by
  rw [← inner_conj_symm, inner_reproducingKernel hw, Complex.star_def]

/-- Inner product of two Bergman reproducing kernels:
`⟪reproducingKernel w hw, reproducingKernel z hz⟫_ℂ = ((1 - star z * w) ^ 2)⁻¹`. -/
theorem inner_reproducingKernel_reproducingKernel {w z : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    ⟪reproducingKernel w hw, reproducingKernel z hz⟫_ℂ = ((1 - star z * w) ^ 2)⁻¹ := by
  rw [inner_reproducingKernel hw, reproducingKernel_apply_of_mem z hz hw, diskBergmanKernel_def,
    inv_pow]

/-- Exact $A^2(\mathbb{D})$ norm of `reproducingKernel w hw`:
`‖reproducingKernel w hw‖ = (1 - ‖w‖ ^ 2)⁻¹`. -/
theorem norm_reproducingKernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖reproducingKernel w hw‖ = (1 - ‖w‖ ^ 2)⁻¹ := by
  have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]
  rw [← Real.sqrt_sq (norm_nonneg _), norm_reproducingKernel_sq hw,
    Real.sqrt_sq (inv_nonneg.mpr hpos.le)]

/-- Exact operator norm of point evaluation on `DiskBergmanSpace 2`:
`‖evalCLM 2 z hz‖ = (1 - ‖z‖ ^ 2)⁻¹`. -/
theorem norm_evalCLM_two (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖evalCLM 2 z hz‖ = (1 - ‖z‖ ^ 2)⁻¹ := by
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  apply le_antisymm
  · have hub := norm_evalCLM_le (p := 2) z hz
    rwa [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg_one] at hub
  · have hev : ‖evalCLM 2 z hz (reproducingKernel z hz)‖ = ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
      rw [evalCLM_apply, reproducingKernel_apply_of_mem z hz hz, diskBergmanKernel_def, inv_pow]
      have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        norm_inv, norm_pow, Complex.norm_of_nonneg hpos.le]
    have hle := (evalCLM 2 z hz).le_opNorm (reproducingKernel z hz)
    rw [hev, norm_reproducingKernel hz] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    have h1 : ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ * (1 - ‖z‖ ^ 2) = (1 - ‖z‖ ^ 2)⁻¹ := by
      field_simp [hpos.ne']
    have h2 : ‖evalCLM 2 z hz‖ * (1 - ‖z‖ ^ 2)⁻¹ * (1 - ‖z‖ ^ 2) = ‖evalCLM 2 z hz‖ := by
      field_simp [hpos.ne']
    linarith

private lemma eq_zero_of_forall_sum_mul_pow_eq_zero (s : Finset ℂ) :
    ∀ (c : ℂ → ℂ), (∀ n : ℕ, ∑ z ∈ s, c z * z ^ n = 0) → ∀ z ∈ s, c z = 0 := by
  classical
  induction s using Finset.induction with
  | empty => intro _ _ _ hz; exact (Finset.notMem_empty _ hz).elim
  | insert a t hat ih =>
    intro c hc
    have hshift : ∀ n : ℕ, ∑ z ∈ t, (c z * (z - a)) * z ^ n = 0 := fun n ↦ by
      have h1 := hc (n + 1)
      have h0 := congrArg (a * ·) (hc n)
      rw [Finset.sum_insert hat] at h1 h0
      rw [mul_zero, mul_add, Finset.mul_sum] at h0
      have hdiff : (∑ z ∈ t, c z * z ^ (n + 1)) - ∑ z ∈ t, a * (c z * z ^ n) =
          ∑ z ∈ t, (c z * (z - a)) * z ^ n := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [pow_succ]; ring
      rw [← hdiff]
      have hca : c a * a ^ (n + 1) = a * (c a * a ^ n) := by rw [pow_succ]; ring
      rw [hca] at h1
      exact sub_eq_zero.mpr (by linear_combination h1 - h0)
    have ht0 : ∀ z ∈ t, c z = 0 := fun z hzt ↦ by
      have hmul := ih (fun u ↦ c u * (u - a)) hshift z hzt
      have hza : z - a ≠ 0 := sub_ne_zero.mpr fun hza ↦ hat (hza ▸ hzt)
      exact (mul_eq_zero.mp hmul).resolve_right hza
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzt
    · have h0 := hc 0
      rw [Finset.sum_insert hat, pow_zero, mul_one,
        Finset.sum_eq_zero fun u hu ↦ by simp [ht0 u hu], add_zero] at h0
      exact h0
    · exact ht0 z hzt

/-- For any subset `U ⊆ Metric.ball (0 : ℂ) 1`, the Bergman reproducing kernels
`w ↦ reproducingKernel w.1 (hU w.2)` indexed by `w : U` are linearly independent over `ℂ`. -/
theorem linearIndependent_reproducingKernel {U : Set ℂ} (hU : U ⊆ ball (0 : ℂ) 1) :
    LinearIndependent ℂ (fun w : U ↦ reproducingKernel w.1 (hU w.2)) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  ext w₀
  by_contra hw₀
  have hmem₀ : w₀ ∈ l.support := Finsupp.mem_support_iff.mpr hw₀
  let s : Finset ℂ := l.support.image (fun w : U ↦ star (w : ℂ))
  let c : ℂ → ℂ := fun u ↦
    ∑ w ∈ l.support.filter (fun w : U ↦ star (w : ℂ) = u), l w
  have hsum_pow : ∀ n : ℕ, ∑ u ∈ s, c u * u ^ n = 0 := fun n ↦ by
    have htn := congrArg (taylorCoeffCLM 2 n) hl
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_zero] at htn
    simp_rw [map_smul, taylorCoeffCLM_reproducingKernel, smul_eq_mul] at htn
    have hfactor : (∑ x ∈ l.support, l x * (((n + 1 : ℕ) : ℂ) * star (x : ℂ) ^ n)) =
        ((n + 1 : ℕ) : ℂ) * ∑ x ∈ l.support, l x * star (x : ℂ) ^ n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hfactor] at htn
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hzero : ∑ x ∈ l.support, l x * star (x : ℂ) ^ n = 0 :=
      (mul_eq_zero.mp htn).resolve_left hn1
    rw [← hzero, Finset.sum_image' (fun x : U ↦ l x * star (x : ℂ) ^ n) fun u _ ↦ by
      dsimp only [c]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]]
  have hc0 := eq_zero_of_forall_sum_mul_pow_eq_zero s c hsum_pow (star (w₀ : ℂ))
    (Finset.mem_image_of_mem _ hmem₀)
  have hfilt : l.support.filter (fun w : U ↦ star (w : ℂ) = star (w₀ : ℂ)) = {w₀} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hst⟩ ↦ Subtype.ext (star_injective hst), ?_⟩
    rintro rfl; exact ⟨hmem₀, rfl⟩
  dsimp only [c] at hc0
  rw [hfilt, Finset.sum_singleton] at hc0
  exact hw₀ hc0

end ReproducingKernel

/-! ### Section 3: Vanishing Subspace $I(U)$, Open Restriction $A^2(\mathbb{D})|_U$, and `RKHS` -/

section VanishingAndRestriction

/-- The subspace $I(U) = \{f \in A^2(\mathbb{D}) : f|_U = 0\}$ of Bergman functions vanishing on
`U : Set ℂ`. -/
def vanishingSubmodule (U : Set ℂ) : Submodule ℂ (DiskBergmanSpace 2) where
  carrier := {f | ∀ z ∈ U, f z = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg z hz := by rw [add_apply, hf z hz, hg z hz, add_zero]
  smul_mem' c _ hf z hz := by rw [smul_apply, hf z hz, mul_zero]

/-- Definitional carrier of `DiskBergmanSpace.vanishingSubmodule`. -/
theorem vanishingSubmodule_def (U : Set ℂ) :
    (vanishingSubmodule U : Set (DiskBergmanSpace 2)) = {f | ∀ z ∈ U, f z = 0} :=
  rfl

@[simp, grind =]
theorem mem_vanishingSubmodule_iff {U : Set ℂ} {f : DiskBergmanSpace 2} :
    f ∈ vanishingSubmodule U ↔ ∀ z ∈ U, f z = 0 :=
  Iff.rfl

/-- For every subset `U ⊆ Metric.ball (0 : ℂ) 1`, `vanishingSubmodule U` is closed in
`DiskBergmanSpace 2`. -/
theorem isClosed_vanishingSubmodule {U : Set ℂ} (hU : U ⊆ ball (0 : ℂ) 1) :
    IsClosed (vanishingSubmodule U : Set (DiskBergmanSpace 2)) := by
  have heq : (vanishingSubmodule U : Set (DiskBergmanSpace 2)) =
      ⋂ z : U, (evalCLM 2 z.1 (hU z.2)) ⁻¹' {(0 : ℂ)} := by
    ext f
    simp
  rw [heq]
  exact isClosed_iInter fun z : U ↦ isClosed_singleton.preimage (evalCLM 2 z.1 (hU z.2)).continuous

/-- **Analytic identity theorem on $A^2(\mathbb{D})$**: for any nonempty open subset
`U ⊆ Metric.ball (0 : ℂ) 1`, the vanishing subspace `vanishingSubmodule U` is trivial (`⊥`). -/
theorem vanishingSubmodule_eq_bot {U : Set ℂ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ ball (0 : ℂ) 1) :
    vanishingSubmodule U = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨z₀, hz₀⟩ := hU_ne
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 z₀] 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds hz₀) fun z hz ↦ hf z hz
  have heqOn := f.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isConnected_ball zero_lt_one).isPreconnected (hU_sub hz₀) hev
  exact ext fun z hz ↦ heqOn hz

/-- For any nonempty open subset `U ⊆ Metric.ball (0 : ℂ) 1`, the orthogonal complement
`(vanishingSubmodule U)ᗮ` is `⊤`. -/
theorem orthogonal_vanishingSubmodule_eq_top {U : Set ℂ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ ball (0 : ℂ) 1) :
    (vanishingSubmodule U)ᗮ = ⊤ := by
  rw [vanishingSubmodule_eq_bot hU_open hU_ne hU_sub, Submodule.bot_orthogonal_eq_top]

/-- Complex-linear restriction map `DiskBergmanSpace 2 →ₗ[ℂ] (U → ℂ)` sending `f` to `f|_U`. -/
def restrictMap (U : Set ℂ) : DiskBergmanSpace 2 →ₗ[ℂ] (U → ℂ) where
  toFun f z := f z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `DiskBergmanSpace.restrictMap`. -/
theorem restrictMap_def (U : Set ℂ) (f : DiskBergmanSpace 2) :
    restrictMap U f = fun z : U ↦ f z.1 :=
  rfl

@[simp, grind =]
theorem restrictMap_apply (U : Set ℂ) (f : DiskBergmanSpace 2) (z : U) :
    restrictMap U f z = f z.1 :=
  rfl

/-- The kernel of `restrictMap U` equals `vanishingSubmodule U`. -/
theorem ker_restrictMap (U : Set ℂ) : LinearMap.ker (restrictMap U) = vanishingSubmodule U := by
  ext f
  simp [LinearMap.mem_ker, funext_iff]

/-- For any nonempty open subset `U ⊆ Metric.ball (0 : ℂ) 1`, `restrictMap U` is injective. -/
theorem restrictMap_injective {U : Set ℂ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ ball (0 : ℂ) 1) :
    Function.Injective (restrictMap U) := by
  rw [← LinearMap.ker_eq_bot, ker_restrictMap]
  exact vanishingSubmodule_eq_bot hU_open hU_ne hU_sub

/-- The space $A^2(\mathbb{D})|_U$ of restrictions of elements of `DiskBergmanSpace 2` to `U`.
Defined as a `def` (rather than `abbrev`) so its Hilbert-space and `RKHS` instances stay scoped to
`RestrictedBergman U`. -/
def RestrictedBergman (U : Set ℂ) : Type := ↥(LinearMap.range (restrictMap U))

/-- Additive commutative group structure on `RestrictedBergman U`. -/
instance instAddCommGroupRestrictedBergman (U : Set ℂ) :
    AddCommGroup (RestrictedBergman U) :=
  Submodule.addCommGroup (LinearMap.range (restrictMap U))

/-- Complex vector space structure on `RestrictedBergman U`. -/
instance instModuleRestrictedBergman (U : Set ℂ) :
    Module ℂ (RestrictedBergman U) :=
  Submodule.module (LinearMap.range (restrictMap U))

/-- Typeclass bundling that `U ⊆ ℂ` is a nonempty open subset of the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
class IsOpenSubdisc (U : Set ℂ) : Prop where
  /-- `U` is open in `ℂ`. -/
  isOpen : IsOpen U
  /-- `U` is nonempty. -/
  nonempty : U.Nonempty
  /-- `U` is contained in the open unit disc `Metric.ball (0 : ℂ) 1`. -/
  subset_ball : U ⊆ ball (0 : ℂ) 1

/-- Canonical `IsOpenSubdisc` witness for the open unit disc `Metric.ball (0 : ℂ) 1`. -/
instance instIsOpenSubdiscUnitBall : IsOpenSubdisc (ball (0 : ℂ) 1) where
  isOpen := isOpen_ball
  nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  subset_ball := Subset.rfl

/-- Canonical `IsOpenSubdisc` witness for any concentric open subdisc `Metric.ball (0 : ℂ) r`
with `0 < r` and `r ≤ 1`. -/
instance instIsOpenSubdiscConcentricBall {r : ℝ} [Fact (0 < r)] [Fact (r ≤ 1)] :
    IsOpenSubdisc (ball (0 : ℂ) r) where
  isOpen := isOpen_ball
  nonempty := ⟨0, mem_ball_self Fact.out⟩
  subset_ball := ball_subset_ball Fact.out

end VanishingAndRestriction

section OpenRestrictionRKHS

variable {U : Set ℂ} [IsOpenSubdisc U]

variable (U) in
/-- Complex-linear equivalence `DiskBergmanSpace 2 ≃ₗ[ℂ] RestrictedBergman U` induced by
restriction to a nonempty open subset `U ⊆ Metric.ball (0 : ℂ) 1`. -/
def restrictLinearEquiv : DiskBergmanSpace 2 ≃ₗ[ℂ] RestrictedBergman U :=
  LinearEquiv.ofInjective (restrictMap U)
    (by
      exact restrictMap_injective (IsOpenSubdisc.isOpen (U := U))
        (IsOpenSubdisc.nonempty (U := U)) (IsOpenSubdisc.subset_ball (U := U)))

/-- Normed additive commutative group structure on `RestrictedBergman U` transported from
`DiskBergmanSpace 2` along restriction. -/
instance instNormedAddCommGroupRestrictedBergman : NormedAddCommGroup (RestrictedBergman U) :=
  NormedAddCommGroup.induced (RestrictedBergman U) (DiskBergmanSpace 2)
    (restrictLinearEquiv U).symm.toLinearMap.toAddMonoidHom
    (by exact (restrictLinearEquiv U).symm.injective)

/-- Complex normed space structure on `RestrictedBergman U`. -/
instance instNormedSpaceRestrictedBergman : NormedSpace ℂ (RestrictedBergman U) :=
  NormedSpace.induced ℂ (RestrictedBergman U) (DiskBergmanSpace 2)
    (restrictLinearEquiv U).symm.toLinearMap

/-- Complex inner product space structure on `RestrictedBergman U` transported from
`DiskBergmanSpace 2` along restriction. -/
instance instInnerProductSpaceRestrictedBergman : InnerProductSpace ℂ (RestrictedBergman U) where
  toNormedSpace := instNormedSpaceRestrictedBergman
  inner g₁ g₂ := ⟪(restrictLinearEquiv U).symm g₁, (restrictLinearEquiv U).symm g₂⟫_ℂ
  norm_sq_eq_re_inner g := by exact norm_sq_eq_re_inner ((restrictLinearEquiv U).symm g)
  conj_inner_symm g₁ g₂ := by
    exact inner_conj_symm ((restrictLinearEquiv U).symm g₁) ((restrictLinearEquiv U).symm g₂)
  add_left g₁ g₂ g₃ := by
    change ⟪(restrictLinearEquiv U).symm (g₁ + g₂), (restrictLinearEquiv U).symm g₃⟫_ℂ = _
    rw [(restrictLinearEquiv U).symm.map_add, inner_add_left]
  smul_left g₁ g₂ c := by
    change ⟪(restrictLinearEquiv U).symm (c • g₁), (restrictLinearEquiv U).symm g₂⟫_ℂ = _
    rw [(restrictLinearEquiv U).symm.map_smul, inner_smul_left]

variable (U) in
/-- Surjective unitary restriction equivalence $A^2(\mathbb{D}) \xrightarrow{\sim}
A^2(\mathbb{D})|_U$ for a nonempty open subset `U ⊆ Metric.ball (0 : ℂ) 1`. -/
def restrictUnitary : DiskBergmanSpace 2 ≃ₗᵢ[ℂ] RestrictedBergman U where
  toLinearEquiv := restrictLinearEquiv U
  norm_map' f := by
    change ‖(restrictLinearEquiv U).symm (restrictLinearEquiv U f)‖ = ‖f‖
    rw [(restrictLinearEquiv U).symm_apply_apply]

/-- Completeness of `RestrictedBergman U` under the transported Bergman Hilbert norm. -/
instance instCompleteSpaceRestrictedBergman : CompleteSpace (RestrictedBergman U) :=
  (restrictUnitary U).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- Reproducing kernel Hilbert space structure on `RestrictedBergman U` ($A^2(\mathbb{D})|_U$) for
any nonempty open subset `U ⊆ Metric.ball (0 : ℂ) 1`. -/
instance instRKHSRestrictedBergman : RKHS ℂ (RestrictedBergman U) U ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : U ↦
    (evalCLM 2 z.1 (by exact IsOpenSubdisc.subset_ball z.2)).comp
      (restrictUnitary U).symm.toContinuousLinearEquiv.toContinuousLinearMap
  coeCLM_injective := by
    intro g₁ g₂ hg
    refine (restrictUnitary U).symm.injective ?_
    refine restrictMap_injective (IsOpenSubdisc.isOpen (U := U))
      (IsOpenSubdisc.nonempty (U := U)) (IsOpenSubdisc.subset_ball (U := U)) ?_
    funext z
    exact congrFun hg z

@[simp, grind =]
theorem restrictUnitary_apply (f : DiskBergmanSpace 2) (z : U) :
    restrictUnitary U f z = f z.1 := by
  change ((restrictUnitary U).symm (restrictUnitary U f)) z.1 = f z.1
  rw [(restrictUnitary U).symm_apply_apply]

@[simp, grind =]
theorem restrictUnitary_symm_apply (g : RestrictedBergman U) (z : U) :
    (restrictUnitary U).symm g z.1 = g z :=
  rfl

@[simp]
theorem restrictLinearEquiv_eq_restrictUnitary :
    restrictLinearEquiv U = (restrictUnitary U).toLinearEquiv :=
  rfl

private lemma mem_orthogonal_vanishingSubmodule (f : DiskBergmanSpace 2) :
    f ∈ (vanishingSubmodule U)ᗮ := by
  have htop := orthogonal_vanishingSubmodule_eq_top (IsOpenSubdisc.isOpen (U := U))
    (IsOpenSubdisc.nonempty (U := U)) (IsOpenSubdisc.subset_ball (U := U))
  rw [htop]
  exact Submodule.mem_top

variable (U) in
/-- Surjective unitary restriction equivalence $A^2(\mathbb{D}) \ominus I(U) \xrightarrow{\sim}
A^2(\mathbb{D})|_U$ from the orthogonal complement of `vanishingSubmodule U` onto
`RestrictedBergman U`. -/
def orthogonalVanishingUnitary : ↥(vanishingSubmodule U)ᗮ ≃ₗᵢ[ℂ] RestrictedBergman U :=
  ({ toFun := fun x : ↥(vanishingSubmodule U)ᗮ ↦ (x : DiskBergmanSpace 2)
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     invFun := fun f ↦ ⟨f, by exact mem_orthogonal_vanishingSubmodule f⟩
     left_inv := fun _ ↦ Subtype.ext rfl
     right_inv := fun _ ↦ rfl
     norm_map' := fun _ ↦ rfl } : ↥(vanishingSubmodule U)ᗮ ≃ₗᵢ[ℂ] DiskBergmanSpace 2).trans
    (restrictUnitary U)

/-- Formula relating `orthogonalVanishingUnitary U` to `restrictUnitary U`. -/
theorem orthogonalVanishingUnitary_def (x : ↥(vanishingSubmodule U)ᗮ) :
    orthogonalVanishingUnitary U x = restrictUnitary U (x : DiskBergmanSpace 2) :=
  rfl

@[simp, grind =]
theorem orthogonalVanishingUnitary_apply (x : ↥(vanishingSubmodule U)ᗮ) (z : U) :
    orthogonalVanishingUnitary U x z = (x : DiskBergmanSpace 2) z.1 :=
  restrictUnitary_apply (x : DiskBergmanSpace 2) z

@[simp]
theorem orthogonalVanishingUnitary_symm_coe (g : RestrictedBergman U) :
    (((orthogonalVanishingUnitary U).symm g : ↥(vanishingSubmodule U)ᗮ) : DiskBergmanSpace 2) =
      (restrictUnitary U).symm g :=
  rfl

@[simp]
theorem kerFun_restrictedBergman (w : U) :
    RKHS.kerFun (RestrictedBergman U) w 1 =
      restrictUnitary U (reproducingKernel w.1 (IsOpenSubdisc.subset_ball w.2)) := by
  refine ext_inner_right ℂ fun g ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
  set hw : (w : ℂ) ∈ ball (0 : ℂ) 1 := IsOpenSubdisc.subset_ball w.2
  have hg : g = restrictUnitary U ((restrictUnitary U).symm g) :=
    ((restrictUnitary U).apply_symm_apply g).symm
  conv_rhs => rw [hg]
  rw [(restrictUnitary U).inner_map_map, inner_reproducingKernel hw,
    restrictUnitary_symm_apply]

@[simp]
theorem kernel_restrictedBergman (z w : U) :
    RKHS.kernel (RestrictedBergman U) z w 1 = ((1 - star (w : ℂ) * (z : ℂ)) ^ 2)⁻¹ := by
  have hw : (w : ℂ) ∈ ball (0 : ℂ) 1 := IsOpenSubdisc.subset_ball w.2
  have hz : (z : ℂ) ∈ ball (0 : ℂ) 1 := IsOpenSubdisc.subset_ball z.2
  rw [← RKHS.kerFun_apply, kerFun_restrictedBergman, restrictUnitary_apply,
    reproducingKernel_apply_of_mem w.1 hw hz, diskBergmanKernel_def, inv_pow]

/-- Linear independence of the reproducing kernel sections
`w ↦ RKHS.kerFun (RestrictedBergman U) w 1` in `RestrictedBergman U` for any nonempty open subset
`U ⊆ Metric.ball (0 : ℂ) 1`. -/
theorem linearIndependent_kerFun_restrictedBergman :
    LinearIndependent ℂ (fun w : U ↦ RKHS.kerFun (RestrictedBergman U) w 1) := by
  have hsub : U ⊆ ball (0 : ℂ) 1 := IsOpenSubdisc.subset_ball (U := U)
  have hfun : (fun w : U ↦ RKHS.kerFun (RestrictedBergman U) w 1) =
      (restrictUnitary U).toLinearEquiv.toLinearMap ∘
        fun w : U ↦ reproducingKernel w.1 (hsub w.2) := by
    funext w
    exact kerFun_restrictedBergman w
  rw [hfun]
  exact (linearIndependent_reproducingKernel hsub).map'
    (restrictUnitary U).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (restrictUnitary U).injective)

end OpenRestrictionRKHS

end DiskBergmanSpace

end Complex
