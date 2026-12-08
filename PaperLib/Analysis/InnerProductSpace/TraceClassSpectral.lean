module

public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import PaperLib.Probability.Distributions.HilbertGaussian

import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Order.Northcott.Enumeration

/-!
# Arbitrary-Dimension Spectral Calculus, Operator Young Inequality, and Effective Dimension

This module develops continuous functional calculus on eigenvectors in arbitrary-dimensional
complete Hilbert spaces, real positive fractional powers `ContinuousLinearMap.posRpow`, the
operator Young inequality, Pythagorean and resolvent norm estimates for `(T + lam • 1) ^ (1 / 2)`
and `invSqrt (T + lam • 1)`, trace-class positive spectral decompositions (with antitone `ℕ`
enumeration via Northcott sublevel finiteness), Hilbert–Schmidt effective dimension
`ContinuousLinearMap.effectiveDimension`, and a concrete infinite-dimensional witness on
`ℓ²(ℕ, ℝ)`.

## Main declarations

* `ContinuousLinearMap.cfc_apply_eq_smul_of_continuousOn`,
  `ContinuousLinearMap.cfcSqrt_apply_eq_smul`, `ContinuousLinearMap.invSqrt_apply_eq_smul`:
  arbitrary-dimension eigenvector evaluation of `cfc`, `CFC.sqrt`, and `invSqrt` (generalizing
  the finite-dimensional lemmas in `PaperLib.Analysis.InnerProductSpace.PositivePerturbation`).
* `ContinuousLinearMap.posRpow`, `ContinuousLinearMap.posRpow_def`,
  `ContinuousLinearMap.posRpow_zero`, `ContinuousLinearMap.posRpow_one`,
  `ContinuousLinearMap.posRpow_half`, `ContinuousLinearMap.posRpow_add`,
  `ContinuousLinearMap.isSelfAdjoint_posRpow`, `ContinuousLinearMap.adjoint_posRpow`,
  `ContinuousLinearMap.nonneg_posRpow`, `ContinuousLinearMap.opNorm_posRpow_le`,
  `ContinuousLinearMap.posRpow_apply_of_apply_eq_smul`: real fractional powers
  `cfc (fun t : ℝ ↦ t ^ r) T` and their algebraic, order, norm, and eigenvector properties.
* `ContinuousLinearMap.smul_posRpow_le_add_smul`,
  `ContinuousLinearMap.norm_sq_cfcSqrt_add_smul_one`,
  `ContinuousLinearMap.norm_cfcSqrt_le_cfcSqrt_add_smul`,
  `ContinuousLinearMap.sqrt_mul_norm_le_cfcSqrt_add_smul`,
  `ContinuousLinearMap.norm_cfcSqrt_add_sqrt_mul_le`,
  `ContinuousLinearMap.norm_cfcSqrt_add_smul_le`,
  `ContinuousLinearMap.norm_smul_posRpow_le_cfcSqrt_add_smul`,
  `ContinuousLinearMap.opNorm_invSqrt_add_smul_comp_self_invSqrt_le`,
  `ContinuousLinearMap.opNorm_invSqrt_add_smul_comp_cfcSqrt_le`,
  `ContinuousLinearMap.isHilbertSchmidt_invSqrt_add_smul_comp`,
  `ContinuousLinearMap.hilbertSchmidtNorm_invSqrt_comp_le`,
  `ContinuousLinearMap.opNorm_invSqrt_comp_comp_invSqrt_le`: operator Young inequality,
  Pythagorean square-root identities, and `(T + lam • 1)⁻¹/²` operator/Hilbert–Schmidt bounds.
* `ContinuousLinearMap.exists_hilbertBasis_traceClass_pos`,
  `ContinuousLinearMap.exists_hilbertBasis_nat_antitone_of_traceClass_pos`: countable and
  antitone `ℕ`-indexed orthonormal eigenvector bases for positive trace-class operators on
  separable Hilbert spaces.
* `ContinuousLinearMap.effectiveDimension`, `ContinuousLinearMap.effectiveDimension_def`,
  `ContinuousLinearMap.effectiveDimension_nonneg`,
  `ContinuousLinearMap.isHilbertSchmidt_invSqrt_comp_cfcSqrt_of_mem_traceClass`,
  `ContinuousLinearMap.effectiveDimension_eq_tsum`,
  `ContinuousLinearMap.effectiveDimension_eq_operatorTrace`,
  `ContinuousLinearMap.effectiveDimension_le_operatorTrace_div`,
  `ContinuousLinearMap.norm_sq_invSqrt_eq_tsum`,
  `ContinuousLinearMap.sq_hilbertSchmidtNorm_invSqrt_comp_rankOne`: unbundled Hilbert–Schmidt
  effective dimension (distinct in name from `ContinuousLinearMap.effectiveDim` in
  `PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge`), trace/series formulas, and
  rank-one resolvent identities.
* `ContinuousLinearMap.witness_traceClass_effectiveDimension_lp_nat`: infinite-dimensional witness
  on `ℓ²(ℕ, ℝ)` with eigenvalues `(n + 1) ^ (-2 : ℝ)`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace ContinuousLinearMap

/-! ### Arbitrary-Dimension Eigenvector Functional Calculus and Positive Powers -/

section ArbitraryDimHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma real_smul_one_eq_ofReal (c : ℝ) :
    c • (1 : E →L[𝕜] E) = (c : 𝕜) • (1 : E →L[𝕜] E) := by
  rw [← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply ℝ 𝕜 (E →L[𝕜] E),
    Algebra.algebraMap_eq_smul_one, RCLike.algebraMap_eq_ofReal]

private lemma real_smul_apply (c : ℝ) (A : E →L[𝕜] E) (x : E) :
    (c • A) x = (c : 𝕜) • A x := by
  rw [← IsScalarTower.algebraMap_smul 𝕜 c A, RCLike.algebraMap_eq_ofReal, smul_apply]

private lemma re_inner_real_smul_one_right (c : ℝ) (x : E) :
    RCLike.re ⟪x, (c • (1 : E →L[𝕜] E)) x⟫_𝕜 = c * ‖x‖ ^ 2 := by
  rw [real_smul_one_eq_ofReal, smul_apply, one_apply_eq_self, inner_smul_right,
    RCLike.re_ofReal_mul, inner_self_eq_norm_sq]

private lemma real_algebraMap_apply (r : ℝ) (x : E) :
    (algebraMap ℝ (E →L[𝕜] E) r) x = (r : 𝕜) • x := by
  rw [Algebra.algebraMap_eq_smul_one, real_smul_one_eq_ofReal, smul_apply, one_apply_eq_self]

end ArbitraryDimHelpers

section ArbitraryDimCFC

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

private lemma mem_spectrum_of_apply_eq_smul {T : E →L[𝕜] E} {x : E}
    (hx0 : x ≠ 0) {μ : ℝ} (hx : T x = (μ : 𝕜) • x) : μ ∈ spectrum ℝ T := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, real_smul_one_eq_ofReal]
  intro hu
  have hker : ((μ : 𝕜) • (1 : E →L[𝕜] E) - T) x = 0 := by
    simp only [sub_apply, smul_apply, one_apply_eq_self, hx, sub_self]
  exact hx0 ((isUnit_iff_bijective.mp hu).injective (hker.trans (map_zero _).symm))

open scoped ContinuousFunctionalCalculus in
/-- **Arbitrary-dimension continuous functional calculus on an eigenvector.**
For any complete Hilbert space `E` over `RCLike 𝕜`, if `T : E →L[𝕜] E` is self-adjoint,
`T x = (μ : 𝕜) • x`, and `f : ℝ → ℝ` is continuous on `spectrum ℝ T`, then
`cfc f T x = (f μ : 𝕜) • x`. -/
theorem cfc_apply_eq_smul_of_continuousOn {T : E →L[𝕜] E} (hT : IsSelfAdjoint T)
    {x : E} {μ : ℝ} (hx : T x = (μ : 𝕜) • x) {f : ℝ → ℝ}
    (hf : ContinuousOn f (spectrum ℝ T)) :
    cfc f T x = (f μ : 𝕜) • x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  have hμ : μ ∈ spectrum ℝ T := mem_spectrum_of_apply_eq_smul hx0 hx
  have hkey : ∀ g : C(spectrum ℝ T, ℝ), cfcHom hT g x = (g ⟨μ, hμ⟩ : 𝕜) • x := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      have hconst : ContinuousMap.const (spectrum ℝ T) r =
          algebraMap ℝ C(spectrum ℝ T, ℝ) r := rfl
      rw [hconst, AlgHomClass.commutes (cfcHom hT) r, real_algebraMap_apply]
      rfl
    | id =>
      rw [cfcHom_id hT]
      exact hx
    | star_id =>
      have hstar : star (ContinuousMap.restrict (spectrum ℝ T) (.id ℝ)) =
          ContinuousMap.restrict (spectrum ℝ T) (.id ℝ) := by
        ext t; simp
      rw [hstar, cfcHom_id hT]
      exact hx
    | add g₁ g₂ hg₁ hg₂ =>
      rw [map_add, add_apply, hg₁, hg₂, ContinuousMap.add_apply, RCLike.ofReal_add, add_smul]
    | mul g₁ g₂ hg₁ hg₂ =>
      rw [map_mul, mul_def, comp_apply, hg₂, map_smul, hg₁, ContinuousMap.mul_apply, smul_smul,
        RCLike.ofReal_mul, mul_comm (g₂ ⟨μ, hμ⟩ : 𝕜)]
    | frequently g hfreq =>
      have hφ₁ : Continuous (fun h : C(spectrum ℝ T, ℝ) ↦ cfcHom hT h x) :=
        (apply 𝕜 E x).continuous.comp (cfcHom_continuous hT)
      have hφ₂ : Continuous (fun h : C(spectrum ℝ T, ℝ) ↦ (h ⟨μ, hμ⟩ : 𝕜) • x) := by fun_prop
      have hmem : g ∈ closure {h : C(spectrum ℝ T, ℝ) | cfcHom hT h x = (h ⟨μ, hμ⟩ : 𝕜) • x} :=
        hfreq.mem_closure
      rwa [(isClosed_eq hφ₁ hφ₂).closure_eq] at hmem
  rw [cfc_apply f T hT hf]
  exact hkey ⟨_, hf.domRestrict⟩

/-- **Arbitrary-dimension eigenvector action of `CFC.sqrt`.** If `0 ≤ T` and `T x = (μ : 𝕜) • x`,
then `CFC.sqrt T x = (Real.sqrt μ : 𝕜) • x`. -/
theorem cfcSqrt_apply_eq_smul {T : E →L[𝕜] E} (hT : 0 ≤ T) {x : E} {μ : ℝ}
    (hx : T x = (μ : 𝕜) • x) :
    CFC.sqrt T x = (Real.sqrt μ : 𝕜) • x := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  rw [CFC.sqrt_eq_real_sqrt T hT, cfcₙ_eq_cfc]
  exact cfc_apply_eq_smul_of_continuousOn hsa hx Real.continuous_sqrt.continuousOn

/-- **Arbitrary-dimension eigenvector action of `invSqrt`.** If `IsStrictlyPositive T` and
`T x = (μ : 𝕜) • x`, then `invSqrt T x = (((Real.sqrt μ)⁻¹ : ℝ) : 𝕜) • x`. -/
theorem invSqrt_apply_eq_smul {T : E →L[𝕜] E} (hT : IsStrictlyPositive T) {x : E} {μ : ℝ}
    (hx : T x = (μ : 𝕜) • x) :
    invSqrt T x = (((Real.sqrt μ)⁻¹ : ℝ) : 𝕜) • x := by
  have hsa : IsSelfAdjoint T := hT.nonneg.isSelfAdjoint
  have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (spectrum ℝ T) := by
    refine Real.continuous_sqrt.continuousOn.inv₀ fun t ht ↦ ?_
    exact (Real.sqrt_pos.mpr ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos T hsa).mp
      hT t ht)).ne'
  rw [invSqrt_def]
  exact cfc_apply_eq_smul_of_continuousOn hsa hx hcont

private lemma continuousOn_rpow_Ici_zero {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Ici 0) := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp only [Real.rpow_zero]; exact continuousOn_const
  · exact continuousOn_id.rpow_const fun _ _ ↦ Or.inr hrpos.le

/-- **Real positive fractional power `T.posRpow r = cfc (fun t : ℝ ↦ t ^ r) T`** via the real
continuous functional calculus on a complete Hilbert space over `RCLike 𝕜`. -/
noncomputable def posRpow (T : E →L[𝕜] E) (r : ℝ) : E →L[𝕜] E :=
  cfc (fun t : ℝ ↦ t ^ r) T

/-- Definitional formula for `ContinuousLinearMap.posRpow`. -/
theorem posRpow_def (T : E →L[𝕜] E) (r : ℝ) :
    T.posRpow r = cfc (fun t : ℝ ↦ t ^ r) T := rfl

/-- Zeroth real fractional power of a self-adjoint operator is the identity. -/
@[simp]
theorem posRpow_zero {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    T.posRpow 0 = 1 := by
  rw [posRpow_def]
  simp only [Real.rpow_zero]
  exact cfc_const_one ℝ T hT

/-- First real fractional power of a nonnegative operator is the operator itself. -/
@[simp]
theorem posRpow_one {T : E →L[𝕜] E} (hT : 0 ≤ T) :
    T.posRpow 1 = T := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  rw [posRpow_def]
  simp only [Real.rpow_one]
  exact cfc_id' ℝ T hsa

/-- Fractional power `1 / 2` of a nonnegative operator agrees with `CFC.sqrt`. -/
theorem posRpow_half {T : E →L[𝕜] E} (hT : 0 ≤ T) :
    T.posRpow (1 / 2) = CFC.sqrt T := by
  rw [posRpow_def, CFC.sqrt_eq_real_sqrt T hT, cfcₙ_eq_cfc]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
  exact (Real.sqrt_eq_rpow t).symm

/-- Exponent addition law for `posRpow` of a nonnegative operator at nonnegative exponents. -/
theorem posRpow_add {T : E →L[𝕜] E} (hT : 0 ≤ T) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    T.posRpow (r₁ + r₂) = T.posRpow r₁ ∘L T.posRpow r₂ := by
  have hspec : spectrum ℝ T ⊆ Set.Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hT ht
  have hc₁ : ContinuousOn (fun t : ℝ ↦ t ^ r₁) (spectrum ℝ T) :=
    (continuousOn_rpow_Ici_zero hr₁).mono hspec
  have hc₂ : ContinuousOn (fun t : ℝ ↦ t ^ r₂) (spectrum ℝ T) :=
    (continuousOn_rpow_Ici_zero hr₂).mono hspec
  rw [posRpow_def, posRpow_def, posRpow_def, ← mul_def, ← cfc_mul _ _ T hc₁ hc₂]
  refine cfc_congr fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hT ht
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · rcases eq_or_lt_of_le hr₁ with rfl | hr₁p <;> rcases eq_or_lt_of_le hr₂ with rfl | hr₂p
    · simp
    · simp [hr₂p.ne']
    · simp [hr₁p.ne']
    · simp [(add_pos hr₁p hr₂p).ne', hr₁p.ne', hr₂p.ne']
  · exact Real.rpow_add hpos r₁ r₂

/-- Every `posRpow` is self-adjoint. -/
theorem isSelfAdjoint_posRpow (T : E →L[𝕜] E) (r : ℝ) :
    IsSelfAdjoint (T.posRpow r) :=
  cfc_predicate _ T

/-- The adjoint of `T.posRpow r` equals `T.posRpow r`. -/
@[simp, grind =]
theorem adjoint_posRpow (T : E →L[𝕜] E) (r : ℝ) :
    (T.posRpow r).adjoint = T.posRpow r :=
  (isSelfAdjoint_posRpow T r).adjoint_eq

/-- For a nonnegative operator `T`, every `T.posRpow r` is nonnegative. -/
theorem nonneg_posRpow {T : E →L[𝕜] E} (hT : 0 ≤ T) (r : ℝ) :
    0 ≤ T.posRpow r := by
  rw [posRpow_def]
  exact cfc_nonneg fun t ht ↦ Real.rpow_nonneg (spectrum_nonneg_of_nonneg hT ht) r

/-- Operator-norm bound for `posRpow` at nonnegative exponents: `‖T.posRpow r‖ ≤ ‖T‖ ^ r`. -/
theorem opNorm_posRpow_le {T : E →L[𝕜] E} (hT : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r) :
    ‖T.posRpow r‖ ≤ ‖T‖ ^ r := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hT_le : T ≤ ‖T‖ • (1 : E →L[𝕜] E) :=
    (opNorm_le_iff_le_smul_one_of_nonneg hT (norm_nonneg T)).mp le_rfl
  have hspec_le : spectrum ℝ T ⊆ Set.Iic ‖T‖ :=
    (le_smul_one_iff_spectrum_subset_Iic hsa).mp hT_le
  have hpow_le : T.posRpow r ≤ (‖T‖ ^ r) • (1 : E →L[𝕜] E) := by
    rw [posRpow_def, ← Algebra.algebraMap_eq_smul_one, ← cfc_const (R := ℝ) (‖T‖ ^ r) T hsa,
      cfc_le_iff (f := fun t : ℝ ↦ t ^ r) (g := fun _ ↦ ‖T‖ ^ r) (a := T)
        ((continuousOn_rpow_Ici_zero hr).mono fun _ ht ↦ spectrum_nonneg_of_nonneg hT ht)
        continuousOn_const hsa]
    intro t ht
    exact Real.rpow_le_rpow (spectrum_nonneg_of_nonneg hT ht) (hspec_le ht) hr
  exact (opNorm_le_iff_le_smul_one_of_nonneg (nonneg_posRpow hT r)
    (Real.rpow_nonneg (norm_nonneg T) r)).mpr hpow_le

/-- Eigenvector evaluation of `posRpow` for a nonnegative operator and nonnegative exponent. -/
theorem posRpow_apply_of_apply_eq_smul {T : E →L[𝕜] E} (hT : 0 ≤ T) {r : ℝ} (hr : 0 ≤ r)
    {x : E} {μ : ℝ} (hx : T x = (μ : 𝕜) • x) :
    T.posRpow r x = ((μ ^ r : ℝ) : 𝕜) • x := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (spectrum ℝ T) :=
    (continuousOn_rpow_Ici_zero hr).mono fun _ ht ↦ spectrum_nonneg_of_nonneg hT ht
  rw [posRpow_def]
  exact cfc_apply_eq_smul_of_continuousOn hsa hx hcont

/-- Eigenvector evaluation of `posRpow` for a strictly positive operator and arbitrary real
exponent. -/
theorem posRpow_apply_of_apply_eq_smul_of_isStrictlyPositive {T : E →L[𝕜] E}
    (hT : IsStrictlyPositive T) (r : ℝ) {x : E} {μ : ℝ} (hx : T x = (μ : 𝕜) • x) :
    T.posRpow r x = ((μ ^ r : ℝ) : 𝕜) • x := by
  have hsa : IsSelfAdjoint T := hT.nonneg.isSelfAdjoint
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (spectrum ℝ T) :=
    continuousOn_id.rpow_const fun t ht ↦
      Or.inl ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos T hsa).mp hT t ht).ne'
  rw [posRpow_def]
  exact cfc_apply_eq_smul_of_continuousOn hsa hx hcont

end ArbitraryDimCFC

/-! ### Operator Young Inequality, Pythagorean Root Identity, and Resolvent Bounds -/

section OperatorYoungAndResolvent

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Operator Young inequality** for a nonnegative bounded operator `T : E →L[𝕜] E`:
for `0 < lam` and `0 ≤ r ≤ 1 / 2`,
`lam ^ (1 - 2 * r) • T.posRpow (2 * r) ≤ ((1 - 2 * r) * lam) • 1 + (2 * r) • T`. -/
theorem smul_posRpow_le_add_smul {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam r : ℝ} (hlam : 0 < lam)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    (lam ^ (1 - 2 * r)) • T.posRpow (2 * r) ≤
      ((1 - 2 * r) * lam) • (1 : E →L[𝕜] E) + (2 * r) • T := by
  have hsa : IsSelfAdjoint T := (nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have h2r0 : 0 ≤ 2 * r := by linarith
  have h1m0 : 0 ≤ 1 - 2 * r := by linarith
  have hspec : spectrum ℝ T ⊆ Set.Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hT ht
  have hcontL : ContinuousOn (fun t : ℝ ↦ lam ^ (1 - 2 * r) * t ^ (2 * r)) (spectrum ℝ T) :=
    continuousOn_const.mul ((continuousOn_rpow_Ici_zero h2r0).mono hspec)
  have hcontR : ContinuousOn (fun t : ℝ ↦ (1 - 2 * r) * lam + (2 * r) * t) (spectrum ℝ T) :=
    continuousOn_const.add (continuousOn_const.mul continuousOn_id)
  have hL : (lam ^ (1 - 2 * r)) • T.posRpow (2 * r) =
      cfc (fun t : ℝ ↦ lam ^ (1 - 2 * r) * t ^ (2 * r)) T := by
    rw [posRpow_def, cfc_const_mul _ _ T ((continuousOn_rpow_Ici_zero h2r0).mono hspec)]
  have hR : ((1 - 2 * r) * lam) • (1 : E →L[𝕜] E) + (2 * r) • T =
      cfc (fun t : ℝ ↦ (1 - 2 * r) * lam + (2 * r) * t) T := by
    rw [cfc_add (fun _ : ℝ ↦ (1 - 2 * r) * lam) (fun t : ℝ ↦ (2 * r) * t) (a := T)
        continuousOn_const (continuousOn_const.mul continuousOn_id),
      cfc_const ((1 - 2 * r) * lam) T hsa, Algebra.algebraMap_eq_smul_one,
      cfc_const_mul_id (2 * r) T hsa]
  rw [hL, hR, cfc_le_iff _ _ T hcontL hcontR hsa]
  intro t ht
  exact Real.geom_mean_le_arith_mean2_weighted h1m0 h2r0 hlam.le (hspec ht) (by ring)

/-- **Pythagorean square-root norm identity** for `T + lam • 1`:
for `0 ≤ T` and `0 ≤ lam`, `‖CFC.sqrt (T + lam • 1) x‖ ^ 2 = ‖CFC.sqrt T x‖ ^ 2 + lam * ‖x‖ ^ 2`.
-/
theorem norm_sq_cfcSqrt_add_smul_one {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : E) :
    ‖CFC.sqrt (T + lam • (1 : E →L[𝕜] E)) x‖ ^ 2 = ‖CFC.sqrt T x‖ ^ 2 + lam * ‖x‖ ^ 2 := by
  have hlam1 : 0 ≤ lam • (1 : E →L[𝕜] E) := by
    rw [real_smul_one_eq_ofReal, nonneg_iff_isPositive, isPositive_def']
    refine ⟨?_, fun y ↦ ?_⟩
    · rw [IsSelfAdjoint, star_smul, RCLike.star_def, RCLike.conj_ofReal, star_one]
    · rw [reApplyInnerSelf_apply, smul_apply, one_apply_eq_self, inner_smul_left,
        RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
      exact mul_nonneg hlam (sq_nonneg ‖y‖)
  have hS : 0 ≤ T + lam • (1 : E →L[𝕜] E) := add_nonneg hT hlam1
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
    ← inner_apply_eq_inner_cfcSqrt hS, ← inner_apply_eq_inner_cfcSqrt hT,
    add_apply, inner_add_right, map_add, re_inner_real_smul_one_right]

/-- Monotonicity of `‖CFC.sqrt · x‖` under adding `lam • 1` (`0 ≤ T`, `0 ≤ lam`). -/
theorem norm_cfcSqrt_le_cfcSqrt_add_smul {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : E) :
    ‖CFC.sqrt T x‖ ≤ ‖CFC.sqrt (T + lam • (1 : E →L[𝕜] E)) x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_cfcSqrt_add_smul_one hT hlam x]
  exact le_add_of_nonneg_right (mul_nonneg hlam (sq_nonneg ‖x‖))

/-- Lower bound `√lam * ‖x‖ ≤ ‖CFC.sqrt (T + lam • 1) x‖` (`0 ≤ T`, `0 ≤ lam`). -/
theorem sqrt_mul_norm_le_cfcSqrt_add_smul {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : E) :
    Real.sqrt lam * ‖x‖ ≤ ‖CFC.sqrt (T + lam • (1 : E →L[𝕜] E)) x‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, Real.sq_sqrt hlam, norm_sq_cfcSqrt_add_smul_one hT hlam x]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Upper bound `‖CFC.sqrt T x‖ + √lam * ‖x‖ ≤ √2 * ‖CFC.sqrt (T + lam • 1) x‖`. -/
theorem norm_cfcSqrt_add_sqrt_mul_le {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : E) :
    ‖CFC.sqrt T x‖ + Real.sqrt lam * ‖x‖ ≤
      Real.sqrt 2 * ‖CFC.sqrt (T + lam • (1 : E →L[𝕜] E)) x‖ := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  have hlam_sq : (Real.sqrt lam * ‖x‖) ^ 2 = lam * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam]
  rw [mul_pow, Real.sq_sqrt (by norm_num), norm_sq_cfcSqrt_add_smul_one hT hlam x]
  nlinarith [sq_nonneg (‖CFC.sqrt T x‖ - Real.sqrt lam * ‖x‖)]

/-- Triangle bound `‖CFC.sqrt (T + lam • 1) x‖ ≤ ‖CFC.sqrt T x‖ + √lam * ‖x‖`. -/
theorem norm_cfcSqrt_add_smul_le {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : E) :
    ‖CFC.sqrt (T + lam • (1 : E →L[𝕜] E)) x‖ ≤ ‖CFC.sqrt T x‖ + Real.sqrt lam * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hlam_sq : (Real.sqrt lam * ‖x‖) ^ 2 = lam * ‖x‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hlam]
  have hcross : 0 ≤ ‖CFC.sqrt T x‖ * (Real.sqrt lam * ‖x‖) := by positivity
  rw [norm_sq_cfcSqrt_add_smul_one hT hlam x]
  linarith [hlam_sq, hcross]

/-- **Vector-norm consequence of the operator Young inequality**: for `0 ≤ T`, `0 < lam`,
`0 ≤ r ≤ 1 / 2`, and `x : E`,
`‖((lam ^ (1 / 2 - r)) • T.posRpow r) x‖ ≤ ‖CFC.sqrt (T + lam • 1) x‖`. -/
theorem norm_smul_posRpow_le_cfcSqrt_add_smul {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam r : ℝ}
    (hlam : 0 < lam) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (x : E) :
    ‖((lam ^ (1 / 2 - r)) • T.posRpow r) x‖ ≤ ‖CFC.sqrt (T + lam • (1 : E →L[𝕜] E)) x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hPow2 : T.posRpow r ∘L T.posRpow r = T.posRpow (2 * r) := by
    rw [← posRpow_add hT hr0 hr0, two_mul]
  have hcoef : (lam ^ (1 / 2 - r)) ^ 2 = lam ^ (1 - 2 * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1
    ring
  have hLHS : ‖((lam ^ (1 / 2 - r)) • T.posRpow r) x‖ ^ 2 =
      RCLike.re ⟪((lam ^ (1 - 2 * r)) • T.posRpow (2 * r)) x, x⟫_𝕜 := by
    rw [real_smul_apply, norm_smul, RCLike.norm_ofReal,
      abs_of_nonneg (Real.rpow_nonneg hlam.le _), mul_pow, hcoef,
      norm_sq_eq_re_inner (𝕜 := 𝕜), ← (isSelfAdjoint_posRpow T r).isSymmetric.apply_clm _ _,
      ← comp_apply (f := T.posRpow r), hPow2, real_smul_apply, inner_smul_left,
      RCLike.conj_ofReal, RCLike.re_ofReal_mul]
  have hyoung := smul_posRpow_le_add_smul hT hlam hr0 hr1
  rw [le_def, isPositive_def'] at hyoung
  have hyx := hyoung.2 x
  rw [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg] at hyx
  have hRHS : RCLike.re ⟪(((1 - 2 * r) * lam) • (1 : E →L[𝕜] E) + (2 * r) • T) x, x⟫_𝕜 =
      (1 - 2 * r) * lam * ‖x‖ ^ 2 + (2 * r) * ‖CFC.sqrt T x‖ ^ 2 := by
    rw [add_apply, real_smul_apply, real_smul_apply, one_apply_eq_self, inner_add_left, map_add,
      inner_smul_left, inner_smul_left, RCLike.conj_ofReal, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
      inner_re_symm, inner_apply_eq_inner_cfcSqrt hT, ← norm_sq_eq_re_inner (𝕜 := 𝕜)]
  rw [hLHS, norm_sq_cfcSqrt_add_smul_one hT hlam.le x]
  have hle1 : (1 - 2 * r) * lam * ‖x‖ ^ 2 ≤ lam * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hlam.le (by linarith)) (sq_nonneg ‖x‖)
  have hle2 : (2 * r) * ‖CFC.sqrt T x‖ ^ 2 ≤ ‖CFC.sqrt T x‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (by linarith)
  linarith [hyx, hRHS]

private lemma isStrictlyPositive_add_smul_one {T : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) :
    IsStrictlyPositive (T + lam • (1 : E →L[𝕜] E)) := by
  have hlam_le : lam • (1 : E →L[𝕜] E) ≤ T + lam • (1 : E →L[𝕜] E) := by
    simpa only [zero_add] using add_le_add hT (le_rfl : lam • (1 : E →L[𝕜] E) ≤ _)
  have hsa_lam : IsSelfAdjoint (lam • (1 : E →L[𝕜] E)) := by
    rw [real_smul_one_eq_ofReal, IsSelfAdjoint, star_smul, RCLike.star_def,
      RCLike.conj_ofReal, star_one]
  exact isStrictlyPositive_of_smul_one_le ((nonneg_iff_isPositive.mp hT).isSelfAdjoint.add hsa_lam)
    hlam hlam_le

/-- For `0 ≤ T` and `0 < lam`, `‖invSqrt (T + lam • 1) ∘L T ∘L invSqrt (T + lam • 1)‖ ≤ 1`. -/
theorem opNorm_invSqrt_add_smul_comp_self_invSqrt_le {T : E →L[𝕜] E} (hT : 0 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖invSqrt (T + lam • (1 : E →L[𝕜] E)) ∘L T ∘L invSqrt (T + lam • (1 : E →L[𝕜] E))‖ ≤ 1 := by
  set S := T + lam • (1 : E →L[𝕜] E)
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_add_smul_one hT hlam
  set R := invSqrt S ∘L T ∘L invSqrt S
  have hRsa : IsSelfAdjoint R := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, adjoint_invSqrt,
      (nonneg_iff_isPositive.mp hT).isSelfAdjoint.adjoint_eq, comp_assoc]
  have hR_nn : 0 ≤ R := by
    rw [nonneg_iff_isPositive, isPositive_def']
    refine ⟨hRsa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply]
    change 0 ≤ RCLike.re ⟪invSqrt S (T (invSqrt S x)), x⟫_𝕜
    rw [← adjoint_inner_right (invSqrt S), adjoint_invSqrt]
    have hTpos := nonneg_iff_isPositive.mp hT
    simpa [reApplyInnerSelf_apply] using hTpos.re_inner_nonneg_left (invSqrt S x)
  have hR_le : R ≤ (1 : ℝ) • (1 : E →L[𝕜] E) := by
    rw [one_smul, le_def, isPositive_def']
    refine ⟨(IsSelfAdjoint.one (R := E →L[𝕜] E)).sub hRsa, fun x ↦ ?_⟩
    rw [reApplyInnerSelf_apply, sub_apply, one_apply_eq_self, inner_sub_left, map_sub,
      sub_nonneg]
    have h1 : RCLike.re ⟪x, x⟫_𝕜 = RCLike.re ⟪(invSqrt S ∘L S ∘L invSqrt S) x, x⟫_𝕜 := by
      rw [invSqrt_comp_self_comp_invSqrt hSsp, one_apply_eq_self]
    rw [h1]
    change RCLike.re ⟪invSqrt S (T (invSqrt S x)), x⟫_𝕜 ≤
      RCLike.re ⟪invSqrt S (S (invSqrt S x)), x⟫_𝕜
    rw [← adjoint_inner_right (invSqrt S), ← adjoint_inner_right (invSqrt S), adjoint_invSqrt]
    have hT_le_S : T ≤ S := by
      rw [le_def, show S - T = 0 + lam • (1 : E →L[𝕜] E) by simp only [S, zero_add]; abel,
        ← nonneg_iff_isPositive]
      exact (isStrictlyPositive_add_smul_one (T := (0 : E →L[𝕜] E)) le_rfl hlam).nonneg
    rw [le_def, isPositive_def'] at hT_le_S
    have hx := hT_le_S.2 (invSqrt S x)
    rwa [reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg] at hx
  exact (opNorm_le_iff_le_smul_one_of_nonneg hR_nn zero_le_one).mpr hR_le

/-- For `0 ≤ T` and `0 < lam`, `‖invSqrt (T + lam • 1) ∘L CFC.sqrt T‖ ≤ 1`. -/
theorem opNorm_invSqrt_add_smul_comp_cfcSqrt_le {T : E →L[𝕜] E} (hT : 0 ≤ T)
    {lam : ℝ} (hlam : 0 < lam) :
    ‖invSqrt (T + lam • (1 : E →L[𝕜] E)) ∘L CFC.sqrt T‖ ≤ 1 := by
  set S := T + lam • (1 : E →L[𝕜] E)
  set A := invSqrt S ∘L CFC.sqrt T
  have hAA : A ∘L A.adjoint = invSqrt S ∘L T ∘L invSqrt S := by
    rw [adjoint_comp, adjoint_cfcSqrt, adjoint_invSqrt, comp_assoc, ← comp_assoc (CFC.sqrt T),
      cfcSqrt_comp_cfcSqrt hT]
  have hsq : ‖A‖ ^ 2 ≤ 1 := by
    rw [sq, ← LinearIsometryEquiv.norm_map adjoint A, ← norm_adjoint_comp_self A.adjoint,
      adjoint_adjoint, hAA]
    exact opNorm_invSqrt_add_smul_comp_self_invSqrt_le hT hlam
  exact (sq_le_sq₀ (norm_nonneg A) zero_le_one).mp (by simpa using hsq)

/-- Left composition with `invSqrt (T + lam • 1)` preserves the Hilbert–Schmidt property. -/
theorem isHilbertSchmidt_invSqrt_add_smul_comp {T A : E →L[𝕜] E} (lam : ℝ)
    (hA : A.IsHilbertSchmidt) :
    ((invSqrt (T + lam • (1 : E →L[𝕜] E))).comp A).IsHilbertSchmidt :=
  hA.comp_left _

/-- Hilbert–Schmidt norm bound: for `0 ≤ T`, `0 < lam`, and Hilbert–Schmidt `A`,
`‖invSqrt (T + lam • 1) ∘L A‖_HS ≤ (√lam)⁻¹ * ‖A‖_HS`. -/
theorem hilbertSchmidtNorm_invSqrt_comp_le {T A : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) (hA : A.IsHilbertSchmidt) :
    ((invSqrt (T + lam • (1 : E →L[𝕜] E))).comp A).hilbertSchmidtNorm ≤
      (Real.sqrt lam)⁻¹ * A.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hle := hilbertSchmidtNorm_comp_comp_le (invSqrt (T + lam • (1 : E →L[𝕜] E))) A
    (ContinuousLinearMap.id 𝕜 E) b (hA.hilbertSchmidtEnergy_ne_top b)
  rw [comp_id] at hle
  have h1 : ‖invSqrt (T + lam • (1 : E →L[𝕜] E))‖ ≤ (Real.sqrt lam)⁻¹ := by
    refine opNorm_invSqrt_le hlam ?_
    simpa only [zero_add] using add_le_add hT (le_rfl : lam • (1 : E →L[𝕜] E) ≤ _)
  have h2 : ‖invSqrt (T + lam • (1 : E →L[𝕜] E))‖ * A.hilbertSchmidtNorm *
      ‖ContinuousLinearMap.id 𝕜 E‖ ≤ (Real.sqrt lam)⁻¹ * A.hilbertSchmidtNorm := by
    have hnorm1 : ‖invSqrt (T + lam • (1 : E →L[𝕜] E))‖ * A.hilbertSchmidtNorm *
        ‖ContinuousLinearMap.id 𝕜 E‖ ≤
        ‖invSqrt (T + lam • (1 : E →L[𝕜] E))‖ * A.hilbertSchmidtNorm :=
      mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) A.hilbertSchmidtNorm_nonneg)
        ContinuousLinearMap.norm_id_le
    exact hnorm1.trans (mul_le_mul_of_nonneg_right h1 A.hilbertSchmidtNorm_nonneg)
  exact hle.trans h2

/-- Operator-norm bound for two-sided resolvent sandwiching of a Hilbert–Schmidt operator:
for `0 ≤ T`, `0 < lam`, and Hilbert–Schmidt `A`,
`‖invSqrt (T + lam • 1) ∘L A ∘L invSqrt (T + lam • 1)‖ ≤
  (√lam)⁻¹ * ‖invSqrt (T + lam • 1) ∘L A‖_HS`. -/
theorem opNorm_invSqrt_comp_comp_invSqrt_le {T A : E →L[𝕜] E} (hT : 0 ≤ T) {lam : ℝ}
    (hlam : 0 < lam) (hA : A.IsHilbertSchmidt) :
    ‖invSqrt (T + lam • (1 : E →L[𝕜] E)) ∘L A ∘L invSqrt (T + lam • (1 : E →L[𝕜] E))‖ ≤
      (Real.sqrt lam)⁻¹ * ((invSqrt (T + lam • (1 : E →L[𝕜] E))).comp A).hilbertSchmidtNorm := by
  set L := (invSqrt (T + lam • (1 : E →L[𝕜] E))).comp A
  have hL : L.IsHilbertSchmidt := isHilbertSchmidt_invSqrt_add_smul_comp lam hA
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  have hL_norm : ‖L‖ ≤ L.hilbertSchmidtNorm := norm_le_hilbertSchmidtNorm L b
    (hL.hilbertSchmidtEnergy_ne_top b)
  have hinv : ‖invSqrt (T + lam • (1 : E →L[𝕜] E))‖ ≤ (Real.sqrt lam)⁻¹ := by
    refine opNorm_invSqrt_le hlam ?_
    simpa only [zero_add] using add_le_add hT (le_rfl : lam • (1 : E →L[𝕜] E) ≤ _)
  rw [← comp_assoc]
  calc ‖L ∘L invSqrt (T + lam • (1 : E →L[𝕜] E))‖
      ≤ ‖L‖ * ‖invSqrt (T + lam • (1 : E →L[𝕜] E))‖ := opNorm_comp_le _ _
    _ ≤ L.hilbertSchmidtNorm * (Real.sqrt lam)⁻¹ :=
        mul_le_mul hL_norm hinv (norm_nonneg _) L.hilbertSchmidtNorm_nonneg
    _ = (Real.sqrt lam)⁻¹ * L.hilbertSchmidtNorm := mul_comm _ _

end OperatorYoungAndResolvent

/-! ### Trace-Class Spectral Decomposition and Effective Dimension -/

section TraceClassHelpers

universe v

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma countable_of_hilbertBasis {ι : Type*} [SecondCountableTopology H]
    (b : HilbertBasis ι ℝ H) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (b i) (2⁻¹ : ℝ))
    ?_ (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  refine Metric.ball_disjoint_ball ?_
  have hsq : dist (b i) (b j) ^ 2 = 2 := by
    rw [dist_eq_norm, @norm_sub_sq ℝ, b.orthonormal.1 i, b.orthonormal.1 j, b.orthonormal.2 hij]
    norm_num
  nlinarith [dist_nonneg (x := b i) (y := b j)]

private lemma eig_nonneg_of_nonneg {ι : Type*} {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (e : HilbertBasis ι ℝ H) (s : ι → ℝ) (heig : ∀ j, Γ (e j) = s j • e j) (j : ι) :
    0 ≤ s j := by
  have hinner : 0 ≤ ⟪Γ (e j), e j⟫_ℝ := by
    simpa [reApplyInnerSelf_apply] using (nonneg_iff_isPositive.mp hΓ).re_inner_nonneg_left (e j)
  rwa [heig j, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow,
    mul_one] at hinner

end TraceClassHelpers

section TraceClassSpectral

universe v

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_eigBasis_mem_traceClass_pos {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ∃ (ι : Type v) (e : HilbertBasis ι ℝ H) (s : ι → ℝ),
      (∀ j, 0 ≤ s j) ∧ Summable s ∧ (∀ j, Γ (e j) = s j • e j) ∧
        Γ.operatorTrace = ∑' j, s j := by
  have hfin : Γ.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hΓ_tc
  have hcomp : IsCompactOperator Γ := isCompactOperator_of_nuclearENorm_ne_top hfin
  have hsym : (Γ : H →ₗ[ℝ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hΓ).isSelfAdjoint
  obtain ⟨ι, e, s, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hcomp hsym
  have heig : ∀ j, Γ (e j) = s j • e j := fun j ↦ by
    have hact := (hev j).apply_eq_smul
    simpa [congrFun hb j] using hact
  have hs0 : ∀ j, 0 ≤ s j := eig_nonneg_of_nonneg hΓ e s heig
  have hdiag (j : ι) : ⟪e j, Γ (e j)⟫_ℝ = s j := by
    rw [heig j, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow,
      mul_one]
  have hs_sum : Summable s := by
    refine (summable_norm_inner_apply_of_mem_traceClass hΓ_tc e).congr fun j ↦ ?_
    rw [hdiag j, Real.norm_of_nonneg (hs0 j)]
  have htr : Γ.operatorTrace = ∑' j, s j := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hΓ_tc e]
    exact tsum_congr fun j ↦ hdiag j
  exact ⟨ι, e, s, hs0, hs_sum, heig, htr⟩

/-- **Spectral decomposition of a positive trace-class operator on a separable real Hilbert
space**: there exist a `Countable` index type `ι`, a Hilbert basis `e : HilbertBasis ι ℝ H`, and
summable nonnegative eigenvalues `s : ι → ℝ` such that `Γ (e j) = s j • e j`,
`Γ.operatorTrace = ∑' j, s j`, and `ker Γ = ⊥ ↔ ∀ j, 0 < s j`. -/
theorem exists_hilbertBasis_traceClass_pos [SecondCountableTopology H] {Γ : H →L[ℝ] H}
    (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    ∃ (ι : Type v) (e : HilbertBasis ι ℝ H) (s : ι → ℝ),
      Countable ι ∧ (∀ j, 0 ≤ s j) ∧ Summable s ∧
        (∀ j, Γ (e j) = s j • e j) ∧ Γ.operatorTrace = ∑' j, s j ∧
        (LinearMap.ker (Γ : H →ₗ[ℝ] H) = ⊥ ↔ ∀ j, 0 < s j) := by
  obtain ⟨ι, e, s, hs0, hs_sum, heig, htr⟩ := exists_eigBasis_mem_traceClass_pos hΓ hΓ_tc
  have hcount : Countable ι := countable_of_hilbertBasis e
  have hsym : (Γ : H →ₗ[ℝ] H).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hΓ).isSelfAdjoint
  have hker : LinearMap.ker (Γ : H →ₗ[ℝ] H) = ⊥ ↔ ∀ j, 0 < s j := by
    refine ⟨fun hbot j ↦ ?_, fun hpos ↦ ?_⟩
    · refine lt_of_le_of_ne (hs0 j) fun h0 ↦ ?_
      have hmem : e j ∈ LinearMap.ker (Γ : H →ₗ[ℝ] H) := by
        simp [LinearMap.mem_ker, heig j, ← h0]
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 := e.orthonormal.1 j
      simp [hmem] at h1
    · rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, coe_coe] at hx
      apply e.repr.injective
      ext j
      have hj : s j * ⟪e j, x⟫_ℝ = 0 := by
        have hsymx : ⟪Γ (e j), x⟫_ℝ = ⟪e j, Γ x⟫_ℝ := hsym (e j) x
        rw [hx, inner_zero_right, heig j, real_inner_smul_left] at hsymx
        exact hsymx
      simp only [e.repr_apply_apply, map_zero]
      exact (mul_eq_zero.mp hj).resolve_left (hpos j).ne'
  exact ⟨ι, e, s, hcount, hs0, hs_sum, heig, htr, hker⟩

/-- **Decreasing `ℕ`-enumeration for an injective positive trace-class operator** on an
infinite-dimensional separable complete real Hilbert space. -/
theorem exists_hilbertBasis_nat_antitone_of_traceClass_pos [SecondCountableTopology H]
    (hinf : ¬ FiniteDimensional ℝ H) {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    (hker : LinearMap.ker (Γ : H →ₗ[ℝ] H) = ⊥) :
    ∃ (e : HilbertBasis ℕ ℝ H) (s : ℕ → ℝ),
      Antitone s ∧ (∀ j, 0 < s j) ∧ Summable s ∧ Tendsto s atTop (𝓝 0) ∧
        (∀ j, Γ (e j) = s j • e j) ∧ Γ.operatorTrace = ∑' j, s j := by
  obtain ⟨ι, e₀, s₀, _, _, hs₀_sum, heig₀, htr₀, hker₀⟩ :=
    exists_hilbertBasis_traceClass_pos hΓ hΓ_tc
  have hs₀_pos : ∀ j, 0 < s₀ j := hker₀.mp hker
  have hι_inf : Infinite ι := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e₀)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range e₀)
    have hcl : IsClosed (Submodule.span ℝ (Set.range e₀) : Set H) :=
      (Submodule.span ℝ (Set.range e₀)).isClosed_of_finiteDimensional
    have htop : Submodule.span ℝ (Set.range e₀) = ⊤ := by
      rw [← hcl.submodule_topologicalClosure_eq, e₀.dense_span]
    have hfd_top : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := htop ▸ hfd
    let _ : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := hfd_top
    exact hinf (Submodule.topEquiv (R := ℝ) (M := H)).finiteDimensional
  have hsublevel : ∀ a : ℝ, {j : ι | (s₀ j)⁻¹ ≤ a}.Finite := fun a ↦ by
    rcases le_or_gt a 0 with ha | ha
    · have hempty : {j : ι | (s₀ j)⁻¹ ≤ a} = ∅ := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact ha.trans_lt (inv_pos.mpr (hs₀_pos j))
      rw [hempty]
      exact Set.finite_empty
    · have hnull : Tendsto s₀ cofinite (𝓝 0) := hs₀_sum.tendsto_cofinite_zero
      have hfin : {j : ι | a⁻¹ ≤ s₀ j}.Finite := by
        simpa only [Filter.eventually_cofinite, not_lt] using
          hnull.eventually_lt_const (inv_pos.mpr ha)
      refine hfin.subset fun j hj ↦ ?_
      rw [Set.mem_ofPred_eq] at hj ⊢
      exact (inv_le_comm₀ (hs₀_pos j) ha).mp hj
  obtain ⟨σ, hσ_mono⟩ :=
    TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le (fun j ↦ (s₀ j)⁻¹) hsublevel
  let s : ℕ → ℝ := s₀ ∘ σ
  have hs_pos : ∀ n, 0 < s n := fun n ↦ hs₀_pos (σ n)
  have hs_anti : Antitone s := fun m n hmn ↦ by
    have hle : (s m)⁻¹ ≤ (s n)⁻¹ := hσ_mono hmn
    exact (inv_le_inv₀ (hs_pos m) (hs_pos n)).mp hle
  have hsp : ⊤ ≤ (Submodule.span ℝ (Set.range (e₀ ∘ σ))).topologicalClosure := by
    rw [σ.surjective.range_comp]
    exact e₀.dense_span.ge
  let e : HilbertBasis ℕ ℝ H := HilbertBasis.mk (e₀.orthonormal.comp σ σ.injective) hsp
  have he_apply (n : ℕ) : e n = e₀ (σ n) :=
    congrFun (HilbertBasis.coe_mk (e₀.orthonormal.comp σ σ.injective) hsp) n
  have hs_sum : Summable s := σ.summable_iff.mpr hs₀_sum
  refine ⟨e, s, hs_anti, hs_pos, hs_sum, hs_sum.tendsto_atTop_zero, fun n ↦ ?_, ?_⟩
  · rw [he_apply n]; exact heig₀ (σ n)
  · rw [htr₀]; exact (σ.tsum_eq s₀).symm

/-- **Effective dimension** (degrees of freedom) of a bounded operator `Γ : H →L[ℝ] H` at
regularization parameter `lam : ℝ`, defined as the squared Hilbert–Schmidt norm
`‖invSqrt (Γ + lam • 1) ∘L CFC.sqrt Γ‖_HS ^ 2`.
(Named `effectiveDimension` to avoid colliding with `ContinuousLinearMap.effectiveDim` in
`PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge`.) -/
noncomputable def effectiveDimension (Γ : H →L[ℝ] H) (lam : ℝ) : ℝ :=
  ((invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp (CFC.sqrt Γ)).hilbertSchmidtNorm ^ 2

/-- Definitional formula for `ContinuousLinearMap.effectiveDimension`. -/
theorem effectiveDimension_def (Γ : H →L[ℝ] H) (lam : ℝ) :
    Γ.effectiveDimension lam =
      ((invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp (CFC.sqrt Γ)).hilbertSchmidtNorm ^ 2 := rfl

/-- `ContinuousLinearMap.effectiveDimension` is always nonnegative. -/
theorem effectiveDimension_nonneg (Γ : H →L[ℝ] H) (lam : ℝ) :
    0 ≤ Γ.effectiveDimension lam :=
  sq_nonneg _

private lemma isHilbertSchmidt_cfcSqrt_of_mem_traceClass {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule) :
    (CFC.sqrt Γ).IsHilbertSchmidt := by
  obtain ⟨ι, e, s, hs0, hs_sum, heig, _⟩ := exists_eigBasis_mem_traceClass_pos hΓ hΓ_tc
  rw [isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ e, hilbertSchmidtEnergy_def]
  have hterm (j : ι) : ‖CFC.sqrt Γ (e j)‖ₑ ^ 2 = ENNReal.ofReal (s j) := by
    rw [cfcSqrt_apply_eq_smul hΓ (heig j), RCLike.ofReal_real_eq_id, id_eq, eNorm_smul,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← ofReal_norm,
      e.orthonormal.1 j, ENNReal.ofReal_one, mul_one, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt (hs0 j)]
  simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg hs0 hs_sum]
  exact ENNReal.ofReal_ne_top

/-- For positive trace-class `Γ` and `0 < lam`, `invSqrt (Γ + lam • 1) ∘L CFC.sqrt Γ` is
Hilbert–Schmidt. -/
theorem isHilbertSchmidt_invSqrt_comp_cfcSqrt_of_mem_traceClass {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {lam : ℝ} (_hlam : 0 < lam) :
    ((invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp (CFC.sqrt Γ)).IsHilbertSchmidt :=
  (isHilbertSchmidt_cfcSqrt_of_mem_traceClass hΓ hΓ_tc).comp_left _

/-- **Eigenvalue series formula for effective dimension**: in any Hilbert basis `(e, s)` of
eigenvectors of a positive trace-class operator `Γ`,
`Γ.effectiveDimension lam = ∑' j, s j / (s j + lam)`. -/
theorem effectiveDimension_eq_tsum {ι : Type*} {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {lam : ℝ} (hlam : 0 < lam) (e : HilbertBasis ι ℝ H) (s : ι → ℝ)
    (heig : ∀ j, Γ (e j) = s j • e j) :
    Γ.effectiveDimension lam = ∑' j, s j / (s j + lam) := by
  have hSsp : IsStrictlyPositive (Γ + lam • (1 : H →L[ℝ] H)) :=
    isStrictlyPositive_add_smul_one hΓ hlam
  have hHS := isHilbertSchmidt_invSqrt_comp_cfcSqrt_of_mem_traceClass hΓ hΓ_tc hlam
  rw [effectiveDimension_def, ← hHS.tsum_norm_sq_apply e]
  refine tsum_congr fun j ↦ ?_
  have hsj : 0 ≤ s j := eig_nonneg_of_nonneg hΓ e s heig j
  have heig_shift : (Γ + lam • (1 : H →L[ℝ] H)) (e j) = (s j + lam) • e j := by
    simp only [add_apply, smul_apply, one_apply_eq_self, heig j, add_smul]
  rw [comp_apply, cfcSqrt_apply_eq_smul hΓ (heig j), RCLike.ofReal_real_eq_id, id_eq, map_smul,
    invSqrt_apply_eq_smul hSsp heig_shift, RCLike.ofReal_real_eq_id, id_eq, smul_smul, norm_smul,
    e.orthonormal.1 j, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))),
    mul_pow, inv_pow, Real.sq_sqrt hsj]
  rw [show Add.add (s j) lam = s j + lam from rfl, Real.sq_sqrt (by linarith), ← div_eq_mul_inv]

/-- **Canonical-trace formula for effective dimension**: for positive trace-class `Γ` and `0 < lam`,
`Γ.effectiveDimension lam = (Ring.inverse (Γ + lam • 1) ∘L Γ).operatorTrace`. -/
theorem effectiveDimension_eq_operatorTrace {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {lam : ℝ} (hlam : 0 < lam) :
    Γ.effectiveDimension lam =
      (Ring.inverse (Γ + lam • (1 : H →L[ℝ] H)) ∘L Γ).operatorTrace := by
  set S := Γ + lam • (1 : H →L[ℝ] H)
  have hSsp : IsStrictlyPositive S := isStrictlyPositive_add_smul_one hΓ hlam
  set A := (invSqrt S).comp (CFC.sqrt Γ)
  have hA : A.IsHilbertSchmidt :=
    isHilbertSchmidt_invSqrt_comp_cfcSqrt_of_mem_traceClass hΓ hΓ_tc hlam
  have hnorm_inner : A.hilbertSchmidtNorm ^ 2 =
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner A A := by
    rw [PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
      RCLike.ofReal_real_eq_id, id_eq]
  have hAA : A ∘L A.adjoint = (invSqrt S ∘L Γ) ∘L invSqrt S := by
    rw [adjoint_comp, adjoint_cfcSqrt, adjoint_invSqrt, comp_assoc,
      ← comp_assoc (CFC.sqrt Γ), cfcSqrt_comp_cfcSqrt hΓ, comp_assoc]
  have hΓ_fin : Γ.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] using hΓ_tc
  have hinvΓ_fin : (invSqrt S ∘L Γ).nuclearENorm < ∞ := by
    have hle := nuclearENorm_comp_comp_le (invSqrt S) Γ (ContinuousLinearMap.id ℝ H)
    rw [comp_id] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hΓ_fin) eNorm_lt_top)
  calc Γ.effectiveDimension lam
      = PaperLib.ContinuousLinearMap.hilbertSchmidtInner A A := by
          rw [effectiveDimension_def, hnorm_inner]
    _ = (A.adjoint ∘L A).operatorTrace := (operatorTrace_adjoint_comp A A).symm
    _ = (A ∘L A.adjoint).operatorTrace := hA.adjoint.operatorTrace_comp_comm hA
    _ = ((invSqrt S ∘L Γ) ∘L invSqrt S).operatorTrace := by rw [hAA]
    _ = (invSqrt S ∘L (invSqrt S ∘L Γ)).operatorTrace :=
        (operatorTrace_comp_comm hinvΓ_fin (invSqrt S)).symm
    _ = (Ring.inverse S ∘L Γ).operatorTrace := by
        rw [← comp_assoc, invSqrt_comp_invSqrt_eq_inv hSsp]

/-- **Upper bound on effective dimension by trace**: for positive trace-class `Γ` and `0 < lam`,
`Γ.effectiveDimension lam ≤ Γ.operatorTrace / lam`. -/
theorem effectiveDimension_le_operatorTrace_div {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    (hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule)
    {lam : ℝ} (hlam : 0 < lam) :
    Γ.effectiveDimension lam ≤ Γ.operatorTrace / lam := by
  have hsqrt_hs : (CFC.sqrt Γ).IsHilbertSchmidt :=
    isHilbertSchmidt_cfcSqrt_of_mem_traceClass hΓ hΓ_tc
  have hbound := hilbertSchmidtNorm_invSqrt_comp_le hΓ hlam hsqrt_hs
  have hsq : Γ.effectiveDimension lam ≤ lam⁻¹ * (CFC.sqrt Γ).hilbertSchmidtNorm ^ 2 := by
    rw [effectiveDimension_def]
    calc ((invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp (CFC.sqrt Γ)).hilbertSchmidtNorm ^ 2
        ≤ ((Real.sqrt lam)⁻¹ * (CFC.sqrt Γ).hilbertSchmidtNorm) ^ 2 :=
          pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hbound 2
      _ = lam⁻¹ * (CFC.sqrt Γ).hilbertSchmidtNorm ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le]
  have htr : (CFC.sqrt Γ).hilbertSchmidtNorm ^ 2 = Γ.operatorTrace := by
    have hinner : (CFC.sqrt Γ).hilbertSchmidtNorm ^ 2 =
        PaperLib.ContinuousLinearMap.hilbertSchmidtInner (CFC.sqrt Γ) (CFC.sqrt Γ) := by
      rw [PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
        RCLike.ofReal_real_eq_id, id_eq]
    rw [hinner, ← operatorTrace_adjoint_comp (CFC.sqrt Γ) (CFC.sqrt Γ), adjoint_cfcSqrt,
      cfcSqrt_comp_cfcSqrt hΓ]
  rwa [htr, inv_mul_eq_div] at hsq

/-- **Parseval series for `‖invSqrt (Γ + lam • 1) x‖ ^ 2`** in any orthonormal eigenvector basis
`(e, s)` of `Γ`. -/
theorem norm_sq_invSqrt_eq_tsum {ι : Type*} {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ) {lam : ℝ}
    (hlam : 0 < lam) (e : HilbertBasis ι ℝ H) (s : ι → ℝ)
    (heig : ∀ k, Γ (e k) = s k • e k) (x : H) :
    ‖invSqrt (Γ + lam • (1 : H →L[ℝ] H)) x‖ ^ 2 = ∑' k, ⟪x, e k⟫_ℝ ^ 2 / (s k + lam) := by
  have hSsp : IsStrictlyPositive (Γ + lam • (1 : H →L[ℝ] H)) :=
    isStrictlyPositive_add_smul_one hΓ hlam
  have hparseval : ‖invSqrt (Γ + lam • (1 : H →L[ℝ] H)) x‖ ^ 2 =
      ∑' k, ⟪invSqrt (Γ + lam • (1 : H →L[ℝ] H)) x, e k⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← e.tsum_inner_mul_inner
      (invSqrt (Γ + lam • (1 : H →L[ℝ] H)) x) (invSqrt (Γ + lam • (1 : H →L[ℝ] H)) x)]
    exact tsum_congr fun k ↦ by rw [real_inner_comm (e k), ← sq]
  rw [hparseval]
  refine tsum_congr fun k ↦ ?_
  have hsk : 0 ≤ s k := eig_nonneg_of_nonneg hΓ e s heig k
  have heig_shift : (Γ + lam • (1 : H →L[ℝ] H)) (e k) = (s k + lam) • e k := by
    simp only [add_apply, smul_apply, one_apply_eq_self, heig k, add_smul]
  have hinner : ⟪invSqrt (Γ + lam • (1 : H →L[ℝ] H)) x, e k⟫_ℝ =
      (Real.sqrt (s k + lam))⁻¹ * ⟪x, e k⟫_ℝ := by
    rw [← adjoint_inner_right, adjoint_invSqrt, invSqrt_apply_eq_smul hSsp heig_shift,
      RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_right]
    rfl
  rw [hinner, mul_pow, inv_pow, Real.sq_sqrt (by linarith), inv_mul_eq_div]

/-- **Rank-one resolvent Hilbert–Schmidt identity**:
`‖invSqrt (Γ + lam • 1) ∘L rankOne ℝ x x‖_HS ^ 2 =
  (∑' k, ⟪x, e k⟫_ℝ ^ 2 / (s k + lam)) * ∑' j, ⟪x, e j⟫_ℝ ^ 2`. -/
theorem sq_hilbertSchmidtNorm_invSqrt_comp_rankOne {ι : Type*} {Γ : H →L[ℝ] H} (hΓ : 0 ≤ Γ)
    {lam : ℝ} (hlam : 0 < lam) (e : HilbertBasis ι ℝ H) (s : ι → ℝ)
    (heig : ∀ k, Γ (e k) = s k • e k) (x : H) :
    ((invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp
      (InnerProductSpace.rankOne ℝ x x)).hilbertSchmidtNorm ^ 2 =
      (∑' k, ⟪x, e k⟫_ℝ ^ 2 / (s k + lam)) * ∑' j, ⟪x, e j⟫_ℝ ^ 2 := by
  rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_def, hilbertSchmidtNorm_rankOne,
    mul_pow, mul_comm (‖x‖ ^ 2), norm_sq_invSqrt_eq_tsum hΓ hlam e s heig x]
  congr 1
  rw [← real_inner_self_eq_norm_sq, ← e.tsum_inner_mul_inner x x]
  exact tsum_congr fun j ↦ by rw [real_inner_comm (e j) x, ← sq]

end TraceClassSpectral

/-! ### Concrete Infinite-Dimensional Witness on `ℓ²(ℕ, ℝ)` -/

section Witness

/-- Concrete infinite-dimensional witness on `ℓ²(ℕ, ℝ)` with trace-class diagonal operator
`s n = (n + 1) ^ (-2 : ℝ)`, verifying `ProbabilityTheory.hilbertBasisDiagCLM`,
`ContinuousLinearMap.effectiveDimension`, and the operator Young inequality. -/
theorem witness_traceClass_effectiveDimension_lp_nat :
    let H := ℓ^2(ℕ, ℝ)
    let b : HilbertBasis ℕ ℝ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
    let s : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ)) ^ (-2 : ℝ)
    let Γ : H →L[ℝ] H := ProbabilityTheory.hilbertBasisDiagCLM b s
    ¬ FiniteDimensional ℝ H ∧
      0 ≤ Γ ∧
      Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule ∧
      LinearMap.ker (Γ : H →ₗ[ℝ] H) = ⊥ ∧
      (∀ n, Γ (b n) = s n • b n) ∧
      Γ.operatorTrace = ∑' n, s n ∧
      (∀ lam : ℝ, 0 < lam →
        ((invSqrt (Γ + lam • (1 : H →L[ℝ] H))).comp (CFC.sqrt Γ)).IsHilbertSchmidt ∧
        Γ.effectiveDimension lam = ∑' n, s n / (s n + lam) ∧
        Γ.effectiveDimension lam = (Ring.inverse (Γ + lam • (1 : H →L[ℝ] H)) ∘L Γ).operatorTrace ∧
        0 < Γ.effectiveDimension lam ∧
        Γ.effectiveDimension lam < Γ.operatorTrace / lam) ∧
      (∀ lam : ℝ, 0 < lam → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / 2 →
        (lam ^ (1 - 2 * r)) • Γ.posRpow (2 * r) ≤
          ((1 - 2 * r) * lam) • (1 : H →L[ℝ] H) + (2 * r) • Γ ∧
        (∀ x : H, ‖((lam ^ (1 / 2 - r)) • Γ.posRpow r) x‖ ≤
          ‖CFC.sqrt (Γ + lam • (1 : H →L[ℝ] H)) x‖) ∧
        (∀ n, Γ.posRpow r (b n) = (s n ^ r) • b n)) := by
  intro H b s Γ
  have hnot_fd : ¬ FiniteDimensional ℝ H := fun hfd ↦
    (b.orthonormal.linearIndependent.finite : Finite ℕ).false
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ Real.rpow_pos_of_pos (by positivity) _
  have hs_sum : Summable s := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      Nat.succ_injective
    refine h.congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_succ, s,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), Real.rpow_two]
  have hs_abs : Summable fun n ↦ |s n| := hs_sum.congr fun n ↦ (abs_of_pos (hs_pos n)).symm
  have hbdd : Memℓp s ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Real.norm_of_nonneg (hs_pos n).le]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by norm_num)
  have hΓ_nn : 0 ≤ Γ :=
    nonneg_iff_isPositive.mpr
      (ProbabilityTheory.isPositive_hilbertBasisDiagCLM b fun n ↦ (hs_pos n).le)
  have hΓ_tc : Γ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge H H).finiteSubmodule :=
    ProbabilityTheory.hilbertBasisDiagCLM_mem_traceClass b hs_abs
  have hker : LinearMap.ker (Γ : H →ₗ[ℝ] H) = ⊥ :=
    (ProbabilityTheory.ker_hilbertBasisDiagCLM_eq_bot_iff b hbdd).mpr fun n ↦ (hs_pos n).ne'
  have heig : ∀ n, Γ (b n) = s n • b n := fun n ↦
    ProbabilityTheory.hilbertBasisDiagCLM_apply_basis b hbdd n
  have htr : Γ.operatorTrace = ∑' n, s n := by
    simpa only [RCLike.ofReal_real_eq_id] using
      ProbabilityTheory.operatorTrace_hilbertBasisDiagCLM b hs_abs
  refine ⟨hnot_fd, hΓ_nn, hΓ_tc, hker, heig, htr, fun lam hlam ↦ ?_, fun lam hlam r hr0 hr1 ↦ ?_⟩
  · have hHS := isHilbertSchmidt_invSqrt_comp_cfcSqrt_of_mem_traceClass hΓ_nn hΓ_tc hlam
    have htsum := effectiveDimension_eq_tsum hΓ_nn hΓ_tc hlam b s heig
    have htr_eq := effectiveDimension_eq_operatorTrace hΓ_nn hΓ_tc hlam
    have hsum_div : Summable fun n ↦ s n / (s n + lam) := by
      refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (hs_pos n).le (by linarith [hs_pos n]))
        (fun n ↦ ?_) (hs_sum.div_const lam)
      exact div_le_div_of_nonneg_left (hs_pos n).le hlam (by linarith [hs_pos n])
    have hpos_dim : 0 < Γ.effectiveDimension lam := by
      rw [htsum]
      exact (div_pos (hs_pos 0) (by linarith [hs_pos 0])).trans_le
        (hsum_div.le_tsum 0 fun n _ ↦ div_nonneg (hs_pos n).le (by linarith [hs_pos n]))
    have hstrict : Γ.effectiveDimension lam < Γ.operatorTrace / lam := by
      rw [htsum, htr, ← tsum_div_const]
      exact hsum_div.tsum_lt_tsum (fun n ↦
        div_le_div_of_nonneg_left (hs_pos n).le hlam (by linarith [hs_pos n]))
        (div_lt_div_of_pos_left (hs_pos 0) hlam (by linarith [hs_pos 0]))
        (hs_sum.div_const lam)
    exact ⟨hHS, htsum, htr_eq, hpos_dim, hstrict⟩
  · exact ⟨smul_posRpow_le_add_smul hΓ_nn hlam hr0 hr1,
      norm_smul_posRpow_le_cfcSqrt_add_smul hΓ_nn hlam hr0 hr1,
      fun n ↦ posRpow_apply_of_apply_eq_smul hΓ_nn hr0 (heig n)⟩

end Witness

end ContinuousLinearMap
