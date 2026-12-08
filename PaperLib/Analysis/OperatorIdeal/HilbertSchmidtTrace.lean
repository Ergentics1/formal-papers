/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.InnerProductSpace.L2.Product

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.IntegralEquation.HilbertSchmidtNorm
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Hilbert–Schmidt Integral Isometry, Unitary Trace Invariance, Truncation, and Positive Trace

This module develops core Hilbert–Schmidt and trace-class operator-ideal theory on Hilbert spaces
over `[RCLike 𝕜]` under standard Lean axioms:

1. **Exact Hilbert–Schmidt energy, norm, inner product, and composition trace of $L^2$-kernel
   integral operators**: using the pointwise conjugated Hilbert basis
   `PaperLib.MeasureTheory.hilbertBasisStar`, the integral operator assignment
   `MeasureTheory.hilbertSchmidtIntegralCLM` is an isometry identifying
   `L²(μ ⊗ ν; 𝕜)` with the Hilbert–Schmidt ideal `𝒮₂(L²(ν), L²(μ))`, preserving Hilbert–Schmidt
   inner products, making compositions of two $L^2$-kernel operators trace-class and nuclear, and
   evaluating their canonical operator trace as the swapped kernel product and iterated integrals.
   Separable-source variants requiring only `[SFinite ν]` are also included.
2. **Singular-value tail bounds and rank-`k` Hilbert–Schmidt truncation**: antitone summable
   sequence tail inequalities lift to arbitrary trace-class operators `T : E →L[𝕜] F`, yielding
   `T.hilbertSchmidtNorm ≤ T.nuclearENorm.toReal` and rank-`≤ k` approximations `T_k` with
   `(T - T_k).hilbertSchmidtNorm ≤ (1 / (2 * Real.sqrt k)) * T.nuclearENorm.toReal`.
3. **Positive trace-class operators**: spectral diagonalization identifies `T.operatorTrace` with
   `T.nuclearENorm.toReal` for positive trace-class endomorphisms `T : H →L[𝕜] H`, yielding
   `‖(S ∘L V).operatorTrace‖ ≤ ‖S‖ * RCLike.re V.operatorTrace` and nonnegativity for compositions
   of positive operators.
4. **Unitary conjugation invariance and trace linearity**: conjugation by a linear isometric
   equivalence `U : H₁ ≃ₗᵢ[𝕜] H₂` preserves Hilbert–Schmidt status, Hilbert–Schmidt norm,
   trace-class and nuclear membership, and canonical operator trace, together with linearity of
   `operatorTrace` on differences of trace-class operators.

## Main definitions

- `PaperLib.MeasureTheory.hilbertBasisStar`: pointwise conjugate of a Hilbert basis of `Lp 𝕜 2 μ`.

## Main results

- `PaperLib.MeasureTheory.hilbertBasisStar_apply`, `PaperLib.MeasureTheory.hilbertBasisStar_def`,
  `PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM`,
  `PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_comp_mem_traceClass`,
  `PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_comp_mem_nuclearOperators`,
  `PaperLib.MeasureTheory.integrable_kernel_mul_swap`,
  `PaperLib.MeasureTheory.inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM`,
  `PaperLib.MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq`,
  `PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM`,
  `PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective`,
  `PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective_of_separable`,
  `PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq`,
  `PaperLib.MeasureTheory.hilbertSchmidtInner_hilbertSchmidtIntegralCLM`,
  `PaperLib.MeasureTheory.hilbertSchmidtInner_hilbertSchmidtIntegralCLM_of_separable`,
  `PaperLib.MeasureTheory.operatorTrace_comp_hilbertSchmidtIntegralCLM`,
  `PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_comp`,
  `PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_comp_of_separable`,
  `PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_comp_iterated`,
  `PaperLib.MeasureTheory.operatorTrace_hilbertSchmidtIntegralCLM_comp_iterated_of_separable`.
- `PaperLib.Real.mul_le_sum_range_of_antitone`,
  `PaperLib.Real.mul_pred_le_sum_range_of_antitone`,
  `PaperLib.Real.tsum_tail_sq_le_sq_tsum_div_four_mul`,
  `PaperLib.Real.tsum_tail_pred_sq_le_sq_tsum_div`.
- `PaperLib.ContinuousLinearMap.sqrt_tsum_singularValue_tail_le`,
  `PaperLib.ContinuousLinearMap.sqrt_tsum_singularValue_tail_le_inv_sqrt`,
  `PaperLib.ContinuousLinearMap.sqrt_tsum_singularValue_pred_tail_le`,
  `PaperLib.ContinuousLinearMap.hilbertSchmidtNorm_le_nuclearENorm_toReal`,
  `PaperLib.ContinuousLinearMap.exists_rank_le_hilbertSchmidtNorm_sub_le`,
  `PaperLib.ContinuousLinearMap.exists_rank_le_hilbertSchmidtNorm_sub_le_inv_sqrt`.
- `PaperLib.ContinuousLinearMap.operatorTrace_eq_nuclearENorm_of_isPositive`,
  `PaperLib.ContinuousLinearMap.re_operatorTrace_eq_nuclearENorm_of_isPositive`,
  `PaperLib.ContinuousLinearMap.operatorTrace_eq_nuclearENorm_real_of_isPositive`,
  `PaperLib.ContinuousLinearMap.norm_operatorTrace_comp_le_of_isPositive`,
  `PaperLib.ContinuousLinearMap.re_operatorTrace_comp_nonneg_of_isPositive`.
- `PaperLib.ContinuousLinearMap.adjoint_linearIsometryEquiv`,
  `PaperLib.ContinuousLinearMap.hilbertSchmidtNorm_conj_linearIsometryEquiv`,
  `PaperLib.ContinuousLinearMap.isHilbertSchmidt_conj_linearIsometryEquiv_iff`,
  `PaperLib.ContinuousLinearMap.mem_traceClass_conj_linearIsometryEquiv_iff`,
  `PaperLib.ContinuousLinearMap.mem_nuclearOperators_conj_linearIsometryEquiv_iff`,
  `PaperLib.ContinuousLinearMap.operatorTrace_conj_linearIsometryEquiv`,
  `PaperLib.ContinuousLinearMap.operatorTrace_sub_of_mem_traceClass`.

## References

- B. Simon, *Trace Ideals and Their Applications*, 2nd ed., Mathematical Surveys and Monographs
  **120**, AMS, Providence, RI, 2005, doi:10.1090/surv/120.
- I. Gohberg and M. G. Kreĭn, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Translations of Mathematical Monographs **18**, AMS, 1969, doi:10.1090/mmono/018.
- I. Gohberg, S. Goldberg, and M. A. Kaashoek, *Classes of Linear Operators Vol. I*, Birkhäuser,
  1990, doi:10.1007/978-3-0348-7509-7.
- V. I. Paulsen and M. Raghupathi, *An Introduction to the Theory of Reproducing Kernel Hilbert
  Spaces*, Cambridge Studies in Advanced Mathematics **152**, Cambridge Univ. Press, 2016,
  doi:10.1017/cbo9781316219232.
- J. C. Ferreira and V. A. Menegatto, *Eigenvalues of Integral Operators Defined by Smooth Positive
  Definite Kernels*, Integral Equations Operator Theory **64** (2009), 61–81,
  doi:10.1007/s00020-009-1680-3.
- I. Steinwart and C. Scovel, *Mercer's Theorem on General Domains: On the Interaction between
  Measures, Kernels, and RKHSs*, Constr. Approx. **35** (2012), 363–417,
  doi:10.1007/s00365-012-9153-3.
- A. Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*,
  Selecta Math. (N.S.) **5** (1999), 29–106, doi:10.1007/s000290050042.
-/

public section

noncomputable section

open Filter Finset Function Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace PaperLib

/-! ### Exact Hilbert–Schmidt energy, norm, inner product, and trace of integral operators -/

namespace MeasureTheory

open _root_.MeasureTheory

section HilbertSchmidtIsometry

variable {α β 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

private theorem inner_star_star_L2 (u v : Lp 𝕜 2 μ) :
    ⟪star u, star v⟫_𝕜 = ⟪v, u⟫_𝕜 := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Pointwise conjugate of a Hilbert basis `b` of `Lp 𝕜 2 μ`. -/
def hilbertBasisStar {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) :
    HilbertBasis ι 𝕜 (Lp 𝕜 2 μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i : ι ↦ star (b i))
    (by
      classical
      rw [orthonormal_iff_ite]
      intro i j
      rw [inner_star_star_L2, orthonormal_iff_ite.mp b.orthonormal]
      by_cases h : i = j <;> simp [h, eq_comm])
    (by
      refine (Submodule.eq_bot_iff _).2 fun f hf ↦ ?_
      rw [Submodule.mem_orthogonal] at hf
      have hsf : star f = 0 := by
        refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
        rw [b.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
        have h0 : ⟪star (b i), f⟫_𝕜 = 0 := hf _ (Submodule.subset_span ⟨i, rfl⟩)
        have h1 : ⟪star f, b i⟫_𝕜 = ⟪star (b i), f⟫_𝕜 := by
          simpa using (inner_star_star_L2 (b i) (star f)).symm
        rw [← inner_conj_symm, h1, h0, map_zero]
      have hz : star (0 : Lp 𝕜 2 μ) = 0 :=
        Lp.ext <| by
          filter_upwards [Lp.coeFn_star (0 : Lp 𝕜 2 μ), Lp.coeFn_zero 𝕜 2 μ] with x hx hz
          rw [hx, Pi.star_apply, hz, Pi.zero_apply, star_zero]
      have h := congrArg star hsf
      simpa only [star_star, hz] using h)

/-- Pointwise evaluation characterization of `PaperLib.MeasureTheory.hilbertBasisStar`. -/
@[simp, grind =]
theorem hilbertBasisStar_apply {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) (i : ι) :
    hilbertBasisStar b i = star (b i) := by
  rw [hilbertBasisStar, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Definitional characterization of `PaperLib.MeasureTheory.hilbertBasisStar`. -/
theorem hilbertBasisStar_def {ι : Type*} (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 μ)) :
    ⇑(hilbertBasisStar b) = fun i : ι ↦ star (b i) :=
  funext (hilbertBasisStar_apply b)

/-- Every $L^2$-kernel integral operator `hilbertSchmidtIntegralCLM K` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).IsHilbertSchmidt := by
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  exact (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b₂).2
    (hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_ne_top b₂ K)

/-- The product of two Hilbert–Schmidt integral operators on $L^2(\mu; \mathbb{K})$ is trace-class
whenever $\mu$ is $s$-finite. -/
theorem hilbertSchmidtIntegralCLM_comp_mem_traceClass [SFinite μ]
    (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂ ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)).finiteSubmodule :=
  (isHilbertSchmidt_hilbertSchmidtIntegralCLM K₁).comp_mem_traceClass
    (isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂)

/-- The product of two Hilbert–Schmidt integral operators on $L^2(\mu; \mathbb{K})$ is nuclear
whenever $\mu$ is $s$-finite. -/
theorem hilbertSchmidtIntegralCLM_comp_mem_nuclearOperators [SFinite μ]
    (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂ ∈
      TauCeti.nuclearOperators 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) :=
  TauCeti.mem_nuclearOperators_iff_mem_traceClass.mpr
    (hilbertSchmidtIntegralCLM_comp_mem_traceClass K₁ K₂)

/-- For $K_1, K_2 \in L^2(\mu \otimes \mu)$, the swapped kernel product
$(x, y) \mapsto K_1(x, y)\,K_2(y, x)$ is integrable on $\mu \otimes \mu$. -/
theorem integrable_kernel_mul_swap [SFinite μ] (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    Integrable (fun p : α × α ↦ K₁ (p.1, p.2) * K₂ (p.2, p.1)) (μ.prod μ) := by
  have h1 : MemLp (fun p : α × α ↦ K₁ (p.1, p.2)) 2 (μ.prod μ) := Lp.memLp K₁
  have h2 : MemLp (fun p : α × α ↦ K₂ (p.2, p.1)) 2 (μ.prod μ) :=
    (Lp.memLp K₂).comp_measurePreserving (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  exact h1.integrable_mul h2

/-- **Uniqueness of Hilbert–Schmidt integral kernels (separable source)**: if $L^2(\nu)$ is
separable and $\nu$ is $s$-finite, then `hilbertSchmidtIntegralCLM` is injective on
$L^2(\mu \otimes \nu)$ without requiring $\sigma$-finiteness. -/
theorem hilbertSchmidtIntegralCLM_injective_of_separable [SFinite ν]
    [TopologicalSpace.SeparableSpace (Lp 𝕜 2 ν)] :
    Function.Injective
      (hilbertSchmidtIntegralCLM (α := α) (β := β) (𝕜 := 𝕜) (μ := μ) (ν := ν)) := by
  intro K₁ K₂ hEq
  have hzero : hilbertSchmidtIntegralCLM (K₁ - K₂) = 0 := by
    rw [map_sub, hEq, sub_self]
  have hnorm : ‖K₁ - K₂‖ = 0 := by
    rw [← hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq (K₁ - K₂), hzero,
      ContinuousLinearMap.hilbertSchmidtNorm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

private theorem four_mul_inner_eq_polarization {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x y : H) :
    4 * ⟪x, y⟫_ℂ =
      (‖y + x‖ : ℂ) ^ 2 - (‖y - x‖ : ℂ) ^ 2 -
        Complex.I * (‖y - Complex.I • x‖ : ℂ) ^ 2 +
        Complex.I * (‖y + Complex.I • x‖ : ℂ) ^ 2 := by
  have hsq : ∀ z : H, (‖z‖ : ℂ) ^ 2 = ⟪z, z⟫_ℂ := fun z ↦ by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; rfl
  have hadd : (‖y + x‖ : ℂ) ^ 2 = (‖y‖ : ℂ) ^ 2 + ⟪y, x⟫_ℂ + ⟪x, y⟫_ℂ + (‖x‖ : ℂ) ^ 2 := by
    rw [hsq, inner_add_left, inner_add_right, inner_add_right, ← hsq, ← hsq]; ring
  have hsub : (‖y - x‖ : ℂ) ^ 2 = (‖y‖ : ℂ) ^ 2 - ⟪y, x⟫_ℂ - ⟪x, y⟫_ℂ + (‖x‖ : ℂ) ^ 2 := by
    rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right, ← hsq, ← hsq]; ring
  have hsubI : (‖y - Complex.I • x‖ : ℂ) ^ 2 =
      (‖y‖ : ℂ) ^ 2 - Complex.I * ⟪y, x⟫_ℂ + Complex.I * ⟪x, y⟫_ℂ + (‖x‖ : ℂ) ^ 2 := by
    rw [hsq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, ← hsq, ← hsq]
    linear_combination -((‖x‖ : ℂ) ^ 2) * Complex.I_mul_I
  have haddI : (‖y + Complex.I • x‖ : ℂ) ^ 2 =
      (‖y‖ : ℂ) ^ 2 + Complex.I * ⟪y, x⟫_ℂ - Complex.I * ⟪x, y⟫_ℂ + (‖x‖ : ℂ) ^ 2 := by
    rw [hsq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_I, ← hsq, ← hsq]
    linear_combination -((‖x‖ : ℂ) ^ 2) * Complex.I_mul_I
  rw [hadd, hsub, hsubI, haddI]
  linear_combination (2 * ⟪x, y⟫_ℂ - 2 * ⟪y, x⟫_ℂ) * Complex.I_sq

/-- **Hilbert–Schmidt inner product of complex $L^2$ integral operators (separable source)**:
for $K_1, K_2 \in L^2(\mu \otimes \nu; \mathbb{C})$ with $L^2(\nu)$ separable and $\nu$ $s$-finite,
$\langle \mathcal{T}_{K_1}, \mathcal{T}_{K_2} \rangle_{\mathrm{HS}} =
\langle K_1, K_2 \rangle_{L^2}$. -/
theorem hilbertSchmidtInner_hilbertSchmidtIntegralCLM_of_separable [SFinite ν]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 ν)]
    (K₁ K₂ : Lp ℂ 2 (μ.prod ν)) :
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        (hilbertSchmidtIntegralCLM K₁) (hilbertSchmidtIntegralCLM K₂) =
      ⟪K₁, K₂⟫_ℂ := by
  have h4 : 4 * PaperLib.ContinuousLinearMap.hilbertSchmidtInner
      (hilbertSchmidtIntegralCLM K₁) (hilbertSchmidtIntegralCLM K₂) =
      4 * ⟪K₁, K₂⟫_ℂ := by
    rw [ContinuousLinearMap.four_mul_hilbertSchmidtInner
        (isHilbertSchmidt_hilbertSchmidtIntegralCLM K₁)
        (isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂),
      four_mul_inner_eq_polarization K₁ K₂]
    have h1 : hilbertSchmidtIntegralCLM K₂ + hilbertSchmidtIntegralCLM K₁ =
        hilbertSchmidtIntegralCLM (K₂ + K₁) := (map_add _ K₂ K₁).symm
    have h2 : hilbertSchmidtIntegralCLM K₂ - hilbertSchmidtIntegralCLM K₁ =
        hilbertSchmidtIntegralCLM (K₂ - K₁) := (map_sub _ K₂ K₁).symm
    have h3 : hilbertSchmidtIntegralCLM K₂ - Complex.I • hilbertSchmidtIntegralCLM K₁ =
        hilbertSchmidtIntegralCLM (K₂ - Complex.I • K₁) := by
      rw [map_sub, map_smul]
    have h4' : hilbertSchmidtIntegralCLM K₂ + Complex.I • hilbertSchmidtIntegralCLM K₁ =
        hilbertSchmidtIntegralCLM (K₂ + Complex.I • K₁) := by
      rw [map_add, map_smul]
    rw [h1, h2, h3, h4',
      hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
      hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
      hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq,
      hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_eq]
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4

/-- **Trace formula for the product of two Hilbert–Schmidt integral operators (separable,
product integral)**: for $K_1, K_2 \in L^2(\mu \otimes \mu; \mathbb{C})$ with $\mu$ $s$-finite and
$L^2(\mu; \mathbb{C})$ separable,
$\mathrm{tr}(\mathcal{T}_{K_1} \circ \mathcal{T}_{K_2}) =
\int_{X \times X} K_1(x, y)\,K_2(y, x)\,d(\mu \otimes \mu)(x, y)$. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_comp_of_separable [SFinite μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (K₁ K₂ : Lp ℂ 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
      ∫ p : α × α, K₁ (p.1, p.2) * K₂ (p.2, p.1) ∂(μ.prod μ) := by
  have hadj : hilbertSchmidtIntegralCLM K₁ =
      ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM (adjointKernelL2 K₁)) := by
    rw [adjoint_hilbertSchmidtIntegralCLM, adjointKernelL2_adjointKernelL2]
  rw [hadj, ContinuousLinearMap.operatorTrace_adjoint_comp,
    hilbertSchmidtInner_hilbertSchmidtIntegralCLM_of_separable, L2.inner_def]
  have hswap : ∫ p : α × α, ⟪adjointKernelL2 K₁ p, K₂ p⟫_ℂ ∂(μ.prod μ) =
      ∫ p : α × α, K₁ (p.2, p.1) * K₂ (p.1, p.2) ∂(μ.prod μ) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_adjointKernelL2 K₁] with p hp
    rw [hp, RCLike.inner_apply, mul_comm]
    simp [Prod.swap]
  rw [hswap, ← _root_.MeasureTheory.integral_prod_swap]
  rfl

/-- **Trace formula for the product of two Hilbert–Schmidt integral operators (separable,
iterated integral)**: for $K_1, K_2 \in L^2(\mu \otimes \mu; \mathbb{C})$ with $\mu$ $s$-finite and
$L^2(\mu; \mathbb{C})$ separable,
$\mathrm{tr}(\mathcal{T}_{K_1} \circ \mathcal{T}_{K_2}) =
\int_X \int_X K_1(x, y)\,K_2(y, x)\,d\mu(y)\,d\mu(x)$. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_comp_iterated_of_separable [SFinite μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (K₁ K₂ : Lp ℂ 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
      ∫ x : α, ∫ y : α, K₁ (x, y) * K₂ (y, x) ∂μ ∂μ := by
  rw [operatorTrace_hilbertSchmidtIntegralCLM_comp_of_separable,
    _root_.MeasureTheory.integral_prod _ (integrable_kernel_mul_swap K₁ K₂)]

variable [SigmaFinite μ] [SigmaFinite ν]

/-- Fundamental pairing identity: the `(i, j)` coefficient of `K ∈ L²(μ ⊗ ν)` in the tensor
Hilbert basis `b₁ ⊗ star b₂` equals the operator matrix entry `⟪b₁ i, T_K (b₂ j)⟫`. -/
theorem inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM {ι₁ ι₂ : Type*}
    (b₁ : HilbertBasis ι₁ 𝕜 (Lp 𝕜 2 μ)) (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν))
    (K : Lp 𝕜 2 (μ.prod ν)) (i : ι₁) (j : ι₂) :
    ⟪(b₁.prod (hilbertBasisStar b₂)) (i, j), K⟫_𝕜 =
      ⟪b₁ i, hilbertSchmidtIntegralCLM K (b₂ j)⟫_𝕜 := by
  rw [L2.inner_def, inner_hilbertSchmidtIntegralCLM_right]
  refine integral_congr_ae ?_
  filter_upwards [HilbertBasis.coeFn_prod b₁ (hilbertBasisStar b₂) (i, j),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_star (b₂ j))] with p hp hstar
  dsimp only [Function.comp_apply] at hstar
  rw [hp, hilbertBasisStar_apply, hstar, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- **Exact Hilbert–Schmidt energy identity for $L^2$-kernel integral operators**:
`(hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b₂ = ‖K‖ₑ ^ 2`. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq {ι₂ : Type*}
    (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b₂ = ‖K‖ₑ ^ 2 := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum _ b₂ b₁,
    ← (b₁.prod (hilbertBasisStar b₂)).tsum_enorm_sq_inner K, tsum_prod', _root_.tsum_comm]
  refine tsum_congr fun j ↦ tsum_congr fun i ↦ ?_
  rw [inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM]

/-- **Exact Hilbert–Schmidt norm of an $L^2$-kernel integral operator**:
`(hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖`. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b₂,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg K), ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg K)]

/-- `hilbertSchmidtIntegralCLM` is injective on `L²(μ ⊗ ν)` for all $\sigma$-finite measures `μ`,
`ν`. -/
theorem hilbertSchmidtIntegralCLM_injective :
    Function.Injective (hilbertSchmidtIntegralCLM (𝕜 := 𝕜) (μ := μ) (ν := ν)) := by
  intro K₁ K₂ h
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  refine (b₁.prod (hilbertBasisStar b₂)).repr.injective (lp.ext (funext fun p ↦ ?_))
  rw [(b₁.prod (hilbertBasisStar b₂)).repr_apply_apply,
    (b₁.prod (hilbertBasisStar b₂)).repr_apply_apply,
    inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM,
    inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM, h]

/-- Existence and uniqueness of the `L²(μ ⊗ ν)` kernel representing any Hilbert–Schmidt operator
`Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ`. -/
theorem existsUnique_hilbertSchmidtIntegralCLM_eq {ι₂ : Type*}
    (b₂ : HilbertBasis ι₂ 𝕜 (Lp 𝕜 2 ν)) (T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ)
    (hT : T.hilbertSchmidtEnergy b₂ ≠ ⊤) :
    ∃! K : Lp 𝕜 2 (μ.prod ν), hilbertSchmidtIntegralCLM K = T := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  let c : _ × ι₂ → 𝕜 := fun p ↦ ⟪b₁ p.1, T (b₂ p.2)⟫_𝕜
  have hc_mem : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have htsum : ∑' p : _ × ι₂, ‖c p‖ₑ ^ 2 = T.hilbertSchmidtEnergy b₂ := by
      rw [ContinuousLinearMap.hilbertSchmidtEnergy_eq_tsum_tsum T b₂ b₁,
        tsum_prod', _root_.tsum_comm]
    have hlt : ∑' p : _ × ι₂, ENNReal.ofReal (‖c p‖ ^ 2) ≠ ⊤ := by
      have hconv : (fun p : _ × ι₂ ↦ ENNReal.ofReal (‖c p‖ ^ 2)) = fun p ↦ ‖c p‖ₑ ^ 2 := by
        ext p; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [hconv, htsum]
      exact hT
    exact (ENNReal.summable_toReal hlt).congr fun p ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  let K : Lp 𝕜 2 (μ.prod ν) := (b₁.prod (hilbertBasisStar b₂)).repr.symm ⟨c, hc_mem⟩
  have hKT : hilbertSchmidtIntegralCLM K = T := by
    refine HilbertBasis.ext_inner_apply b₂ b₁ fun i j ↦ ?_
    rw [← inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM,
      ← (b₁.prod (hilbertBasisStar b₂)).repr_apply_apply]
    simp [K, c]
  exact ⟨K, hKT, fun K' hK' ↦ hilbertSchmidtIntegralCLM_injective (hK'.trans hKT.symm)⟩

/-- **Isometric Hilbert–Schmidt inner product identity**: the Hilbert–Schmidt inner product of
two $L^2$-kernel integral operators equals the `L²(μ ⊗ ν)` inner product of their kernels. -/
theorem hilbertSchmidtInner_hilbertSchmidtIntegralCLM (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) :
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        (hilbertSchmidtIntegralCLM K₁) (hilbertSchmidtIntegralCLM K₂) =
      ⟪K₁, K₂⟫_𝕜 := by
  obtain ⟨_, b₁, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 μ)
  obtain ⟨_, b₂, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_tsum
    (isHilbertSchmidt_hilbertSchmidtIntegralCLM K₁)
    (isHilbertSchmidt_hilbertSchmidtIntegralCLM K₂) b₂]
  have he_sum : Summable fun p : _ × _ ↦ ⟪K₁, (b₁.prod (hilbertBasisStar b₂)) p⟫_𝕜 *
      ⟪(b₁.prod (hilbertBasisStar b₂)) p, K₂⟫_𝕜 :=
    (b₁.prod (hilbertBasisStar b₂)).summable_inner_mul_inner K₁ K₂
  have hcol (j) :
      ⟪hilbertSchmidtIntegralCLM K₁ (b₂ j), hilbertSchmidtIntegralCLM K₂ (b₂ j)⟫_𝕜 =
        ∑' i, ⟪K₁, (b₁.prod (hilbertBasisStar b₂)) (i, j)⟫_𝕜 *
          ⟪(b₁.prod (hilbertBasisStar b₂)) (i, j), K₂⟫_𝕜 := by
    rw [← b₁.tsum_inner_mul_inner]
    refine tsum_congr fun i ↦ ?_
    nth_rw 1 [← inner_conj_symm]
    rw [← inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM b₁ b₂ K₁ i j,
      ← inner_prod_star_eq_inner_hilbertSchmidtIntegralCLM b₁ b₂ K₂ i j, inner_conj_symm]
  simp_rw [hcol]
  have he_row (i) : Summable fun j ↦
      ⟪K₁, (b₁.prod (hilbertBasisStar b₂)) (i, j)⟫_𝕜 *
        ⟪(b₁.prod (hilbertBasisStar b₂)) (i, j), K₂⟫_𝕜 :=
    he_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2
  have he_col (j) : Summable fun i ↦
      ⟪K₁, (b₁.prod (hilbertBasisStar b₂)) (i, j)⟫_𝕜 *
        ⟪(b₁.prod (hilbertBasisStar b₂)) (i, j), K₂⟫_𝕜 :=
    he_sum.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
  have hswap := Summable.tsum_comm' (f := fun i j ↦
      ⟪K₁, (b₁.prod (hilbertBasisStar b₂)) (i, j)⟫_𝕜 *
        ⟪(b₁.prod (hilbertBasisStar b₂)) (i, j), K₂⟫_𝕜)
    he_sum he_row he_col
  rw [hswap, ← he_sum.tsum_prod' he_row]
  exact (b₁.prod (hilbertBasisStar b₂)).tsum_inner_mul_inner K₁ K₂

/-- **Operator trace of composed $L^2$-kernel integral operators**: for $K_1, K_2 \in
L^2(\mu \otimes \mu)$ on a $\sigma$-finite measure space $(X, \mu)$,
$\mathrm{tr}(\mathcal{T}_{K_1} \circ \mathcal{T}_{K_2}) = \int K_1(x, y)\,K_2(y, x)\,d(\mu \otimes
\mu)(y, x)$. -/
theorem operatorTrace_comp_hilbertSchmidtIntegralCLM {K₁ K₂ : Lp 𝕜 2 (μ.prod μ)} :
    (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
      ∫ p : α × α, K₁ p.swap * K₂ p ∂(μ.prod μ) := by
  have hfac : hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂ =
      ContinuousLinearMap.adjoint (ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM K₁)) ∘L
        hilbertSchmidtIntegralCLM K₂ := by
    rw [ContinuousLinearMap.adjoint_adjoint]
  rw [hfac, ContinuousLinearMap.operatorTrace_adjoint_comp, adjoint_hilbertSchmidtIntegralCLM,
    hilbertSchmidtInner_hilbertSchmidtIntegralCLM, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_adjointKernelL2 K₁] with p hp
  rw [hp, RCLike.inner_apply, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- **Trace formula for the product of two Hilbert–Schmidt integral operators (product integral)**:
for $K_1, K_2 \in L^2(\mu \otimes \mu; \mathbb{K})$ on a $\sigma$-finite measure space $(X, \mu)$,
$\mathrm{tr}(\mathcal{T}_{K_1} \circ \mathcal{T}_{K_2}) =
\int_{X \times X} K_1(x, y)\,K_2(y, x)\,d(\mu \otimes \mu)(x, y)$. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_comp (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
      ∫ p : α × α, K₁ (p.1, p.2) * K₂ (p.2, p.1) ∂(μ.prod μ) := by
  rw [operatorTrace_comp_hilbertSchmidtIntegralCLM, ← _root_.MeasureTheory.integral_prod_swap]
  rfl

/-- **Trace formula for the product of two Hilbert–Schmidt integral operators (iterated integral)**:
$\mathrm{tr}(\mathcal{T}_{K_1} \circ \mathcal{T}_{K_2}) =
\int_X \int_X K_1(x, y)\,K_2(y, x)\,d\mu(y)\,d\mu(x)$. -/
theorem operatorTrace_hilbertSchmidtIntegralCLM_comp_iterated (K₁ K₂ : Lp 𝕜 2 (μ.prod μ)) :
    (hilbertSchmidtIntegralCLM K₁ ∘L hilbertSchmidtIntegralCLM K₂).operatorTrace =
      ∫ x : α, ∫ y : α, K₁ (x, y) * K₂ (y, x) ∂μ ∂μ := by
  rw [operatorTrace_hilbertSchmidtIntegralCLM_comp,
    _root_.MeasureTheory.integral_prod _ (integrable_kernel_mul_swap K₁ K₂)]

end HilbertSchmidtIsometry

end MeasureTheory

/-! ### Singular-value tail and rank-`k` truncation bounds -/

namespace Real

/-- For an antitone sequence `σ : ℕ → ℝ` and `k : ℕ`, `k * σ k ≤ ∑ i ∈ Finset.range k, σ i`. -/
theorem mul_le_sum_range_of_antitone {σ : ℕ → ℝ} (hσ : Antitone σ) (k : ℕ) :
    (k : ℝ) * σ k ≤ ∑ i ∈ Finset.range k, σ i := by
  simpa using Finset.card_nsmul_le_sum (Finset.range k) σ (σ k) fun i hi ↦
    hσ (Finset.mem_range.1 hi).le

/-- For an antitone sequence `σ : ℕ → ℝ` and `k : ℕ`,
`k * σ (k - 1) ≤ ∑ i ∈ Finset.range k, σ i`. -/
theorem mul_pred_le_sum_range_of_antitone {σ : ℕ → ℝ} (hσ : Antitone σ) (k : ℕ) :
    (k : ℝ) * σ (k - 1) ≤ ∑ i ∈ Finset.range k, σ i := by
  simpa using Finset.card_nsmul_le_sum (Finset.range k) σ (σ (k - 1)) fun i hi ↦
    hσ (Nat.le_pred_of_lt (Finset.mem_range.1 hi))

private theorem summable_tail_of_summable {σ : ℕ → ℝ} (hsum : Summable σ) (m : ℕ) :
    Summable fun j : ℕ ↦ σ (m + j) := by
  simpa only [Nat.add_comm] using (summable_nat_add_iff m).2 hsum

private theorem summable_sq_of_antitone_nonneg {σ : ℕ → ℝ} (hσ : Antitone σ)
    (hσ₀ : ∀ n, 0 ≤ σ n) (hsum : Summable σ) : Summable fun n : ℕ ↦ (σ n) ^ 2 :=
  .of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hσ (Nat.zero_le n)) (hσ₀ n))
    (hsum.mul_left (σ 0))

/-- **Singular-value tail $L^2$ bound (`k`-shifted)**: for any antitone nonnegative summable
sequence `σ : ℕ → ℝ` and `1 ≤ k`, `∑' j, (σ (k + j)) ^ 2 ≤ (∑' i, σ i) ^ 2 / (4 * k)`. -/
theorem tsum_tail_sq_le_sq_tsum_div_four_mul {σ : ℕ → ℝ} (hσ : Antitone σ)
    (hσ₀ : ∀ n, 0 ≤ σ n) (hsum : Summable σ) {k : ℕ} (hk : 1 ≤ k) :
    ∑' j : ℕ, (σ (k + j)) ^ 2 ≤ (∑' i, σ i) ^ 2 / (4 * (k : ℝ)) := by
  have hsq_sum : Summable fun j : ℕ ↦ (σ (k + j)) ^ 2 := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff k).2 (summable_sq_of_antitone_nonneg hσ hσ₀ hsum)
  have hB_sum : Summable fun j : ℕ ↦ σ (k + j) := summable_tail_of_summable hsum k
  set A : ℝ := ∑ i ∈ Finset.range k, σ i
  set B : ℝ := ∑' j : ℕ, σ (k + j)
  have hAB : A + B = ∑' i, σ i := by
    simpa only [A, B, Nat.add_comm] using hsum.sum_add_tsum_nat_add k
  have hB_nonneg : 0 ≤ B := tsum_nonneg fun j ↦ hσ₀ (k + j)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hσk_le : σ k ≤ A / (k : ℝ) := (le_div_iff₀ hk_pos).2 (by
    rw [mul_comm]; exact mul_le_sum_range_of_antitone hσ k)
  have htail_le : ∑' j : ℕ, (σ (k + j)) ^ 2 ≤ σ k * B := by
    rw [← tsum_mul_left]
    refine hsq_sum.tsum_le_tsum (fun j ↦ ?_) (hB_sum.mul_left (σ k))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hσ (Nat.le_add_right k j)) (hσ₀ (k + j))
  have hamgm : 4 * (A * B) ≤ (A + B) ^ 2 := by nlinarith [sq_nonneg (A - B)]
  calc ∑' j : ℕ, (σ (k + j)) ^ 2
      ≤ σ k * B := htail_le
    _ ≤ (A / (k : ℝ)) * B := mul_le_mul_of_nonneg_right hσk_le hB_nonneg
    _ = (4 * (A * B)) / (4 * (k : ℝ)) := by field_simp
    _ ≤ (A + B) ^ 2 / (4 * (k : ℝ)) := div_le_div_of_nonneg_right hamgm (by positivity)
    _ = (∑' i, σ i) ^ 2 / (4 * (k : ℝ)) := by rw [hAB]

/-- **Singular-value tail $L^2$ bound (`k - 1`-shifted)**: for any antitone nonnegative summable
sequence `σ : ℕ → ℝ` and `1 ≤ k`, `∑' j, (σ (k - 1 + j)) ^ 2 ≤ (∑' i, σ i) ^ 2 / k`. -/
theorem tsum_tail_pred_sq_le_sq_tsum_div {σ : ℕ → ℝ} (hσ : Antitone σ)
    (hσ₀ : ∀ n, 0 ≤ σ n) (hsum : Summable σ) {k : ℕ} (hk : 1 ≤ k) :
    ∑' j : ℕ, (σ (k - 1 + j)) ^ 2 ≤ (∑' i, σ i) ^ 2 / (k : ℝ) := by
  have hsq_sum : Summable fun j : ℕ ↦ (σ (k - 1 + j)) ^ 2 := by
    simpa only [Nat.add_comm] using
      (summable_nat_add_iff (k - 1)).2 (summable_sq_of_antitone_nonneg hσ hσ₀ hsum)
  have hB_sum : Summable fun j : ℕ ↦ σ (k - 1 + j) := summable_tail_of_summable hsum (k - 1)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hprefix_le : ∑ i ∈ Finset.range k, σ i ≤ ∑' i, σ i :=
    hsum.sum_le_tsum (Finset.range k) fun i _ ↦ hσ₀ i
  have hσ_pred_le : σ (k - 1) ≤ (∑' i, σ i) / (k : ℝ) := (le_div_iff₀ hk_pos).2 <| by
    rw [mul_comm]
    exact (mul_pred_le_sum_range_of_antitone hσ k).trans hprefix_le
  have hB_le : ∑' j : ℕ, σ (k - 1 + j) ≤ ∑' i, σ i := by
    have hsplit : ∑ i ∈ Finset.range (k - 1), σ i + ∑' j : ℕ, σ (k - 1 + j) = ∑' i, σ i := by
      simpa only [Nat.add_comm] using hsum.sum_add_tsum_nat_add (k - 1)
    have hnn : 0 ≤ ∑ i ∈ Finset.range (k - 1), σ i := Finset.sum_nonneg fun i _ ↦ hσ₀ i
    exact le_add_of_nonneg_left hnn |>.trans_eq hsplit
  have htail_le : ∑' j : ℕ, (σ (k - 1 + j)) ^ 2 ≤ σ (k - 1) * ∑' j : ℕ, σ (k - 1 + j) := by
    rw [← tsum_mul_left]
    refine hsq_sum.tsum_le_tsum (fun j ↦ ?_) (hB_sum.mul_left (σ (k - 1)))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hσ (Nat.le_add_right (k - 1) j)) (hσ₀ (k - 1 + j))
  calc ∑' j : ℕ, (σ (k - 1 + j)) ^ 2
      ≤ σ (k - 1) * ∑' j : ℕ, σ (k - 1 + j) := htail_le
    _ ≤ ((∑' i, σ i) / (k : ℝ)) * (∑' i, σ i) :=
        mul_le_mul hσ_pred_le hB_le (tsum_nonneg fun j ↦ hσ₀ (k - 1 + j))
          (div_nonneg (tsum_nonneg hσ₀) hk_pos.le)
    _ = (∑' i, σ i) ^ 2 / (k : ℝ) := by ring

end Real

namespace ContinuousLinearMap

open _root_.ContinuousLinearMap

section TailAndTruncation

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

private theorem summable_singularValue_of_nuclearENorm_lt_top {T : E →L[𝕜] F}
    (hT : T.nuclearENorm < ⊤) : Summable fun n : ℕ ↦ (T.singularValue n : ℝ) :=
  NNReal.summable_coe.2 ((T.nuclearENorm_ne_top_iff_summable).1 hT.ne)

private theorem tsum_singularValue_eq_nuclearENorm_toReal (T : E →L[𝕜] F) :
    ∑' n : ℕ, (T.singularValue n : ℝ) = T.nuclearENorm.toReal := by
  rw [_root_.ContinuousLinearMap.nuclearENorm_def,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.coe_ne_top]
  rfl

/-- **Hilbert–Schmidt singular-value tail bound (`k`-shifted)** for trace-class operators:
for `1 ≤ k`, `Real.sqrt (∑' j, (T.singularValue (k + j)) ^ 2) ≤ (1 / (2 * Real.sqrt k)) *
T.nuclearENorm.toReal`. -/
theorem sqrt_tsum_singularValue_tail_le {T : E →L[𝕜] F} (hT : T.nuclearENorm < ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    _root_.Real.sqrt (∑' j : ℕ, (T.singularValue (k + j) : ℝ) ^ 2) ≤
      (1 / (2 * _root_.Real.sqrt k)) * T.nuclearENorm.toReal := by
  have hanti : Antitone (fun n : ℕ ↦ (T.singularValue n : ℝ)) := fun _ _ h ↦
    NNReal.coe_le_coe.2 (T.antitone_singularValue h)
  have hnn (n : ℕ) : 0 ≤ (T.singularValue n : ℝ) := NNReal.coe_nonneg _
  have hsum := summable_singularValue_of_nuclearENorm_lt_top hT
  have hsq := PaperLib.Real.tsum_tail_sq_le_sq_tsum_div_four_mul hanti hnn hsum hk
  rw [tsum_singularValue_eq_nuclearENorm_toReal T] at hsq
  calc _root_.Real.sqrt (∑' j : ℕ, (T.singularValue (k + j) : ℝ) ^ 2)
      ≤ _root_.Real.sqrt (T.nuclearENorm.toReal ^ 2 / (4 * (k : ℝ))) := _root_.Real.sqrt_le_sqrt hsq
    _ = T.nuclearENorm.toReal / (2 * _root_.Real.sqrt k) := by
        rw [_root_.Real.sqrt_div (sq_nonneg _), _root_.Real.sqrt_sq ENNReal.toReal_nonneg,
          show (4 * (k : ℝ)) = 2 ^ 2 * (k : ℝ) by norm_num,
          _root_.Real.sqrt_mul (by positivity), _root_.Real.sqrt_sq (by positivity)]
    _ = (1 / (2 * _root_.Real.sqrt k)) * T.nuclearENorm.toReal := by ring

/-- Weakened `1 / Real.sqrt k` form of `sqrt_tsum_singularValue_tail_le`. -/
theorem sqrt_tsum_singularValue_tail_le_inv_sqrt {T : E →L[𝕜] F} (hT : T.nuclearENorm < ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    _root_.Real.sqrt (∑' j : ℕ, (T.singularValue (k + j) : ℝ) ^ 2) ≤
      (1 / _root_.Real.sqrt k) * T.nuclearENorm.toReal := by
  have hk_pos : (0 : ℝ) < _root_.Real.sqrt k := _root_.Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  refine (sqrt_tsum_singularValue_tail_le hT hk).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
  exact one_div_le_one_div_of_le hk_pos (by linarith)

/-- **Hilbert–Schmidt singular-value tail bound (`k - 1`-shifted)** for trace-class operators:
for `1 ≤ k`, `Real.sqrt (∑' j, (T.singularValue (k - 1 + j)) ^ 2) ≤ (1 / Real.sqrt k) *
T.nuclearENorm.toReal`. -/
theorem sqrt_tsum_singularValue_pred_tail_le {T : E →L[𝕜] F} (hT : T.nuclearENorm < ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    _root_.Real.sqrt (∑' j : ℕ, (T.singularValue (k - 1 + j) : ℝ) ^ 2) ≤
      (1 / _root_.Real.sqrt k) * T.nuclearENorm.toReal := by
  have hanti : Antitone (fun n : ℕ ↦ (T.singularValue n : ℝ)) := fun _ _ h ↦
    NNReal.coe_le_coe.2 (T.antitone_singularValue h)
  have hnn (n : ℕ) : 0 ≤ (T.singularValue n : ℝ) := NNReal.coe_nonneg _
  have hsum := summable_singularValue_of_nuclearENorm_lt_top hT
  have hsq := PaperLib.Real.tsum_tail_pred_sq_le_sq_tsum_div hanti hnn hsum hk
  rw [tsum_singularValue_eq_nuclearENorm_toReal T] at hsq
  calc _root_.Real.sqrt (∑' j : ℕ, (T.singularValue (k - 1 + j) : ℝ) ^ 2)
      ≤ _root_.Real.sqrt (T.nuclearENorm.toReal ^ 2 / (k : ℝ)) := _root_.Real.sqrt_le_sqrt hsq
    _ = T.nuclearENorm.toReal / _root_.Real.sqrt k := by
        rw [_root_.Real.sqrt_div (sq_nonneg _), _root_.Real.sqrt_sq ENNReal.toReal_nonneg]
    _ = (1 / _root_.Real.sqrt k) * T.nuclearENorm.toReal := by ring

/-- For any trace-class operator `T : E →L[𝕜] F`, `T.hilbertSchmidtNorm ≤ T.nuclearENorm.toReal`.
-/
theorem hilbertSchmidtNorm_le_nuclearENorm_toReal [CompleteSpace E]
    {T : E →L[𝕜] F} (hT : T.nuclearENorm < ⊤) :
    T.hilbertSchmidtNorm ≤ T.nuclearENorm.toReal := by
  have h := sqrt_tsum_singularValue_pred_tail_le hT (k := 1) le_rfl
  simp only [Nat.sub_self, zero_add, Nat.cast_one, _root_.Real.sqrt_one, div_one, one_mul] at h
  rw [← T.sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq,
    _root_.Real.sqrt_sq T.hilbertSchmidtNorm_nonneg] at h
  exact h

private theorem rank_rankOne_le_one (v : F) (u : E) :
    ((InnerProductSpace.rankOne 𝕜 v u : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤ 1 := by
  refine (Submodule.rank_mono ?_).trans (by simpa using rank_span_le ({v} : Set F))
  rintro _ ⟨x, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

private theorem rank_sum_rankOne_le {ι : Type*} (s : Finset ι) (v : ι → F) (u : ι → E) :
    ((∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (v i) (u i) : E →L[𝕜] F) : E →ₗ[𝕜] F).rank ≤
      (s.card : Cardinal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one,
      _root_.ContinuousLinearMap.toLinearMap_add, add_comm (s.card : Cardinal) 1]
    exact (LinearMap.rank_add_le _ _).trans (add_le_add (rank_rankOne_le_one (v a) (u a)) ih)

private theorem exists_finset_top_of_tendsto_cofinite {ι : Type*} [DecidableEq ι] {r : ι → ℝ}
    (hr₀ : ∀ i, 0 ≤ r i) (hr : Tendsto r cofinite (𝓝 0)) (k : ℕ) :
    ∃ s : Finset ι, s.card ≤ k ∧
      ∀ n : ℕ, TauCeti.decreasingRearrangement (fun j ↦ if j ∈ s then 0 else r j) n =
        TauCeti.decreasingRearrangement r (k + n) := by
  classical
  have hbdd : BddAbove (Set.range r) := hr.bddAbove_range_of_cofinite
  set a : ℝ := TauCeti.decreasingRearrangement r k
  have ha₀ : 0 ≤ a := TauCeti.decreasingRearrangement_nonneg k
  by_cases ha : a = 0
  · have hfin := TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k
    have hcard : hfin.toFinset.card ≤ k :=
      TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by
        simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi
    refine ⟨hfin.toFinset, hcard, fun n ↦ ?_⟩
    have hzero : (fun j ↦ if j ∈ hfin.toFinset then (0 : ℝ) else r j) = 0 := by
      ext j; split_ifs with hj
      · rfl
      · refine le_antisymm (not_lt.1 fun hlt ↦ hj (hfin.mem_toFinset.2 ?_)) (hr₀ j)
        change a < r j; rwa [ha]
    have hkn : TauCeti.decreasingRearrangement r (k + n) = 0 :=
      le_antisymm ((TauCeti.antitone_decreasingRearrangement (Nat.le_add_right k n)).trans_eq
        ha) (TauCeti.decreasingRearrangement_nonneg (k + n))
    rw [hzero, TauCeti.decreasingRearrangement_zero, hkn]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha₀ (Ne.symm ha)
    have hSgt := TauCeti.finite_setOf_decreasingRearrangement_lt hbdd k
    have hSge : {i : ι | a ≤ r i}.Finite := by
      simpa only [Filter.eventually_cofinite, not_lt] using hr.eventually_lt_const ha_pos
    have hSgt_card : hSgt.toFinset.card ≤ k :=
      TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by
        simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hi
    have hSge_ge : k + 1 ≤ hSge.toFinset.card := by
      by_contra! hlt
      have hsub : {i : ι | a / 2 ≤ r i}.Finite := by
        simpa only [Filter.eventually_cofinite, not_lt] using
          hr.eventually_lt_const (half_pos ha_pos)
      let rem := (hsub.toFinset \ hSge.toFinset).image r
      let b : ℝ := if hrem : rem.Nonempty then max (a / 2) (rem.max' hrem) else a / 2
      have hb_lt : b < a := by
        by_cases hrem : rem.Nonempty
        · simp only [b, dite_eq_left hrem, max_lt_iff]
          refine ⟨half_lt_self ha_pos, (Finset.max'_lt_iff rem hrem).2 fun y hy ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
          exact lt_of_not_ge fun hge ↦ (Finset.mem_sdiff.1 hi).2 (hSge.mem_toFinset.2 hge)
        · simp only [b, dite_eq_right hrem]; exact half_lt_self ha_pos
      have hb₀ : 0 ≤ b := by
        by_cases hrem : rem.Nonempty
        · simp only [b, dite_eq_left hrem]; exact le_max_of_le_left (half_pos ha_pos).le
        · simp only [b, dite_eq_right hrem]; exact (half_pos ha_pos).le
      have hrem_le : ∀ j ∉ hSge.toFinset, r j ≤ b := fun j hj ↦ by
        by_cases hj2 : a / 2 ≤ r j
        · have hj_rem : r j ∈ rem := Finset.mem_image_of_mem r
            (Finset.mem_sdiff.2 ⟨hsub.mem_toFinset.2 hj2, hj⟩)
          have hrem : rem.Nonempty := ⟨r j, hj_rem⟩
          simp only [b, dite_eq_left hrem]; exact le_max_of_le_right (Finset.le_max' rem _ hj_rem)
        · refine (not_le.1 hj2).le.trans ?_
          by_cases hrem : rem.Nonempty
          · simp only [b, dite_eq_left hrem]; exact le_max_left _ _
          · simp only [b, dite_eq_right hrem]; exact le_rfl
      exact (TauCeti.decreasingRearrangement_le_of_card_le hb₀ (Nat.lt_succ_iff.1 hlt) hrem_le)
        |>.not_gt hb_lt
    have hdiff_sub : hSgt.toFinset ⊆ hSge.toFinset := fun i hi ↦ by
      have hi' : a < r i := hSgt.mem_toFinset.1 hi
      exact hSge.mem_toFinset.2 hi'.le
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq
      (show k - hSgt.toFinset.card ≤ (hSge.toFinset \ hSgt.toFinset).card by
        rw [Finset.card_sdiff_of_subset hdiff_sub]; omega)
    have hdisj : Disjoint hSgt.toFinset t := Disjoint.mono_right ht_sub disjoint_sdiff_self_right
    set s : Finset ι := hSgt.toFinset ∪ t
    have hs_card : s.card = k := by rw [Finset.card_union_of_disjoint hdisj, ht_card]; omega
    have hs_ge : ∀ i ∈ s, a ≤ r i := fun i hi ↦ by
      rcases Finset.mem_union.1 hi with hi1 | hi2
      · have hi1' : a < r i := hSgt.mem_toFinset.1 hi1; exact hi1'.le
      · exact hSge.mem_toFinset.1 (Finset.mem_sdiff.1 (ht_sub hi2)).1
    have hs_le : ∀ j ∉ s, r j ≤ a := fun j hj ↦
      not_lt.1 fun hlt ↦ hj (Finset.mem_union_left _ (hSgt.mem_toFinset.2 hlt))
    refine ⟨s, hs_card.le, fun n ↦ ?_⟩
    let r' : ι → ℝ := fun j ↦ if j ∈ s then 0 else r j
    have hbdd' : BddAbove (Set.range r') := by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨max 0 M, fun _ ⟨j, hj⟩ ↦ ?_⟩
      subst hj; dsimp only [r']; split_ifs
      · exact le_max_left _ _
      · exact (hM ⟨j, rfl⟩).trans (le_max_right _ _)
    refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
      (le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_)
    · rcases lt_or_ge c 0 with hc0 | hc0
      · exact hc0.le.trans (TauCeti.decreasingRearrangement_nonneg (k + n))
      obtain ⟨u, hu_card, hu_lt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd' hc0 n).1 hc
      have hu_disj : Disjoint s u := Finset.disjoint_left.2 fun i his hiu ↦ by
        have hlt := hu_lt i hiu; simp only [r', his, ↓reduceIte] at hlt; exact hc0.not_gt hlt
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < u.card)
      have hi₀_not : i₀ ∉ s := fun his ↦ Finset.disjoint_left.1 hu_disj his hi₀
      have hc_le_a : c ≤ a := by
        have hlt := hu_lt i₀ hi₀; simp only [r', hi₀_not, ↓reduceIte] at hlt
        exact hlt.le.trans (hs_le i₀ hi₀_not)
      refine TauCeti.le_decreasingRearrangement hbdd (s := s ∪ u)
        (by rw [Finset.card_union_of_disjoint hu_disj, hs_card, hu_card]; omega) fun i hi ↦ ?_
      rcases Finset.mem_union.1 hi with his | hiu
      · exact hc_le_a.trans (hs_ge i his)
      · have hi_not : i ∉ s := fun h ↦ Finset.disjoint_left.1 hu_disj h hiu
        have hlt := hu_lt i hiu; simp only [r', hi_not, ↓reduceIte] at hlt; exact hlt.le
    · rcases lt_or_ge c 0 with hc0 | hc0
      · exact hc0.le.trans (TauCeti.decreasingRearrangement_nonneg n)
      obtain ⟨v, _, hv_lt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd hc0 (k + n)).1 hc
      obtain ⟨u, hu_sub, hu_card⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ (v \ s).card by
        have hle := Finset.card_sdiff_add_card_inter v s
        have hinter : (v ∩ s).card ≤ k :=
          (Finset.card_le_card (Finset.inter_subset_right (s₁ := v) (s₂ := s))).trans hs_card.le
        omega)
      refine TauCeti.le_decreasingRearrangement hbdd' (s := u) hu_card fun j hj ↦ ?_
      have hjv := Finset.mem_sdiff.1 (hu_sub hj)
      simp only [r', hjv.2, ↓reduceIte]; exact (hv_lt j hjv.1).le

/-- **Rank-`k` Hilbert–Schmidt truncation bound for trace-class operators**: for any trace-class
operator `T : E →L[𝕜] F` and `1 ≤ k`, there exists a bounded operator `T_k : E →L[𝕜] F` of rank at
most `k` such that `(T - T_k).hilbertSchmidtNorm ≤ (1 / (2 * Real.sqrt k)) *
T.nuclearENorm.toReal`. -/
theorem exists_rank_le_hilbertSchmidtNorm_sub_le [CompleteSpace E] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.nuclearENorm < ⊤) {k : ℕ} (hk : 1 ≤ k) :
    ∃ T_k : E →L[𝕜] F,
      (T_k : E →ₗ[𝕜] F).rank ≤ k ∧
      (T - T_k).hilbertSchmidtNorm ≤ (1 / (2 * _root_.Real.sqrt k)) * T.nuclearENorm.toReal := by
  classical
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hT.ne
  obtain ⟨ι, b, _, hT_orth⟩ := hTc.exists_hilbertBasis_pairwise_inner_eq_zero
  obtain ⟨s, hs_card, hs_rearr⟩ := exists_finset_top_of_tendsto_cofinite
    (fun i ↦ norm_nonneg (T (b i))) (b.orthonormal.tendsto_norm_apply_cofinite hTc) k
  let T_k : E →L[𝕜] F := ∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (T (b i)) (b i)
  have hTk_rank : (T_k : E →ₗ[𝕜] F).rank ≤ k :=
    (rank_sum_rankOne_le (𝕜 := 𝕜) s (fun i ↦ T (b i)) b).trans (Nat.cast_le.2 hs_card)
  have hdiff_apply (j : ι) : (T - T_k) (b j) = if j ∈ s then 0 else T (b j) := by
    rw [sub_apply, sum_apply]
    have hterm (i : ι) : InnerProductSpace.rankOne 𝕜 (T (b i)) (b i) (b j) =
        if i = j then T (b j) else 0 := by
      rw [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with h <;> simp [h]
    simp_rw [hterm, Finset.sum_ite_eq']; split_ifs <;> simp
  have hdiff_orth : Pairwise fun i j ↦ ⟪(T - T_k) (b i), (T - T_k) (b j)⟫_𝕜 = 0 := fun i j hij ↦ by
    dsimp only; rw [hdiff_apply i, hdiff_apply j]; split_ifs <;> simp [hT_orth hij]
  have hsing_eq (n : ℕ) : ((T - T_k).singularValue n : ℝ) = (T.singularValue (k + n) : ℝ) := by
    rw [b.singularValue_eq_decreasingRearrangement hdiff_orth n,
      b.singularValue_eq_decreasingRearrangement hT_orth (k + n)]
    have hnorm_eq : (fun j : ι ↦ ‖(T - T_k) (b j)‖) =
        fun j ↦ if j ∈ s then 0 else ‖T (b j)‖ := by ext j; rw [hdiff_apply j]; split_ifs <;> simp
    rw [hnorm_eq, hs_rearr n]
  refine ⟨T_k, hTk_rank, ?_⟩
  have hhs_sq : (T - T_k).hilbertSchmidtNorm ^ 2 = ∑' n : ℕ, (T.singularValue (k + n) : ℝ) ^ 2 := by
    rw [(T - T_k).sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq]
    exact tsum_congr fun n ↦ by rw [hsing_eq n]
  have hsqrt := congrArg _root_.Real.sqrt hhs_sq
  rw [_root_.Real.sqrt_sq (T - T_k).hilbertSchmidtNorm_nonneg] at hsqrt
  exact hsqrt.trans_le (sqrt_tsum_singularValue_tail_le hT hk)

/-- Weakened `1 / Real.sqrt k` form of `exists_rank_le_hilbertSchmidtNorm_sub_le`. -/
theorem exists_rank_le_hilbertSchmidtNorm_sub_le_inv_sqrt [CompleteSpace E] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.nuclearENorm < ⊤) {k : ℕ} (hk : 1 ≤ k) :
    ∃ T_k : E →L[𝕜] F,
      (T_k : E →ₗ[𝕜] F).rank ≤ k ∧
      (T - T_k).hilbertSchmidtNorm ≤ (1 / _root_.Real.sqrt k) * T.nuclearENorm.toReal := by
  obtain ⟨T_k, hrank, hle⟩ := exists_rank_le_hilbertSchmidtNorm_sub_le hT hk
  have hk_pos : (0 : ℝ) < _root_.Real.sqrt k := _root_.Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  refine ⟨T_k, hrank, hle.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)⟩
  exact one_div_le_one_div_of_le hk_pos (by linarith)

end TailAndTruncation

section PositiveTrace

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

omit [CompleteSpace H] in
private theorem isPositive_eigenvalue_nonneg {T : H →L[𝕜] H} (hT : T.IsPositive)
    {v : H} {μ : 𝕜} (hv : Module.End.HasEigenvector (T : Module.End 𝕜 H) μ v) :
    μ = (RCLike.re μ : 𝕜) ∧ 0 ≤ RCLike.re μ := by
  have hμ_eq : μ = (RCLike.re μ : 𝕜) :=
    (RCLike.conj_eq_iff_re.1
      (hT.isSymmetric.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector hv))).symm
  have hTv : T v = μ • v := hv.apply_eq_smul
  have hpos := hT.re_inner_nonneg_right v
  rw [hTv, inner_smul_right, inner_self_eq_norm_sq_to_K, hμ_eq, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re] at hpos
  exact ⟨hμ_eq, nonneg_of_mul_nonneg_left hpos (sq_pos_of_pos (norm_pos_iff.2 hv.2))⟩

/-- For a positive trace-class operator `T : H →L[𝕜] H`, `T.operatorTrace` equals
`(T.nuclearENorm.toReal : 𝕜)`. -/
theorem operatorTrace_eq_nuclearENorm_of_isPositive {T : H →L[𝕜] H}
    (hT_pos : T.IsPositive) (hT_fin : T.nuclearENorm < ⊤) :
    T.operatorTrace = (T.nuclearENorm.toReal : 𝕜) := by
  have hTc : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hT_fin.ne
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hTc hT_pos.isSymmetric
  have hTe (i : s) : T (e i) = (RCLike.re (nu i) : 𝕜) • e i := by
    have hv := (isPositive_eigenvalue_nonneg hT_pos (hev i)).1
    have happly : T (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
    rwa [hv] at happly
  have horth : Pairwise fun i j ↦ ⟪T (e i), T (e j)⟫_𝕜 = 0 := fun i j hij ↦ by
    dsimp only
    rw [hTe i, hTe j, inner_smul_left, inner_smul_right, e.orthonormal.inner_eq_zero hij,
      mul_zero, mul_zero]
  have hnorm_eq (i : s) : ‖T (e i)‖ = RCLike.re (nu i) := by
    rw [hTe i, norm_smul, RCLike.norm_ofReal, e.orthonormal.1 i, mul_one,
      abs_of_nonneg (isPositive_eigenvalue_nonneg hT_pos (hev i)).2]
  have hnull : Tendsto (fun i : s ↦ RCLike.re (nu i)) cofinite (𝓝 0) := by
    simpa only [hnorm_eq] using e.orthonormal.tendsto_norm_apply_cofinite hTc
  have hsing_fun : (fun n : ℕ ↦ (T.singularValue n : ℝ)) =
      TauCeti.decreasingRearrangement (fun i : s ↦ RCLike.re (nu i)) :=
    funext fun n ↦ by simpa only [hnorm_eq] using e.singularValue_eq_decreasingRearrangement horth n
  have hT_mem :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hsum_re : Summable (fun i : s ↦ RCLike.re (nu i)) :=
    (TauCeti.summable_decreasingRearrangement_iff
      (fun i ↦ (isPositive_eigenvalue_nonneg hT_pos (hev i)).2) hnull).1
      (hsing_fun ▸ summable_singularValue_of_nuclearENorm_lt_top hT_fin)
  have htsum_re : (∑' i : s, RCLike.re (nu i)) = T.nuclearENorm.toReal := by
    rw [← TauCeti.tsum_decreasingRearrangement
      (fun i ↦ (isPositive_eigenvalue_nonneg hT_pos (hev i)).2) hnull, ← hsing_fun]
    exact tsum_singularValue_eq_nuclearENorm_toReal T
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT_mem e]
  have hdiag (i : s) : ⟪e i, T (e i)⟫_𝕜 = (RCLike.re (nu i) : 𝕜) := by
    rw [hTe i, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; simp
  simp_rw [hdiag, ← htsum_re]
  exact ((RCLike.ofRealCLM (K := 𝕜)).hasSum hsum_re.hasSum).tsum_eq

/-- For a positive trace-class operator `T : H →L[𝕜] H`, `RCLike.re T.operatorTrace =
T.nuclearENorm.toReal`. -/
theorem re_operatorTrace_eq_nuclearENorm_of_isPositive {T : H →L[𝕜] H}
    (hT_pos : T.IsPositive) (hT_fin : T.nuclearENorm < ⊤) :
    RCLike.re T.operatorTrace = T.nuclearENorm.toReal := by
  rw [operatorTrace_eq_nuclearENorm_of_isPositive hT_pos hT_fin, RCLike.ofReal_re]

/-- Over `ℝ`, a positive trace-class operator `T : H →L[ℝ] H` satisfies
`T.operatorTrace = T.nuclearENorm.toReal`. -/
theorem operatorTrace_eq_nuclearENorm_real_of_isPositive {H₀ : Type*} [NormedAddCommGroup H₀]
    [InnerProductSpace ℝ H₀] [CompleteSpace H₀] {T : H₀ →L[ℝ] H₀}
    (hT_pos : T.IsPositive) (hT_fin : T.nuclearENorm < ⊤) :
    T.operatorTrace = T.nuclearENorm.toReal := by
  simpa using operatorTrace_eq_nuclearENorm_of_isPositive hT_pos hT_fin

/-- **Operator composition trace bound**: for any bounded operator `S : H →L[𝕜] H` and positive
trace-class operator `V : H →L[𝕜] H`, `(S ∘L V).nuclearENorm < ⊤` and
`‖(S ∘L V).operatorTrace‖ ≤ ‖S‖ * RCLike.re V.operatorTrace`. -/
theorem norm_operatorTrace_comp_le_of_isPositive (S : H →L[𝕜] H) {V : H →L[𝕜] H}
    (hV_pos : V.IsPositive) (hV_fin : V.nuclearENorm < ⊤) :
    (S ∘L V).nuclearENorm < ⊤ ∧
      ‖(S ∘L V).operatorTrace‖ ≤ ‖S‖ * RCLike.re V.operatorTrace := by
  have hid : ‖_root_.ContinuousLinearMap.id 𝕜 H‖ₑ ≤ 1 := by
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 _root_.ContinuousLinearMap.norm_id_le
  have hSV_le : (S ∘L V).nuclearENorm ≤ ‖S‖ₑ * V.nuclearENorm := by
    calc (S ∘L V).nuclearENorm
        = (S ∘L V ∘L _root_.ContinuousLinearMap.id 𝕜 H).nuclearENorm := by simp
      _ ≤ ‖S‖ₑ * V.nuclearENorm * ‖_root_.ContinuousLinearMap.id 𝕜 H‖ₑ :=
          nuclearENorm_comp_comp_le S V (_root_.ContinuousLinearMap.id 𝕜 H)
      _ ≤ ‖S‖ₑ * V.nuclearENorm * 1 := mul_le_mul_of_nonneg_left hid (by simp)
      _ = ‖S‖ₑ * V.nuclearENorm := mul_one _
  have hSV_fin : (S ∘L V).nuclearENorm < ⊤ :=
    hSV_le.trans_lt (ENNReal.mul_lt_top eNorm_lt_top hV_fin)
  have hSV_mem :
      S ∘L V ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  refine ⟨hSV_fin, ?_⟩
  calc ‖(S ∘L V).operatorTrace‖
      ≤ (S ∘L V).nuclearENorm.toReal := norm_operatorTrace_le_nuclearENorm hSV_mem
    _ ≤ (‖S‖ₑ * V.nuclearENorm).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hV_fin.ne) hSV_le
    _ = ‖S‖ * V.nuclearENorm.toReal := by rw [ENNReal.toReal_mul, toReal_eNorm]
    _ = ‖S‖ * RCLike.re V.operatorTrace := by
        rw [re_operatorTrace_eq_nuclearENorm_of_isPositive hV_pos hV_fin]

/-- For positive operators `S, V : H →L[𝕜] H` with `V` trace-class,
`0 ≤ RCLike.re (S ∘L V).operatorTrace`. -/
theorem re_operatorTrace_comp_nonneg_of_isPositive {S V : H →L[𝕜] H}
    (hS_pos : S.IsPositive) (hV_pos : V.IsPositive) (hV_fin : V.nuclearENorm < ⊤) :
    0 ≤ RCLike.re (S ∘L V).operatorTrace := by
  have hVc : IsCompactOperator V := V.isCompactOperator_of_nuclearENorm_ne_top hV_fin.ne
  obtain ⟨s, e, nu, he_coe, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hVc hV_pos.isSymmetric
  have hVe (i : s) : V (e i) = (RCLike.re (nu i) : 𝕜) • e i := by
    have hv := (isPositive_eigenvalue_nonneg hV_pos (hev i)).1
    have happly : V (e i) = nu i • e i := by rw [he_coe]; exact (hev i).apply_eq_smul
    rwa [hv] at happly
  have hSV_mem : S ∘L V ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
    exact (norm_operatorTrace_comp_le_of_isPositive S hV_pos hV_fin).1
  rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hSV_mem e]
  have hsumm : Summable fun i : s ↦ ⟪e i, (S ∘L V) (e i)⟫_𝕜 :=
    hasSummableDiagonalTrace_of_mem_traceClass hSV_mem e
  change 0 ≤ RCLike.reCLM (∑' i : s, ⟪e i, (S ∘L V) (e i)⟫_𝕜)
  rw [(RCLike.reCLM (K := 𝕜)).map_tsum hsumm]
  refine tsum_nonneg fun i ↦ ?_
  rw [RCLike.reCLM_apply, _root_.ContinuousLinearMap.comp_apply, hVe i, map_smul, inner_smul_right]
  simp only [RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (isPositive_eigenvalue_nonneg hV_pos (hev i)).2 (hS_pos.re_inner_nonneg_right _)

end PositiveTrace

section UnitaryConjugation

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- The Hilbert-space adjoint of a linear isometric equivalence `U : H₁ ≃ₗᵢ[𝕜] H₂` is its inverse
`U.symm`. -/
theorem adjoint_linearIsometryEquiv (U : H₁ ≃ₗᵢ[𝕜] H₂) :
    _root_.ContinuousLinearMap.adjoint U.toLinearIsometry.toContinuousLinearMap =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ((_root_.ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  change ⟪U.symm x, y⟫_𝕜 = ⟪x, U y⟫_𝕜
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (U.inner_map_map (U.symm x) y).symm

/-- Conjugation by a linear isometric equivalence preserves the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_conj_linearIsometryEquiv (U : H₁ ≃ₗᵢ[𝕜] H₂) (T : H₁ →L[𝕜] H₁) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).hilbertSchmidtNorm =
      T.hilbertSchmidtNorm := by
  refine hilbertSchmidtNorm_isometry_comp_coisometry
    U.toLinearIsometry.toContinuousLinearMap (fun x ↦ U.norm_map x) T
    U.symm.toLinearIsometry.toContinuousLinearMap fun x ↦ ?_
  rw [adjoint_linearIsometryEquiv]
  exact U.norm_map x

/-- Conjugation by a linear isometric equivalence preserves the Hilbert–Schmidt property. -/
theorem isHilbertSchmidt_conj_linearIsometryEquiv_iff (U : H₁ ≃ₗᵢ[𝕜] H₂) (T : H₁ →L[𝕜] H₁) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).IsHilbertSchmidt ↔
      T.IsHilbertSchmidt := by
  constructor
  · intro h
    have hcomp : T = U.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
        U.toLinearIsometry.toContinuousLinearMap := by
      ext1 x
      simp
    rw [hcomp]
    exact _root_.ContinuousLinearMap.IsHilbertSchmidt.comp_right
      (h.comp_left U.symm.toLinearIsometry.toContinuousLinearMap)
      U.toLinearIsometry.toContinuousLinearMap
  · intro h
    exact _root_.ContinuousLinearMap.IsHilbertSchmidt.comp_right
      (h.comp_left U.toLinearIsometry.toContinuousLinearMap)
      U.symm.toLinearIsometry.toContinuousLinearMap

private theorem mem_traceClass_conj_forward {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (V : E ≃ₗᵢ[𝕜] F) {S : E →L[𝕜] E}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge E E).finiteSubmodule) :
    V.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
      V.symm.toLinearIsometry.toContinuousLinearMap ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge F F).finiteSubmodule := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hS
  have hcomp : V.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
      V.symm.toLinearIsometry.toContinuousLinearMap =
      (V.toLinearIsometry.toContinuousLinearMap ∘L _root_.ContinuousLinearMap.adjoint S₂) ∘L
        (S₁ ∘L V.symm.toLinearIsometry.toContinuousLinearMap) := by
    rw [hfac]
    ext1 x; simp
  rw [hcomp]
  exact (hS₂.adjoint.comp_left V.toLinearIsometry.toContinuousLinearMap).comp_mem_traceClass
    (hS₁.comp_right V.symm.toLinearIsometry.toContinuousLinearMap)

/-- Conjugation by a linear isometric equivalence preserves trace-class membership. -/
theorem mem_traceClass_conj_linearIsometryEquiv_iff (U : H₁ ≃ₗᵢ[𝕜] H₂) (T : H₁ →L[𝕜] H₁) :
    U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₂ H₂).finiteSubmodule ↔
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule := by
  constructor
  · intro h
    have hcomp : T = U.symm.toLinearIsometry.toContinuousLinearMap ∘L
        (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
        U.toLinearIsometry.toContinuousLinearMap := by
      ext1 x
      simp
    rw [hcomp]
    exact mem_traceClass_conj_forward U.symm h
  · exact mem_traceClass_conj_forward U

/-- Conjugation by a linear isometric equivalence preserves nuclearity. -/
theorem mem_nuclearOperators_conj_linearIsometryEquiv_iff (U : H₁ ≃ₗᵢ[𝕜] H₂) (T : H₁ →L[𝕜] H₁) :
    U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap ∈ TauCeti.nuclearOperators 𝕜 H₂ H₂ ↔
      T ∈ TauCeti.nuclearOperators 𝕜 H₁ H₁ := by
  rw [TauCeti.mem_nuclearOperators_iff_mem_traceClass,
    TauCeti.mem_nuclearOperators_iff_mem_traceClass]
  exact mem_traceClass_conj_linearIsometryEquiv_iff U T

/-- **Unitary invariance of the canonical operator trace**: for any trace-class operator $T$ on
$H_1$ and any linear isometric equivalence $U : H_1 \simeq_{\mathrm{li}} H_2$,
$\mathrm{Tr}(U T U^{-1}) = \mathrm{Tr}(T)$. -/
theorem operatorTrace_conj_linearIsometryEquiv (U : H₁ ≃ₗᵢ[𝕜] H₂) {T : H₁ →L[𝕜] H₁}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule) :
    (U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap).operatorTrace = T.operatorTrace := by
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, -, -, -⟩ :=
    exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hT
  have hright : T ∘L U.symm.toLinearIsometry.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₂ H₁).finiteSubmodule := by
    have hEq : T ∘L U.symm.toLinearIsometry.toContinuousLinearMap =
        _root_.ContinuousLinearMap.adjoint S₂ ∘L
          (S₁ ∘L U.symm.toLinearIsometry.toContinuousLinearMap) := by
      rw [hfac]; ext1 x; simp
    rw [hEq]
    exact hS₂.adjoint.comp_mem_traceClass
      (hS₁.comp_right U.symm.toLinearIsometry.toContinuousLinearMap)
  rw [operatorTrace_comp_comm_of_mem_traceClass hright U.toLinearIsometry.toContinuousLinearMap]
  have hcomp : (T ∘L U.symm.toLinearIsometry.toContinuousLinearMap) ∘L
      U.toLinearIsometry.toContinuousLinearMap = T := by
    ext1 x
    simp
  rw [hcomp]

/-- Linearity of `operatorTrace` on differences of trace-class operators. -/
theorem operatorTrace_sub_of_mem_traceClass {S T : H₁ →L[𝕜] H₁}
    (hS : S ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule) :
    (S - T).operatorTrace = S.operatorTrace - T.operatorTrace := by
  have hneg :
      -T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule :=
    Submodule.neg_mem _ hT
  have hneg_tr : (-T).operatorTrace = -T.operatorTrace := by
    have h0 := operatorTrace_add_of_mem_traceClass hT hneg
    rw [add_neg_cancel, operatorTrace_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0.symm
  rw [sub_eq_add_neg, operatorTrace_add_of_mem_traceClass hS hneg, hneg_tr, sub_eq_add_neg]

end UnitaryConjugation

end ContinuousLinearMap

end PaperLib
