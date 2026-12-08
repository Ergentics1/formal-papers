module

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Product
public import TauCeti.MeasureTheory.Function.Lp.Star

import PaperLib.Analysis.IntegralEquation.Compact
import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Compactness of Hilbert–Schmidt Operators and $L^2$ Integral Kernel Operators

Establishes compactness of arbitrary Hilbert–Schmidt operators between real or complex Hilbert
spaces and develops the Hilbert–Schmidt operator-ideal API on `MeasureTheory.Lp` for integral
operators induced by square-integrable kernels
$K \in L^2(X \times Y, \mu \otimes \nu; \mathbb{K})$ under standard Lean axioms.

## Main declarations

- `ContinuousLinearMap.IsHilbertSchmidt.isCompactOperator`: every Hilbert–Schmidt operator between
  complete real or complex Hilbert spaces is compact.
- `MeasureTheory.Lp.hilbertSchmidtIntegralCLM`, `MeasureTheory.Lp.hilbertSchmidtIntegralOpCLM`:
  the integral operator $f \mapsto \bigl(x \mapsto \int_Y K(x, y)\,f(y)\,d\nu(y)\bigr)$ from
  $L^2(\nu)$ to $L^2(\mu)$ and the contractive continuous linear assignment $K \mapsto T_K$.
- `MeasureTheory.Lp.isHilbertSchmidt_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.Lp.isCompactOperator_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le`,
  `MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_of_separable`,
  `MeasureTheory.Lp.hilbertSchmidtIntegralEquiv`: unconditional Hilbert–Schmidt membership,
  compactness, norm bounds on $s$-finite spaces, exact Parseval norm equalities under
  $\sigma$-finiteness or separability, and the isometric Hilbert–Schmidt kernel equivalence
  $L^2(\mu \otimes \nu) \simeq \mathcal{L}_2(L^2(\nu), L^2(\mu))$.
- `MeasureTheory.Lp.inner_hilbertSchmidtIntegralCLM`, `MeasureTheory.Lp.adjointKernel`,
  `MeasureTheory.Lp.adjoint_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.Lp.isSelfAdjoint_hilbertSchmidtIntegralCLM`,
  `MeasureTheory.Lp.hilbertSchmidtIntegralCLM_rankOne`: double-integral inner-product pairing,
  conjugate-transpose adjoint kernel, self-adjointness criterion, and rank-one product kernels.
- `MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel`,
  `MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel_sub_le`,
  `MeasureTheory.Lp.tendsto_hilbertSchmidtNorm_of_dominated`,
  `MeasureTheory.Lp.tendsto_hilbertSchmidtIntegralOfKernel_of_dominated`: raw curried kernel
  constructor $k \colon X \to Y \to \mathbb{K}$ and dominated convergence in Hilbert–Schmidt and
  operator norms, together with concrete examples and non-examples on $L^2(\mathbb{R})$.
-/

public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### Compactness of Hilbert–Schmidt operators -/

namespace ContinuousLinearMap

/-- **Compactness of Hilbert–Schmidt operators.** Every Hilbert–Schmidt operator between complete
Hilbert spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a compact operator. -/
theorem IsHilbertSchmidt.isCompactOperator {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) : IsCompactOperator T :=
  isCompactOperator_of_hilbertSchmidtEnergy_ne_top hT

end ContinuousLinearMap

/-! ### $L^2(\mu \otimes \nu)$ Hilbert–Schmidt integral operators -/

namespace MeasureTheory.Lp

section CoreOperator

variable {X Y 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- For $K \in L^2(\mu \otimes \nu)$ and $f \in L^2(\nu)$ on an $s$-finite space $(Y, \nu)$, the
fiberwise product $y \mapsto K(x, y)\,f(y)$ is $\nu$-integrable for $\mu$-almost every $x$. -/
theorem ae_integrable_kernel_mul [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ K (x, y) * f y) ν :=
  MeasureTheory.ae_integrable_kernel_mul K f

/-- For $K \in L^2(\mu \otimes \nu)$ and $f \in L^2(\nu)$ on an $s$-finite space $(Y, \nu)$, the
integral function $x \mapsto \int_Y K(x, y)\,f(y)\,d\nu(y)$ belongs to $L^2(\mu)$. -/
theorem memLp_integral_kernel_mul [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    MemLp (fun x ↦ ∫ y, K (x, y) * f y ∂ν) 2 μ :=
  MeasureTheory.memLp_integral_kernel_mul K f

/-- **Bundled Hilbert–Schmidt integral operator map** $K \mapsto T_K$ as a contractive continuous
linear map $L^2(\mu \otimes \nu) \to \mathcal{L}(L^2(\nu), L^2(\mu))$. -/
def hilbertSchmidtIntegralOpCLM [SFinite ν] :
    Lp 𝕜 2 (μ.prod ν) →L[𝕜] (Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ) :=
  MeasureTheory.hilbertSchmidtIntegralCLM

/-- **Hilbert–Schmidt integral operator** $T_K \colon L^2(\nu) \to L^2(\mu)$ associated with a
square-integrable kernel $K \in L^2(\mu \otimes \nu)$, sending $f$ to the equivalence class of
$x \mapsto \int_Y K(x, y)\,f(y)\,d\nu(y)$. -/
def hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  MeasureTheory.hilbertSchmidtIntegralCLM K

/-- Applying `hilbertSchmidtIntegralOpCLM` to a kernel $K$ yields
`hilbertSchmidtIntegralCLM K`. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralOpCLM_apply [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralOpCLM K = hilbertSchmidtIntegralCLM K := by
  rw [hilbertSchmidtIntegralOpCLM, hilbertSchmidtIntegralCLM]

/-- Explicit `MemLp.toLp` characterization of `hilbertSchmidtIntegralCLM K f`. -/
theorem hilbertSchmidtIntegralCLM_def [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralCLM K f =
      (memLp_integral_kernel_mul K f).toLp (fun x ↦ ∫ y, K (x, y) * f y ∂ν) :=
  MeasureTheory.hilbertSchmidtIntegralCLM_def K f

@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_zero [SFinite ν] :
    hilbertSchmidtIntegralCLM (0 : Lp 𝕜 2 (μ.prod ν)) = 0 := by
  rw [← hilbertSchmidtIntegralOpCLM_apply, map_zero]

@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_add [SFinite ν] (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralCLM (K₁ + K₂) =
      hilbertSchmidtIntegralCLM K₁ + hilbertSchmidtIntegralCLM K₂ := by
  simpa only [hilbertSchmidtIntegralOpCLM_apply] using map_add hilbertSchmidtIntegralOpCLM K₁ K₂

@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_sub [SFinite ν] (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralCLM (K₁ - K₂) =
      hilbertSchmidtIntegralCLM K₁ - hilbertSchmidtIntegralCLM K₂ := by
  simpa only [hilbertSchmidtIntegralOpCLM_apply] using map_sub hilbertSchmidtIntegralOpCLM K₁ K₂

@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_neg [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralCLM (-K) = -hilbertSchmidtIntegralCLM K := by
  simpa only [hilbertSchmidtIntegralOpCLM_apply] using map_neg hilbertSchmidtIntegralOpCLM K

@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_smul [SFinite ν] (c : 𝕜) (K : Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralCLM (c • K) = c • hilbertSchmidtIntegralCLM K := by
  simpa only [hilbertSchmidtIntegralOpCLM_apply] using map_smul hilbertSchmidtIntegralOpCLM c K

/-- Linearity of `hilbertSchmidtIntegralCLM` over finite sums of kernels. -/
theorem hilbertSchmidtIntegralCLM_finset_sum [SFinite ν] {ι : Type*} (s : Finset ι)
    (K : ι → Lp 𝕜 2 (μ.prod ν)) :
    hilbertSchmidtIntegralCLM (∑ i ∈ s, K i) = ∑ i ∈ s, hilbertSchmidtIntegralCLM (K i) := by
  simpa only [hilbertSchmidtIntegralOpCLM_apply] using map_sum hilbertSchmidtIntegralOpCLM K s

/-- `hilbertSchmidtIntegralCLM K f` agrees $\mu$-almost everywhere with
$x \mapsto \int_Y K(x, y)\,f(y)\,d\nu(y)$. -/
theorem coeFn_hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    (hilbertSchmidtIntegralCLM K f : X → 𝕜) =ᵐ[μ] fun x ↦ ∫ y, K (x, y) * f y ∂ν :=
  MeasureTheory.coeFn_hilbertSchmidtIntegralCLM K f

/-- Almost-everywhere characterization of $T_K f = g$ in $L^2(\mu)$. -/
theorem hilbertSchmidtIntegralCLM_eq_iff [SFinite ν] {K : Lp 𝕜 2 (μ.prod ν)}
    {f : Lp 𝕜 2 ν} {g : Lp 𝕜 2 μ} :
    hilbertSchmidtIntegralCLM K f = g ↔ (fun x ↦ ∫ y, K (x, y) * f y ∂ν) =ᵐ[μ] g :=
  MeasureTheory.hilbertSchmidtIntegralCLM_eq_iff

/-- The operator norm of $K \mapsto T_K$ into $\mathcal{L}(L^2(\nu), L^2(\mu))$ is at most $1$. -/
theorem norm_hilbertSchmidtIntegralOpCLM_le [SFinite ν] :
    ‖hilbertSchmidtIntegralOpCLM (𝕜 := 𝕜) (μ := μ) (ν := ν)‖ ≤ 1 :=
  MeasureTheory.norm_hilbertSchmidtIntegralCLM_le

/-- **Operator norm bound**: $\|T_K\|_{\mathcal{L}(L^2(\nu), L^2(\mu))} \le \|K\|_{L^2}$. -/
theorem norm_hilbertSchmidtIntegralCLM_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    ‖hilbertSchmidtIntegralCLM K‖ ≤ ‖K‖ :=
  MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_le K

/-- Pointwise $L^2$ bound
$\|T_K f\|_{L^2(\mu)} \le \|K\|_{L^2(\mu \otimes \nu)} \|f\|_{L^2(\nu)}$. -/
theorem norm_hilbertSchmidtIntegralCLM_apply_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (f : Lp 𝕜 2 ν) : ‖hilbertSchmidtIntegralCLM K f‖ ≤ ‖K‖ * ‖f‖ :=
  MeasureTheory.norm_hilbertSchmidtIntegralCLM_apply_apply_le K f

end CoreOperator

/-! ### Hilbert–Schmidt energy, norm bounds, compactness, and isometric kernel equivalence -/

section EnergyAndIsometry

variable {X Y 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem enorm_sq_eq_lintegral_enorm_sq {Z : Type*} [MeasurableSpace Z]
    {ρ : Measure Z} (f : Lp 𝕜 2 ρ) :
    ‖f‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ρ := by
  have h : ‖f‖ₑ = eLpNorm f 2 ρ := by
    rw [← ofReal_norm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [h, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]

private theorem inner_conj_slice_eq_integral {f : Y → 𝕜} (hf : MemLp f 2 ν) (u : Lp 𝕜 2 ν) :
    ⟪hf.star.toLp (star f), u⟫_𝕜 = ∫ y, f y * u y ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.star.coeFn_toLp] with y hy
  rw [hy, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
    RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

private theorem countable_of_orthonormal {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [SeparableSpace E] {v : ι → E} (hv : Orthonormal 𝕜 v) :
    Countable ι := by
  have hdisj : Pairwise fun i j ↦ Disjoint (Metric.ball (v i) (1 / 2))
      (Metric.ball (v j) (1 / 2)) := by
    intro i j hij
    refine Metric.ball_disjoint_ball ?_
    have hsq : ‖v i - v j‖ ^ 2 = 2 := by
      rw [@norm_sub_sq 𝕜, hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij, map_zero]
      ring
    have h1 : (1 : ℝ) ≤ ‖v i - v j‖ := by
      nlinarith [norm_nonneg (v i - v j)]
    rw [_root_.dist_eq_norm]
    linarith
  exact hdisj.countable_of_isOpen_disjoint (fun _ ↦ Metric.isOpen_ball) fun i ↦
    Metric.nonempty_ball.mpr (by norm_num)

/-- **Unconditional Hilbert–Schmidt energy bound**: for any $s$-finite $(Y, \nu)$ and any Hilbert
basis $b$ of $L^2(\nu)$, $E_b(T_K) \le \|K\|_{L^2(\mu \otimes \nu)}^2$ in $[0, \infty]$. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le [SFinite ν] {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b ≤ ‖K‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg K)]
  exact MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_le b K

/-- Every $L^2(\mu \otimes \nu)$ integral operator $T_K$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).IsHilbertSchmidt :=
  PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM K

/-- Every $L^2(\mu \otimes \nu)$ integral operator $T_K$ is a compact operator. -/
theorem isCompactOperator_hilbertSchmidtIntegralCLM [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    IsCompactOperator (hilbertSchmidtIntegralCLM K) :=
  (isHilbertSchmidt_hilbertSchmidtIntegralCLM K).isCompactOperator

/-- **Unconditional Hilbert–Schmidt norm bound**: $\|T_K\|_{\mathrm{HS}} \le \|K\|_{L^2}$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm ≤ ‖K‖ :=
  MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le K

/-- Lipschitz bound $\|T_{K_1} - T_{K_2}\|_{\mathrm{HS}} \le \|K_1 - K_2\|_{L^2}$ in
Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_sub_le [SFinite ν]
    (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K₁ - hilbertSchmidtIntegralCLM K₂).hilbertSchmidtNorm ≤
      ‖K₁ - K₂‖ := by
  rw [← hilbertSchmidtIntegralCLM_sub]
  exact hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le (K₁ - K₂)

/-- **Exact Hilbert–Schmidt energy for countable bases**: if $b$ is a countable Hilbert basis of
$L^2(\nu)$ on an $s$-finite space $(Y, \nu)$, then $E_b(T_K) = \|K\|_e^2$. -/
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_of_countable [SFinite ν] {ι : Type*}
    [Countable ι] (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hcol (i : ι) : ‖hilbertSchmidtIntegralCLM K (b i)‖ₑ ^ 2 =
      ∫⁻ x, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 ∂μ := by
    rw [enorm_sq_eq_lintegral_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_hilbertSchmidtIntegralCLM K (b i)] with x hx
    rw [hx]
  have hmeas (i : ι) : AEMeasurable (fun x ↦ ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2) μ :=
    (memLp_integral_kernel_mul K (b i)).aestronglyMeasurable.eNorm.pow_const 2
  simp_rw [hcol]
  rw [← lintegral_tsum hmeas]
  have hslice : (fun x ↦ ∑' i, ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2) =ᵐ[μ]
      fun x ↦ ∫⁻ y, ‖K (x, y)‖ₑ ^ 2 ∂ν := by
    filter_upwards [(Lp.memLp K).ae_memLp_prod_right] with x hx
    let k : Lp 𝕜 2 ν := hx.star.toLp (star fun y ↦ K (x, y))
    have hterm (i : ι) : ‖∫ y, K (x, y) * b i y ∂ν‖ₑ ^ 2 = ‖⟪b i, k⟫_𝕜‖ₑ ^ 2 := by
      rw [← inner_conj_slice_eq_integral hx (b i), ← ofReal_norm, norm_inner_symm, ofReal_norm]
    simp_rw [hterm]
    rw [b.tsum_enorm_sq_inner k, enorm_sq_eq_lintegral_enorm_sq k]
    refine lintegral_congr_ae ?_
    filter_upwards [hx.star.coeFn_toLp] with y hy
    rw [hy, Pi.star_apply, RCLike.star_def, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  rw [lintegral_congr_ae hslice,
    ← lintegral_prod _ ((Lp.aestronglyMeasurable K).eNorm.pow_const 2),
    ← enorm_sq_eq_lintegral_enorm_sq K]

/-- **Exact Hilbert–Schmidt norm on separable $L^2(\nu)$**: when $(Y, \nu)$ is $s$-finite and
$L^2(\nu)$ is separable, $\|T_K\|_{\mathrm{HS}} = \|K\|_{L^2(\mu \otimes \nu)}$ without any
assumption on $\mu$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_of_separable [SFinite ν]
    [SeparableSpace (Lp 𝕜 2 ν)] (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖ := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  have : Countable ι := countable_of_orthonormal b.orthonormal
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
    hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_of_countable b K,
    ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg K)]

section SigmaFiniteIsometry

variable [SigmaFinite μ] [SigmaFinite ν]

/-- **Exact Hilbert–Schmidt energy identity** on $\sigma$-finite product measure spaces:
$E_b(T_K) = \|K\|_e^2$ for every Hilbert basis $b$ of $L^2(\nu)$ without separability. -/
@[simp, grind =]
theorem hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM {ι : Type*}
    (b : HilbertBasis ι 𝕜 (Lp 𝕜 2 ν)) (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtEnergy b = ‖K‖ₑ ^ 2 :=
  PaperLib.MeasureTheory.hilbertSchmidtEnergy_hilbertSchmidtIntegralCLM_eq b K

/-- **Exact Hilbert–Schmidt norm identity** on $\sigma$-finite product measure spaces:
$\|T_K\|_{\mathrm{HS}} = \|K\|_{L^2(\mu \otimes \nu)}$. -/
@[simp, grind =]
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralCLM (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = ‖K‖ :=
  PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM K

/-- **Hilbert–Schmidt inner-product isometry**: $\langle T_{K_1}, T_{K_2} \rangle_{\mathrm{HS}} =
\langle K_1, K_2 \rangle_{L^2(\mu \otimes \nu)}$. -/
theorem hilbertSchmidtInner_hilbertSchmidtIntegralCLM (K₁ K₂ : Lp 𝕜 2 (μ.prod ν)) :
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        (hilbertSchmidtIntegralCLM K₁) (hilbertSchmidtIntegralCLM K₂) =
      ⟪K₁, K₂⟫_𝕜 :=
  PaperLib.MeasureTheory.hilbertSchmidtInner_hilbertSchmidtIntegralCLM K₁ K₂

/-- On $\sigma$-finite measure spaces, `hilbertSchmidtIntegralCLM` is injective. -/
theorem hilbertSchmidtIntegralCLM_injective :
    Function.Injective (hilbertSchmidtIntegralCLM (𝕜 := 𝕜) (μ := μ) (ν := ν)) :=
  PaperLib.MeasureTheory.hilbertSchmidtIntegralCLM_injective

/-- **Hilbert–Schmidt kernel representation**: every Hilbert–Schmidt operator
$T \colon L^2(\nu) \to L^2(\mu)$ on $\sigma$-finite measure spaces is represented by a unique
kernel $K \in L^2(\mu \otimes \nu)$. -/
theorem existsUnique_hilbertSchmidtIntegralCLM_eq {T : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ}
    (hT : T.IsHilbertSchmidt) :
    ∃! K : Lp 𝕜 2 (μ.prod ν), hilbertSchmidtIntegralCLM K = T :=
  PaperLib.MeasureTheory.existsUnique_hilbertSchmidtIntegralCLM_eq
    (exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)).choose_spec.choose T hT

private def hilbertSchmidtIntegralLinearIsometry :
    Lp 𝕜 2 (μ.prod ν) →ₗᵢ[𝕜] TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) where
  toLinearMap :=
    { toFun K := TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt (hilbertSchmidtIntegralCLM K)
        (isHilbertSchmidt_hilbertSchmidtIntegralCLM K)
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
  norm_map' K := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
      TauCeti.HilbertSchmidtOp.toContinuousLinearMap_ofIsHilbertSchmidt,
      hilbertSchmidtNorm_hilbertSchmidtIntegralCLM]

/-- **Isometric Hilbert–Schmidt kernel equivalence**
$L^2(\mu \otimes \nu) \simeq \mathcal{L}_2(L^2(\nu), L^2(\mu))$ on $\sigma$-finite spaces. -/
def hilbertSchmidtIntegralEquiv :
    Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ[𝕜] TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) :=
  LinearIsometryEquiv.ofSurjective hilbertSchmidtIntegralLinearIsometry fun T ↦ by
    obtain ⟨K, hK, -⟩ := existsUnique_hilbertSchmidtIntegralCLM_eq
      T.isHilbertSchmidt_toContinuousLinearMap
    refine ⟨K, ?_⟩
    ext x : 2
    exact DFunLike.congr_fun hK x

@[simp, grind =]
theorem toContinuousLinearMap_hilbertSchmidtIntegralEquiv (K : Lp 𝕜 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralEquiv K).toContinuousLinearMap = hilbertSchmidtIntegralCLM K := by
  have h : hilbertSchmidtIntegralEquiv K = hilbertSchmidtIntegralLinearIsometry K :=
    congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) K
  rw [h]
  rfl

@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_hilbertSchmidtIntegralEquiv_symm
    (T : TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ)) :
    hilbertSchmidtIntegralCLM (hilbertSchmidtIntegralEquiv.symm T) =
      T.toContinuousLinearMap := by
  have h := congrArg (fun S : TauCeti.HilbertSchmidtOp 𝕜 (Lp 𝕜 2 ν) (Lp 𝕜 2 μ) ↦
    S.toContinuousLinearMap) (hilbertSchmidtIntegralEquiv.apply_symm_apply T)
  simpa only [toContinuousLinearMap_hilbertSchmidtIntegralEquiv] using h

end SigmaFiniteIsometry

end EnergyAndIsometry

/-! ### Inner-product pairing, adjoint kernel, self-adjointness, and rank-one kernels -/

section PairingAdjointRankOne

variable {X Y 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Integrability of $(x, y) \mapsto \overline{g(x)}\,K(x, y)\,f(y)$ on $\mu \otimes \nu$. -/
theorem integrable_star_mul_kernel_mul (K : Lp 𝕜 2 (μ.prod ν)) (g : Lp 𝕜 2 μ) (f : Lp 𝕜 2 ν) :
    Integrable (fun p : X × Y ↦ star (g p.1) * K p * f p.2) (μ.prod ν) := by
  simpa only [RCLike.star_def] using MeasureTheory.integrable_conj_mul_kernel_mul K f g

/-- **Double-integral inner-product pairing**:
$\langle g, T_K f \rangle_{L^2(\mu)} = \int_{X \times Y} \overline{g(x)}\,K(x, y)\,f(y)\,
d(\mu \otimes \nu)(x, y)$. -/
theorem inner_hilbertSchmidtIntegralCLM [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (g : Lp 𝕜 2 μ) (f : Lp 𝕜 2 ν) :
    ⟪g, hilbertSchmidtIntegralCLM K f⟫_𝕜 =
      ∫ p, star (g p.1) * K p * f p.2 ∂(μ.prod ν) := by
  rw [hilbertSchmidtIntegralCLM]
  simpa only [RCLike.star_def] using MeasureTheory.inner_hilbertSchmidtIntegralCLM_right K f g

/-- Left inner-product pairing:
$\langle T_K f, g \rangle_{L^2(\mu)} = \int_{X \times Y} \overline{K(x, y)}\,\overline{f(y)}\,
g(x)\,d(\mu \otimes \nu)(x, y)$. -/
theorem inner_hilbertSchmidtIntegralCLM_left [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν))
    (f : Lp 𝕜 2 ν) (g : Lp 𝕜 2 μ) :
    ⟪hilbertSchmidtIntegralCLM K f, g⟫_𝕜 =
      ∫ p, star (K p) * star (f p.2) * g p.1 ∂(μ.prod ν) := by
  rw [hilbertSchmidtIntegralCLM]
  simpa only [RCLike.star_def] using MeasureTheory.inner_hilbertSchmidtIntegralCLM_left K f g

/-- **Conjugate-transpose adjoint kernel** $K^\dagger \in L^2(\nu \otimes \mu)$ defined as a
conjugate-linear isometric equivalence sending $K$ to the class of $(y, x) \mapsto
\overline{K(x, y)}$. -/
def adjointKernel [SFinite μ] [SFinite ν] :
    Lp 𝕜 2 (μ.prod ν) ≃ₗᵢ⋆[𝕜] Lp 𝕜 2 (ν.prod μ) :=
  MeasureTheory.adjointKernelL2

/-- `adjointKernel K` agrees $(\nu \otimes \mu)$-almost everywhere with
$(y, x) \mapsto \overline{K(x, y)}$. -/
theorem coeFn_adjointKernel [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    (adjointKernel K : Y × X → 𝕜) =ᵐ[ν.prod μ] fun q ↦ star (K q.swap) := by
  rw [adjointKernel]
  simpa only [RCLike.star_def] using MeasureTheory.coeFn_adjointKernelL2 K

/-- Almost-everywhere characterization of `adjointKernel K = L`. -/
theorem adjointKernel_eq_iff [SFinite μ] [SFinite ν] {K : Lp 𝕜 2 (μ.prod ν)}
    {L : Lp 𝕜 2 (ν.prod μ)} :
    adjointKernel K = L ↔ (fun q : Y × X ↦ star (K q.swap)) =ᵐ[ν.prod μ] L := by
  rw [adjointKernel]
  simpa only [RCLike.star_def] using MeasureTheory.adjointKernelL2_eq_iff (K := K) (L := L)

@[simp, grind =]
theorem adjointKernel_adjointKernel [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    adjointKernel (adjointKernel K) = K :=
  MeasureTheory.adjointKernelL2_adjointKernelL2 K

@[simp, grind =]
theorem symm_adjointKernel [SFinite μ] [SFinite ν] :
    (adjointKernel (𝕜 := 𝕜) (μ := μ) (ν := ν)).symm =
      adjointKernel (𝕜 := 𝕜) (μ := ν) (ν := μ) :=
  MeasureTheory.symm_adjointKernelL2

/-- **Hilbert-space adjoint of a Hilbert–Schmidt integral operator**:
$(T_K)^* = T_{K^\dagger}$. -/
@[simp, grind =]
theorem adjoint_hilbertSchmidtIntegralCLM [SFinite μ] [SFinite ν] (K : Lp 𝕜 2 (μ.prod ν)) :
    ContinuousLinearMap.adjoint (hilbertSchmidtIntegralCLM K) =
      hilbertSchmidtIntegralCLM (adjointKernel K) :=
  MeasureTheory.adjoint_hilbertSchmidtIntegralCLM K

/-- On $(X, \mu)$, if `adjointKernel K = K`, then $T_K$ is self-adjoint on $L^2(\mu)$. -/
theorem isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernel_eq [SFinite μ]
    {K : Lp 𝕜 2 (μ.prod μ)} (hK : adjointKernel K = K) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM K) :=
  MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq hK

/-- **Self-adjointness from Hermitian symmetry**: if $K(y, x) = \overline{K(x, y)}$ holds
$(\mu \otimes \mu)$-almost everywhere on an $s$-finite space $(X, \mu)$, then $T_K$ is
self-adjoint on $L^2(\mu)$. -/
theorem isSelfAdjoint_hilbertSchmidtIntegralCLM [SFinite μ] {K : Lp 𝕜 2 (μ.prod μ)}
    (hK : ∀ᵐ p ∂(μ.prod μ), K (p.2, p.1) = star (K (p.1, p.2))) :
    IsSelfAdjoint (hilbertSchmidtIntegralCLM K) := by
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernel_eq (adjointKernel_eq_iff.2 ?_)
  filter_upwards [hK] with ⟨x, y⟩ hp
  simpa only [Prod.swap_prod_mk, star_star] using congrArg star hp

/-- Integral operator of an elementary product kernel `prodMul f g` equals the rank-one operator
$u \mapsto \langle \overline{g}, u \rangle_{L^2(\nu)} f$. -/
theorem hilbertSchmidtIntegralCLM_prodMul [SFinite ν] (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralCLM (prodMul f g) = (innerSL 𝕜 (star g)).smulRight f := by
  ext u : 1
  refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
  have hprod : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, prodMul f g (x, y) = f x * g y :=
    Measure.ae_ae_of_ae_prod (coeFn_prodMul f g)
  have hsmul : (((innerSL 𝕜 (star g)).smulRight f) u : X → 𝕜) =ᵐ[μ]
      fun x ↦ ⟪star g, u⟫_𝕜 * f x := by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    filter_upwards [Lp.coeFn_smul ⟪star g, u⟫_𝕜 f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hinner : ⟪star g, u⟫_𝕜 = ∫ y, g y * u y ∂ν := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_star g] with y hy
    rw [hy, Pi.star_apply, RCLike.star_def, RCLike.inner_apply,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  filter_upwards [hprod, hsmul] with x hx hxs
  rw [hxs, hinner, mul_comm (∫ y, g y * u y ∂ν) (f x), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy, mul_assoc]

/-- **Rank-one product kernel identity**: the kernel $(x, y) \mapsto f(x)\,\overline{g(y)}$
represented by `prodMul f (star g)` induces the rank-one operator
$u \mapsto \langle g, u \rangle_{L^2(\nu)} f$. -/
@[simp, grind =]
theorem hilbertSchmidtIntegralCLM_rankOne [SFinite ν] (f : Lp 𝕜 2 μ) (g : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralCLM (prodMul f (star g)) = (innerSL 𝕜 g).smulRight f := by
  rw [hilbertSchmidtIntegralCLM_prodMul, star_star]

end PairingAdjointRankOne

/-! ### Raw kernel constructor and dominated convergence in Hilbert–Schmidt norm -/

section RawKernel

variable {X Y 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private theorem ae_integral_toLp_uncurry_eq [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    (fun x ↦ ∫ y, hk.toLp (Function.uncurry k) (x, y) * f y ∂ν) =ᵐ[μ]
      fun x ↦ ∫ y, k x y * f y ∂ν := by
  filter_upwards [Measure.ae_ae_of_ae_prod hk.coeFn_toLp] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy, Function.uncurry_apply_pair]

/-- For a curried kernel $k \colon X \to Y \to \mathbb{K}$ with `MemLp (Function.uncurry k) 2
(μ.prod ν)` and $f \in L^2(\nu)$, $x \mapsto \int_Y k(x, y)\,f(y)\,d\nu(y)$ belongs to
$L^2(\mu)$. -/
theorem memLp_integral_uncurry_mul [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    MemLp (fun x ↦ ∫ y, k x y * f y ∂ν) 2 μ :=
  (memLp_integral_kernel_mul (hk.toLp (Function.uncurry k)) f).ae_eq
    (ae_integral_toLp_uncurry_eq hk f)

/-- **Hilbert–Schmidt integral operator from a raw curried kernel** $k \colon X \to Y \to
\mathbb{K}$ satisfying `MemLp (Function.uncurry k) 2 (μ.prod ν)`. -/
def hilbertSchmidtIntegralOfKernel [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) : Lp 𝕜 2 ν →L[𝕜] Lp 𝕜 2 μ :=
  hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))

/-- Unapplied characterization of `hilbertSchmidtIntegralOfKernel` via `MemLp.toLp`. -/
theorem hilbertSchmidtIntegralOfKernel_def [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    hilbertSchmidtIntegralOfKernel hk =
      hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k)) := by
  rw [hilbertSchmidtIntegralOfKernel]

/-- Evaluation of `hilbertSchmidtIntegralOfKernel hk` on $f \in L^2(\nu)$ as the `toLp` class of
$x \mapsto \int_Y k(x, y)\,f(y)\,d\nu(y)$. -/
theorem hilbertSchmidtIntegralOfKernel_apply [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    hilbertSchmidtIntegralOfKernel hk f =
      (memLp_integral_uncurry_mul hk f).toLp (fun x ↦ ∫ y, k x y * f y ∂ν) := by
  rw [hilbertSchmidtIntegralOfKernel_def, hilbertSchmidtIntegralCLM_def]
  exact MemLp.toLp_congr _ _ (ae_integral_toLp_uncurry_eq hk f)

/-- `hilbertSchmidtIntegralOfKernel hk f` agrees $\mu$-almost everywhere with
$x \mapsto \int_Y k(x, y)\,f(y)\,d\nu(y)$. -/
theorem coeFn_hilbertSchmidtIntegralOfKernel [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) (f : Lp 𝕜 2 ν) :
    (hilbertSchmidtIntegralOfKernel hk f : X → 𝕜) =ᵐ[μ] fun x ↦ ∫ y, k x y * f y ∂ν := by
  rw [hilbertSchmidtIntegralOfKernel_def]
  exact (coeFn_hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k)) f).trans
    (ae_integral_toLp_uncurry_eq hk f)

/-- Double-integral inner-product formula for `hilbertSchmidtIntegralOfKernel`. -/
theorem inner_hilbertSchmidtIntegralOfKernel [SFinite μ] [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) (g : Lp 𝕜 2 μ) (f : Lp 𝕜 2 ν) :
    ⟪g, hilbertSchmidtIntegralOfKernel hk f⟫_𝕜 =
      ∫ p, star (g p.1) * k p.1 p.2 * f p.2 ∂(μ.prod ν) := by
  rw [hilbertSchmidtIntegralOfKernel_def, inner_hilbertSchmidtIntegralCLM]
  refine integral_congr_ae ?_
  filter_upwards [hk.coeFn_toLp] with p hp
  rw [hp, Function.uncurry_apply_pair]

/-- Every raw $L^2$ kernel operator `hilbertSchmidtIntegralOfKernel hk` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_hilbertSchmidtIntegralOfKernel [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralOfKernel hk).IsHilbertSchmidt := by
  rw [hilbertSchmidtIntegralOfKernel_def]
  exact isHilbertSchmidt_hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))

/-- Every raw $L^2$ kernel operator `hilbertSchmidtIntegralOfKernel hk` is compact. -/
theorem isCompactOperator_hilbertSchmidtIntegralOfKernel [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    IsCompactOperator (hilbertSchmidtIntegralOfKernel hk) := by
  rw [hilbertSchmidtIntegralOfKernel_def]
  exact isCompactOperator_hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))

/-- Unconditional Hilbert–Schmidt norm bound for a raw kernel:
$\|T_k\|_{\mathrm{HS}} \le
\bigl(\int_{X \times Y} \|k(x, y)\|^2\,d(\mu \otimes \nu)\bigr)^{1/2}$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel_le [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralOfKernel hk).hilbertSchmidtNorm ≤
      √(∫ p, ‖k p.1 p.2‖ ^ 2 ∂(μ.prod ν)) := by
  rw [hilbertSchmidtIntegralOfKernel_def]
  calc (hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))).hilbertSchmidtNorm
      ≤ ‖hk.toLp (Function.uncurry k)‖ :=
        hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_le (hk.toLp (Function.uncurry k))
    _ = √(∫ p, ‖k p.1 p.2‖ ^ 2 ∂(μ.prod ν)) := by
        rw [← Real.sqrt_sq (norm_nonneg (hk.toLp (Function.uncurry k))),
          MeasureTheory.MemLp.norm_toLp_sq]
        rfl

/-- Operator norm bound for a raw kernel:
$\|T_k\| \le \bigl(\int_{X \times Y} \|k(x, y)\|^2\,d(\mu \otimes \nu)\bigr)^{1/2}$. -/
theorem norm_hilbertSchmidtIntegralOfKernel_le [SFinite ν] {k : X → Y → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    ‖hilbertSchmidtIntegralOfKernel hk‖ ≤ √(∫ p, ‖k p.1 p.2‖ ^ 2 ∂(μ.prod ν)) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (Lp 𝕜 2 ν)
  exact (ContinuousLinearMap.norm_le_hilbertSchmidtNorm _ b
    ((ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mp
      (isHilbertSchmidt_hilbertSchmidtIntegralOfKernel hk))).trans
    (hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel_le hk)

/-- Exact Hilbert–Schmidt norm of a raw kernel on $\sigma$-finite spaces:
$\|T_k\|_{\mathrm{HS}} =
\bigl(\int_{X \times Y} \|k(x, y)\|^2\,d(\mu \otimes \nu)\bigr)^{1/2}$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel [SigmaFinite μ] [SigmaFinite ν]
    {k : X → Y → 𝕜} (hk : MemLp (Function.uncurry k) 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralOfKernel hk).hilbertSchmidtNorm =
      √(∫ p, ‖k p.1 p.2‖ ^ 2 ∂(μ.prod ν)) := by
  rw [hilbertSchmidtIntegralOfKernel_def, hilbertSchmidtNorm_hilbertSchmidtIntegralCLM,
    ← Real.sqrt_sq (norm_nonneg (hk.toLp (Function.uncurry k))),
    MeasureTheory.MemLp.norm_toLp_sq]
  rfl

/-- **Hilbert–Schmidt difference bound for raw kernels**:
$\|T_{k_1} - T_{k_2}\|_{\mathrm{HS}} \le \bigl(\int_{X \times Y} \|k_1(x, y) - k_2(x, y)\|^2\,
d(\mu \otimes \nu)\bigr)^{1/2}$. -/
theorem hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel_sub_le [SFinite ν]
    {k₁ k₂ : X → Y → 𝕜} (hk₁ : MemLp (Function.uncurry k₁) 2 (μ.prod ν))
    (hk₂ : MemLp (Function.uncurry k₂) 2 (μ.prod ν)) :
    (hilbertSchmidtIntegralOfKernel hk₁ -
        hilbertSchmidtIntegralOfKernel hk₂).hilbertSchmidtNorm ≤
      √(∫ p, ‖k₁ p.1 p.2 - k₂ p.1 p.2‖ ^ 2 ∂(μ.prod ν)) := by
  have hsub : hk₁.toLp (Function.uncurry k₁) - hk₂.toLp (Function.uncurry k₂) =
      (hk₁.sub hk₂).toLp (Function.uncurry k₁ - Function.uncurry k₂) :=
    (MemLp.toLp_sub hk₁ hk₂).symm
  rw [hilbertSchmidtIntegralOfKernel_def, hilbertSchmidtIntegralOfKernel_def]
  calc (hilbertSchmidtIntegralCLM (hk₁.toLp (Function.uncurry k₁)) -
          hilbertSchmidtIntegralCLM (hk₂.toLp (Function.uncurry k₂))).hilbertSchmidtNorm
      ≤ ‖hk₁.toLp (Function.uncurry k₁) - hk₂.toLp (Function.uncurry k₂)‖ :=
        hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_sub_le _ _
    _ = √(∫ p, ‖k₁ p.1 p.2 - k₂ p.1 p.2‖ ^ 2 ∂(μ.prod ν)) := by
        rw [hsub, ← Real.sqrt_sq (norm_nonneg _), MeasureTheory.MemLp.norm_toLp_sq]
        rfl

/-- Self-adjointness of `hilbertSchmidtIntegralOfKernel hk` when $k(y, x) = \overline{k(x, y)}$
almost everywhere on $\mu \otimes \mu$. -/
theorem isSelfAdjoint_hilbertSchmidtIntegralOfKernel [SFinite μ] {k : X → X → 𝕜}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ))
    (hsym : ∀ᵐ p ∂(μ.prod μ), k p.2 p.1 = star (k p.1 p.2)) :
    IsSelfAdjoint (hilbertSchmidtIntegralOfKernel hk) := by
  rw [hilbertSchmidtIntegralOfKernel_def]
  refine isSelfAdjoint_hilbertSchmidtIntegralCLM ?_
  filter_upwards [hk.coeFn_toLp,
    (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae_eq_comp
      hk.coeFn_toLp, hsym] with p hp hswap hp_sym
  change hk.toLp (Function.uncurry k) p.swap = star (hk.toLp (Function.uncurry k) p)
  have hswap' : hk.toLp (Function.uncurry k) p.swap = k p.2 p.1 := hswap
  rw [hswap', hp, Function.uncurry_apply_pair, hp_sym]

/-- If curried kernels $k_i \to k_0$ almost everywhere along a countably generated nontrivial
filter $l$ and $\|k_i(x, y)\| \le G(x, y)$ with $G \in L^2(\mu \otimes \nu)$, then the limit
kernel $k_0$ also satisfies `MemLp (Function.uncurry k₀) 2 (μ.prod ν)`. -/
theorem memLp_uncurry_of_tendsto_of_dominated {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {k : ι → X → Y → 𝕜} {k₀ : X → Y → 𝕜} {G : X → Y → ℝ}
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (Function.uncurry (k i)) (μ.prod ν))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod ν))
    (hbound : ∀ᶠ i in l, ∀ᵐ p ∂(μ.prod ν), ‖k i p.1 p.2‖ ≤ G p.1 p.2)
    (hlim : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun i ↦ k i p.1 p.2) l (𝓝 (k₀ p.1 p.2))) :
    MemLp (Function.uncurry k₀) 2 (μ.prod ν) := by
  obtain ⟨u, hu, hum⟩ := exists_seq_forall_of_frequently (hmeas.and hbound).frequently
  have hk₀_meas : AEStronglyMeasurable (Function.uncurry k₀) (μ.prod ν) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hum n).1)
      (hlim.mono fun p hp ↦ hp.comp hu)
  have hall : ∀ᵐ p ∂(μ.prod ν), ∀ n, ‖k (u n) p.1 p.2‖ ≤ G p.1 p.2 :=
    ae_all_iff.2 fun n ↦ (hum n).2
  refine hG.mono hk₀_meas ?_
  filter_upwards [hall, hlim] with p hp hplim
  exact (le_of_tendsto (hplim.comp hu).norm (Filter.Eventually.of_forall hp)).trans
    (le_abs_self _)

private theorem tendsto_toLp_uncurry_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {k : ι → X → Y → 𝕜} {k₀ : X → Y → 𝕜} {G : X → Y → ℝ}
    (hk : ∀ i, MemLp (Function.uncurry (k i)) 2 (μ.prod ν))
    (hk₀ : MemLp (Function.uncurry k₀) 2 (μ.prod ν))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod ν))
    (hbound : ∀ᶠ i in l, ∀ᵐ p ∂(μ.prod ν), ‖k i p.1 p.2‖ ≤ G p.1 p.2)
    (hlim : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun i ↦ k i p.1 p.2) l (𝓝 (k₀ p.1 p.2))) :
    Tendsto (fun i ↦ (hk i).toLp (Function.uncurry (k i))) l
      (𝓝 (hk₀.toLp (Function.uncurry k₀))) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  obtain ⟨u, hu, hub⟩ := exists_seq_forall_of_frequently hbound.frequently
  have hall : ∀ᵐ p ∂(μ.prod ν), ∀ n, ‖k (u n) p.1 p.2‖ ≤ G p.1 p.2 := ae_all_iff.2 hub
  have hk₀_le : ∀ᵐ p ∂(μ.prod ν), ‖k₀ p.1 p.2‖ ≤ G p.1 p.2 := by
    filter_upwards [hall, hlim] with p hp hplim
    exact le_of_tendsto (hplim.comp hu).norm (Filter.Eventually.of_forall hp)
  have hdom : ∀ᶠ i in l, ∀ᵐ p ∂(μ.prod ν),
      ‖(Function.uncurry (k i) - Function.uncurry k₀) p‖ₑ ≤
        (2 : ℝ≥0) * ‖Function.uncurry G p‖ₑ := by
    refine hbound.mono fun i hi ↦ ?_
    filter_upwards [hi, hk₀_le] with p hip hp₀
    have hle : ‖k i p.1 p.2 - k₀ p.1 p.2‖ ≤ 2 * ‖G p.1 p.2‖ := by
      calc ‖k i p.1 p.2 - k₀ p.1 p.2‖
          ≤ ‖k i p.1 p.2‖ + ‖k₀ p.1 p.2‖ := norm_sub_le _ _
        _ ≤ G p.1 p.2 + G p.1 p.2 := add_le_add hip hp₀
        _ = 2 * G p.1 p.2 := (two_mul _).symm
        _ ≤ 2 * ‖G p.1 p.2‖ := mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
    have h2 : ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) := by norm_num
    calc ‖(Function.uncurry (k i) - Function.uncurry k₀) p‖ₑ
        = ENNReal.ofReal ‖k i p.1 p.2 - k₀ p.1 p.2‖ := by
          change ‖k i p.1 p.2 - k₀ p.1 p.2‖ₑ = _
          rw [← ofReal_norm]
      _ ≤ ENNReal.ofReal (2 * ‖G p.1 p.2‖) := ENNReal.ofReal_le_ofReal hle
      _ = (2 : ℝ≥0) * ‖Function.uncurry G p‖ₑ := by
          change _ = (2 : ℝ≥0) * ‖G p.1 p.2‖ₑ
          rw [ENNReal.ofReal_mul zero_le_two, h2, ofReal_norm]
  have heLp : Tendsto (fun i ↦ eLpNorm (Function.uncurry (k i) - Function.uncurry k₀) 2
      (μ.prod ν)) l (𝓝 0) :=
    TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofNat_ne_top
      (Filter.Eventually.of_forall fun i ↦ (hk i).aestronglyMeasurable) hG hdom hlim
  rw [tendsto_iff_edist_tendsto_0]
  simpa only [Lp.edist_toLp_toLp] using heLp

/-- **Dominated convergence in Hilbert–Schmidt norm**: if $k_i(x, y) \to k_0(x, y)$ almost
everywhere along a countably generated filter $l$ and $\|k_i(x, y)\| \le G(x, y)$ eventually
with $G \in L^2(\mu \otimes \nu)$, then $\|T_{k_i} - T_{k_0}\|_{\mathrm{HS}} \to 0$. -/
theorem tendsto_hilbertSchmidtNorm_of_dominated [SFinite ν] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {k : ι → X → Y → 𝕜} {k₀ : X → Y → 𝕜} {G : X → Y → ℝ}
    (hk : ∀ i, MemLp (Function.uncurry (k i)) 2 (μ.prod ν))
    (hk₀ : MemLp (Function.uncurry k₀) 2 (μ.prod ν))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod ν))
    (hbound : ∀ᶠ i in l, ∀ᵐ p ∂(μ.prod ν), ‖k i p.1 p.2‖ ≤ G p.1 p.2)
    (hlim : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun i ↦ k i p.1 p.2) l (𝓝 (k₀ p.1 p.2))) :
    Tendsto (fun i ↦ (hilbertSchmidtIntegralOfKernel (hk i) -
        hilbertSchmidtIntegralOfKernel hk₀).hilbertSchmidtNorm) l (𝓝 0) := by
  have hLp := tendsto_toLp_uncurry_of_dominated hk hk₀ hG hbound hlim
  have hnorm : Tendsto (fun i ↦ ‖(hk i).toLp (Function.uncurry (k i)) -
      hk₀.toLp (Function.uncurry k₀)‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hLp.sub_const (hk₀.toLp (Function.uncurry k₀))).norm
  refine squeeze_zero (fun _ ↦ ContinuousLinearMap.hilbertSchmidtNorm_nonneg _) (fun i ↦ ?_) hnorm
  rw [hilbertSchmidtIntegralOfKernel_def, hilbertSchmidtIntegralOfKernel_def]
  exact hilbertSchmidtNorm_hilbertSchmidtIntegralCLM_sub_le _ _

/-- **Dominated convergence in operator norm**: under the hypotheses of
`tendsto_hilbertSchmidtNorm_of_dominated`, $T_{k_i} \to T_{k_0}$ in
$\mathcal{L}(L^2(\nu), L^2(\mu))$. -/
theorem tendsto_hilbertSchmidtIntegralOfKernel_of_dominated [SFinite ν] {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {k : ι → X → Y → 𝕜} {k₀ : X → Y → 𝕜}
    {G : X → Y → ℝ} (hk : ∀ i, MemLp (Function.uncurry (k i)) 2 (μ.prod ν))
    (hk₀ : MemLp (Function.uncurry k₀) 2 (μ.prod ν))
    (hG : MemLp (Function.uncurry G) 2 (μ.prod ν))
    (hbound : ∀ᶠ i in l, ∀ᵐ p ∂(μ.prod ν), ‖k i p.1 p.2‖ ≤ G p.1 p.2)
    (hlim : ∀ᵐ p ∂(μ.prod ν), Tendsto (fun i ↦ k i p.1 p.2) l (𝓝 (k₀ p.1 p.2))) :
    Tendsto (fun i ↦ hilbertSchmidtIntegralOfKernel (hk i)) l
      (𝓝 (hilbertSchmidtIntegralOfKernel hk₀)) := by
  simpa only [Function.comp_def, hilbertSchmidtIntegralOfKernel_def,
    ← hilbertSchmidtIntegralOpCLM_apply] using
    (hilbertSchmidtIntegralOpCLM.continuous.tendsto _).comp
      (tendsto_toLp_uncurry_of_dominated hk hk₀ hG hbound hlim)

end RawKernel

/-! ### Concrete examples and non-examples on $L^2(\mathbb{R})$ -/

section Examples

private theorem volume_unitIcc_ne_top :
    (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private def unitIccIndLp : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) 1) 2
    measurableSet_Icc volume_unitIcc_ne_top (1 : ℝ)

private theorem norm_unitIccIndLp : ‖unitIccIndLp‖ = 1 := by
  rw [unitIccIndLp, norm_indicatorConstLp (by norm_num) (by norm_num),
    Real.volume_real_Icc_of_le zero_le_one]
  norm_num

/-- On $L^2(\mathbb{R})$, the rank-one box kernel
$\mathbf{1}_{[0, 1]}(x)\,\mathbf{1}_{[0, 1]}(y)$ defines a nonzero, self-adjoint, compact
Hilbert–Schmidt integral operator of Hilbert–Schmidt norm $1$. -/
theorem exists_nonzero_selfAdjoint_compact_hilbertSchmidtIntegralCLM_real :
    ∃ K : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)),
      hilbertSchmidtIntegralCLM K ≠ 0 ∧
      (hilbertSchmidtIntegralCLM K).IsHilbertSchmidt ∧
      IsCompactOperator (hilbertSchmidtIntegralCLM K) ∧
      IsSelfAdjoint (hilbertSchmidtIntegralCLM K) ∧
      (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = 1 := by
  let K : Lp ℝ 2 ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    prodMul unitIccIndLp (star unitIccIndLp)
  refine ⟨K, ?_, isHilbertSchmidt_hilbertSchmidtIntegralCLM K,
    isCompactOperator_hilbertSchmidtIntegralCLM K, ?_, ?_⟩
  · intro h0
    have hnorm : (hilbertSchmidtIntegralCLM K).hilbertSchmidtNorm = 1 := by
      rw [hilbertSchmidtNorm_hilbertSchmidtIntegralCLM, norm_prodMul, norm_star,
        norm_unitIccIndLp, mul_one]
    rw [h0, ContinuousLinearMap.hilbertSchmidtNorm_zero] at hnorm
    exact zero_ne_one hnorm
  · rw [hilbertSchmidtIntegralCLM_rankOne, ContinuousLinearMap.isSelfAdjoint_iff']
    ext u : 1; apply ext_inner_left ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_smul_right, inner_smul_left, RCLike.conj_to_real, real_inner_comm unitIccIndLp v,
      real_inner_comm u unitIccIndLp, mul_comm]
  · rw [hilbertSchmidtNorm_hilbertSchmidtIntegralCLM, norm_prodMul, norm_star,
      norm_unitIccIndLp, mul_one]

private theorem volume_Ico_nat_ne_top (n : ℕ) :
    (volume : Measure ℝ) (Set.Ico (n : ℝ) (n + 1)) ≠ ∞ := by
  rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top

private def natIcoIndLp (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp (μ := (volume : Measure ℝ)) (s := Set.Ico (n : ℝ) (n + 1)) 2
    measurableSet_Ico (volume_Ico_nat_ne_top n) (1 : ℝ)

private theorem not_finiteDimensional_Lp_real :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ)) := by
  have horth : Orthonormal ℝ natIcoIndLp := by
    rw [orthonormal_iff_ite]; intro i j; split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, natIcoIndLp,
        norm_indicatorConstLp (by norm_num) (by norm_num)]
      have hlen : (volume : Measure ℝ).real (Set.Ico (i : ℝ) (i + 1)) = 1 := by
        rw [Real.volume_real_Ico_of_le (by linarith)]; ring
      rw [hlen]; norm_num
    · rw [L2.inner_def]
      have hdisj : Disjoint (Set.Ico (i : ℝ) (i + 1)) (Set.Ico (j : ℝ) (j + 1)) := by
        rw [Set.disjoint_iff_inter_eq_empty]; ext x
        simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      have hae : (fun x : ℝ ↦ ⟪natIcoIndLp i x, natIcoIndLp j x⟫_ℝ) =ᵐ[volume]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2)
            (hs := measurableSet_Ico (a := (i : ℝ)) (b := i + 1))
            (hμs := volume_Ico_nat_ne_top i) (c := (1 : ℝ)),
          indicatorConstLp_coeFn (μ := (volume : Measure ℝ)) (p := 2)
            (hs := measurableSet_Ico (a := (j : ℝ)) (b := j + 1))
            (hμs := volume_Ico_nat_ne_top j) (c := (1 : ℝ))] with x hxi hxj
        rw [natIcoIndLp, natIcoIndLp, hxi, hxj]
        by_cases hx : x ∈ Set.Ico (i : ℝ) (i + 1)
        · simp [hx, Set.disjoint_left.mp hdisj hx]
        · simp [hx]
      rw [integral_congr_ae hae, integral_zero]
  intro hfin
  exact not_infinite_iff_finite.mpr horth.linearIndependent.finite inferInstance

/-- The identity operator on $L^2(\mathbb{R})$ is not compact. -/
theorem not_isCompactOperator_id_Lp_real :
    ¬ IsCompactOperator (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))) := by
  change ¬ IsCompactOperator (id : Lp ℝ 2 (volume : Measure ℝ) → Lp ℝ 2 (volume : Measure ℝ))
  rw [isCompactOperator_id_iff_locallyCompactSpace]; intro hloc
  exact not_finiteDimensional_Lp_real (FiniteDimensional.of_locallyCompactSpace ℝ)

/-- The identity operator on $L^2(\mathbb{R})$ is not Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_id_Lp_real :
    ¬ (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ))).IsHilbertSchmidt :=
  mt ContinuousLinearMap.IsHilbertSchmidt.isCompactOperator not_isCompactOperator_id_Lp_real

/-- The identity operator on $L^2(\mathbb{R})$ is not represented by any $L^2(\mathbb{R}^2)$
integral kernel. -/
theorem id_Lp_real_notMem_range_hilbertSchmidtIntegralCLM :
    ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure ℝ)) ∉
      Set.range (hilbertSchmidtIntegralCLM (𝕜 := ℝ)
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))) := by
  rintro ⟨K, hK⟩
  exact not_isCompactOperator_id_Lp_real (hK ▸ isCompactOperator_hilbertSchmidtIntegralCLM K)

end Examples

end MeasureTheory.Lp
