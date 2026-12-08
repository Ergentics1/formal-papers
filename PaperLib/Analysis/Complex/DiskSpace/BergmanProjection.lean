/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.BergmanDensity
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Hilbert Structure, Reproducing Kernel, and Bergman Projections on $A^2(\mathbb{D})$

Equips `Complex.DiskBergmanSpace 2` ($A^2(\mathbb{D})$) with its diamond-free Hilbert space
structure (`InnerProductSpace ℂ (DiskBergmanSpace 2)`) induced by the canonical linear isometry
`Complex.DiskBergmanSpace.toLpTwo : DiskBergmanSpace 2 →ₗᵢ[ℂ] Lp ℂ 2 diskAreaMeasure`,
constructs the explicit monomial orthonormal Hilbert basis
`Complex.DiskBergmanSpace.orthonormalBasis` and Parseval identity, develops the Bergman
reproducing kernel `Complex.diskBergmanKernel` / `Complex.DiskBergmanSpace.reproducingKernel`,
defines the closed $L^2$ Bergman subspace `Complex.bergmanSubmodule` and orthogonal Bergman
projections `Complex.bergmanProj` and `Complex.bergmanProjSpace`, and establishes the
$L^1(\mathbb{D}, \mathrm{d}A)$ integral Bergman projection `Complex.bergmanProjL1Fun` /
`Complex.bergmanProjL1` together with its holomorphicity, compact-open continuity, power-series
expansion, monomial action $P(z^p \bar{z}^q)$, and agreement with the $L^2$ orthogonal projection.

## Main declarations

* `Complex.DiskBergmanSpace.instFactOneLeTwo`, `Complex.DiskBergmanSpace.memLp_two`,
  `Complex.DiskBergmanSpace.toLpTwo`, `Complex.DiskBergmanSpace.toLpTwo_def`,
  `Complex.DiskBergmanSpace.toLpTwo_coeFn_ae`, `Complex.DiskBergmanSpace.toLpTwo_injective`:
  bridge between `DiskBergmanSpace 2` (`ENNReal.ofReal 2`) and `Lp ℂ 2 diskAreaMeasure`.
* `Complex.DiskBergmanSpace.instInner`, `Complex.DiskBergmanSpace.instInnerProductSpace`,
  `Complex.DiskBergmanSpace.inner_def`, `Complex.DiskBergmanSpace.inner_eq_integral`,
  `Complex.DiskBergmanSpace.inner_monomial_monomial`,
  `Complex.DiskBergmanSpace.norm_monomial_two`:
  diamond-free Hilbert space structure and monomial orthogonality on $A^2(\mathbb{D})$.
* `Complex.DiskBergmanSpace.orthonormalBasis`, `Complex.DiskBergmanSpace.orthonormalBasis_apply`,
  `Complex.DiskBergmanSpace.orthonormalBasis_repr_apply`,
  `Complex.DiskBergmanSpace.sqrt_mul_orthonormalBasis_repr`,
  `Complex.DiskBergmanSpace.inner_monomial_eq_taylorCoeffCLM`,
  `Complex.DiskBergmanSpace.summable_norm_sq_taylorCoeffCLM`,
  `Complex.DiskBergmanSpace.tsum_norm_sq_taylorCoeffCLM`:
  Hilbert basis $\{ \sqrt{n + 1}\, z^n \}_{n \ge 0}$ and Parseval identity.
* `Complex.diskBergmanKernel`, `Complex.diskBergmanKernel_def`,
  `Complex.diskBergmanKernel_conj_symm`,
  `Complex.norm_one_sub_mul_star_ge`, `Complex.norm_one_sub_star_mul_ge`,
  `Complex.differentiableOn_bergmanKernel`, `Complex.memLp_bergmanKernel`,
  `Complex.DiskBergmanSpace.reproducingKernel`,
  `Complex.DiskBergmanSpace.reproducingKernel_apply_of_mem`,
  `Complex.DiskBergmanSpace.hasSum_reproducingKernel`,
  `Complex.DiskBergmanSpace.taylorCoeffCLM_reproducingKernel`,
  `Complex.DiskBergmanSpace.inner_reproducingKernel`,
  `Complex.DiskBergmanSpace.reproducingKernel_eq_toDual_symm`,
  `Complex.DiskBergmanSpace.norm_reproducingKernel_sq`:
  Bergman reproducing kernel $K_z(w) = (1 - \bar{z} w)^{-2}$ and Riesz representation of
  point evaluation.
* `Complex.bergmanSubmodule`, `Complex.isClosed_bergmanSubmodule`,
  `Complex.mem_bergmanSubmodule_iff`, `Complex.bergmanSubspaceEquiv`,
  `Complex.bergmanProj`, `Complex.bergmanProjSpace`,
  `Complex.bergmanProj_eq_toLpTwo_bergmanProjSpace`, `Complex.bergmanProj_apply_mem`,
  `Complex.bergmanProj_idempotent`, `Complex.bergmanProj_isSelfAdjoint`,
  `Complex.inner_bergmanProj_left`, `Complex.bergmanProj_eq_self_of_mem`,
  `Complex.bergmanProjSpace_apply_of_mem`:
  closed $L^2$ Bergman subspace and orthogonal Bergman projection.
* `Complex.bergmanProjL1Fun`, `Complex.integrable_bergmanKernel_div`,
  `Complex.differentiableOn_bergmanProjL1Fun`, `Complex.bergmanProjL1Fun_zero`,
  `Complex.bergmanProjL1Fun_conj_zero`, `Complex.norm_bergmanProjL1Fun_sub_le`,
  `Complex.bergmanProjL1`, `Complex.continuous_bergmanProjL1`,
  `Complex.hasSum_bergmanProjL1Fun`, `Complex.bergmanProjL1Fun_pow_mul_star_pow`,
  `Complex.bergmanProjSpace_eq_bergmanProjL1Fun`, `Complex.bergmanProj_coeFn_ae`,
  `Complex.memLp_pow_mul_star_pow`, `Complex.bergmanProjSpace_pow_mul_star_pow`,
  `Complex.bergmanProj_pow_mul_star_pow`:
  $L^1$ integral Bergman projection, holomorphicity, continuity into the compact-open topology,
  monomial projection formula $P(z^p \bar{z}^q)$, and agreement on $L^2(\mathbb{D}, \mathrm{d}A)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal InnerProductSpace Real

namespace Complex

namespace DiskBergmanSpace

/-! ### Bridge to `Lp ℂ 2 diskAreaMeasure` -/

section LpTwoBridge

/-- Canonical witness `Fact (1 ≤ (2 : ℝ))` for the Hilbert Bergman space `DiskBergmanSpace 2`. -/
instance instFactOneLeTwo : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

/-- Every element of `DiskBergmanSpace 2` lies in `MemLp _ 2 diskAreaMeasure`. -/
theorem memLp_two (f : DiskBergmanSpace 2) : MemLp (f : ℂ → ℂ) 2 diskAreaMeasure := by
  simpa [ENNReal.ofReal_ofNat] using f.memLp

/-- Canonical linear isometry embedding `DiskBergmanSpace 2` into `Lp ℂ 2 diskAreaMeasure`. -/
def toLpTwo : DiskBergmanSpace 2 →ₗᵢ[ℂ] Lp ℂ 2 diskAreaMeasure where
  toFun f := (memLp_two f).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two (f + g)),
      Lp.coeFn_add ((memLp_two f).toLp f) ((memLp_two g).toLp g),
      MemLp.coeFn_toLp (memLp_two f), MemLp.coeFn_toLp (memLp_two g)] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two (c • f)),
      Lp.coeFn_smul c ((memLp_two f).toLp f),
      MemLp.coeFn_toLp (memLp_two f)] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
    rfl
  norm_map' f := by
    change ‖(memLp_two f).toLp f‖ = ‖f‖
    rw [Lp.norm_toLp (f : ℂ → ℂ) (memLp_two f), norm_eq_eLpNorm]
    congr 1
    norm_num

/-- Definitional expansion of `DiskBergmanSpace.toLpTwo`. -/
theorem toLpTwo_def (f : DiskBergmanSpace 2) : toLpTwo f = (memLp_two f).toLp f :=
  rfl

/-- `toLpTwo f` agrees almost everywhere with `f` under `Complex.diskAreaMeasure`. -/
theorem toLpTwo_coeFn_ae (f : DiskBergmanSpace 2) :
    (toLpTwo f : ℂ → ℂ) =ᵐ[diskAreaMeasure] f :=
  (memLp_two f).coeFn_toLp

/-- `DiskBergmanSpace.toLpTwo` is injective. -/
theorem toLpTwo_injective :
    Function.Injective (toLpTwo : DiskBergmanSpace 2 → Lp ℂ 2 diskAreaMeasure) :=
  toLpTwo.injective

end LpTwoBridge

/-! ### Diamond-Free Hilbert Space Structure on `DiskBergmanSpace 2` -/

section HilbertSpaceStructure

/-- Inner product on `DiskBergmanSpace 2` induced by `Lp ℂ 2 diskAreaMeasure`. -/
instance instInner : Inner ℂ (DiskBergmanSpace 2) where
  inner f g := ⟪toLpTwo f, toLpTwo g⟫_ℂ

/-- Diamond-free `InnerProductSpace ℂ (DiskBergmanSpace 2)` instance reusing the existing
`NormedAddCommGroup` and `NormedSpace` instances. -/
instance instInnerProductSpace : InnerProductSpace ℂ (DiskBergmanSpace 2) where
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = RCLike.re ⟪toLpTwo f, toLpTwo f⟫_ℂ
    rw [← toLpTwo.norm_map f]
    exact InnerProductSpace.norm_sq_eq_re_inner (toLpTwo f)
  conj_inner_symm f g := @inner_conj_symm ℂ _ _ _ _ (toLpTwo f) (toLpTwo g)
  add_left f₁ f₂ g := by
    change ⟪toLpTwo (f₁ + f₂), toLpTwo g⟫_ℂ =
      ⟪toLpTwo f₁, toLpTwo g⟫_ℂ + ⟪toLpTwo f₂, toLpTwo g⟫_ℂ
    rw [map_add, inner_add_left]
  smul_left f g r := by
    change ⟪toLpTwo (r • f), toLpTwo g⟫_ℂ = (starRingEnd ℂ) r * ⟪toLpTwo f, toLpTwo g⟫_ℂ
    rw [map_smul, inner_smul_left]

/-- Definitional expansion of the inner product on `DiskBergmanSpace 2`. -/
theorem inner_def (f g : DiskBergmanSpace 2) : ⟪f, g⟫_ℂ = ⟪toLpTwo f, toLpTwo g⟫_ℂ :=
  rfl

/-- Integral representation of the inner product on `DiskBergmanSpace 2`:
`⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂diskAreaMeasure`. -/
theorem inner_eq_integral (f g : DiskBergmanSpace 2) :
    ⟪f, g⟫_ℂ = ∫ z, star (f z) * g z ∂diskAreaMeasure := by
  rw [inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toLpTwo_coeFn_ae f, toLpTwo_coeFn_ae g] with z hf hg
  rw [hf, hg, RCLike.inner_apply, mul_comm, Complex.star_def]

/-- Orthogonal relation for monomials in `DiskBergmanSpace 2`. -/
theorem inner_monomial_monomial (m n : ℕ) :
    ⟪monomial 2 m, monomial 2 n⟫_ℂ = if m = n then (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [inner_eq_integral]
  have hcongr : (fun z : ℂ ↦ star (monomial 2 m z) * monomial 2 n z) =
      (ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ star (z ^ m) * z ^ n) := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz]
    · simp [hz, monomial_apply_of_notMem 2 m hz, monomial_apply_of_notMem 2 n hz]
  rw [hcongr, integral_indicator isOpen_ball.measurableSet,
    setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl m n]
  split_ifs with h
  · simp [one_div]
  · rfl

/-- Exact Hilbert norm of the monomial `monomial 2 n`:
`‖monomial 2 n‖ = (Real.sqrt (n + 1))⁻¹`. -/
theorem norm_monomial_two (n : ℕ) :
    ‖monomial 2 n‖ = (Real.sqrt (n + 1 : ℝ))⁻¹ := by
  have hsq : ‖monomial 2 n‖ ^ 2 = ((Real.sqrt (n + 1 : ℝ))⁻¹) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_monomial_monomial]
    simp only [↓reduceIte, RCLike.re_to_complex, Complex.ofReal_re, inv_pow]
    rw [Real.sq_sqrt (by positivity)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end HilbertSpaceStructure

/-! ### Hilbert Basis and Parseval Identity -/

section HilbertBasisSection

/-- Canonical orthonormal Hilbert basis $\{ \sqrt{n + 1}\, z^n \}_{n \ge 0}$ of
`DiskBergmanSpace 2`. -/
def orthonormalBasis : HilbertBasis ℕ ℂ (DiskBergmanSpace 2) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n : ℕ ↦ ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • monomial 2 n)
    (by
      rw [orthonormal_iff_ite]
      intro m n
      rw [inner_smul_left, inner_smul_right, inner_monomial_monomial, Complex.conj_ofReal]
      split_ifs with h
      · subst h
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc,
          Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
      · simp)
    (by
      rw [eq_bot_iff]
      intro f hf
      have hzero_mon : ∀ n : ℕ, ⟪f, monomial 2 n⟫_ℂ = 0 := fun n ↦ by
        have hmem : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • monomial 2 n ∈
            Submodule.span ℂ
              (Set.range fun k : ℕ ↦ ((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) • monomial 2 k) :=
          Submodule.subset_span ⟨n, rfl⟩
        have h0 := (Submodule.mem_orthogonal' _ f).mp hf _ hmem
        rw [inner_smul_right] at h0
        have hne : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
        exact (mul_eq_zero.mp h0).resolve_left hne
      have hspan : Set.EqOn (innerSL ℂ f) (0 : DiskBergmanSpace 2 →L[ℂ] ℂ)
          (Submodule.span ℂ (Set.range (monomial 2)) : Set (DiskBergmanSpace 2)) := by
        intro g hg
        refine Submodule.span_induction (p := fun x _ ↦ innerSL ℂ f x = 0) ?_ ?_ ?_ ?_ hg
        · rintro _ ⟨n, rfl⟩
          rw [innerSL_apply_apply, hzero_mon n]
        · simp
        · intro x y _ _ hx hy
          rw [map_add, hx, hy, add_zero]
        · intro c x _ hx
          rw [map_smul, hx, smul_zero]
      have hfull := Continuous.ext_on (dense_span_monomial (p := 2))
        (innerSL ℂ f).continuous continuous_zero hspan
      have hff : ⟪f, f⟫_ℂ = 0 := by
        simpa using congrArg (fun φ : DiskBergmanSpace 2 → ℂ ↦ φ f) hfull
      exact inner_self_eq_zero.mp hff)

/-- Explicit formula for the `n`-th basis vector of `DiskBergmanSpace.orthonormalBasis`. -/
@[simp]
theorem orthonormalBasis_apply (n : ℕ) :
    orthonormalBasis n = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • monomial 2 n := by
  rw [orthonormalBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

private lemma eq_of_eq_on_monomial_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T₁ T₂ : DiskBergmanSpace 2 →L[ℂ] E} (h : ∀ n : ℕ, T₁ (monomial 2 n) = T₂ (monomial 2 n)) :
    T₁ = T₂ := by
  have hspan : Set.EqOn T₁ T₂
      (Submodule.span ℂ (Set.range (monomial 2)) : Set (DiskBergmanSpace 2)) := by
    intro g hg
    refine Submodule.span_induction (p := fun x _ ↦ T₁ x = T₂ x) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨n, rfl⟩; exact h n
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro c x _ hx; simp [hx]
  exact ContinuousLinearMap.ext fun g ↦
    congrFun (Continuous.ext_on (dense_span_monomial (p := 2))
      T₁.continuous T₂.continuous hspan) g

private lemma taylorCoeffCLM_two_monomial (n k : ℕ) :
    taylorCoeffCLM 2 n (monomial 2 k) = if n = k then 1 else 0 := by
  rw [taylorCoeffCLM_apply,
    (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1,
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one),
      fun _ hz ↦ monomial_apply_of_mem 2 k hz⟩).iteratedDeriv_eq n,
    iteratedDeriv_fun_pow_zero]
  split_ifs with h
  · subst h; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  · simp

/-- Explicit formula for Hilbert-basis coordinates in `DiskBergmanSpace 2` in terms of
Taylor coefficients:
`orthonormalBasis.repr f n = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ)⁻¹ * taylorCoeffCLM 2 n f`. -/
theorem orthonormalBasis_repr_apply (f : DiskBergmanSpace 2) (n : ℕ) :
    orthonormalBasis.repr f n =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ)⁻¹ * taylorCoeffCLM 2 n f := by
  let L₁ : DiskBergmanSpace 2 →L[ℂ] ℂ := innerSL ℂ (orthonormalBasis n)
  let L₂ : DiskBergmanSpace 2 →L[ℂ] ℂ :=
    (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ)⁻¹) • taylorCoeffCLM 2 n
  have hEq : L₁ = L₂ := eq_of_eq_on_monomial_two fun m ↦ by
    simp only [L₁, L₂, innerSL_apply_apply, orthonormalBasis_apply, _root_.smul_apply,
      smul_eq_mul, inner_smul_left, Complex.conj_ofReal, inner_monomial_monomial,
      taylorCoeffCLM_two_monomial]
    split_ifs with h
    · subst h
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hsqrt_ne : Real.sqrt (n + 1 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
      rw [← Complex.ofReal_mul, ← Complex.ofReal_inv, mul_one]
      congr 1
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt hpos.le]
    · simp
  have hf := congrArg (fun L : DiskBergmanSpace 2 →L[ℂ] ℂ ↦ L f) hEq
  rw [orthonormalBasis.repr_apply_apply]
  simpa [L₁, L₂] using hf

/-- `Real.sqrt (n + 1) * orthonormalBasis.repr f n = taylorCoeffCLM 2 n f`. -/
theorem sqrt_mul_orthonormalBasis_repr (f : DiskBergmanSpace 2) (n : ℕ) :
    ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * orthonormalBasis.repr f n = taylorCoeffCLM 2 n f := by
  rw [orthonormalBasis_repr_apply]
  have hne : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Inner product with `monomial 2 n` extracts `(n + 1)⁻¹` times the `n`-th Taylor coefficient. -/
theorem inner_monomial_eq_taylorCoeffCLM (f : DiskBergmanSpace 2) (n : ℕ) :
    ⟪monomial 2 n, f⟫_ℂ = ((n + 1 : ℂ))⁻¹ * taylorCoeffCLM 2 n f := by
  have hrepr := orthonormalBasis_repr_apply f n
  rw [orthonormalBasis.repr_apply_apply, orthonormalBasis_apply, inner_smul_left,
    Complex.conj_ofReal] at hrepr
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_ne : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  apply mul_left_cancel₀ hsqrt_ne
  rw [hrepr, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_inv,
    show ((n + 1 : ℂ))⁻¹ = (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.sqrt_ne_zero'.mpr hpos]
  exact (Real.sq_sqrt hpos.le).symm

private lemma hasSum_norm_sq_taylorCoeffCLM (f : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1 : ℝ)) (‖f‖ ^ 2) := by
  have hsum := (orthonormalBasis.hasSum_inner_mul_inner f f).map Complex.reCLM
    Complex.reCLM.continuous
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  refine hsum.congr_fun fun n ↦ ?_
  have hterm : ⟪f, orthonormalBasis n⟫_ℂ * ⟪orthonormalBasis n, f⟫_ℂ =
      ((‖orthonormalBasis.repr f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← orthonormalBasis.repr_apply_apply, ← inner_conj_symm (𝕜 := ℂ) f (orthonormalBasis n),
      ← orthonormalBasis.repr_apply_apply, Complex.conj_mul', Complex.ofReal_pow]
  rw [Function.comp_apply, hterm, Complex.reCLM_apply, Complex.ofReal_re,
    orthonormalBasis_repr_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_eq_div]

/-- Parseval summability for Taylor coefficients of elements of `DiskBergmanSpace 2`. -/
theorem summable_norm_sq_taylorCoeffCLM (f : DiskBergmanSpace 2) :
    Summable fun n : ℕ ↦ ‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1 : ℝ) :=
  (hasSum_norm_sq_taylorCoeffCLM f).summable

/-- Exact Parseval identity on `DiskBergmanSpace 2`:
`∑' n, ‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1 : ℝ) = ‖f‖ ^ 2`. -/
theorem tsum_norm_sq_taylorCoeffCLM (f : DiskBergmanSpace 2) :
    ∑' n : ℕ, ‖taylorCoeffCLM 2 n f‖ ^ 2 / (n + 1 : ℝ) = ‖f‖ ^ 2 :=
  (hasSum_norm_sq_taylorCoeffCLM f).tsum_eq

end HilbertBasisSection

end DiskBergmanSpace

/-! ### Bergman Reproducing Kernel on the Open Unit Disc -/

section BergmanKernel

/-- The Bergman kernel function $K(z, w) = (1 - \bar{z} w)^{-2}$ on
$\mathbb{C} \times \mathbb{C}$. -/
def diskBergmanKernel (z w : ℂ) : ℂ := (1 - star z * w)⁻¹ ^ 2

/-- Definitional expansion of `Complex.diskBergmanKernel`. -/
theorem diskBergmanKernel_def (z w : ℂ) : diskBergmanKernel z w = (1 - star z * w)⁻¹ ^ 2 :=
  rfl

/-- Conjugate symmetry of `Complex.diskBergmanKernel`:
`star (diskBergmanKernel z w) = diskBergmanKernel w z`. -/
theorem diskBergmanKernel_conj_symm (z w : ℂ) :
    star (diskBergmanKernel z w) = diskBergmanKernel w z := by
  simp only [diskBergmanKernel_def, star_pow, star_inv₀, star_sub, star_one, star_mul', star_star]
  ring

/-- Lower bound `1 - ρ ≤ ‖1 - z * star w‖` whenever `‖z‖ ≤ ρ` and `‖w‖ < 1`. -/
theorem norm_one_sub_mul_star_ge {z w : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ < 1) :
    1 - ρ ≤ ‖1 - z * star w‖ := by
  have hzw : ‖z * star w‖ ≤ ρ := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg z) hw.le).trans hz
  have h := norm_sub_norm_le (1 : ℂ) (z * star w)
  rw [norm_one] at h
  linarith

/-- Lower bound `1 - ρ ≤ ‖1 - star z * w‖` whenever `‖z‖ ≤ ρ` and `‖w‖ < 1`. -/
theorem norm_one_sub_star_mul_ge {z w : ℂ} {ρ : ℝ} (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ < 1) :
    1 - ρ ≤ ‖1 - star z * w‖ := by
  have hzw : ‖star z * w‖ ≤ ρ := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg z) hw.le).trans hz
  have h := norm_sub_norm_le (1 : ℂ) (star z * w)
  rw [norm_one] at h
  linarith

/-- For fixed `z ∈ Metric.ball (0 : ℂ) 1`, `w ↦ diskBergmanKernel z w` is holomorphic on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_bergmanKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (diskBergmanKernel z) (ball (0 : ℂ) 1) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine (((differentiableOn_const (1 : ℂ)).sub
    ((differentiableOn_const (star z)).mul differentiableOn_id)).inv fun w hw ↦ ?_).pow 2
  exact norm_pos_iff.mp (lt_of_lt_of_le (sub_pos.mpr hz1)
    (norm_one_sub_star_mul_ge (z := z) le_rfl (mem_ball_zero_iff.mp hw)))

/-- For fixed `z ∈ Metric.ball (0 : ℂ) 1`, `w ↦ diskBergmanKernel z w` lies in
`MemLp _ (ENNReal.ofReal 2) diskAreaMeasure`. -/
theorem memLp_bergmanKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    MemLp (diskBergmanKernel z) (ENNReal.ofReal 2) diskAreaMeasure := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  refine MemLp.of_bound
    (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
      (differentiableOn_bergmanKernel hz).continuousOn)
    ((1 - ‖z‖)⁻¹ ^ 2) ?_
  filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw
  have hge := norm_one_sub_star_mul_ge (z := z) le_rfl hw
  rw [diskBergmanKernel_def, norm_pow, norm_inv]
  exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hge)) (inv_anti₀ hpos hge) 2

end BergmanKernel

namespace DiskBergmanSpace

section ReproducingKernel

private lemma one_sub_sq_mul_sum_succ_mul_pow' (u : ℂ) (N : ℕ) :
    (1 - u) ^ 2 * ∑ n ∈ Finset.range N, (n + 1 : ℂ) * u ^ n =
      1 - (N + 1 : ℂ) * u ^ N + (N : ℂ) * u ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma summable_succ_mul_rpow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * r ^ n := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) * r ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa [abs_of_nonneg hr0] using hr1)
  have h2 : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  exact (h1.add h2).congr fun n ↦ by ring

private lemma norm_sum_succ_mul_pow_sub_le {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr1 : r < 1) (N : ℕ) :
    ‖(∑ n ∈ Finset.range N, (n + 1 : ℂ) * u ^ n) - (1 - u)⁻¹ ^ 2‖ ≤
      (1 - r)⁻¹ ^ 2 * (2 * ((N + 1 : ℝ) * r ^ N)) := by
  have hr : 0 < 1 - r := sub_pos.mpr hr1
  have h1u_ge : 1 - r ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    rw [norm_one] at this
    linarith
  have h1u : 1 - u ≠ 0 := norm_pos_iff.mp (hr.trans_le h1u_ge)
  have halg : (∑ n ∈ Finset.range N, (n + 1 : ℂ) * u ^ n) - (1 - u)⁻¹ ^ 2 =
      (1 - u)⁻¹ ^ 2 * ((N : ℂ) * u ^ (N + 1) - (N + 1 : ℂ) * u ^ N) := by
    have hsq : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 h1u
    apply mul_left_cancel₀ hsq
    have hkey := one_sub_sq_mul_sum_succ_mul_pow' u N
    have hinv : (1 - u) ^ 2 * (1 - u)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ h1u, one_pow]
    rw [mul_sub, hkey, hinv, ← mul_assoc, hinv, one_mul]
    ring
  have hr0 : 0 ≤ r := (norm_nonneg u).trans hu
  rw [halg, norm_mul, norm_pow, norm_inv]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀ hr h1u_ge) 2) ?_
    (norm_nonneg _) (by positivity)
  have hu1 : ‖u‖ ≤ 1 := hu.trans hr1.le
  have hpow1 : ‖u ^ (N + 1)‖ ≤ r ^ N := by
    rw [norm_pow, pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu N) hu1 (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have hpow2 : ‖u ^ N‖ ≤ r ^ N := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu N
  have hN1 : ‖(N : ℂ)‖ ≤ (N + 1 : ℝ) := by
    rw [Complex.norm_natCast]; exact_mod_cast Nat.le_succ N
  have hN2 : ‖(N + 1 : ℂ)‖ = (N + 1 : ℝ) := by
    rw [show (N + 1 : ℂ) = ((N + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast; rfl
  calc ‖(N : ℂ) * u ^ (N + 1) - (N + 1 : ℂ) * u ^ N‖
      ≤ ‖(N : ℂ) * u ^ (N + 1)‖ + ‖(N + 1 : ℂ) * u ^ N‖ := norm_sub_le _ _
    _ = ‖(N : ℂ)‖ * ‖u ^ (N + 1)‖ + ‖(N + 1 : ℂ)‖ * ‖u ^ N‖ := by rw [norm_mul, norm_mul]
    _ ≤ (N + 1 : ℝ) * r ^ N + (N + 1 : ℝ) * r ^ N :=
        add_le_add (mul_le_mul hN1 hpow1 (norm_nonneg _) (by positivity))
          (by rw [hN2]; exact mul_le_mul_of_nonneg_left hpow2 (by positivity))
    _ = 2 * ((N + 1 : ℝ) * r ^ N) := by ring

private lemma hasSum_succ_mul_pow {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℂ) * u ^ n) ((1 - u)⁻¹ ^ 2) := by
  have hsumm_real := summable_succ_mul_rpow (norm_nonneg u) hu
  have hsumm : Summable fun n : ℕ ↦ (n + 1 : ℂ) * u ^ n := by
    refine Summable.of_norm_bounded hsumm_real fun n ↦ ?_
    rw [norm_mul, norm_pow, show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl,
      Complex.norm_natCast]
    push_cast; rfl
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm.norm, tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun N : ℕ ↦ ((1 - ‖u‖) ^ 2)⁻¹ * (2 * ((N + 1 : ℝ) * ‖u‖ ^ N)))
      atTop (𝓝 0) := by
    simpa using
      (hsumm_real.tendsto_atTop_zero.const_mul 2).const_mul (((1 - ‖u‖) ^ 2)⁻¹)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hzero
  intro N
  simpa only [inv_pow] using norm_sum_succ_mul_pow_sub_le le_rfl hu N

/-- Reproducing kernel element $K_z(w) = (1 - \bar{z} w)^{-2}$ in `DiskBergmanSpace 2`
for `z ∈ Metric.ball (0 : ℂ) 1`. -/
def reproducingKernel (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : DiskBergmanSpace 2 :=
  mkOfDifferentiableOn 2 (diskBergmanKernel z) (differentiableOn_bergmanKernel hz)
    (memLp_bergmanKernel hz)

/-- Definitional expansion of `DiskBergmanSpace.reproducingKernel`. -/
theorem reproducingKernel_def (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) (w : ℂ) :
    reproducingKernel z hz w = (ball (0 : ℂ) 1).indicator (diskBergmanKernel z) w :=
  rfl

@[simp, grind =]
theorem reproducingKernel_apply_of_mem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    reproducingKernel z hz w = diskBergmanKernel z w :=
  mkOfDifferentiableOn_apply_of_mem 2 (diskBergmanKernel z) _ _ hw

/-- Outside `Metric.ball (0 : ℂ) 1`, `reproducingKernel z hz` vanishes. -/
@[grind =]
theorem reproducingKernel_apply_of_notMem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) {w : ℂ}
    (hw : w ∉ ball (0 : ℂ) 1) :
    reproducingKernel z hz w = 0 :=
  mkOfDifferentiableOn_apply_of_notMem 2 (diskBergmanKernel z) _ _ hw

private lemma sum_smul_monomial_two_apply (s : Finset ℕ) (c : ℕ → ℂ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    (∑ n ∈ s, c n • monomial 2 n) w = ∑ n ∈ s, c n * w ^ n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, add_apply, smul_apply,
      monomial_apply_of_mem 2 a hw, ih]

/-- Norm-convergent monomial expansion of `DiskBergmanSpace.reproducingKernel`:
`∑' n, ((n + 1 : ℂ) * star z ^ n) • monomial 2 n = reproducingKernel z hz`. -/
theorem hasSum_reproducingKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) * star z ^ n) • monomial 2 n)
      (reproducingKernel z hz) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsumm_real := summable_succ_mul_rpow (norm_nonneg z) hz1
  have hsumm_norm : Summable fun n : ℕ ↦
      ‖(((n + 1 : ℕ) : ℂ) * star z ^ n) • monomial 2 n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsumm_real
    have hmon_le : ‖monomial 2 n‖ ≤ 1 :=
      norm_le_of_forall_mem_ball_norm_le zero_le_one fun w hw ↦ by
        rw [monomial_apply_of_mem 2 n hw, norm_pow]
        exact pow_le_one₀ (norm_nonneg w) (mem_ball_zero_iff.mp hw).le
    rw [norm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_star]
    push_cast
    exact (mul_le_mul_of_nonneg_left hmon_le (by positivity)).trans_eq (mul_one _)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm, tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ N : ℕ,
      ‖(∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℂ) * star z ^ n) • monomial 2 n) -
          reproducingKernel z hz‖ ≤
        (1 - ‖z‖)⁻¹ ^ 2 * (2 * ((N + 1 : ℝ) * ‖z‖ ^ N)) := by
    intro N
    refine norm_le_of_forall_mem_ball_norm_le (by positivity) fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hzw : ‖star z * w‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left hw1.le (norm_nonneg z)).trans_eq (mul_one _)
    rw [sub_apply, sum_smul_monomial_two_apply _ _ hw, reproducingKernel_apply_of_mem z hz hw,
      diskBergmanKernel_def]
    have hsum_eq : ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) * star z ^ n * w ^ n =
        ∑ n ∈ Finset.range N, (n + 1 : ℂ) * (star z * w) ^ n := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_pow]; push_cast; ring
    rw [hsum_eq]
    exact norm_sum_succ_mul_pow_sub_le hzw hz1 N
  have hzero : Tendsto (fun N : ℕ ↦ ((1 - ‖z‖) ^ 2)⁻¹ * (2 * ((N + 1 : ℝ) * ‖z‖ ^ N)))
      atTop (𝓝 0) := by
    simpa using
      (hsumm_real.tendsto_atTop_zero.const_mul 2).const_mul (((1 - ‖z‖) ^ 2)⁻¹)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hzero
  simpa only [inv_pow] using hbound N

/-- Taylor coefficients of the reproducing kernel `reproducingKernel z hz`. -/
theorem taylorCoeffCLM_reproducingKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (n : ℕ) :
    taylorCoeffCLM 2 n (reproducingKernel z hz) = ((n + 1 : ℕ) : ℂ) * star z ^ n := by
  have hmap := (hasSum_reproducingKernel hz).map
    (taylorCoeffCLM 2 n) (taylorCoeffCLM 2 n).continuous
  have hsingle : HasSum (fun k : ℕ ↦ (((k + 1 : ℕ) : ℂ) * star z ^ k) *
      (if n = k then (1 : ℂ) else 0)) (((n + 1 : ℕ) : ℂ) * star z ^ n) := by
    convert hasSum_ite_eq n (((n + 1 : ℕ) : ℂ) * star z ^ n) using 1
    ext k
    by_cases h : n = k <;> simp [h, eq_comm]
  refine hmap.unique (hsingle.congr_fun fun k ↦ ?_)
  simp only [Function.comp_apply, map_smul, smul_eq_mul, taylorCoeffCLM_two_monomial]

/-- **Reproducing-kernel property** of $A^2(\mathbb{D})$: for every `z ∈ Metric.ball (0 : ℂ) 1`
and `f : DiskBergmanSpace 2`, `⟪reproducingKernel z hz, f⟫_ℂ = f z`. -/
theorem inner_reproducingKernel {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (f : DiskBergmanSpace 2) :
    ⟪reproducingKernel z hz, f⟫_ℂ = f z := by
  have hcont : Continuous (fun w : DiskBergmanSpace 2 ↦ ⟪w, f⟫_ℂ) :=
    (continuous_inner (𝕜 := ℂ)).comp (continuous_id.prodMk continuous_const)
  let φ : DiskBergmanSpace 2 →+ ℂ :=
    { toFun := fun w ↦ ⟪w, f⟫_ℂ
      map_zero' := inner_zero_left f
      map_add' := fun x y ↦ inner_add_left x y f }
  have h1 := (hasSum_reproducingKernel hz).map φ hcont
  have h2 := f.hasSum_taylorCoeffCLM_mul_pow hz
  have hcongr : (fun n : ℕ ↦ ⟪(((n + 1 : ℕ) : ℂ) * star z ^ n) • monomial 2 n, f⟫_ℂ) =
      fun n : ℕ ↦ taylorCoeffCLM 2 n f * z ^ n := by
    ext n
    rw [inner_smul_left, map_mul, map_natCast, map_pow, Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply, inner_monomial_eq_taylorCoeffCLM]
    have hne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp [hne]
  change HasSum (fun n : ℕ ↦ ⟪(((n + 1 : ℕ) : ℂ) * star z ^ n) • monomial 2 n, f⟫_ℂ)
    ⟪reproducingKernel z hz, f⟫_ℂ at h1
  rw [hcongr] at h1
  exact h1.unique h2

/-- Under the Fréchet–Riesz isomorphism `InnerProductSpace.toDual`, `reproducingKernel z hz` is
the Riesz representer of `evalCLM 2 z hz`. -/
theorem reproducingKernel_eq_toDual_symm {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reproducingKernel z hz =
      (InnerProductSpace.toDual ℂ (DiskBergmanSpace 2)).symm (evalCLM 2 z hz) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [inner_reproducingKernel, InnerProductSpace.toDual_symm_apply, evalCLM_apply]

/-- Exact Hilbert norm squared of `reproducingKernel z hz`:
`‖reproducingKernel z hz‖ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ ^ 2`. -/
theorem norm_reproducingKernel_sq {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖reproducingKernel z hz‖ ^ 2 = (1 - ‖z‖ ^ 2)⁻¹ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_reproducingKernel,
    reproducingKernel_apply_of_mem z hz hz, diskBergmanKernel_def]
  have hmul : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [hmul, show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]

end ReproducingKernel

end DiskBergmanSpace

/-! ### Closed Bergman Subspace and Orthogonal Projection $P$ on $L^2(\mathbb{D}, \mathrm{d}A)$ -/

section BergmanProjectionL2

/-- The Bergman subspace $L_a^2(\mathbb{D}) \subseteq L^2(\mathbb{D}, \mathrm{d}A)$ as the
range of `DiskBergmanSpace.toLpTwo`. -/
def bergmanSubmodule : Submodule ℂ (Lp ℂ 2 diskAreaMeasure) :=
  LinearMap.range DiskBergmanSpace.toLpTwo.toLinearMap

/-- `Complex.bergmanSubmodule` is a closed subspace of `Lp ℂ 2 diskAreaMeasure`. -/
theorem isClosed_bergmanSubmodule :
    IsClosed (bergmanSubmodule : Set (Lp ℂ 2 diskAreaMeasure)) :=
  DiskBergmanSpace.toLpTwo.isometry.isClosedEmbedding.isClosed_range

/-- `bergmanSubmodule` is complete as a closed subspace of `Lp ℂ 2 diskAreaMeasure`. -/
instance instCompleteSpaceBergmanSubmodule : CompleteSpace bergmanSubmodule :=
  isClosed_bergmanSubmodule.completeSpace_coe

/-- Membership characterization for `Complex.bergmanSubmodule`. -/
theorem mem_bergmanSubmodule_iff {u : Lp ℂ 2 diskAreaMeasure} :
    u ∈ bergmanSubmodule ↔ ∃ f : DiskBergmanSpace 2, DiskBergmanSpace.toLpTwo f = u :=
  Iff.rfl

/-- Canonical linear isometric equivalence between `DiskBergmanSpace 2` and the closed submodule
`Complex.bergmanSubmodule`. -/
def bergmanSubspaceEquiv : DiskBergmanSpace 2 ≃ₗᵢ[ℂ] bergmanSubmodule :=
  LinearIsometryEquiv.ofSurjective
    ({ toFun := fun f ↦ ⟨DiskBergmanSpace.toLpTwo f, f, rfl⟩
       map_add' := fun f g ↦ Subtype.ext (map_add DiskBergmanSpace.toLpTwo f g)
       map_smul' := fun c f ↦ Subtype.ext (map_smul DiskBergmanSpace.toLpTwo c f)
       norm_map' := fun f ↦ DiskBergmanSpace.toLpTwo.norm_map f } :
      DiskBergmanSpace 2 →ₗᵢ[ℂ] bergmanSubmodule)
    fun ⟨_, f, hf⟩ ↦ ⟨f, Subtype.ext hf⟩

@[simp]
theorem bergmanSubspaceEquiv_apply (f : DiskBergmanSpace 2) :
    (bergmanSubspaceEquiv f : Lp ℂ 2 diskAreaMeasure) = DiskBergmanSpace.toLpTwo f :=
  rfl

@[simp]
theorem toLpTwo_bergmanSubspaceEquiv_symm (u : bergmanSubmodule) :
    DiskBergmanSpace.toLpTwo (bergmanSubspaceEquiv.symm u) = u :=
  Subtype.ext_iff.mp (bergmanSubspaceEquiv.apply_symm_apply u)

/-- The orthogonal Bergman projection
$P : L^2(\mathbb{D}, \mathrm{d}A) \to L^2(\mathbb{D}, \mathrm{d}A)$ onto
`Complex.bergmanSubmodule`. -/
def bergmanProj : Lp ℂ 2 diskAreaMeasure →L[ℂ] Lp ℂ 2 diskAreaMeasure :=
  bergmanSubmodule.starProjection

/-- Definitional expansion of `Complex.bergmanProj`. -/
theorem bergmanProj_def : bergmanProj = bergmanSubmodule.starProjection :=
  rfl

/-- The orthogonal Bergman projection viewed as a bounded operator
`Lp ℂ 2 diskAreaMeasure →L[ℂ] DiskBergmanSpace 2`. -/
def bergmanProjSpace : Lp ℂ 2 diskAreaMeasure →L[ℂ] DiskBergmanSpace 2 :=
  bergmanSubspaceEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    bergmanSubmodule.orthogonalProjectionOnto

/-- `bergmanProj f` is the image of `bergmanProjSpace f` under `DiskBergmanSpace.toLpTwo`. -/
theorem bergmanProj_eq_toLpTwo_bergmanProjSpace (f : Lp ℂ 2 diskAreaMeasure) :
    bergmanProj f = DiskBergmanSpace.toLpTwo (bergmanProjSpace f) := by
  rw [bergmanProj_def, Submodule.starProjection_apply]
  change (bergmanSubmodule.orthogonalProjectionOnto f : Lp ℂ 2 diskAreaMeasure) =
    DiskBergmanSpace.toLpTwo
      (bergmanSubspaceEquiv.symm (bergmanSubmodule.orthogonalProjectionOnto f))
  rw [toLpTwo_bergmanSubspaceEquiv_symm]

/-- `bergmanProj f` belongs to `Complex.bergmanSubmodule`. -/
theorem bergmanProj_apply_mem (f : Lp ℂ 2 diskAreaMeasure) :
    bergmanProj f ∈ bergmanSubmodule := by
  rw [bergmanProj_def]
  exact Submodule.starProjection_apply_mem bergmanSubmodule f

/-- Idempotence of `Complex.bergmanProj`: `bergmanProj (bergmanProj f) = bergmanProj f`. -/
theorem bergmanProj_idempotent (f : Lp ℂ 2 diskAreaMeasure) :
    bergmanProj (bergmanProj f) = bergmanProj f := by
  rw [bergmanProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem bergmanSubmodule f)

/-- `Complex.bergmanProj` is self-adjoint on `Lp ℂ 2 diskAreaMeasure`. -/
theorem bergmanProj_isSelfAdjoint : IsSelfAdjoint bergmanProj :=
  isSelfAdjoint_starProjection bergmanSubmodule

/-- Self-adjointness inner-product identity for `Complex.bergmanProj`:
`⟪bergmanProj f, g⟫_ℂ = ⟪f, bergmanProj g⟫_ℂ`. -/
theorem inner_bergmanProj_left (f g : Lp ℂ 2 diskAreaMeasure) :
    ⟪bergmanProj f, g⟫_ℂ = ⟪f, bergmanProj g⟫_ℂ :=
  Submodule.inner_starProjection_left_eq_right bergmanSubmodule f g

/-- `Complex.bergmanProj` fixes elements of `Complex.bergmanSubmodule`. -/
theorem bergmanProj_eq_self_of_mem {f : Lp ℂ 2 diskAreaMeasure} (hf : f ∈ bergmanSubmodule) :
    bergmanProj f = f := by
  rw [bergmanProj_def]
  exact Submodule.starProjection_eq_self_iff.mpr hf

/-- `Complex.bergmanProjSpace` is a left inverse to `DiskBergmanSpace.toLpTwo`. -/
@[simp]
theorem bergmanProjSpace_toLpTwo (f : DiskBergmanSpace 2) :
    bergmanProjSpace (DiskBergmanSpace.toLpTwo f) = f := by
  apply DiskBergmanSpace.toLpTwo_injective
  rw [← bergmanProj_eq_toLpTwo_bergmanProjSpace]
  exact bergmanProj_eq_self_of_mem ⟨f, rfl⟩

/-- Pointwise integral formula for the $L^2$ Bergman projection:
for every `f : Lp ℂ 2 diskAreaMeasure` and `z ∈ Metric.ball (0 : ℂ) 1`,
`bergmanProjSpace f z = ∫ w, f w / (1 - z * star w) ^ 2 ∂diskAreaMeasure`. -/
theorem bergmanProjSpace_apply_of_mem (f : Lp ℂ 2 diskAreaMeasure) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjSpace f z = ∫ w, f w / (1 - z * star w) ^ 2 ∂diskAreaMeasure := by
  have hk_mem : DiskBergmanSpace.toLpTwo (DiskBergmanSpace.reproducingKernel z hz) ∈
      bergmanSubmodule :=
    ⟨DiskBergmanSpace.reproducingKernel z hz, rfl⟩
  have hid : bergmanProjSpace f z =
      ⟪DiskBergmanSpace.toLpTwo (DiskBergmanSpace.reproducingKernel z hz), f⟫_ℂ := by
    calc bergmanProjSpace f z
        = ⟪DiskBergmanSpace.reproducingKernel z hz, bergmanProjSpace f⟫_ℂ :=
          (DiskBergmanSpace.inner_reproducingKernel hz (bergmanProjSpace f)).symm
      _ = ⟪DiskBergmanSpace.toLpTwo (DiskBergmanSpace.reproducingKernel z hz),
            DiskBergmanSpace.toLpTwo (bergmanProjSpace f)⟫_ℂ := rfl
      _ = ⟪DiskBergmanSpace.toLpTwo (DiskBergmanSpace.reproducingKernel z hz),
            bergmanProj f⟫_ℂ := by rw [bergmanProj_eq_toLpTwo_bergmanProjSpace]
      _ = ⟪bergmanProj (DiskBergmanSpace.toLpTwo (DiskBergmanSpace.reproducingKernel z hz)),
            f⟫_ℂ := (inner_bergmanProj_left _ _).symm
      _ = ⟪DiskBergmanSpace.toLpTwo (DiskBergmanSpace.reproducingKernel z hz), f⟫_ℂ := by
          rw [bergmanProj_eq_self_of_mem hk_mem]
  rw [hid, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [DiskBergmanSpace.toLpTwo_coeFn_ae (DiskBergmanSpace.reproducingKernel z hz),
    ae_mem_ball_diskAreaMeasure] with w hkw hw
  rw [hkw, RCLike.inner_apply, mul_comm, Complex.star_def,
    DiskBergmanSpace.reproducingKernel_apply_of_mem z hz hw, diskBergmanKernel_def]
  simp [div_eq_mul_inv, inv_pow, mul_comm]

end BergmanProjectionL2

/-! ### Integral Bergman Projection on $L^1(\mathbb{D}, \mathrm{d}A)$ and Compact-Open Continuity -/

section BergmanProjectionL1

/-- Integral Bergman projection
$(P f)(z) = \int_{\mathbb{D}} f(w)(1 - z\bar{w})^{-2}\,\mathrm{d}A(w)$. -/
def bergmanProjL1Fun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ w, f w / (1 - z * star w) ^ 2 ∂diskAreaMeasure

/-- Definitional expansion of `Complex.bergmanProjL1Fun`. -/
theorem bergmanProjL1Fun_def (f : ℂ → ℂ) (z : ℂ) :
    bergmanProjL1Fun f z = ∫ w, f w / (1 - z * star w) ^ 2 ∂diskAreaMeasure :=
  rfl

private lemma aestronglyMeasurable_pow_inv_mul {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g diskAreaMeasure) (z : ℂ) (k : ℕ) :
    AEStronglyMeasurable (fun w ↦ g w / (1 - z * star w) ^ k) diskAreaMeasure := by
  have hden : Measurable fun w : ℂ ↦ ((1 - z * star w) ^ k)⁻¹ :=
    ((measurable_const.sub (measurable_const.mul continuous_star.measurable)).pow_const k).inv
  have hmul : AEStronglyMeasurable (fun w ↦ g w * ((1 - z * star w) ^ k)⁻¹) diskAreaMeasure :=
    hg.mul hden.aestronglyMeasurable
  simpa only [div_eq_mul_inv] using hmul

/-- Integrability of the Bergman kernel integrand `w ↦ f w / (1 - z * star w) ^ 2` for
`Integrable f diskAreaMeasure` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem integrable_bergmanKernel_div {f : ℂ → ℂ} (hf : Integrable f diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Integrable (fun w ↦ f w / (1 - z * star w) ^ 2) diskAreaMeasure := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  refine (hf.norm.const_mul ((1 - ‖z‖)⁻¹ ^ 2)).mono'
    (aestronglyMeasurable_pow_inv_mul hf.aestronglyMeasurable z 2) ?_
  filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw
  have hge := norm_one_sub_mul_star_ge (z := z) le_rfl hw
  rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm ‖f w‖, ← inv_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (inv_nonneg.mpr (hpos.le.trans hge)) (inv_anti₀ hpos hge) 2)
    (norm_nonneg _)

/-- Holomorphicity of `bergmanProjL1Fun f` on `Metric.ball (0 : ℂ) 1` for every
`Integrable f diskAreaMeasure`. -/
theorem differentiableOn_bergmanProjL1Fun {f : ℂ → ℂ} (hf : Integrable f diskAreaMeasure) :
    DifferentiableOn ℂ (bergmanProjL1Fun f) (ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  have hz₀1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp hz₀
  let R : ℝ := (1 + ‖z₀‖) / 2
  have hR_lt : R < 1 := by dsimp only [R]; linarith
  have hz₀_lt_R : ‖z₀‖ < R := by dsimp only [R]; linarith
  have hR_pos : 0 < 1 - R := sub_pos.mpr hR_lt
  let F : ℂ → ℂ → ℂ := fun z w ↦ f w / (1 - z * star w) ^ 2
  let F' : ℂ → ℂ → ℂ := fun z w ↦ (2 * star w * f w) / (1 - z * star w) ^ 3
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) diskAreaMeasure :=
    Eventually.of_forall fun z ↦ aestronglyMeasurable_pow_inv_mul hf.aestronglyMeasurable z 2
  have hF'_meas : AEStronglyMeasurable (F' z₀) diskAreaMeasure :=
    aestronglyMeasurable_pow_inv_mul
      ((continuous_const.mul continuous_star).aestronglyMeasurable.mul hf.aestronglyMeasurable) z₀ 3
  have h_bound : ∀ᵐ w ∂diskAreaMeasure, ∀ z ∈ ball (0 : ℂ) R,
      ‖F' z w‖ ≤ (2 * (1 - R)⁻¹ ^ 3) * ‖f w‖ := by
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw z hz
    have hge := norm_one_sub_mul_star_ge (mem_ball_zero_iff.mp hz).le hw
    dsimp only [F']
    rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, norm_star, norm_pow, div_eq_mul_inv]
    have hinv : (‖1 - z * star w‖ ^ 3)⁻¹ ≤ (1 - R)⁻¹ ^ 3 := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hR_pos.le.trans hge)) (inv_anti₀ hR_pos hge) 3
    calc 2 * ‖w‖ * ‖f w‖ * (‖1 - z * star w‖ ^ 3)⁻¹
        ≤ 2 * 1 * ‖f w‖ * (1 - R)⁻¹ ^ 3 := by gcongr
      _ = 2 * (1 - R)⁻¹ ^ 3 * ‖f w‖ := by ring
  have h_diff : ∀ᵐ w ∂diskAreaMeasure, ∀ z ∈ ball (0 : ℂ) R,
      HasDerivAt (F · w) (F' z w) z := by
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw z hz
    have hge := norm_one_sub_mul_star_ge (mem_ball_zero_iff.mp hz).le hw
    have hden : 1 - z * star w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hR_pos hge)
    have hlin : HasDerivAt (fun u : ℂ ↦ 1 - u * star w) (-star w) z := by
      simpa using ((hasDerivAt_id z).mul_const (star w)).const_sub (1 : ℂ)
    have hpow2 : HasDerivAt (fun u : ℂ ↦ (1 - u * star w) ^ 2)
        (2 * (1 - z * star w) * (-star w)) z := by
      simpa using hlin.fun_pow 2
    have hinv : HasDerivAt (fun u : ℂ ↦ ((1 - u * star w) ^ 2)⁻¹)
        (-(2 * (1 - z * star w) * (-star w)) / ((1 - z * star w) ^ 2) ^ 2) z :=
      hpow2.inv (pow_ne_zero 2 hden)
    have hmul := hinv.const_mul (f w)
    have heq : (fun u : ℂ ↦ f w * ((1 - u * star w) ^ 2)⁻¹) = fun u : ℂ ↦ F u w := by
      ext u; simp [F, div_eq_mul_inv]
    rw [heq] at hmul
    refine hmul.congr_deriv ?_
    dsimp only [F']
    field_simp [hden]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz₀_lt_R))
    hF_meas (integrable_bergmanKernel_div hf hz₀) hF'_meas
    h_bound (hf.norm.const_mul _) h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-- Value of `bergmanProjL1Fun f` at `0`: `bergmanProjL1Fun f 0 = ∫ w, f w ∂diskAreaMeasure`. -/
theorem bergmanProjL1Fun_zero (f : ℂ → ℂ) :
    bergmanProjL1Fun f 0 = ∫ w, f w ∂diskAreaMeasure := by
  simp [bergmanProjL1Fun_def]

/-- Conjugation symmetry at `0`:
`bergmanProjL1Fun (fun w ↦ star (f w)) 0 = star (bergmanProjL1Fun f 0)`. -/
theorem bergmanProjL1Fun_conj_zero (f : ℂ → ℂ) :
    bergmanProjL1Fun (fun w ↦ star (f w)) 0 = star (bergmanProjL1Fun f 0) := by
  rw [bergmanProjL1Fun_zero, bergmanProjL1Fun_zero, Complex.star_def]
  simp_rw [← Complex.star_def]
  exact integral_conj

/-- Quantitative uniform bound on compact subsets `K ⊆ closedBall (0 : ℂ) ρ` (`ρ < 1`) for the
$L^1$ integral Bergman projection. -/
theorem norm_bergmanProjL1Fun_sub_le {f₁ f₂ : ℂ → ℂ}
    (hf₁ : Integrable f₁ diskAreaMeasure) (hf₂ : Integrable f₂ diskAreaMeasure)
    {K : Set ℂ} {ρ : ℝ} (hK : K ⊆ closedBall (0 : ℂ) ρ) (hρ : ρ < 1)
    {z : ℂ} (hz : z ∈ K) :
    ‖bergmanProjL1Fun f₁ z - bergmanProjL1Fun f₂ z‖ ≤
      (1 - ρ)⁻¹ ^ 2 * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by
  have hzρ : ‖z‖ ≤ ρ := mem_closedBall_zero_iff.mp (hK hz)
  have hzB : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzρ.trans_lt hρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ
  rw [bergmanProjL1Fun_def, bergmanProjL1Fun_def,
    ← integral_sub (integrable_bergmanKernel_div hf₁ hzB) (integrable_bergmanKernel_div hf₂ hzB)]
  have hsub_eq : (fun w ↦ f₁ w / (1 - z * star w) ^ 2 - f₂ w / (1 - z * star w) ^ 2) =
      fun w ↦ (f₁ w - f₂ w) / (1 - z * star w) ^ 2 := by
    ext w; rw [sub_div]
  rw [hsub_eq]
  have hint_diff : Integrable (fun w ↦ (f₁ w - f₂ w) / (1 - z * star w) ^ 2) diskAreaMeasure :=
    integrable_bergmanKernel_div (hf₁.sub hf₂) hzB
  calc ‖∫ w, (f₁ w - f₂ w) / (1 - z * star w) ^ 2 ∂diskAreaMeasure‖
      ≤ ∫ w, ‖(f₁ w - f₂ w) / (1 - z * star w) ^ 2‖ ∂diskAreaMeasure :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w, (1 - ρ)⁻¹ ^ 2 * ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := by
        refine integral_mono_ae hint_diff.norm ((hf₁.sub hf₂).norm.const_mul _) ?_
        filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw
        have hge := norm_one_sub_mul_star_ge hzρ hw
        rw [norm_div, norm_pow, div_eq_mul_inv, mul_comm ‖f₁ w - f₂ w‖, ← inv_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.mpr (h1ρ.le.trans hge)) (inv_anti₀ h1ρ hge) 2)
          (norm_nonneg _)
    _ = (1 - ρ)⁻¹ ^ 2 * ∫ w, ‖f₁ w - f₂ w‖ ∂diskAreaMeasure := integral_const_mul _ _

/-- The $L^1(\mathbb{D}, \mathrm{d}A) \to \mathrm{Hol}(\mathbb{D})$ integral Bergman projection
as a $\mathbb{C}$-linear map into `C(↥(Metric.ball (0 : ℂ) 1), ℂ)` equipped with the
compact-open topology. -/
def bergmanProjL1 : Lp ℂ 1 diskAreaMeasure →ₗ[ℂ] C(↥(ball (0 : ℂ) 1), ℂ) where
  toFun f :=
    { toFun := fun z ↦ bergmanProjL1Fun (f : ℂ → ℂ) z.1
      continuous_toFun :=
        (continuousOn_iff_continuous_domRestrict.mp
          (differentiableOn_bergmanProjL1Fun (L1.integrable_coeFn f)).continuousOn) }
  map_add' f g := by
    ext z
    change bergmanProjL1Fun ((f + g : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) z.1 =
      bergmanProjL1Fun (f : ℂ → ℂ) z.1 + bergmanProjL1Fun (g : ℂ → ℂ) z.1
    have hz : z.1 ∈ ball (0 : ℂ) 1 := z.2
    have hcongr : (fun w ↦ ((f + g : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) w /
        (1 - z.1 * star w) ^ 2) =ᵐ[diskAreaMeasure]
        fun w ↦ f w / (1 - z.1 * star w) ^ 2 + g w / (1 - z.1 * star w) ^ 2 := by
      filter_upwards [Lp.coeFn_add f g] with w hw
      rw [hw, Pi.add_apply, add_div]
    rw [bergmanProjL1Fun_def, integral_congr_ae hcongr,
      integral_add (integrable_bergmanKernel_div (L1.integrable_coeFn f) hz)
        (integrable_bergmanKernel_div (L1.integrable_coeFn g) hz)]
    rfl
  map_smul' c f := by
    ext z
    change bergmanProjL1Fun ((c • f : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) z.1 =
      c * bergmanProjL1Fun (f : ℂ → ℂ) z.1
    have hcongr : (fun w ↦ ((c • f : Lp ℂ 1 diskAreaMeasure) : ℂ → ℂ) w /
        (1 - z.1 * star w) ^ 2) =ᵐ[diskAreaMeasure]
        fun w ↦ c * (f w / (1 - z.1 * star w) ^ 2) := by
      filter_upwards [Lp.coeFn_smul c f] with w hw
      rw [hw, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
    rw [bergmanProjL1Fun_def, integral_congr_ae hcongr, integral_const_mul]
    rfl

/-- Definitional expansion of `Complex.bergmanProjL1`. -/
theorem bergmanProjL1_def (f : Lp ℂ 1 diskAreaMeasure) (z : ↥(ball (0 : ℂ) 1)) :
    bergmanProjL1 f z = bergmanProjL1Fun (f : ℂ → ℂ) z.1 :=
  rfl

@[simp, grind =]
theorem bergmanProjL1_apply (f : Lp ℂ 1 diskAreaMeasure) (z : ↥(ball (0 : ℂ) 1)) :
    bergmanProjL1 f z = bergmanProjL1Fun (f : ℂ → ℂ) z.1 :=
  rfl

private lemma L1_dist_eq_integral_norm (g f : Lp ℂ 1 diskAreaMeasure) :
    dist g f = ∫ w, ‖g w - f w‖ ∂diskAreaMeasure := by
  rw [dist_eq_norm, L1.norm_sub_eq_lintegral]
  have hint : Integrable (fun w ↦ ‖g w - f w‖) diskAreaMeasure :=
    ((L1.integrable_coeFn g).sub (L1.integrable_coeFn f)).norm
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun w ↦ ?_
  rw [ofReal_norm]

/-- Continuity of `Complex.bergmanProjL1` from `Lp ℂ 1 diskAreaMeasure` into
`C(↥(Metric.ball (0 : ℂ) 1), ℂ)` with the compact-open topology. -/
theorem continuous_bergmanProjL1 :
    Continuous (bergmanProjL1 : Lp ℂ 1 diskAreaMeasure → C(↥(ball (0 : ℂ) 1), ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro f
  change Tendsto bergmanProjL1 (𝓝 f) (𝓝 (bergmanProjL1 f))
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  by_cases hne : K.Nonempty
  · have hK_val : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    obtain ⟨z₀, hz₀_mem, hmax⟩ := hK_val.exists_isMaxOn (hne.image _) continuous_norm.continuousOn
    obtain ⟨w₀, _, rfl⟩ := hz₀_mem
    have hρ : ‖w₀.1‖ < 1 := mem_ball_zero_iff.mp w₀.2
    have h1ρ : 0 < 1 - ‖w₀.1‖ := sub_pos.mpr hρ
    have hK_sub : Subtype.val '' K ⊆ closedBall (0 : ℂ) ‖w₀.1‖ := fun z hz ↦
      mem_closedBall_zero_iff.mpr (hmax hz)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let δ : ℝ := (1 - ‖w₀.1‖) ^ 2 * ε
    have hδ : 0 < δ := mul_pos (pow_pos h1ρ 2) hε
    filter_upwards [Metric.ball_mem_nhds f hδ] with g hg z hz
    have hdist_lt : ∫ w, ‖g w - f w‖ ∂diskAreaMeasure < δ := by
      rw [← L1_dist_eq_integral_norm g f]
      exact Metric.mem_ball.mp hg
    have hle := norm_bergmanProjL1Fun_sub_le (L1.integrable_coeFn g) (L1.integrable_coeFn f)
      hK_sub hρ (mem_image_of_mem Subtype.val hz)
    rw [dist_eq_norm, norm_sub_rev, bergmanProjL1_apply, bergmanProjL1_apply]
    calc ‖bergmanProjL1Fun (g : ℂ → ℂ) z.1 - bergmanProjL1Fun (f : ℂ → ℂ) z.1‖
        ≤ (1 - ‖w₀.1‖)⁻¹ ^ 2 * ∫ w, ‖g w - f w‖ ∂diskAreaMeasure := hle
      _ < (1 - ‖w₀.1‖)⁻¹ ^ 2 * δ := mul_lt_mul_of_pos_left hdist_lt (by positivity)
      _ = ε := by dsimp only [δ]; rw [inv_pow]; field_simp [h1ρ.ne']
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact tendstoUniformlyOn_empty

/-- Taylor series expansion of `bergmanProjL1Fun f` on `Metric.ball (0 : ℂ) 1` for any
`Integrable f diskAreaMeasure`. -/
theorem hasSum_bergmanProjL1Fun {f : ℂ → ℂ} (hf : Integrable f diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (n + 1 : ℂ) * (∫ w, f w * star w ^ n ∂diskAreaMeasure) * z ^ n)
      (bergmanProjL1Fun f z) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsumm_real := DiskBergmanSpace.summable_succ_mul_rpow (norm_nonneg z) hz1
  let F : ℕ → ℂ → ℂ := fun n w ↦ (n + 1 : ℂ) * (f w * star w ^ n) * z ^ n
  let bound : ℕ → ℂ → ℝ := fun n w ↦ (n + 1 : ℝ) * ‖z‖ ^ n * ‖f w‖
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) diskAreaMeasure := fun n ↦
    ((hf.aestronglyMeasurable.mul
      ((continuous_star.pow n).aestronglyMeasurable)).const_mul _).mul_const _
  have h_bound : ∀ n : ℕ, ∀ᵐ w ∂diskAreaMeasure, ‖F n w‖ ≤ bound n w := fun n ↦ by
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw
    dsimp only [F, bound]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_star,
      show (n + 1 : ℂ) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    push_cast
    have hwn : ‖w‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg w) hw.le
    calc (n + 1 : ℝ) * (‖f w‖ * ‖w‖ ^ n) * ‖z‖ ^ n
        ≤ (n + 1 : ℝ) * (‖f w‖ * 1) * ‖z‖ ^ n := by gcongr
      _ = (n + 1 : ℝ) * ‖z‖ ^ n * ‖f w‖ := by ring
  have h_summ : ∀ᵐ w ∂diskAreaMeasure, Summable fun n : ℕ ↦ bound n w :=
    Eventually.of_forall fun w ↦ hsumm_real.mul_right ‖f w‖
  have h_int : Integrable (fun w ↦ ∑' n : ℕ, bound n w) diskAreaMeasure := by
    have heq : (fun w ↦ ∑' n : ℕ, bound n w) =
        fun w ↦ (∑' n : ℕ, (n + 1 : ℝ) * ‖z‖ ^ n) * ‖f w‖ := by
      ext w; exact tsum_mul_right
    rw [heq]
    exact hf.norm.const_mul _
  have h_lim : ∀ᵐ w ∂diskAreaMeasure,
      HasSum (fun n : ℕ ↦ F n w) (f w / (1 - z * star w) ^ 2) := by
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw
    have hzw : ‖z * star w‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg z) hw.le).trans_lt hz1
    have hser := (DiskBergmanSpace.hasSum_succ_mul_pow hzw).mul_left (f w)
    rw [inv_pow, ← div_eq_mul_inv] at hser
    refine hser.congr_fun fun n ↦ ?_
    dsimp only [F]
    rw [mul_pow]
    ring
  have htot := hasSum_integral_of_dominated_convergence bound hF_meas h_bound h_summ h_int h_lim
  refine htot.congr_fun fun n ↦ ?_
  dsimp only [F]
  rw [integral_mul_const, integral_const_mul]

/-- Every monomial product `w ↦ w ^ p * star w ^ q` belongs to `MemLp _ 2 diskAreaMeasure`. -/
theorem memLp_pow_mul_star_pow (p q : ℕ) :
    MemLp (fun w : ℂ ↦ w ^ p * star w ^ q) 2 diskAreaMeasure := by
  have hcont : Continuous (fun w : ℂ ↦ w ^ p * star w ^ q) := by fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable 1 ?_
  filter_upwards [ae_norm_lt_one_diskAreaMeasure] with w hw
  rw [norm_mul, norm_pow, norm_pow, norm_star]
  calc ‖w‖ ^ p * ‖w‖ ^ q ≤ 1 * 1 :=
        mul_le_mul (pow_le_one₀ (norm_nonneg w) hw.le) (pow_le_one₀ (norm_nonneg w) hw.le)
          (pow_nonneg (norm_nonneg w) q) zero_le_one
    _ = 1 := one_mul 1

/-- Explicit Bergman projection formula for monomial products $z^p \bar{z}^q$:
for `z ∈ Metric.ball (0 : ℂ) 1`,
`bergmanProjL1Fun (fun w ↦ w ^ p * star w ^ q) z` equals
`((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℂ) * z ^ (p - q)` when `q ≤ p` and `0` when `p < q`. -/
theorem bergmanProjL1Fun_pow_mul_star_pow (p q : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjL1Fun (fun w ↦ w ^ p * star w ^ q) z =
      if q ≤ p then (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) * z ^ (p - q) else 0 := by
  have hint : Integrable (fun w : ℂ ↦ w ^ p * star w ^ q) diskAreaMeasure :=
    (memLp_pow_mul_star_pow p q).integrable one_le_two
  have hsum := hasSum_bergmanProjL1Fun hint hz
  have hcoeff : ∀ n : ℕ, ∫ w, (w ^ p * star w ^ q) * star w ^ n ∂diskAreaMeasure =
      if q + n = p then (((p + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0 := fun n ↦ by
    have hae : (fun w : ℂ ↦ (w ^ p * star w ^ q) * star w ^ n) =ᵐ[diskAreaMeasure]
        (ball (0 : ℂ) 1).indicator (fun w : ℂ ↦ star (w ^ (q + n)) * w ^ p) := by
      filter_upwards [ae_mem_ball_diskAreaMeasure] with w hw
      rw [indicator_of_mem hw, star_pow, pow_add]
      ring
    rw [integral_congr_ae hae, integral_indicator isOpen_ball.measurableSet,
      setIntegral_star_pow_mul_pow_diskAreaMeasure zero_le_one le_rfl (q + n) p]
    split_ifs with h
    · simp [one_div]
    · rfl
  have hser := hsum.congr_fun fun n ↦ by rw [hcoeff n]
  by_cases hqp : q ≤ p
  · simp only [hqp, ↓reduceIte]
    have hsingle : HasSum (fun n : ℕ ↦ (n + 1 : ℂ) *
        (if q + n = p then (((p + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0) * z ^ n)
        ((((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) * z ^ (p - q)) := by
      convert hasSum_ite_eq (p - q)
        ((((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) * z ^ (p - q)) using 1
      ext n
      by_cases hn : n = p - q
      · subst hn
        have hsum_eq : q + (p - q) = p := Nat.add_sub_of_le hqp
        simp only [↓reduceIte, hsum_eq]
        have hcast : ((p - q + 1 : ℝ) : ℂ) = ((p - q : ℕ) : ℂ) + 1 := by
          rw [Nat.cast_sub hqp]; push_cast; ring
        rw [Complex.ofReal_div, hcast, Complex.ofReal_add, Complex.ofReal_natCast,
          Complex.ofReal_one, div_eq_mul_inv]
        push_cast; ring
      · have hne : q + n ≠ p := by omega
        simp [hn, hne]
    exact hser.unique hsingle
  · simp only [hqp, ↓reduceIte]
    have hzero : (fun n : ℕ ↦ (n + 1 : ℂ) *
        (if q + n = p then (((p + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0) * z ^ n) = 0 := by
      ext n
      have hne : q + n ≠ p := by omega
      simp [hne]
    rw [hzero] at hser
    exact hser.unique hasSum_zero

/-- On `Lp ℂ 2 diskAreaMeasure`, `bergmanProjSpace f` agrees everywhere on `Metric.ball (0 : ℂ) 1`
with `bergmanProjL1Fun (f : ℂ → ℂ)`. -/
theorem bergmanProjSpace_eq_bergmanProjL1Fun (f : Lp ℂ 2 diskAreaMeasure) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanProjSpace f z = bergmanProjL1Fun (f : ℂ → ℂ) z :=
  bergmanProjSpace_apply_of_mem f hz

/-- `bergmanProj f` agrees almost everywhere under `Complex.diskAreaMeasure` with
`bergmanProjL1Fun (f : ℂ → ℂ)`. -/
theorem bergmanProj_coeFn_ae (f : Lp ℂ 2 diskAreaMeasure) :
    (bergmanProj f : ℂ → ℂ) =ᵐ[diskAreaMeasure] bergmanProjL1Fun (f : ℂ → ℂ) := by
  filter_upwards [DiskBergmanSpace.toLpTwo_coeFn_ae (bergmanProjSpace f),
    ae_mem_ball_diskAreaMeasure] with z hz hball
  rw [bergmanProj_eq_toLpTwo_bergmanProjSpace, hz, bergmanProjSpace_eq_bergmanProjL1Fun f hball]

/-- `Complex.bergmanProjSpace` applied to the $L^2$ monomial product $z^p \bar{z}^q$. -/
theorem bergmanProjSpace_pow_mul_star_pow (p q : ℕ) :
    bergmanProjSpace ((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q)) =
      if q ≤ p then
        (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) • DiskBergmanSpace.monomial 2 (p - q)
      else 0 := by
  ext z hz
  rw [bergmanProjSpace_eq_bergmanProjL1Fun _ hz]
  have hcongr : bergmanProjL1Fun
      (((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q) : ℂ → ℂ)) z =
      bergmanProjL1Fun (fun w : ℂ ↦ w ^ p * star w ^ q) z := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pow_mul_star_pow p q).coeFn_toLp] with w hw
    rw [hw]
  rw [hcongr, bergmanProjL1Fun_pow_mul_star_pow p q hz]
  split_ifs with h
  · simp [hz]
  · simp

/-- `Complex.bergmanProj` applied to the $L^2$ monomial product $z^p \bar{z}^q$. -/
theorem bergmanProj_pow_mul_star_pow (p q : ℕ) :
    bergmanProj ((memLp_pow_mul_star_pow p q).toLp (fun w : ℂ ↦ w ^ p * star w ^ q)) =
      if q ≤ p then
        (((p - q + 1 : ℝ) / (p + 1 : ℝ) : ℝ) : ℂ) •
          DiskBergmanSpace.toLpTwo (DiskBergmanSpace.monomial 2 (p - q))
      else 0 := by
  rw [bergmanProj_eq_toLpTwo_bergmanProjSpace, bergmanProjSpace_pow_mul_star_pow]
  split_ifs <;> simp

end BergmanProjectionL1

end Complex

end
