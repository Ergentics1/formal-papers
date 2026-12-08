module

public import PaperLib.Analysis.Fourier.HardyComposition
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import TauCeti.Analysis.InnerProductSpace.Modulus

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Berezin Symbols, Berezin Numbers, and Berezin Norms on Reproducing Kernel Hilbert Spaces

General operator-theoretic Berezin calculus on scalar reproducing kernel Hilbert spaces
(`RKHS 𝕜 H X 𝕜`), Berezin symbol injectivity on connected analytic complex reproducing kernel
spaces (with a discrete sharpness counterexample on `EuclideanSpace ℂ (Fin 2)`), and the
realization of `TauCeti.HardySpace` as a nonvanishing analytic reproducing kernel Hilbert space
over the open unit disk.

## Main declarations

- Nonvanishing spaces and kernel properties (`RKHS`): `RKHS.IsNonvanishing`,
  `RKHS.isNonvanishing_iff`, `RKHS.nontrivial_of_isNonvanishing`,
  `RKHS.kerFun_apply_eq_smul_scalarKer`, `RKHS.isNonvanishing_iff_scalarKer_ne_zero`,
  `RKHS.scalarKer_ne_zero`, `RKHS.topologicalClosure_span_scalarKer`, `RKHS.dense_span_scalarKer`,
  `RKHS.norm_normKerFun_le_one`, `RKHS.norm_normKerFun_of_isNonvanishing`,
  `RKHS.normKerFun_ne_zero`, `RKHS.inner_normKerFun_self`,
  `RKHS.scalarKer_eq_norm_smul_normKerFun`, `RKHS.dense_span_normKerFun`,
  `RKHS.ext_of_apply_normKerFun`.
- Berezin invariants (`RKHS`): `RKHS.berezinSymbol`, `RKHS.berezinSet`, `RKHS.berezinNumber`,
  `RKHS.berezinNorm`, `RKHS.berezinSymbol_adjoint`, `RKHS.berezinSymbol_modulus_sq`,
  `RKHS.berezinSet_subset_numericalRange`, `RKHS.berezinNumber_le_numericalRadius`,
  `RKHS.berezinNumber_le_berezinNorm`, `RKHS.berezinNorm_le_opNorm`,
  `RKHS.berezinNumber_le_opNorm`, `RKHS.berezinNumber_smul`, `RKHS.berezinNorm_smul`,
  `RKHS.berezinNumber_add_le`, `RKHS.berezinNorm_add_le`, `RKHS.berezinNorm_eq_zero_iff`,
  `RKHS.berezinNumber_modulus_sq`, `RKHS.berezinNorm_eq_sqrt_berezinNumber_modulus_sq`.
- Analytic RKHS Berezin uniqueness & discrete sharpness (`RKHS`): `RKHS.IsAnalyticOn`,
  `RKHS.isAnalyticOn_iff`, `RKHS.continuous_scalarKer_of_isAnalyticOn`, `RKHS.sesquiSymbol`,
  `RKHS.analyticOnNhd_sesquiSymbol_of_isAnalyticOn`,
  `RKHS.berezinSymbol_eq_zero_iff_of_isAnalyticOn`,
  `RKHS.berezinNumber_eq_zero_iff_of_isAnalyticOn`,
  `RKHS.berezinSymbol_eq_zero_iff_ball`, `RKHS.berezinNumber_eq_zero_iff_ball`,
  `RKHS.instRKHSEuclideanSpace`, `RKHS.instIsNonvanishingEuclideanSpace`,
  `RKHS.skewRotComplexFinTwo`, `RKHS.exists_ne_zero_berezinSymbol_eq_zero_fin_two`,
  `RKHS.exists_ne_zero_berezinNumber_eq_zero_fin_two`.
- Hardy-space RKHS realization and bridges (`TauCeti.HardySpace`): `TauCeti.HardySpace.instRKHS`,
  `TauCeti.HardySpace.coe_rkhs_apply`, `TauCeti.HardySpace.instIsNonvanishing`,
  `TauCeti.HardySpace.instIsAnalyticOn`, `TauCeti.HardySpace.scalarKer_eq_reproducingKernel`,
  `TauCeti.HardySpace.normKerFun_eq_normalize_reproducingKernel`,
  `TauCeti.HardySpace.berezinSymbol_eq_berezinTransform`,
  `TauCeti.HardySpace.berezinSet_eq_berezinRange`,
  `TauCeti.HardySpace.berezinNumber_eq_berezinRadius`,
  `TauCeti.HardySpace.berezinTransform_eq_zero_iff`,
  `TauCeti.HardySpace.berezinRadius_eq_zero_iff`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Metric Set Submodule
open scoped ComplexConjugate InnerProductSpace Topology

namespace RKHS

/-! ### Scalar Reproducing Kernel Vectors and Nonvanishing Spaces -/

section Nonvanishing

/-- A scalar reproducing kernel Hilbert space `H` over `X` is *nonvanishing* if at every point
`x : X` there exists an element `f : H` with `f x ≠ 0`. -/
class IsNonvanishing (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] : Prop where
  /-- At every point `x : X`, some element of `H` takes a nonzero value. -/
  exists_apply_ne_zero (x : X) : ∃ f : H, f x ≠ 0

@[simp, grind =]
theorem isNonvanishing_iff (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜] :
    IsNonvanishing H ↔ ∀ x : X, ∃ f : H, f x ≠ 0 :=
  ⟨fun h ↦ h.exists_apply_ne_zero, fun h ↦ ⟨h⟩⟩

/-- Every nonvanishing scalar reproducing kernel space over a nonempty domain `X` is nontrivial. -/
theorem nontrivial_of_isNonvanishing (H : Type*) {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [RKHS 𝕜 H X 𝕜]
    [Nonempty X] [IsNonvanishing H] : Nontrivial H := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨f, hf⟩ := IsNonvanishing.exists_apply_ne_zero (H := H) (𝕜 := 𝕜) (X := X) x
  exact ⟨⟨f, 0, fun h ↦ hf (by simp [h])⟩⟩

end Nonvanishing

section ScalarKernel

/-- For scalar reproducing kernel spaces, `kerFun H x c = c • scalarKer H x`. -/
theorem kerFun_apply_eq_smul_scalarKer (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] (x : X) (c : 𝕜) :
    kerFun H x c = c • scalarKer H x := by
  rw [scalarKer_def, ← map_smul, smul_eq_mul, mul_one]

/-- On a complete scalar reproducing kernel space, `IsNonvanishing H` iff
`∀ x, scalarKer H x ≠ 0`. -/
theorem isNonvanishing_iff_scalarKer_ne_zero (H : Type*) {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    IsNonvanishing H ↔ ∀ x : X, scalarKer H x ≠ 0 := by
  rw [isNonvanishing_iff]
  refine ⟨fun h x hk ↦ ?_, fun h x ↦ ⟨scalarKer H x, fun hk ↦ h x ?_⟩⟩
  · obtain ⟨f, hf⟩ := h x
    exact hf (by rw [← inner_scalarKer_left, hk, inner_zero_left])
  · exact inner_self_eq_zero.mp (by rw [inner_scalarKer_left, hk])

@[simp]
theorem scalarKer_ne_zero (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] [IsNonvanishing H] (x : X) :
    scalarKer H x ≠ 0 :=
  (isNonvanishing_iff_scalarKer_ne_zero H).mp ‹_› x

/-- The closed linear span of `{scalarKer H x | x : X}` is the whole Hilbert space `H`. -/
theorem topologicalClosure_span_scalarKer (H : Type*) {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    (Submodule.span 𝕜 (Set.range (scalarKer H))).topologicalClosure = ⊤ := by
  refine orthogonal_eq_bot_iff.mp ((Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_)
  refine RKHS.ext fun x ↦ ?_
  rw [coe_zero, Pi.zero_apply, ← inner_scalarKer_left]
  refine inner_right_of_mem_orthogonal ?_ hf
  exact subset_closure (subset_span ⟨x, rfl⟩)

/-- The linear span of `{scalarKer H x | x : X}` is dense in `H`. -/
theorem dense_span_scalarKer (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    Dense (Submodule.span 𝕜 (Set.range (scalarKer H)) : Set H) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (topologicalClosure_span_scalarKer H)

/-- Every normalized reproducing kernel vector has norm at most `1`. -/
theorem norm_normKerFun_le_one (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] (x : X) :
    ‖normKerFun H x‖ ≤ 1 := by
  by_cases h : scalarKer H x = 0
  · simp [h]
  · rw [norm_normKerFun h]

/-- On a nonvanishing scalar RKHS, `‖normKerFun H x‖ = 1` for every `x : X`. -/
theorem norm_normKerFun_of_isNonvanishing (H : Type*) {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]
    [IsNonvanishing H] (x : X) : ‖normKerFun H x‖ = 1 :=
  norm_normKerFun (scalarKer_ne_zero H x)

@[simp]
theorem normKerFun_ne_zero (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] [IsNonvanishing H] (x : X) :
    normKerFun H x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_normKerFun_of_isNonvanishing]; exact one_ne_zero

/-- The inner product of a normalized reproducing kernel vector with itself is `1`. -/
theorem inner_normKerFun_self (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] [IsNonvanishing H] (x : X) :
    ⟪normKerFun H x, normKerFun H x⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_normKerFun_of_isNonvanishing, RCLike.ofReal_one, one_pow]

/-- Unconditional recovery `scalarKer H x = (‖scalarKer H x‖ : 𝕜) • normKerFun H x`. -/
theorem scalarKer_eq_norm_smul_normKerFun (H : Type*) {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] (x : X) :
    scalarKer H x = (‖scalarKer H x‖ : 𝕜) • normKerFun H x := by
  by_cases h : scalarKer H x = 0
  · simp [h]
  · have hne : (‖scalarKer H x‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    rw [normKerFun_eq_smul, smul_smul, mul_inv_cancel₀ hne, one_smul]

/-- The linear span of `{normKerFun H x | x : X}` is dense in `H`. -/
theorem dense_span_normKerFun (H : Type*) {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] :
    Dense (Submodule.span 𝕜 (Set.range (normKerFun H)) : Set H) := by
  have heq : Submodule.span 𝕜 (Set.range (normKerFun H)) =
      Submodule.span 𝕜 (Set.range (scalarKer H)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, normKerFun_eq_smul]
      exact Submodule.smul_mem _ _ (subset_span ⟨x, rfl⟩)
    · rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, scalarKer_eq_norm_smul_normKerFun]
      exact Submodule.smul_mem _ _ (subset_span ⟨x, rfl⟩)
  rw [heq]; exact dense_span_scalarKer H

/-- Two bounded linear operators on `H` agreeing on all `normKerFun H x` are equal. -/
theorem ext_of_apply_normKerFun {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜] {A B : H →L[𝕜] H}
    (h : ∀ x : X, A (normKerFun H x) = B (normKerFun H x)) : A = B := by
  refine ContinuousLinearMap.ext_on (dense_span_normKerFun H) fun v hv ↦ ?_
  obtain ⟨x, rfl⟩ := hv; exact h x

end ScalarKernel

/-! ### Berezin Symbol, Berezin Set, Berezin Number, and Berezin Norm -/

section BerezinCalculus

variable {𝕜 X H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- The *Berezin symbol* `Ã(x) = ⟪k̂_x, A k̂_x⟫_𝕜` of `A : H →L[𝕜] H`. -/
def berezinSymbol (A : H →L[𝕜] H) (x : X) : 𝕜 := ⟪normKerFun H x, A (normKerFun H x)⟫_𝕜

/-- Definitional formula `berezinSymbol A x = ⟪normKerFun H x, A (normKerFun H x)⟫_𝕜`. -/
theorem berezinSymbol_def (A : H →L[𝕜] H) (x : X) :
    berezinSymbol A x = ⟪normKerFun H x, A (normKerFun H x)⟫_𝕜 := by rfl

/-- The *Berezin set* `Ber(A) = {Ã(x) | x ∈ X}` of `A : H →L[𝕜] H`. -/
def berezinSet (A : H →L[𝕜] H) : Set 𝕜 := Set.range (berezinSymbol A)

/-- Definitional formula `berezinSet A = Set.range (berezinSymbol A)`. -/
theorem berezinSet_def (A : H →L[𝕜] H) : berezinSet A = Set.range (berezinSymbol A) := by rfl

@[simp, grind =]
theorem mem_berezinSet_iff {A : H →L[𝕜] H} {z : 𝕜} :
    z ∈ berezinSet A ↔ ∃ x : X, berezinSymbol A x = z := Set.mem_range

/-- The *Berezin number* `ber(A) = sup_{x ∈ X} ‖Ã(x)‖` of `A : H →L[𝕜] H`. -/
def berezinNumber (A : H →L[𝕜] H) : ℝ := sSup (norm '' berezinSet A)

/-- Definitional formula `berezinNumber A = sSup (norm '' berezinSet A)`. -/
theorem berezinNumber_def (A : H →L[𝕜] H) :
    berezinNumber A = sSup (norm '' berezinSet A) := by rfl

/-- The *Berezin norm* `‖A‖_{ber} = sup_{x ∈ X} ‖A k̂_x‖` of `A : H →L[𝕜] H`. -/
def berezinNorm (A : H →L[𝕜] H) : ℝ := sSup (Set.range fun x : X ↦ ‖A (normKerFun H x)‖)

/-- Definitional formula `berezinNorm A = sSup (Set.range fun x : X ↦ ‖A (normKerFun H x)‖)`. -/
theorem berezinNorm_def (A : H →L[𝕜] H) :
    berezinNorm A = sSup (Set.range fun x : X ↦ ‖A (normKerFun H x)‖) := by rfl

@[simp, grind =] theorem berezinSymbol_zero (x : X) : berezinSymbol (0 : H →L[𝕜] H) x = 0 := by
  simp [berezinSymbol_def]

@[simp, grind =] theorem berezinSymbol_one [IsNonvanishing H] (x : X) :
    berezinSymbol (1 : H →L[𝕜] H) x = 1 := by
  simp [berezinSymbol_def, ContinuousLinearMap.one_def]

@[simp, grind =] theorem berezinSymbol_id [IsNonvanishing H] (x : X) :
    berezinSymbol (ContinuousLinearMap.id 𝕜 H) x = 1 := by simp [berezinSymbol_def]

@[simp, grind =] theorem berezinSymbol_add (A B : H →L[𝕜] H) (x : X) :
    berezinSymbol (A + B) x = berezinSymbol A x + berezinSymbol B x := by
  simp [berezinSymbol_def, inner_add_right]

@[simp, grind =] theorem berezinSymbol_sub (A B : H →L[𝕜] H) (x : X) :
    berezinSymbol (A - B) x = berezinSymbol A x - berezinSymbol B x := by
  simp [berezinSymbol_def, inner_sub_right]

@[simp, grind =] theorem berezinSymbol_neg (A : H →L[𝕜] H) (x : X) :
    berezinSymbol (-A) x = -berezinSymbol A x := by simp [berezinSymbol_def]

@[simp, grind =] theorem berezinSymbol_smul (c : 𝕜) (A : H →L[𝕜] H) (x : X) :
    berezinSymbol (c • A) x = c * berezinSymbol A x := by
  simp [berezinSymbol_def, inner_smul_right]

/-- The Berezin symbol of `A.adjoint` conjugates the Berezin symbol of `A`. -/
@[simp, grind =]
theorem berezinSymbol_adjoint (A : H →L[𝕜] H) (x : X) :
    berezinSymbol A.adjoint x = starRingEnd 𝕜 (berezinSymbol A x) := by
  rw [berezinSymbol_def, berezinSymbol_def, adjoint_inner_right, inner_conj_symm]

/-- The Berezin symbol of `A.modulus ^ 2` is `‖A (normKerFun H x)‖ ^ 2` cast to `𝕜`. -/
@[simp, grind =]
theorem berezinSymbol_modulus_sq (A : H →L[𝕜] H) (x : X) :
    berezinSymbol (A.modulus ^ 2) x = ((‖A (normKerFun H x)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [berezinSymbol_def, sq, mul_apply_eq_comp, modulus_modulus_apply,
    adjoint_inner_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- Pointwise operator-norm bound `‖A (normKerFun H x)‖ ≤ ‖A‖`. -/
theorem norm_apply_normKerFun_le_opNorm (A : H →L[𝕜] H) (x : X) :
    ‖A (normKerFun H x)‖ ≤ ‖A‖ :=
  (A.le_opNorm (normKerFun H x)).trans
    (mul_le_of_le_one_right (opNorm_nonneg A) (norm_normKerFun_le_one H x))

/-- Pointwise Cauchy–Schwarz bound `‖berezinSymbol A x‖ ≤ ‖A (normKerFun H x)‖`. -/
theorem norm_berezinSymbol_le_norm_apply (A : H →L[𝕜] H) (x : X) :
    ‖berezinSymbol A x‖ ≤ ‖A (normKerFun H x)‖ := by
  rw [berezinSymbol_def]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_normKerFun_le_one H x))

/-- The range of `x ↦ ‖A (normKerFun H x)‖` is bounded above by `‖A‖`. -/
theorem bddAbove_range_norm_apply_normKerFun (A : H →L[𝕜] H) :
    BddAbove (Set.range fun x : X ↦ ‖A (normKerFun H x)‖) :=
  ⟨‖A‖, by rintro _ ⟨x, rfl⟩; exact norm_apply_normKerFun_le_opNorm A x⟩

/-- The image `norm '' berezinSet A` is bounded above by `‖A‖`. -/
theorem bddAbove_norm_image_berezinSet (A : H →L[𝕜] H) : BddAbove (norm '' berezinSet A) :=
  ⟨‖A‖, by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
           exact (norm_berezinSymbol_le_norm_apply A x).trans (norm_apply_normKerFun_le_opNorm A x)⟩

/-- Pointwise bound `‖A (normKerFun H x)‖ ≤ berezinNorm A`. -/
theorem norm_apply_normKerFun_le_berezinNorm (A : H →L[𝕜] H) (x : X) :
    ‖A (normKerFun H x)‖ ≤ berezinNorm A :=
  le_csSup (bddAbove_range_norm_apply_normKerFun A) ⟨x, rfl⟩

/-- Pointwise bound `‖berezinSymbol A x‖ ≤ berezinNumber A`. -/
theorem norm_berezinSymbol_le_berezinNumber (A : H →L[𝕜] H) (x : X) :
    ‖berezinSymbol A x‖ ≤ berezinNumber A :=
  le_csSup (bddAbove_norm_image_berezinSet A) ⟨berezinSymbol A x, ⟨x, rfl⟩, rfl⟩

/-- Nonnegativity of `berezinNumber A`. -/
theorem berezinNumber_nonneg (A : H →L[𝕜] H) : 0 ≤ berezinNumber A :=
  Real.sSup_nonneg (by rintro _ ⟨z, -, rfl⟩; exact norm_nonneg z)

/-- Nonnegativity of `berezinNorm A`. -/
theorem berezinNorm_nonneg (A : H →L[𝕜] H) : 0 ≤ berezinNorm A :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)

/-- For `0 ≤ c`, `berezinNumber A ≤ c` iff `‖berezinSymbol A x‖ ≤ c` for all `x : X`. -/
theorem berezinNumber_le_iff {A : H →L[𝕜] H} {c : ℝ} (hc : 0 ≤ c) :
    berezinNumber A ≤ c ↔ ∀ x : X, ‖berezinSymbol A x‖ ≤ c := by
  refine ⟨fun h x ↦ (norm_berezinSymbol_le_berezinNumber A x).trans h, fun h ↦ ?_⟩
  refine Real.sSup_le ?_ hc
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact h x

/-- For `0 ≤ c`, `berezinNorm A ≤ c` iff `‖A (normKerFun H x)‖ ≤ c` for all `x : X`. -/
theorem berezinNorm_le_iff {A : H →L[𝕜] H} {c : ℝ} (hc : 0 ≤ c) :
    berezinNorm A ≤ c ↔ ∀ x : X, ‖A (normKerFun H x)‖ ≤ c := by
  refine ⟨fun h x ↦ (norm_apply_normKerFun_le_berezinNorm A x).trans h, fun h ↦ ?_⟩
  refine Real.sSup_le ?_ hc
  rintro _ ⟨x, rfl⟩; exact h x

/-- On a nonvanishing scalar RKHS, `berezinSet A ⊆ A.numericalRange`. -/
theorem berezinSet_subset_numericalRange [IsNonvanishing H] (A : H →L[𝕜] H) :
    berezinSet A ⊆ A.numericalRange := by
  rintro _ ⟨x, rfl⟩
  exact A.inner_apply_self_mem_numericalRange (norm_normKerFun_of_isNonvanishing H x)

/-- The Berezin number is bounded above by the numerical radius: `berezinNumber A ≤ w(A)`. -/
theorem berezinNumber_le_numericalRadius (A : H →L[𝕜] H) :
    berezinNumber A ≤ A.numericalRadius := by
  rw [berezinNumber_le_iff A.numericalRadius_nonneg]
  intro x
  have hsq : ‖normKerFun H x‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (normKerFun H x), norm_normKerFun_le_one H x]
  exact (A.norm_inner_apply_self_le_numericalRadius (normKerFun H x)).trans
    (mul_le_of_le_one_right A.numericalRadius_nonneg hsq)

/-- The Berezin number is bounded above by the Berezin norm: `berezinNumber A ≤ berezinNorm A`. -/
theorem berezinNumber_le_berezinNorm (A : H →L[𝕜] H) :
    berezinNumber A ≤ berezinNorm A := by
  rw [berezinNumber_le_iff (berezinNorm_nonneg A)]
  intro x
  exact (norm_berezinSymbol_le_norm_apply A x).trans (norm_apply_normKerFun_le_berezinNorm A x)

/-- The Berezin norm is bounded above by the operator norm: `berezinNorm A ≤ ‖A‖`. -/
theorem berezinNorm_le_opNorm (A : H →L[𝕜] H) : berezinNorm A ≤ ‖A‖ :=
  (berezinNorm_le_iff (opNorm_nonneg A)).mpr (norm_apply_normKerFun_le_opNorm A)

/-- The Berezin number is bounded above by the operator norm: `berezinNumber A ≤ ‖A‖`. -/
theorem berezinNumber_le_opNorm (A : H →L[𝕜] H) : berezinNumber A ≤ ‖A‖ :=
  (berezinNumber_le_berezinNorm A).trans (berezinNorm_le_opNorm A)

@[simp] theorem berezinNumber_zero : berezinNumber (0 : H →L[𝕜] H) = 0 :=
  le_antisymm ((berezinNumber_le_opNorm 0).trans (by simp)) (berezinNumber_nonneg 0)

@[simp] theorem berezinNorm_zero : berezinNorm (0 : H →L[𝕜] H) = 0 :=
  le_antisymm ((berezinNorm_le_opNorm 0).trans (by simp)) (berezinNorm_nonneg 0)

@[simp] theorem berezinNumber_one [Nonempty X] [IsNonvanishing H] :
    berezinNumber (1 : H →L[𝕜] H) = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm ((berezinNumber_le_iff zero_le_one).mpr fun x ↦ by simp) ?_
  simpa using norm_berezinSymbol_le_berezinNumber (1 : H →L[𝕜] H) x₀

@[simp] theorem berezinNorm_one [Nonempty X] [IsNonvanishing H] :
    berezinNorm (1 : H →L[𝕜] H) = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine le_antisymm ((berezinNorm_le_iff zero_le_one).mpr fun x ↦ by simp) ?_
  simpa using norm_apply_normKerFun_le_berezinNorm (1 : H →L[𝕜] H) x₀

@[simp] theorem berezinNumber_id [Nonempty X] [IsNonvanishing H] :
    berezinNumber (ContinuousLinearMap.id 𝕜 H) = 1 := berezinNumber_one

@[simp] theorem berezinNorm_id [Nonempty X] [IsNonvanishing H] :
    berezinNorm (ContinuousLinearMap.id 𝕜 H) = 1 := berezinNorm_one

omit [CompleteSpace H] in
private lemma smul_homog {φ : (H →L[𝕜] H) → ℝ} (h0 : ∀ A, 0 ≤ φ A)
    (hle : ∀ (a : 𝕜) (S : H →L[𝕜] H), φ (a • S) ≤ ‖a‖ * φ S)
    (c : 𝕜) (A : H →L[𝕜] H) : φ (c • A) = ‖c‖ * φ A := by
  refine le_antisymm (hle c A) ?_
  by_cases hc : c = 0
  · simp [hc, le_antisymm (by simpa [hc] using hle 0 A) (h0 0)]
  · have hinv := hle c⁻¹ (c • A)
    rw [inv_smul_smul₀ hc, norm_inv] at hinv
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp hinv

/-- Absolute homogeneity of the Berezin number: `berezinNumber (c • A) = ‖c‖ * berezinNumber A`. -/
theorem berezinNumber_smul (c : 𝕜) (A : H →L[𝕜] H) :
    berezinNumber (c • A) = ‖c‖ * berezinNumber A :=
  smul_homog berezinNumber_nonneg (fun a S ↦ by
    rw [berezinNumber_le_iff (mul_nonneg (norm_nonneg a) (berezinNumber_nonneg S))]
    intro x; rw [berezinSymbol_smul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_berezinSymbol_le_berezinNumber S x) (norm_nonneg a)) c A

/-- Absolute homogeneity of the Berezin norm: `berezinNorm (c • A) = ‖c‖ * berezinNorm A`. -/
theorem berezinNorm_smul (c : 𝕜) (A : H →L[𝕜] H) :
    berezinNorm (c • A) = ‖c‖ * berezinNorm A :=
  smul_homog berezinNorm_nonneg (fun a S ↦ by
    rw [berezinNorm_le_iff (mul_nonneg (norm_nonneg a) (berezinNorm_nonneg S))]
    intro x; rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_apply_normKerFun_le_berezinNorm S x) (norm_nonneg a)) c A

@[simp] theorem berezinNumber_neg (A : H →L[𝕜] H) : berezinNumber (-A) = berezinNumber A := by
  rw [← neg_one_smul 𝕜 A, berezinNumber_smul, norm_neg, norm_one, one_mul]

@[simp] theorem berezinNorm_neg (A : H →L[𝕜] H) : berezinNorm (-A) = berezinNorm A := by
  rw [← neg_one_smul 𝕜 A, berezinNorm_smul, norm_neg, norm_one, one_mul]

@[simp] theorem berezinNumber_adjoint (A : H →L[𝕜] H) :
    berezinNumber A.adjoint = berezinNumber A := by
  refine le_antisymm
    ((berezinNumber_le_iff (berezinNumber_nonneg A)).mpr fun x ↦ by
      simpa using norm_berezinSymbol_le_berezinNumber A x)
    ((berezinNumber_le_iff (berezinNumber_nonneg A.adjoint)).mpr fun x ↦ by
      simpa using norm_berezinSymbol_le_berezinNumber A.adjoint x)

/-- Triangle inequality for `berezinNumber`. -/
theorem berezinNumber_add_le (A B : H →L[𝕜] H) :
    berezinNumber (A + B) ≤ berezinNumber A + berezinNumber B := by
  rw [berezinNumber_le_iff (add_nonneg (berezinNumber_nonneg A) (berezinNumber_nonneg B))]
  intro x; rw [berezinSymbol_add]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_berezinSymbol_le_berezinNumber A x) (norm_berezinSymbol_le_berezinNumber B x))

/-- Triangle inequality for `berezinNorm`. -/
theorem berezinNorm_add_le (A B : H →L[𝕜] H) :
    berezinNorm (A + B) ≤ berezinNorm A + berezinNorm B := by
  rw [berezinNorm_le_iff (add_nonneg (berezinNorm_nonneg A) (berezinNorm_nonneg B))]
  intro x; rw [add_apply]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_apply_normKerFun_le_berezinNorm A x)
      (norm_apply_normKerFun_le_berezinNorm B x))

/-- Subadditivity of `berezinNumber` on differences. -/
theorem berezinNumber_sub_le (A B : H →L[𝕜] H) :
    berezinNumber (A - B) ≤ berezinNumber A + berezinNumber B := by
  simpa [sub_eq_add_neg] using berezinNumber_add_le A (-B)

/-- Subadditivity of `berezinNorm` on differences. -/
theorem berezinNorm_sub_le (A B : H →L[𝕜] H) :
    berezinNorm (A - B) ≤ berezinNorm A + berezinNorm B := by
  simpa [sub_eq_add_neg] using berezinNorm_add_le A (-B)

/-- Faithfulness of the Berezin norm: `berezinNorm A = 0 ↔ A = 0`. -/
@[simp] theorem berezinNorm_eq_zero_iff (A : H →L[𝕜] H) : berezinNorm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ext_of_apply_normKerFun fun x ↦ ?_, fun h ↦ by simp [h]⟩
  rw [zero_apply, ← norm_le_zero_iff]
  exact (norm_apply_normKerFun_le_berezinNorm A x).trans h.le

/-- Modulus-square identity `berezinNumber (|A|²) = berezinNorm A ^ 2`. -/
theorem berezinNumber_modulus_sq (A : H →L[𝕜] H) :
    berezinNumber (A.modulus ^ 2) = berezinNorm A ^ 2 := by
  refine le_antisymm ?_ ?_
  · rw [berezinNumber_le_iff (sq_nonneg _)]
    intro x
    rw [berezinSymbol_modulus_sq, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_normKerFun_le_berezinNorm A x) 2
  · have hle : berezinNorm A ≤ √(berezinNumber (A.modulus ^ 2)) := by
      rw [berezinNorm_le_iff (Real.sqrt_nonneg _)]
      intro x
      rw [← Real.sqrt_sq (norm_nonneg (A (normKerFun H x)))]
      refine Real.sqrt_le_sqrt ?_
      have hb := norm_berezinSymbol_le_berezinNumber (A.modulus ^ 2) x
      rwa [berezinSymbol_modulus_sq, RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg _)] at hb
    have hsq := pow_le_pow_left₀ (berezinNorm_nonneg A) hle 2
    rwa [Real.sq_sqrt (berezinNumber_nonneg _)] at hsq

/-- Modulus-square representation `berezinNorm A = √(berezinNumber (|A|²))`. -/
theorem berezinNorm_eq_sqrt_berezinNumber_modulus_sq (A : H →L[𝕜] H) :
    berezinNorm A = √(berezinNumber (A.modulus ^ 2)) := by
  rw [berezinNumber_modulus_sq, Real.sqrt_sq (berezinNorm_nonneg A)]

end BerezinCalculus

/-! ### Analytic Reproducing Kernel Hilbert Spaces and Berezin Uniqueness -/

section AnalyticRKHS

/-- A complex scalar reproducing kernel Hilbert space `H` over `U : Set ℂ` is *analytic on `U`*
if every `f : H` extends to a function `g : ℂ → ℂ` complex differentiable on `U`. -/
class IsAnalyticOn (H : Type*) {U : Set ℂ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H U ℂ] : Prop where
  /-- Every `f : H` agrees on `U` with a function complex differentiable on `U`. -/
  exists_differentiableOn (f : H) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, g z = f z

@[simp, grind =]
theorem isAnalyticOn_iff (H : Type*) {U : Set ℂ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H U ℂ] :
    IsAnalyticOn H ↔ ∀ f : H, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z : U, g z = f z :=
  ⟨fun h ↦ h.exists_differentiableOn, fun h ↦ ⟨h⟩⟩

private def extendZero {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H U ℂ] (f : H) (z : ℂ) : ℂ := by
  classical exact if hz : z ∈ U then f ⟨z, hz⟩ else 0

private lemma extendZero_apply_of_mem {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H U ℂ] (f : H) {z : ℂ} (hz : z ∈ U) :
    extendZero f z = f ⟨z, hz⟩ := by classical rw [extendZero, dite_eq_left hz]

private lemma differentiableOn_extendZero {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [RKHS ℂ H U ℂ] [IsAnalyticOn H] (f : H) :
    DifferentiableOn ℂ (extendZero f) U := by
  obtain ⟨g, hg, hgf⟩ := IsAnalyticOn.exists_differentiableOn (H := H) (U := U) f
  exact hg.congr fun z hz ↦ (extendZero_apply_of_mem f hz).trans (hgf ⟨z, hz⟩).symm

/-- On a complete analytic complex RKHS `H` over an open set `U ⊆ ℂ`, `z ↦ scalarKer H z` is
continuous on `U`. -/
theorem continuous_scalarKer_of_isAnalyticOn (H : Type*) {U : Set ℂ} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ] [IsAnalyticOn H]
    (hU : IsOpen U) : Continuous (scalarKer H) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU z₀.1 z₀.2
  set R : ℝ := r / 3
  have hR_pos : 0 < R := by positivity
  have h2R_sub : closedBall z₀.1 (2 * R) ⊆ U :=
    (closedBall_subset_ball (by dsimp [R]; linarith)).trans hr_sub
  have hBS : ∀ f : H, ∃ M : ℝ, ∀ ζ : closedBall z₀.1 (2 * R),
      ‖eval H ⟨ζ.1, h2R_sub ζ.2⟩ f‖ ≤ M := fun f ↦ by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀.1 (2 * R)).exists_bound_of_continuousOn
      ((differentiableOn_extendZero f).continuousOn.mono h2R_sub)
    exact ⟨M, fun ζ ↦ by
      simpa [eval_apply, extendZero_apply_of_mem f (h2R_sub ζ.2)] using hM ζ.1 ζ.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hBS
  set C₀ : ℝ := max C 0
  have heval_le : ∀ ζ ∈ closedBall z₀.1 (2 * R), ∀ hζ : ζ ∈ U, ‖eval H ⟨ζ, hζ⟩‖ ≤ C₀ :=
    fun ζ hζ _ ↦ (hC ⟨ζ, hζ⟩).trans (le_max_left C 0)
  have hderiv_le : ∀ (f : H), ∀ w ∈ closedBall z₀.1 R,
      ‖deriv (extendZero f) w‖ ≤ C₀ * ‖f‖ / R := fun f w hw ↦ by
    have hw_sub : closedBall w R ⊆ closedBall z₀.1 (2 * R) := fun ζ hζ ↦ by
      rw [mem_closedBall] at hw hζ ⊢; linarith [dist_triangle ζ w z₀.1]
    have hd : DiffContOnCl ℂ (extendZero f) (ball w R) :=
      ((differentiableOn_extendZero f).mono
        (closure_ball_subset_closedBall.trans (hw_sub.trans h2R_sub))).diffContOnCl
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hd fun ζ hζ ↦ ?_
    have hζ2R : ζ ∈ closedBall z₀.1 (2 * R) := hw_sub (sphere_subset_closedBall hζ)
    rw [extendZero_apply_of_mem f (h2R_sub hζ2R), ← eval_apply]
    exact ((eval H ⟨ζ, h2R_sub hζ2R⟩).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (heval_le ζ hζ2R (h2R_sub hζ2R)) (norm_nonneg f))
  have hlip : ∀ z : U, z.1 ∈ ball z₀.1 R →
      ‖scalarKer H z - scalarKer H z₀‖ ≤ C₀ / R * ‖z.1 - z₀.1‖ := fun z hz ↦ by
    set f : H := scalarKer H z - scalarKer H z₀
    have hR2R : ball z₀.1 R ⊆ closedBall z₀.1 (2 * R) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hmvt := (convex_ball z₀.1 R).norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (f := extendZero f) (C := C₀ * ‖f‖ / R)
      (fun w hw ↦ (differentiableOn_extendZero f).differentiableAt
        (hU.mem_nhds (h2R_sub (hR2R hw))))
      (fun w hw ↦ hderiv_le f w (ball_subset_closedBall hw)) (mem_ball_self hR_pos) hz
    rw [extendZero_apply_of_mem f z.2, extendZero_apply_of_mem f z₀.2, ← inner_scalarKer_left,
      ← inner_scalarKer_left, ← inner_sub_left,
      show scalarKer H z - scalarKer H z₀ = f from rfl,
      inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
      abs_of_nonneg (sq_nonneg ‖f‖)] at hmvt
    by_cases hf0 : ‖f‖ = 0
    · rw [hf0]; exact mul_nonneg (div_nonneg (le_max_right C 0) hR_pos.le) (norm_nonneg _)
    · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
      have hrew : C₀ * ‖f‖ / R * ‖z.1 - z₀.1‖ = (C₀ / R * ‖z.1 - z₀.1‖) * ‖f‖ := by ring
      rw [sq, hrew] at hmvt
      exact le_of_mul_le_mul_right hmvt hf_pos
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun z : U ↦ C₀ / R * ‖z.1 - z₀.1‖) (𝓝 z₀) (𝓝 0) := by
    have hcont : Continuous (fun z : U ↦ C₀ / R * ‖z.1 - z₀.1‖) := by fun_prop
    have h0 : C₀ / R * ‖z₀.1 - z₀.1‖ = 0 := by simp
    simpa [h0] using hcont.tendsto z₀
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (ball_mem_nhds z₀.1 hR_pos)] with z hz
  exact hlip z hz

/-- The sesquiholomorphic Berezin pairing `Φ_A(z, w) = ⟪k_z, A k_{star w}⟫_ℂ` on
`U ×ˢ (star ⁻¹' U)`, extended by `0` outside. -/
def sesquiSymbol {U : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H U ℂ] (A : H →L[ℂ] H) (p : ℂ × ℂ) : ℂ := by
  classical
  exact if hp : p ∈ U ×ˢ (star ⁻¹' U) then
    ⟪scalarKer H ⟨p.1, hp.1⟩, A (scalarKer H ⟨star p.2, hp.2⟩)⟫_ℂ
  else 0

/-- Definitional formula for `RKHS.sesquiSymbol`. -/
theorem sesquiSymbol_def {U : Set ℂ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [RKHS ℂ H U ℂ] (A : H →L[ℂ] H) (p : ℂ × ℂ) :
    sesquiSymbol A p = by
      classical
      exact if hp : p ∈ U ×ˢ (star ⁻¹' U) then
        ⟪scalarKer H ⟨p.1, hp.1⟩, A (scalarKer H ⟨star p.2, hp.2⟩)⟫_ℂ
      else 0 := by rw [sesquiSymbol]

/-- Evaluation of `sesquiSymbol A` on `U ×ˢ (star ⁻¹' U)`. -/
@[grind =]
theorem sesquiSymbol_apply_of_mem {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ] (A : H →L[ℂ] H)
    {p : ℂ × ℂ} (hp : p ∈ U ×ˢ (star ⁻¹' U)) :
    sesquiSymbol A p = ⟪scalarKer H ⟨p.1, hp.1⟩, A (scalarKer H ⟨star p.2, hp.2⟩)⟫_ℂ := by
  classical rw [sesquiSymbol, dite_eq_left hp]

/-- Evaluation of `sesquiSymbol A` outside `U ×ˢ (star ⁻¹' U)`. -/
theorem sesquiSymbol_apply_of_notMem {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ] (A : H →L[ℂ] H)
    {p : ℂ × ℂ} (hp : p ∉ U ×ˢ (star ⁻¹' U)) :
    sesquiSymbol A p = 0 := by classical rw [sesquiSymbol, dite_eq_right hp]

/-- Along `(z, star z)` (`z ∈ U`), `sesquiSymbol A` equals
`‖scalarKer H z‖ ^ 2 * berezinSymbol A z`. -/
theorem sesquiSymbol_conj_diag {U : Set ℂ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ] (A : H →L[ℂ] H) (z : U) :
    sesquiSymbol A (z.1, star z.1) = ((‖scalarKer H z‖ ^ 2 : ℝ) : ℂ) * berezinSymbol A z := by
  have hp : (z.1, star z.1) ∈ U ×ˢ (star ⁻¹' U) := ⟨z.2, by simp⟩
  have hsub : (⟨star (star z.1), hp.2⟩ : U) = z := Subtype.ext (star_star z.1)
  rw [sesquiSymbol_apply_of_mem A hp, hsub]
  conv_lhs => rw [scalarKer_eq_norm_smul_normKerFun H z]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← berezinSymbol_def,
    Complex.ofReal_pow]
  simp [mul_assoc, sq]

private def prodEquivFinTwo : (ℂ × ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (fun _ ↦ ContinuousLinearMap.snd ℂ ℂ ℂ)))
    ((ContinuousLinearMap.proj (0 : Fin 2)).prod (ContinuousLinearMap.proj (1 : Fin 2)))
    (fun p ↦ by ext <;> rfl)
    (fun q ↦ by ext i; refine Fin.cases rfl (fun j ↦ ?_) i; rw [Fin.eq_zero j]; rfl)

/-- **Joint analyticity of the sesquiholomorphic Berezin pairing**: on an open set `U ⊆ ℂ`,
`sesquiSymbol A` is jointly complex-analytic on `U ×ˢ (star ⁻¹' U)`. -/
theorem analyticOnNhd_sesquiSymbol_of_isAnalyticOn {U : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ]
    [IsAnalyticOn H] (hU : IsOpen U) (A : H →L[ℂ] H) :
    AnalyticOnNhd ℂ (sesquiSymbol A) (U ×ˢ (star ⁻¹' U)) := by
  set V : Set (ℂ × ℂ) := U ×ˢ (star ⁻¹' U)
  have hV_open : IsOpen V := hU.prod (hU.preimage continuous_star)
  have hker_cont : Continuous (scalarKer H) := continuous_scalarKer_of_isAnalyticOn H hU
  have hcont : ContinuousOn (sesquiSymbol A) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : V.domRestrict (sesquiSymbol A) = fun p : V ↦
        ⟪scalarKer H ⟨p.1.1, p.2.1⟩, A (scalarKer H ⟨star p.1.2, p.2.2⟩)⟫_ℂ :=
      funext fun p ↦ sesquiSymbol_apply_of_mem A p.2
    rw [hfun]
    have hc1 : Continuous (fun p : V ↦ scalarKer H ⟨p.1.1, p.2.1⟩) :=
      hker_cont.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    have hc2 : Continuous (fun p : V ↦ scalarKer H ⟨star p.1.2, p.2.2⟩) :=
      hker_cont.comp ((continuous_star.comp
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact hc1.inner (A.continuous.comp hc2)
  have hd_fst : ∀ p ∈ V, DifferentiableAt ℂ (fun x ↦ sesquiSymbol A (x, p.2)) p.1 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    set f₁ : H := A (scalarKer H ⟨star w, hw⟩)
    refine ((differentiableOn_extendZero f₁).differentiableAt
      (hU.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hz] with x hx
    rw [sesquiSymbol_apply_of_mem A (⟨hx, hw⟩ : (x, w) ∈ V), inner_scalarKer_left,
      extendZero_apply_of_mem f₁ hx]
  have hd_snd : ∀ p ∈ V, DifferentiableAt ℂ (fun y ↦ sesquiSymbol A (p.1, y)) p.2 := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    set f₂ : H := A.adjoint (scalarKer H ⟨z, hz⟩)
    have hana : AnalyticAt ℂ (extendZero f₂) (star w) :=
      ((differentiableOn_extendZero f₂).analyticOnNhd hU) (star w) hw
    refine (show AnalyticAt ℂ (star ∘ extendZero f₂ ∘ star) w by
      simpa using hana.star_star).differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage continuous_star).mem_nhds hw] with y hy
    change sesquiSymbol A (z, y) = star (extendZero f₂ (star y))
    have hzy : (z, y) ∈ U ×ˢ (star ⁻¹' U) := ⟨hz, hy⟩
    have hy' : star y ∈ U := hy
    rw [sesquiSymbol_apply_of_mem A hzy, ← adjoint_inner_left]
    change ⟪f₂, scalarKer H ⟨star y, hy'⟩⟫_ℂ = star (extendZero f₂ (star y))
    rw [inner_scalarKer_right, extendZero_apply_of_mem f₂ hy']; rfl
  set s₂ : Set (Fin 2 → ℂ) := prodEquivFinTwo.symm ⁻¹' V
  have hcont₂ : ContinuousOn (sesquiSymbol A ∘ prodEquivFinTwo.symm) s₂ :=
    hcont.comp prodEquivFinTwo.symm.continuous.continuousOn (mapsTo_preimage _ _)
  have hosgood : AnalyticOnNhd ℂ (sesquiSymbol A ∘ prodEquivFinTwo.symm) s₂ := by
    refine hcont₂.analyticOnNhd_of_differentiableAt_update
      (hV_open.preimage prodEquivFinTwo.symm.continuous) fun q hq i ↦ ?_
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hfn : (fun x ↦ (sesquiSymbol A ∘ prodEquivFinTwo.symm) (Function.update q 0 x)) =
          fun x ↦ sesquiSymbol A (x, (prodEquivFinTwo.symm q).2) := by
        ext x; simp [prodEquivFinTwo]
      rw [hfn]; exact hd_fst (prodEquivFinTwo.symm q) hq
    · rw [Fin.eq_zero j]
      have hfn : (fun x ↦ (sesquiSymbol A ∘ prodEquivFinTwo.symm) (Function.update q 1 x)) =
          fun x ↦ sesquiSymbol A ((prodEquivFinTwo.symm q).1, x) := by
        ext x; simp [prodEquivFinTwo]
      change DifferentiableAt ℂ
        (fun x ↦ (sesquiSymbol A ∘ prodEquivFinTwo.symm) (Function.update q 1 x)) (q 1)
      rw [hfn]; exact hd_snd (prodEquivFinTwo.symm q) hq
  intro p hp
  have hp₂ : prodEquivFinTwo p ∈ s₂ := by simpa [s₂] using hp
  simpa [Function.comp_def] using
    (hosgood (prodEquivFinTwo p) hp₂).comp (prodEquivFinTwo.analyticAt p)

private lemma frequently_ofReal_nhdsNE_zero {P : ℂ → Prop} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : ℝ, |s| < δ → P s) : ∃ᶠ u in 𝓝[≠] (0 : ℂ), P u := by
  rw [frequently_nhdsWithin_iff, frequently_nhds_iff]
  intro W hW0 hW_open
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW_open 0 hW0
  set s : ℝ := min (δ / 2) (ε / 2)
  have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  refine ⟨(s : ℂ), hball ?_, h s ?_, Complex.ofReal_ne_zero.mpr hs_pos.ne'⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  · rw [abs_of_pos hs_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-- **Berezin uniqueness theorem for analytic RKHS**: if `U ⊆ ℂ` is open and preconnected and `H`
is a complete analytic complex RKHS over `U`, then `berezinSymbol A = 0 ↔ A = 0`. -/
theorem berezinSymbol_eq_zero_iff_of_isAnalyticOn {U : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ]
    [IsAnalyticOn H] (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (A : H →L[ℂ] H) :
    berezinSymbol A = 0 ↔ A = 0 := by
  refine ⟨fun hA ↦ ?_, fun h0 ↦ by ext z; simp [h0]⟩
  by_cases hU_ne : U.Nonempty
  · obtain ⟨z₀, hz₀⟩ := hU_ne
    set V : Set (ℂ × ℂ) := U ×ˢ (star ⁻¹' U)
    have hV_open : IsOpen V := hU_open.prod (hU_open.preimage continuous_star)
    have hstarU : star ⁻¹' U = Complex.conjCLE '' U := by
      ext w; simp only [mem_preimage, RCLike.star_def, mem_image, Complex.conjCLE_apply]
      exact ⟨fun hw ↦ ⟨starRingEnd ℂ w, hw, Complex.conj_conj w⟩,
        fun ⟨u, hu, hwu⟩ ↦ by rw [← hwu]; simpa using hu⟩
    have hV_conn : IsPreconnected V :=
      hU_conn.prod (hstarU ▸ hU_conn.image _ Complex.conjCLE.continuous.continuousOn)
    have hana : AnalyticOnNhd ℂ (sesquiSymbol A) V :=
      analyticOnNhd_sesquiSymbol_of_isAnalyticOn hU_open A
    have hdiag : ∀ z : U, sesquiSymbol A (z.1, star z.1) = 0 := fun z ↦ by
      rw [sesquiSymbol_conj_diag, congrFun hA z, Pi.zero_apply, mul_zero]
    let Ψ : ℂ × ℂ → ℂ × ℂ := fun q ↦
      (z₀ + q.1 + Complex.I * q.2, star z₀ + q.1 - Complex.I * q.2)
    let Ψ_inv : ℂ × ℂ → ℂ × ℂ := fun p ↦
      (((p.1 - z₀) + (p.2 - star z₀)) / 2, -Complex.I * ((p.1 - z₀) - (p.2 - star z₀)) / 2)
    have hΨ_ana : ∀ q : ℂ × ℂ, AnalyticAt ℂ Ψ q := fun q ↦
      ((analyticAt_const.add analyticAt_fst).add (analyticAt_const.mul analyticAt_snd)).prod
        ((analyticAt_const.add analyticAt_fst).sub (analyticAt_const.mul analyticAt_snd))
    have hΨ0 : Ψ (0, 0) ∈ V := ⟨by simpa [Ψ] using hz₀, by simpa [Ψ] using hz₀⟩
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp
      ((hΨ_ana (0, 0)).continuousAt.preimage_mem_nhds (hV_open.mem_nhds hΨ0))
    have hprod_sub : ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ ⊆ Ψ ⁻¹' V := fun q hq ↦ by
      apply hball_sub; change dist q (0, 0) < δ; rwa [Prod.dist_eq, max_lt_iff]
    have hG_ana : ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ,
        AnalyticAt ℂ (sesquiSymbol A ∘ Ψ) (u, v) := fun u hu v hv ↦
      (hana (Ψ (u, v)) (hprod_sub ⟨hu, hv⟩)).comp (hΨ_ana (u, v))
    have hG_real : ∀ s : ℝ, |s| < δ → ∀ t : ℝ, |t| < δ →
        (sesquiSymbol A ∘ Ψ) (s, t) = 0 := fun s hs t ht ↦ by
      have hs_b : (s : ℂ) ∈ ball (0 : ℂ) δ := by
        simpa [mem_ball_zero_iff, Complex.norm_real] using hs
      have ht_b : (t : ℂ) ∈ ball (0 : ℂ) δ := by
        simpa [mem_ball_zero_iff, Complex.norm_real] using ht
      have hmem := hprod_sub (⟨hs_b, ht_b⟩ : ((s : ℂ), (t : ℂ)) ∈ ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ)
      have hconj : star (z₀ + (s : ℂ) + Complex.I * (t : ℂ)) =
          star z₀ + (s : ℂ) - Complex.I * (t : ℂ) := by simp [sub_eq_add_neg]
      change sesquiSymbol A (z₀ + s + Complex.I * t, star z₀ + s - Complex.I * t) = 0
      rw [← hconj]; exact hdiag ⟨z₀ + s + Complex.I * t, hmem.1⟩
    have hB_conn : IsPreconnected (ball (0 : ℂ) δ) := (convex_ball 0 δ).isPreconnected
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
    have hG_slice1 : ∀ t : ℝ, |t| < δ → ∀ u ∈ ball (0 : ℂ) δ,
        (sesquiSymbol A ∘ Ψ) (u, t) = 0 := fun t ht u hu ↦ by
      have ht_b : (t : ℂ) ∈ ball (0 : ℂ) δ := by
        simpa [mem_ball_zero_iff, Complex.norm_real] using ht
      have hslice_ana : AnalyticOnNhd ℂ (fun w ↦ (sesquiSymbol A ∘ Ψ) (w, (t : ℂ))) (ball 0 δ) :=
        fun w hw ↦ AnalyticAt.comp (g := sesquiSymbol A ∘ Ψ) (f := fun x ↦ (x, (t : ℂ)))
          (hG_ana w hw (t : ℂ) ht_b) (analyticAt_id.prod (analyticAt_const (v := (t : ℂ))))
      exact hslice_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hB_conn h0_mem
        (frequently_ofReal_nhdsNE_zero hδ fun s hs ↦ hG_real s hs t ht) hu
    have hG_zero : ∀ u ∈ ball (0 : ℂ) δ, ∀ v ∈ ball (0 : ℂ) δ,
        (sesquiSymbol A ∘ Ψ) (u, v) = 0 := fun u hu v hv ↦ by
      have hslice_ana : AnalyticOnNhd ℂ (fun w ↦ (sesquiSymbol A ∘ Ψ) (u, w)) (ball 0 δ) :=
        fun w hw ↦ AnalyticAt.comp (g := sesquiSymbol A ∘ Ψ) (f := fun x ↦ (u, x))
          (hG_ana u hu w hw) ((analyticAt_const (v := u)).prod analyticAt_id)
      exact hslice_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero hB_conn h0_mem
        (frequently_ofReal_nhdsNE_zero hδ fun t ht ↦ hG_slice1 t ht u hu) hv
    have hΨ_left_inv : ∀ p : ℂ × ℂ, Ψ (Ψ_inv p) = p := fun p ↦ by
      ext <;> simp only [Ψ, Ψ_inv] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have hev0 : sesquiSymbol A =ᶠ[𝓝 (z₀, star z₀)] 0 := by
      have hΨ_inv0 : Ψ_inv (z₀, star z₀) ∈ ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) δ := by
        simp [Ψ_inv, h0_mem]
      filter_upwards [(by fun_prop : Continuous Ψ_inv).continuousAt.preimage_mem_nhds
        ((isOpen_ball.prod isOpen_ball).mem_nhds hΨ_inv0)] with p hp
      rw [← hΨ_left_inv p]; exact hG_zero (Ψ_inv p).1 hp.1 (Ψ_inv p).2 hp.2
    have hall_zero : EqOn (sesquiSymbol A) 0 V :=
      hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn ⟨hz₀, by simp [hz₀]⟩ hev0
    have hA_ker : ∀ w : U, A (scalarKer H w) = 0 := fun w ↦ by
      refine RKHS.ext fun z ↦ ?_
      have hp : (z.1, star w.1) ∈ V := ⟨z.2, by simp⟩
      have hsub : (⟨star (star w.1), hp.2⟩ : U) = w := Subtype.ext (star_star w.1)
      have hz0 := hall_zero hp
      rw [sesquiSymbol_apply_of_mem A hp, hsub, inner_scalarKer_left] at hz0; simpa using hz0
    exact ext_of_apply_normKerFun fun w ↦ by
      rw [normKerFun_eq_smul, map_smul, hA_ker w, smul_zero, zero_apply]
  · rw [Set.not_nonempty_iff_eq_empty] at hU_ne
    refine ContinuousLinearMap.ext fun f ↦ RKHS.ext fun z ↦ False.elim ?_
    exact (Set.eq_empty_iff_forall_notMem.mp hU_ne) z.1 z.2

/-- **Berezin number faithfulness on analytic RKHS**: if `U ⊆ ℂ` is open and preconnected and `H`
is a complete analytic complex RKHS over `U`, then `berezinNumber A = 0 ↔ A = 0`. -/
theorem berezinNumber_eq_zero_iff_of_isAnalyticOn {U : Set ℂ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H U ℂ]
    [IsAnalyticOn H] (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (A : H →L[ℂ] H) :
    berezinNumber A = 0 ↔ A = 0 := by
  rw [← berezinSymbol_eq_zero_iff_of_isAnalyticOn hU_open hU_conn A]
  refine ⟨fun h ↦ funext fun z ↦ norm_le_zero_iff.mp
    ((norm_berezinSymbol_le_berezinNumber A z).trans h.le), fun h ↦ ?_⟩
  refine le_antisymm ((berezinNumber_le_iff le_rfl).mpr fun z ↦ ?_) (berezinNumber_nonneg A)
  simp [congrFun h z]

/-- On any complete analytic complex RKHS over `Metric.ball (0 : ℂ) 1`,
`berezinSymbol A = 0 ↔ A = 0`. -/
@[simp] theorem berezinSymbol_eq_zero_iff_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H (ball (0 : ℂ) 1) ℂ] [IsAnalyticOn H]
    (A : H →L[ℂ] H) : berezinSymbol A = 0 ↔ A = 0 :=
  berezinSymbol_eq_zero_iff_of_isAnalyticOn isOpen_ball (convex_ball 0 1).isPreconnected A

/-- On any complete analytic complex RKHS over `Metric.ball (0 : ℂ) 1`,
`berezinNumber A = 0 ↔ A = 0`. -/
@[simp] theorem berezinNumber_eq_zero_iff_ball {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H (ball (0 : ℂ) 1) ℂ] [IsAnalyticOn H]
    (A : H →L[ℂ] H) : berezinNumber A = 0 ↔ A = 0 :=
  berezinNumber_eq_zero_iff_of_isAnalyticOn isOpen_ball (convex_ball 0 1).isPreconnected A

end AnalyticRKHS

/-! ### Finite-Dimensional Euclidean RKHS Instance and Discrete Sharpness Counterexample -/

section DiscreteCounterexample

/-- Coordinate evaluation realizes `EuclideanSpace 𝕜 (Fin n)` as a scalar RKHS over `Fin n`. -/
scoped instance instRKHSEuclideanSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    RKHS 𝕜 (EuclideanSpace 𝕜 (Fin n)) (Fin n) 𝕜 where
  coeCLM := (EuclideanSpace.equiv (Fin n) 𝕜 : EuclideanSpace 𝕜 (Fin n) →L[𝕜] Fin n → 𝕜)
  coeCLM_injective := (EuclideanSpace.equiv (Fin n) 𝕜).injective

/-- `EuclideanSpace 𝕜 (Fin n)` is a nonvanishing RKHS over `Fin n`. -/
instance instIsNonvanishingEuclideanSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    IsNonvanishing (EuclideanSpace 𝕜 (Fin n)) where
  exists_apply_ne_zero i := ⟨EuclideanSpace.single i 1, fun h ↦ by
    change (EuclideanSpace.single i (1 : 𝕜)) i = 0 at h; simp at h⟩

@[scoped simp] theorem scalarKer_euclideanSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (i : Fin n) :
    scalarKer (EuclideanSpace 𝕜 (Fin n)) i = EuclideanSpace.single i 1 := by
  refine ext_inner_right 𝕜 fun v ↦ ?_
  rw [inner_scalarKer_left, EuclideanSpace.inner_single_left, map_one, one_mul]; rfl

@[scoped simp] theorem normKerFun_euclideanSpace {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (i : Fin n) :
    normKerFun (EuclideanSpace 𝕜 (Fin n)) i = EuclideanSpace.single i 1 := by
  rw [normKerFun_eq_smul, scalarKer_euclideanSpace,
    (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin n)).1 i,
    RCLike.ofReal_one, inv_one, one_smul]

/-- The skew-symmetric operator `e₀ ⊗ e₁^* - e₁ ⊗ e₀^*` on `EuclideanSpace ℂ (Fin 2)`. -/
def skewRotComplexFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) -
    InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

/-- Definitional formula for `RKHS.skewRotComplexFinTwo`. -/
theorem skewRotComplexFinTwo_def :
    skewRotComplexFinTwo =
      InnerProductSpace.rankOne ℂ (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) -
        InnerProductSpace.rankOne ℂ (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  rfl

/-- `RKHS.skewRotComplexFinTwo` is nonzero. -/
theorem skewRotComplexFinTwo_ne_zero : skewRotComplexFinTwo ≠ 0 := by
  intro h
  have h1 := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    (T (EuclideanSpace.single 1 1)).ofLp 0) h
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h01 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  have h11 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1, RCLike.ofReal_one, one_pow]
  rw [skewRotComplexFinTwo_def, sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, h11, h01, one_smul, zero_smul, sub_zero, zero_apply] at h1
  simp at h1

@[scoped simp] theorem berezinSymbol_skewRotComplexFinTwo (i : Fin 2) :
    berezinSymbol skewRotComplexFinTwo i = 0 := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h01 : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ), EuclideanSpace.single 1 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  have h10 : ⟪EuclideanSpace.single (1 : Fin 2) (1 : ℂ), EuclideanSpace.single 0 1⟫_ℂ = 0 :=
    horth.2 (by decide)
  rw [berezinSymbol_def, normKerFun_euclideanSpace, skewRotComplexFinTwo_def, sub_apply,
    InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_sub_right,
    inner_smul_right, inner_smul_right]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [h01, h10]
  · rw [Fin.eq_zero j]; simp [h01, h10]

@[scoped simp] theorem berezinNumber_skewRotComplexFinTwo :
    berezinNumber skewRotComplexFinTwo = 0 := by
  refine le_antisymm ((berezinNumber_le_iff le_rfl).mpr fun i ↦ by simp) (berezinNumber_nonneg _)

/-- **Sharpness of analyticity in Berezin uniqueness**: on `EuclideanSpace ℂ (Fin 2)` over
`Fin 2`, there exists a nonzero operator with `berezinSymbol A = 0`. -/
theorem exists_ne_zero_berezinSymbol_eq_zero_fin_two :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ berezinSymbol A = 0 :=
  ⟨skewRotComplexFinTwo, skewRotComplexFinTwo_ne_zero, funext berezinSymbol_skewRotComplexFinTwo⟩

/-- Equivalent Berezin-number form of the discrete sharpness counterexample on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem exists_ne_zero_berezinNumber_eq_zero_fin_two :
    ∃ A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A ≠ 0 ∧ berezinNumber A = 0 :=
  ⟨skewRotComplexFinTwo, skewRotComplexFinTwo_ne_zero, berezinNumber_skewRotComplexFinTwo⟩

end DiscreteCounterexample

end RKHS

/-! ### Canonical Hardy-Space Reproducing Kernel Instance and Berezin Bridges -/

namespace TauCeti.HardySpace

/-- Interior holomorphic evaluation `ContinuousLinearMap.pi diskEvaluation` realizes
`TauCeti.HardySpace` as a complex scalar RKHS over `Metric.ball (0 : ℂ) 1`. -/
instance instRKHS : RKHS ℂ HardySpace (Metric.ball (0 : ℂ) 1) ℂ where
  coeCLM := ContinuousLinearMap.pi diskEvaluation
  coeCLM_injective f₁ f₂ h := by
    have h0 : Set.EqOn (f₁ - f₂).diskFunction 0 (Metric.ball 0 1) := fun z hz ↦ by
      have heval : diskEvaluation ⟨z, hz⟩ (f₁ - f₂) = 0 := by
        rw [map_sub, ← ContinuousLinearMap.pi_apply diskEvaluation,
          ← ContinuousLinearMap.pi_apply diskEvaluation, h, sub_self]
      simpa [diskEvaluation_apply] using heval
    exact sub_eq_zero.mp ((f₁ - f₂).eqOn_diskFunction_zero_iff.mp h0)

@[scoped simp, scoped grind =]
theorem coe_rkhs_apply (f : HardySpace) (w : Metric.ball (0 : ℂ) 1) :
    f w = f.diskFunction w := by
  change ContinuousLinearMap.pi diskEvaluation f w = f.diskFunction w; simp

/-- `TauCeti.HardySpace` is a nonvanishing RKHS over the open unit disk. -/
instance instIsNonvanishing : RKHS.IsNonvanishing HardySpace where
  exists_apply_ne_zero w := ⟨hardyBasis 0, by simp⟩

/-- `TauCeti.HardySpace` is an analytic RKHS over the open unit disk. -/
instance instIsAnalyticOn : RKHS.IsAnalyticOn HardySpace where
  exists_differentiableOn f :=
    ⟨f.diskFunction, f.differentiableOn_diskFunction, fun w ↦ (coe_rkhs_apply f w).symm⟩

@[scoped simp, scoped grind =]
theorem scalarKer_eq_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    RKHS.scalarKer HardySpace w = reproducingKernel w :=
  (eq_reproducingKernel_iff w _).mpr fun x ↦ by simp

@[scoped simp, scoped grind =]
theorem normKerFun_eq_normalize_reproducingKernel (w : Metric.ball (0 : ℂ) 1) :
    RKHS.normKerFun HardySpace w = NormedSpace.normalize (reproducingKernel w) := by
  rw [RKHS.normKerFun_eq_smul, scalarKer_eq_reproducingKernel, norm_reproducingKernel,
    normalize_reproducingKernel, ← RCLike.ofReal_inv, inv_inv]
  congr 1

@[scoped simp, scoped grind =]
theorem berezinSymbol_eq_berezinTransform (T : HardySpace →L[ℂ] HardySpace)
    (w : Metric.ball (0 : ℂ) 1) :
    RKHS.berezinSymbol T w = berezinTransform T w := by
  rw [RKHS.berezinSymbol_def, normKerFun_eq_normalize_reproducingKernel,
    berezinTransform_apply_of_mem_ball T w.2]

@[scoped simp, scoped grind =]
theorem berezinSet_eq_berezinRange (T : HardySpace →L[ℂ] HardySpace) :
    RKHS.berezinSet T = berezinRange T := by
  rw [RKHS.berezinSet_def, berezinRange_def]; congr 1; funext w
  exact berezinSymbol_eq_berezinTransform T w

@[scoped simp, scoped grind =]
theorem berezinNumber_eq_berezinRadius (T : HardySpace →L[ℂ] HardySpace) :
    RKHS.berezinNumber T = berezinRadius T := by
  rw [RKHS.berezinNumber_def, berezinRadius_def, berezinSet_eq_berezinRange]

@[scoped simp]
theorem berezinTransform_eq_zero_iff (T : HardySpace →L[ℂ] HardySpace) :
    berezinTransform T = 0 ↔ T = 0 := by
  refine ⟨fun h ↦ (RKHS.berezinSymbol_eq_zero_iff_ball T).mp ?_, fun h ↦ ?_⟩
  · ext w; rw [berezinSymbol_eq_berezinTransform, congrFun h (w : ℂ)]; simp
  · subst h; ext z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · simp [berezinTransform_apply_of_mem_ball _ hz]
    · simp [berezinTransform_apply_of_notMem_ball _ hz]

@[scoped simp]
theorem berezinRadius_eq_zero_iff (T : HardySpace →L[ℂ] HardySpace) :
    berezinRadius T = 0 ↔ T = 0 := by
  rw [← berezinNumber_eq_berezinRadius, RKHS.berezinNumber_eq_zero_iff_ball]

end TauCeti.HardySpace

end
