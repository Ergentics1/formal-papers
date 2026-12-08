module

public import PaperLib.Geometry.PseudoRiemannian.MovingFrame
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.LogOneAddNormSq
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.EulerCharacteristic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Torus
public import TauCeti.Analysis.Complex.RiemannSurface.Genus
public import TauCeti.Analysis.Complex.RiemannSurface.WeierstrassMap
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Generalized Weierstrass Representation of Stationary Surfaces in $\mathbb{R}_1^4$

Lorentz-Minkowski geometry of $\mathbb{R}_1^4$ (signature $(+,+,+,-)$), generalized Weierstrass
representation, Wirtinger bridge, $\mathrm{O}(2)\times\mathrm{O}(1,1)$ and
$\mathrm{SL}(2,\mathbb{C})$ actions, divisors, periods, regular-end normalization, conformal
Gaussian curvature and total curvature integrals, and compact Riemann surface Weierstrass data
with the Jorge--Meeks formula and genus-1 one-end bounds on complex tori.

## Main declarations

- `minkowski31Sign`, `minkowski31Bilin`, `minkowski31Quad`, `IsLorentz31Transformation`,
  `IsBlockO2O11`, `weierstrassVec`, `weierstrassMetricFactor`, `WeierstrassDivisor`,
  `WeierstrassPeriods`, `sl2LorentzMap`, `sl2Phi`, `sl2Psi`, `sl2Dh`, `normalizeRegularEnd`.
- `conformalGaussCurvature`, `conformalCurvatureDensity`, `totalGaussCurvature`,
  `conformalGaussCurvature_weierstrassMetricFactor`,
  `conformalGaussCurvature_of_wirtingerDeriv_eq_weierstrassVec`, `totalGaussCurvature_enneper`.
- `AlgebraicWeierstrassData`, `AlgebraicWeierstrassData.degree_add_degree_eq_jorgeMeeks`,
  `AlgebraicWeierstrassData.degree_add_degree_eq_jorgeMeeks_torus`,
  `AlgebraicWeierstrassData.three_le_endMultiplicity_of_torus_one_end`,
  `AlgebraicWeierstrassData.endMultiplicity_eq_three_iff_torus_one_end`, `torusMinimalOneEndData`.
-/
@[expose] public section
open scoped BigOperators Matrix ComplexConjugate OnePoint Laplacian Manifold
open Complex Matrix
namespace PseudoEuclidean

/-! ### 1. Minkowski 4-Space `ℝ_1^4` and Lorentz Transformations -/
section Minkowski31
/-- Minkowski signature vector `![1, 1, 1, -1]` of signature `(+, +, +, -)` on `Fin 4`. -/
def minkowski31Sign : Fin 4 → ℝ := ![1, 1, 1, -1]

lemma minkowski31Sign_def : minkowski31Sign = ![1, 1, 1, -1] := rfl

theorem isCausalSignVec_minkowski31Sign : IsCausalSignVec minkowski31Sign := fun i ↦ by
  fin_cases i <;> norm_num [minkowski31Sign_def]

theorem minkowski31Sign_eq_pseudoEuclideanSign : minkowski31Sign = pseudoEuclideanSign 4 1 := by
  ext i; fin_cases i <;> norm_num [minkowski31Sign_def, pseudoEuclideanSign_apply]

/-- Minkowski bilinear form `signedBilinForm minkowski31Sign` of signature `(+, +, +, -)`. -/
def minkowski31Bilin : LinearMap.BilinForm ℝ (Fin 4 → ℝ) := signedBilinForm minkowski31Sign

lemma minkowski31Bilin_def : minkowski31Bilin = signedBilinForm minkowski31Sign := rfl

theorem isSymm_minkowski31Bilin : minkowski31Bilin.IsSymm := isSymm_signedBilinForm minkowski31Sign

theorem nondegenerate_minkowski31Bilin : minkowski31Bilin.Nondegenerate :=
  nondegenerate_signedBilinForm isCausalSignVec_minkowski31Sign

theorem bijective_minkowski31Bilin : Function.Bijective minkowski31Bilin :=
  bijective_signedBilinForm isCausalSignVec_minkowski31Sign
section MinkowskiForms
variable (u v : Fin 4 → ℝ) (z w : Fin 4 → ℂ)
/-- Minkowski inner product `u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3` on `Fin 4 → ℝ`. -/
def minkowski31Inner : ℝ := signedInner minkowski31Sign u v

lemma minkowski31Inner_def : minkowski31Inner u v = signedInner minkowski31Sign u v := rfl

@[simp, grind =] lemma minkowski31Inner_apply :
    minkowski31Inner u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 - u 3 * v 3 := by
  rw [minkowski31Inner_def, signedInner_apply, Fin.sum_univ_four]; simp [minkowski31Sign_def]; ring

lemma minkowski31Inner_comm : minkowski31Inner u v = minkowski31Inner v u :=
  signedInner_comm minkowski31Sign u v

/-- Quadratic form `u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 3 ^ 2` of signature `(+, +, +, -)`. -/
def minkowski31Quad : ℝ := minkowski31Inner u u

lemma minkowski31Quad_def : minkowski31Quad u = minkowski31Inner u u := rfl

@[simp, grind =] lemma minkowski31Quad_apply :
    minkowski31Quad u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - u 3 ^ 2 := by
  rw [minkowski31Quad_def, minkowski31Inner_apply]; ring

lemma minkowski31Quad_smul (c : ℝ) : minkowski31Quad (c • u) = c ^ 2 * minkowski31Quad u := by
  simp only [minkowski31Quad_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma minkowski31Quad_add : minkowski31Quad (u + v) =
    minkowski31Quad u + 2 * minkowski31Inner u v + minkowski31Quad v := by
  simp only [minkowski31Quad_apply, minkowski31Inner_apply, Pi.add_apply]; ring

/-- Spacelike vector predicate `0 < minkowski31Quad u` in `ℝ_1^4`. -/
def IsSpacelike31 : Prop := 0 < minkowski31Quad u

/-- Timelike vector predicate `minkowski31Quad u < 0` in `ℝ_1^4`. -/
def IsTimelike31 : Prop := minkowski31Quad u < 0

/-- Lightlike (null) vector predicate `u ≠ 0 ∧ minkowski31Quad u = 0` in `ℝ_1^4`. -/
def IsLightlike31 : Prop := u ≠ 0 ∧ minkowski31Quad u = 0

@[simp, grind =] lemma isSpacelike31_iff : IsSpacelike31 u ↔ 0 < minkowski31Quad u := Iff.rfl

@[simp, grind =] lemma isTimelike31_iff : IsTimelike31 u ↔ minkowski31Quad u < 0 := Iff.rfl

@[simp, grind =] lemma isLightlike31_iff :
    IsLightlike31 u ↔ u ≠ 0 ∧ minkowski31Quad u = 0 := Iff.rfl

/-- Complexified `ℂ`-bilinear Minkowski form on `Fin 4 → ℂ`. -/
def complexMinkowski31Bilinear : ℂ := z 0 * w 0 + z 1 * w 1 + z 2 * w 2 - z 3 * w 3

@[simp, grind =] lemma complexMinkowski31Bilinear_apply :
    complexMinkowski31Bilinear z w = z 0 * w 0 + z 1 * w 1 + z 2 * w 2 - z 3 * w 3 := rfl

lemma complexMinkowski31Bilinear_comm :
    complexMinkowski31Bilinear z w = complexMinkowski31Bilinear w z := by simp; ring

/-- Complexified Minkowski quadratic form `complexMinkowski31Bilinear z z`. -/
def complexMinkowski31Quad : ℂ := complexMinkowski31Bilinear z z

lemma complexMinkowski31Quad_def : complexMinkowski31Quad z = complexMinkowski31Bilinear z z := rfl

@[simp, grind =] lemma complexMinkowski31Quad_apply :
    complexMinkowski31Quad z = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 - z 3 ^ 2 := by
  rw [complexMinkowski31Quad_def, complexMinkowski31Bilinear_apply]; ring

/-- Hermitian Minkowski squared norm `|z 0|² + |z 1|² + |z 2|² - |z 3|²` on `Fin 4 → ℂ`. -/
def complexMinkowski31NormSq : ℝ :=
  Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2) - Complex.normSq (z 3)

@[simp, grind =] lemma complexMinkowski31NormSq_apply : complexMinkowski31NormSq z =
    Complex.normSq (z 0) + Complex.normSq (z 1) + Complex.normSq (z 2) - Complex.normSq (z 3) := rfl

theorem complexMinkowski31Quad_re : (complexMinkowski31Quad z).re =
    minkowski31Quad (fun i ↦ (z i).re) - minkowski31Quad (fun i ↦ (z i).im) := by
  simp only [complexMinkowski31Quad_apply, minkowski31Quad_apply, sq, sub_re, add_re, mul_re]; ring

theorem complexMinkowski31Quad_im : (complexMinkowski31Quad z).im =
    2 * minkowski31Inner (fun i ↦ (z i).re) (fun i ↦ (z i).im) := by
  simp only [complexMinkowski31Quad_apply, minkowski31Inner_apply, sq, sub_im, add_im, mul_im]; ring

theorem complexMinkowski31NormSq_eq_re_add_im : complexMinkowski31NormSq z =
    minkowski31Quad (fun i ↦ (z i).re) + minkowski31Quad (fun i ↦ (z i).im) := by
  simp only [complexMinkowski31NormSq_apply, Complex.normSq_apply, minkowski31Quad_apply]; ring
end MinkowskiForms
section LorentzMaps
variable (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
/-- Real linear endomorphism preserving `minkowski31Inner`. -/
def IsLorentz31Transformation : Prop :=
  ∀ u v : Fin 4 → ℝ, minkowski31Inner (L u) (L v) = minkowski31Inner u v

@[simp, grind =] lemma isLorentz31Transformation_iff : IsLorentz31Transformation L ↔
    ∀ u v : Fin 4 → ℝ, minkowski31Inner (L u) (L v) = minkowski31Inner u v := Iff.rfl

/-- Polarization characterization of linear Lorentz transformations via `minkowski31Quad`. -/
theorem isLorentz31Transformation_iff_quad :
    IsLorentz31Transformation L ↔ ∀ u : Fin 4 → ℝ, minkowski31Quad (L u) = minkowski31Quad u := by
  refine ⟨fun h u ↦ h u u, fun h u v ↦ ?_⟩
  have h1 := h (u + v)
  rw [map_add, minkowski31Quad_add, minkowski31Quad_add, h u, h v] at h1; linarith

theorem isLorentz31Transformation_id : IsLorentz31Transformation LinearMap.id := fun _ _ ↦ rfl

theorem IsLorentz31Transformation.comp {L₁ L₂ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (h₁ : IsLorentz31Transformation L₁) (h₂ : IsLorentz31Transformation L₂) :
    IsLorentz31Transformation (L₁.comp L₂) := fun u v ↦ (h₁ (L₂ u) (L₂ v)).trans (h₂ u v)

/-- Every linear Lorentz transformation of `ℝ_1^4` is injective by nondegeneracy. -/
theorem IsLorentz31Transformation.injective {L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)}
    (hL : IsLorentz31Transformation L) : Function.Injective L := fun u v huv ↦
  sub_eq_zero.mp (eq_zero_of_forall_signedInner isCausalSignVec_minkowski31Sign fun w ↦ by
    change minkowski31Inner (u - v) w = 0
    rw [← hL (u - v) w, map_sub, huv, sub_self, minkowski31Inner_def, signedInner_zero_left])

/-- Affine Lorentz isometry of `ℝ_1^4`. -/
def IsLorentz31Isometry (f : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : Prop :=
  ∃ (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (b : Fin 4 → ℝ),
    IsLorentz31Transformation L ∧ ∀ x, f x = L x + b

@[simp, grind =] lemma isLorentz31Isometry_iff {f : (Fin 4 → ℝ) → (Fin 4 → ℝ)} :
    IsLorentz31Isometry f ↔ ∃ (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) (b : Fin 4 → ℝ),
      IsLorentz31Transformation L ∧ ∀ x, f x = L x + b := Iff.rfl

theorem isLorentz31Isometry_id : IsLorentz31Isometry id :=
  ⟨LinearMap.id, 0, isLorentz31Transformation_id, fun x ↦ by simp⟩

theorem IsLorentz31Isometry.comp {f g : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hf : IsLorentz31Isometry f) (hg : IsLorentz31Isometry g) : IsLorentz31Isometry (f ∘ g) := by
  rcases hf with ⟨L₁, b₁, hL₁, hf⟩; rcases hg with ⟨L₂, b₂, hL₂, hg⟩
  exact ⟨L₁.comp L₂, L₁ b₂ + b₁, hL₁.comp hL₂, fun x ↦ by simp [hf, hg, add_assoc]⟩

/-- Horizontal Euclidean 2-plane `{v ∈ ℝ_1^4 | v 2 = 0 ∧ v 3 = 0}`. -/
def horizontalPlane : Submodule ℝ (Fin 4 → ℝ) :=
  ⟨⟨⟨{v | v 2 = 0 ∧ v 3 = 0}, fun hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩⟩,
    ⟨rfl, rfl⟩⟩, fun _ _ hv ↦ ⟨by simp [hv.1], by simp [hv.2]⟩⟩

/-- Vertical Lorentz 2-plane `{v ∈ ℝ_1^4 | v 0 = 0 ∧ v 1 = 0}`. -/
def verticalLorentzPlane : Submodule ℝ (Fin 4 → ℝ) :=
  ⟨⟨⟨{v | v 0 = 0 ∧ v 1 = 0}, fun hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩⟩,
    ⟨rfl, rfl⟩⟩, fun _ _ hv ↦ ⟨by simp [hv.1], by simp [hv.2]⟩⟩

@[simp, grind =] lemma mem_horizontalPlane_iff {v : Fin 4 → ℝ} :
    v ∈ horizontalPlane ↔ v 2 = 0 ∧ v 3 = 0 := Iff.rfl

@[simp, grind =] lemma mem_verticalLorentzPlane_iff {v : Fin 4 → ℝ} :
    v ∈ verticalLorentzPlane ↔ v 0 = 0 ∧ v 1 = 0 := Iff.rfl

theorem minkowski31Inner_eq_zero_of_mem_horizontal_vertical {u v : Fin 4 → ℝ}
    (hu : u ∈ horizontalPlane) (hv : v ∈ verticalLorentzPlane) : minkowski31Inner u v = 0 := by
  simp only [minkowski31Inner_apply, hu.1, hu.2, hv.1, hv.2]; ring

/-- Future-directed null vector `(0, 0, 1, 1)` in `verticalLorentzPlane`. -/
def nullVecPlus : Fin 4 → ℝ := ![0, 0, 1, 1]

/-- Complementary null vector `(0, 0, -1, 1)` in `verticalLorentzPlane`. -/
def nullVecMinus : Fin 4 → ℝ := ![0, 0, -1, 1]

lemma nullVecPlus_def : nullVecPlus = ![0, 0, 1, 1] := rfl

lemma nullVecMinus_def : nullVecMinus = ![0, 0, -1, 1] := rfl

theorem isLightlike31_nullVecPlus : IsLightlike31 nullVecPlus :=
  ⟨fun h ↦ by have h2 := congrFun h 2; norm_num [nullVecPlus_def] at h2,
    by simp [nullVecPlus_def]⟩

theorem isLightlike31_nullVecMinus : IsLightlike31 nullVecMinus :=
  ⟨fun h ↦ by have h3 := congrFun h 3; norm_num [nullVecMinus_def] at h3,
    by simp [nullVecMinus_def]⟩

theorem minkowski31Inner_nullVecPlus_nullVecMinus :
    minkowski31Inner nullVecPlus nullVecMinus = -2 := by
  simp [nullVecPlus_def, nullVecMinus_def]; norm_num

/-- Block subgroup `O(2) × O(1, 1)` preserving `horizontalPlane` and `verticalLorentzPlane`. -/
def IsBlockO2O11 : Prop :=
  IsLorentz31Transformation L ∧ (∀ v ∈ horizontalPlane, L v ∈ horizontalPlane) ∧
    (∀ v ∈ verticalLorentzPlane, L v ∈ verticalLorentzPlane)

@[simp, grind =] lemma isBlockO2O11_iff : IsBlockO2O11 L ↔
    IsLorentz31Transformation L ∧ (∀ v ∈ horizontalPlane, L v ∈ horizontalPlane) ∧
      (∀ v ∈ verticalLorentzPlane, L v ∈ verticalLorentzPlane) := Iff.rfl
end LorentzMaps
section BlockO2O11
variable (θ μ s₁ s₂ : ℝ)
/-- Explicit real `O(2) × O(1, 1)` map with rotation `θ`, boost `μ ≠ 0`, signs `s₁, s₂`. -/
noncomputable def blockO2O11RotBoost : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v :=
    ![Real.cos θ * v 0 - Real.sin θ * (s₁ * v 1), Real.sin θ * v 0 + Real.cos θ * (s₁ * v 1),
      ((μ + μ⁻¹) / 2) * (s₂ * v 2) + ((μ - μ⁻¹) / 2) * v 3,
      ((μ - μ⁻¹) / 2) * (s₂ * v 2) + ((μ + μ⁻¹) / 2) * v 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] lemma blockO2O11RotBoost_apply (v : Fin 4 → ℝ) : blockO2O11RotBoost θ μ s₁ s₂ v =
    ![Real.cos θ * v 0 - Real.sin θ * (s₁ * v 1), Real.sin θ * v 0 + Real.cos θ * (s₁ * v 1),
      ((μ + μ⁻¹) / 2) * (s₂ * v 2) + ((μ - μ⁻¹) / 2) * v 3,
      ((μ - μ⁻¹) / 2) * (s₂ * v 2) + ((μ + μ⁻¹) / 2) * v 3] := rfl

theorem isBlockO2O11_blockO2O11RotBoost {θ μ s₁ s₂ : ℝ} (hμ : μ ≠ 0)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) : IsBlockO2O11 (blockO2O11RotBoost θ μ s₁ s₂) := by
  refine ⟨(isLorentz31Transformation_iff_quad _).mpr fun v ↦ ?_,
    fun v hv ↦ ⟨by simp [hv.1, hv.2], by simp [hv.1, hv.2]⟩,
    fun v hv ↦ ⟨by simp [hv.1, hv.2], by simp [hv.1, hv.2]⟩⟩
  have hcs := Real.cos_sq_add_sin_sq θ
  have hab : ((μ + μ⁻¹) / 2) ^ 2 - ((μ - μ⁻¹) / 2) ^ 2 = 1 := by field_simp; ring
  simp only [minkowski31Quad_apply, blockO2O11RotBoost_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (v 0 ^ 2 + s₁ ^ 2 * v 1 ^ 2) * hcs + v 1 ^ 2 * hs₁ +
    (s₂ ^ 2 * v 2 ^ 2 - v 3 ^ 2) * hab + v 2 ^ 2 * hs₂

/-- Complexification of `blockO2O11RotBoost θ μ s₁ s₂` on `Fin 4 → ℂ`. -/
noncomputable def complexBlockO2O11 : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun z :=
    ![(Real.cos θ : ℂ) * z 0 - (Real.sin θ : ℂ) * ((s₁ : ℂ) * z 1),
      (Real.sin θ : ℂ) * z 0 + (Real.cos θ : ℂ) * ((s₁ : ℂ) * z 1),
      (((μ + μ⁻¹) / 2 : ℝ) : ℂ) * ((s₂ : ℂ) * z 2) + (((μ - μ⁻¹) / 2 : ℝ) : ℂ) * z 3,
      (((μ - μ⁻¹) / 2 : ℝ) : ℂ) * ((s₂ : ℂ) * z 2) + (((μ + μ⁻¹) / 2 : ℝ) : ℂ) * z 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring

@[simp] lemma complexBlockO2O11_apply (z : Fin 4 → ℂ) : complexBlockO2O11 θ μ s₁ s₂ z =
    ![(Real.cos θ : ℂ) * z 0 - (Real.sin θ : ℂ) * ((s₁ : ℂ) * z 1),
      (Real.sin θ : ℂ) * z 0 + (Real.cos θ : ℂ) * ((s₁ : ℂ) * z 1),
      (((μ + μ⁻¹) / 2 : ℝ) : ℂ) * ((s₂ : ℂ) * z 2) + (((μ - μ⁻¹) / 2 : ℝ) : ℂ) * z 3,
      (((μ - μ⁻¹) / 2 : ℝ) : ℂ) * ((s₂ : ℂ) * z 2) + (((μ + μ⁻¹) / 2 : ℝ) : ℂ) * z 3] := rfl
end BlockO2O11
/-- Containment of `X : α → ℝ_1^4` in an affine 3-space `{x | ⟨n, x⟩ = c}` (`n ≠ 0`). -/
def ContainedInAffine3Subspace {α : Type*} (X : α → Fin 4 → ℝ) : Prop :=
  ∃ (n : Fin 4 → ℝ) (c : ℝ), n ≠ 0 ∧ ∀ p, minkowski31Inner n (X p) = c

/-- Full immersion predicate in `ℝ_1^4`: not contained in any affine 3-space. -/
def IsFullyImmersedInMinkowski31 {α : Type*} (X : α → Fin 4 → ℝ) : Prop :=
  ¬ ContainedInAffine3Subspace X

@[simp, grind =] lemma containedInAffine3Subspace_iff {α : Type*} {X : α → Fin 4 → ℝ} :
    ContainedInAffine3Subspace X ↔
      ∃ (n : Fin 4 → ℝ) (c : ℝ), n ≠ 0 ∧ ∀ p, minkowski31Inner n (X p) = c := Iff.rfl

@[simp, grind =] lemma isFullyImmersedInMinkowski31_iff {α : Type*} {X : α → Fin 4 → ℝ} :
    IsFullyImmersedInMinkowski31 X ↔ ¬ ContainedInAffine3Subspace X := Iff.rfl
end Minkowski31

/-! ### 2. Generalized Weierstrass Representation and Wirtinger Calculus -/
section WeierstrassRepresentation
/-- Generalized Weierstrass vector `((φ + ψ) dh, -i (φ - ψ) dh, (1 - φ ψ) dh, (1 + φ ψ) dh)`. -/
def weierstrassVec (φ ψ dh : ℂ) : Fin 4 → ℂ :=
  ![(φ + ψ) * dh, -I * (φ - ψ) * dh, (1 - φ * ψ) * dh, (1 + φ * ψ) * dh]

/-- Generalized Weierstrass vector from four 1-form components `(ωφ, ωψ, ωh, ωφψ)`. -/
def weierstrassVecOfForms (ωφ ωψ ωh ωφψ : ℂ) : Fin 4 → ℂ :=
  ![ωφ + ωψ, -I * (ωφ - ωψ), ωh - ωφψ, ωh + ωφψ]

/-- Linear reconstruction `(Θ 0 + i Θ 1) / 2` of `φ dh`. -/
noncomputable def reconstructPhiDh (Θ : Fin 4 → ℂ) : ℂ := (Θ 0 + I * Θ 1) / 2

/-- Linear reconstruction `(Θ 0 - i Θ 1) / 2` of `ψ dh`. -/
noncomputable def reconstructPsiDh (Θ : Fin 4 → ℂ) : ℂ := (Θ 0 - I * Θ 1) / 2

/-- Linear reconstruction `(Θ 2 + Θ 3) / 2` of `dh`. -/
noncomputable def reconstructDh (Θ : Fin 4 → ℂ) : ℂ := (Θ 2 + Θ 3) / 2

/-- Linear reconstruction `(Θ 3 - Θ 2) / 2` of `φ ψ dh`. -/
noncomputable def reconstructPhiPsiDh (Θ : Fin 4 → ℂ) : ℂ := (Θ 3 - Θ 2) / 2
section WeierstrassAPI
variable (φ ψ dh a b c d : ℂ) (Θ : Fin 4 → ℂ)
@[simp, grind =] lemma weierstrassVec_zero : weierstrassVec φ ψ dh 0 = (φ + ψ) * dh := rfl

@[simp, grind =] lemma weierstrassVec_one : weierstrassVec φ ψ dh 1 = -I * (φ - ψ) * dh := rfl

@[simp, grind =] lemma weierstrassVec_two : weierstrassVec φ ψ dh 2 = (1 - φ * ψ) * dh := rfl

@[simp, grind =] lemma weierstrassVec_three : weierstrassVec φ ψ dh 3 = (1 + φ * ψ) * dh := rfl

lemma weierstrassVecOfForms_def :
    weierstrassVecOfForms a b c d = ![a + b, -I * (a - b), c - d, c + d] := rfl

@[simp, grind =] lemma weierstrassVecOfForms_zero : weierstrassVecOfForms a b c d 0 = a + b := rfl

@[simp, grind =] lemma weierstrassVecOfForms_one :
    weierstrassVecOfForms a b c d 1 = -I * (a - b) := rfl

@[simp, grind =] lemma weierstrassVecOfForms_two : weierstrassVecOfForms a b c d 2 = c - d := rfl

@[simp, grind =] lemma weierstrassVecOfForms_three : weierstrassVecOfForms a b c d 3 = c + d := rfl

lemma weierstrassVec_eq_weierstrassVecOfForms :
    weierstrassVec φ ψ dh = weierstrassVecOfForms (φ * dh) (ψ * dh) dh (φ * ψ * dh) := by
  ext i; fin_cases i <;> simp <;> ring

lemma reconstructPhiDh_def : reconstructPhiDh Θ = (Θ 0 + I * Θ 1) / 2 := rfl

lemma reconstructPsiDh_def : reconstructPsiDh Θ = (Θ 0 - I * Θ 1) / 2 := rfl

lemma reconstructDh_def : reconstructDh Θ = (Θ 2 + Θ 3) / 2 := rfl

lemma reconstructPhiPsiDh_def : reconstructPhiPsiDh Θ = (Θ 3 - Θ 2) / 2 := rfl

@[simp, grind =] lemma reconstructPhiDh_weierstrassVecOfForms :
    reconstructPhiDh (weierstrassVecOfForms a b c d) = a := by
  simp only [reconstructPhiDh_def, weierstrassVecOfForms_def, Matrix.cons_val_zero,
    Matrix.cons_val_one]; linear_combination -(a - b) / 2 * I_sq

@[simp, grind =] lemma reconstructPsiDh_weierstrassVecOfForms :
    reconstructPsiDh (weierstrassVecOfForms a b c d) = b := by
  simp only [reconstructPsiDh_def, weierstrassVecOfForms_def, Matrix.cons_val_zero,
    Matrix.cons_val_one]; linear_combination (a - b) / 2 * I_sq

@[simp, grind =] lemma reconstructDh_weierstrassVecOfForms :
    reconstructDh (weierstrassVecOfForms a b c d) = c := by
  simp [reconstructDh_def, weierstrassVecOfForms_def]

@[simp, grind =] lemma reconstructPhiPsiDh_weierstrassVecOfForms :
    reconstructPhiPsiDh (weierstrassVecOfForms a b c d) = d := by
  simp [reconstructPhiPsiDh_def, weierstrassVecOfForms_def]

@[simp, grind =] theorem weierstrassVecOfForms_reconstruct :
    weierstrassVecOfForms (reconstructPhiDh Θ) (reconstructPsiDh Θ)
      (reconstructDh Θ) (reconstructPhiPsiDh Θ) = Θ := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, weierstrassVecOfForms_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, reconstructPhiDh_def, reconstructPsiDh_def,
      reconstructDh_def, reconstructPhiPsiDh_def] <;> ring_nf
  rw [I_sq]; ring

theorem complexMinkowski31Quad_weierstrassVecOfForms :
    complexMinkowski31Quad (weierstrassVecOfForms a b c d) = 4 * (a * b - c * d) := by
  simp only [complexMinkowski31Quad_apply, weierstrassVecOfForms_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  linear_combination (a - b) ^ 2 * I_sq

theorem complexMinkowski31Quad_weierstrassVecOfForms_eq_zero_iff :
    complexMinkowski31Quad (weierstrassVecOfForms a b c d) = 0 ↔ a * b = c * d := by
  rw [complexMinkowski31Quad_weierstrassVecOfForms, mul_eq_zero, sub_eq_zero]; norm_num

theorem complexMinkowski31Quad_weierstrassVec :
    complexMinkowski31Quad (weierstrassVec φ ψ dh) = 0 := by
  rw [weierstrassVec_eq_weierstrassVecOfForms,
    complexMinkowski31Quad_weierstrassVecOfForms_eq_zero_iff]; ring

/-- Conformal metric density factor `|φ - conj ψ|² * |dh|²`. -/
def weierstrassMetricFactor : ℝ := Complex.normSq (φ - conj ψ) * Complex.normSq dh

lemma weierstrassMetricFactor_def :
    weierstrassMetricFactor φ ψ dh = Complex.normSq (φ - conj ψ) * Complex.normSq dh := rfl

lemma weierstrassMetricFactor_nonneg : 0 ≤ weierstrassMetricFactor φ ψ dh :=
  mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

/-- Hermitian Minkowski squared norm of `weierstrassVec φ ψ dh` equals
`2 * weierstrassMetricFactor φ ψ dh`. -/
theorem complexMinkowski31NormSq_weierstrassVec :
    complexMinkowski31NormSq (weierstrassVec φ ψ dh) = 2 * weierstrassMetricFactor φ ψ dh := by
  simp only [complexMinkowski31NormSq_apply, weierstrassMetricFactor_def, weierstrassVec_zero,
    weierstrassVec_one, weierstrassVec_two, weierstrassVec_three, map_mul, Complex.normSq_neg,
    Complex.normSq_I, one_mul]
  have h : Complex.normSq (φ + ψ) + Complex.normSq (φ - ψ) +
      Complex.normSq (1 - φ * ψ) - Complex.normSq (1 + φ * ψ) =
      2 * Complex.normSq (φ - conj ψ) := by
    simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      one_re, one_im, conj_re, conj_im]; ring
  linear_combination h * Complex.normSq dh

theorem weierstrassMetricFactor_pos_iff :
    0 < weierstrassMetricFactor φ ψ dh ↔ φ ≠ conj ψ ∧ dh ≠ 0 := by
  rw [weierstrassMetricFactor_def]
  exact ⟨fun h ↦ ⟨sub_ne_zero.mp (Complex.normSq_pos.mp (by
      nlinarith [Complex.normSq_nonneg (φ - conj ψ), Complex.normSq_nonneg dh])),
    Complex.normSq_pos.mp (by
      nlinarith [Complex.normSq_nonneg (φ - conj ψ), Complex.normSq_nonneg dh])⟩,
    fun ⟨h1, h2⟩ ↦ mul_pos (Complex.normSq_pos.mpr (sub_ne_zero.mpr h1))
      (Complex.normSq_pos.mpr h2)⟩
end WeierstrassAPI

/-! #### Wirtinger Differential Calculus Bridge -/
private lemma fderiv_ofReal_comp_apply (X : ℂ → Fin 4 → ℝ) (z v : ℂ) (i : Fin 4)
    (hX : DifferentiableAt ℝ X z) :
    fderiv ℝ (fun w j ↦ (X w j : ℂ)) z v i = (fderiv ℝ X z v i : ℂ) := by
  have h2 : HasFDerivAt (fun w j ↦ (X w j : ℂ)) _ z :=
    hasFDerivAt_pi.mpr fun j ↦ Complex.ofRealCLM.hasFDerivAt.comp z
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) j).hasFDerivAt.comp z
        hX.hasFDerivAt)
  rw [h2.fderiv]; rfl

/-- Real and imaginary parts of `∂_z X` recover `∂_u X / 2` and `-∂_v X / 2`. -/
theorem wirtingerDeriv_ofReal_re_im {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) (i : Fin 4) :
    (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i).re = fderiv ℝ X z 1 i / 2 ∧
      (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i).im = -fderiv ℝ X z I i / 2 := by
  rw [TauCeti.wirtingerDeriv_apply]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_one,
    fderiv_ofReal_comp_apply X z 1 i hX, fderiv_ofReal_comp_apply X z I i hX]
  constructor <;> simp <;> ring

private lemma wirtingerDeriv_re_im_vec {X : ℂ → Fin 4 → ℝ} {z : ℂ} (hX : DifferentiableAt ℝ X z) :
    (fun i ↦ (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i).re) =
        (2⁻¹ : ℝ) • fderiv ℝ X z 1 ∧
      (fun i ↦ (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 i).im) =
        (-(2⁻¹ : ℝ)) • fderiv ℝ X z I :=
  ⟨by ext i; simp [(wirtingerDeriv_ofReal_re_im hX i).1, div_eq_inv_mul],
   by ext i; simp [(wirtingerDeriv_ofReal_re_im hX i).2, div_eq_inv_mul]⟩

/-- Vanishing of `complexMinkowski31Quad (∂_z X)` is equivalent to isothermal conformality. -/
theorem complexMinkowski31Quad_wirtingerDeriv_eq_zero_iff {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hX : DifferentiableAt ℝ X z) :
    complexMinkowski31Quad (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) = 0 ↔
      minkowski31Quad (fderiv ℝ X z 1) = minkowski31Quad (fderiv ℝ X z I) ∧
        minkowski31Inner (fderiv ℝ X z 1) (fderiv ℝ X z I) = 0 := by
  rcases wirtingerDeriv_re_im_vec hX with ⟨hre, him⟩
  rw [Complex.ext_iff, complexMinkowski31Quad_re, complexMinkowski31Quad_im, hre, him,
    zero_re, zero_im, minkowski31Quad_smul, minkowski31Quad_smul]
  simp only [minkowski31Inner_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- If `∂_z X = weierstrassVec φ ψ f_h`, then `X` is conformal with metric factor
`4 * weierstrassMetricFactor φ ψ f_h`. -/
theorem minkowski31Quad_fderiv_one_of_wirtingerDeriv_eq_weierstrassVec
    {X : ℂ → Fin 4 → ℝ} {z φ ψ f_h : ℂ} (hX : DifferentiableAt ℝ X z)
    (hΘ : TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1 = weierstrassVec φ ψ f_h) :
    minkowski31Quad (fderiv ℝ X z 1) = 4 * weierstrassMetricFactor φ ψ f_h ∧
      minkowski31Quad (fderiv ℝ X z I) = 4 * weierstrassMetricFactor φ ψ f_h ∧
      minkowski31Inner (fderiv ℝ X z 1) (fderiv ℝ X z I) = 0 := by
  have hconf := (complexMinkowski31Quad_wirtingerDeriv_eq_zero_iff hX).mp
    (by rw [hΘ, complexMinkowski31Quad_weierstrassVec])
  rcases wirtingerDeriv_re_im_vec hX with ⟨hre, him⟩
  have hnorm := complexMinkowski31NormSq_eq_re_add_im
    (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1)
  rw [hΘ, complexMinkowski31NormSq_weierstrassVec, ← hΘ, hre, him,
    minkowski31Quad_smul, minkowski31Quad_smul, hconf.1] at hnorm
  exact ⟨by linarith, by linarith, hconf.2⟩

/-- Harmonicity `\bar∂(∂_z X) = 0` when `∂_z X` is complex differentiable at `z`. -/
theorem conjWirtingerDeriv_wirtingerDeriv_eq_zero {X : ℂ → Fin 4 → ℝ} {z : ℂ}
    (hhol : DifferentiableAt ℂ (fun w ↦ TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1) z) :
    TauCeti.conjWirtingerDeriv
      (fun w ↦ TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1) z = 0 :=
  hhol.conjWirtingerDeriv_eq_zero

/-- Converse pointwise Weierstrass reconstruction from a conformal spacelike immersion `X`. -/
theorem wirtingerDeriv_eq_weierstrassVec_of_conformal_spacelike
    {X : ℂ → Fin 4 → ℝ} {z : ℂ} (hX : DifferentiableAt ℝ X z)
    (heq : minkowski31Quad (fderiv ℝ X z 1) = minkowski31Quad (fderiv ℝ X z I))
    (horth : minkowski31Inner (fderiv ℝ X z 1) (fderiv ℝ X z I) = 0)
    (hsp : IsSpacelike31 (fderiv ℝ X z 1))
    (hdh : reconstructDh (TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1) ≠ 0) :
    let Θ := TauCeti.wirtingerDeriv (fun w j ↦ (X w j : ℂ)) z 1
    let φ := reconstructPhiDh Θ / reconstructDh Θ
    let ψ := reconstructPsiDh Θ / reconstructDh Θ
    Θ = weierstrassVec φ ψ (reconstructDh Θ) ∧
      0 < weierstrassMetricFactor φ ψ (reconstructDh Θ) := by
  intro Θ φ ψ
  have hrel : reconstructPhiDh Θ * reconstructPsiDh Θ =
      reconstructDh Θ * reconstructPhiPsiDh Θ := by
    have h0 : complexMinkowski31Quad Θ = 0 :=
      (complexMinkowski31Quad_wirtingerDeriv_eq_zero_iff hX).mpr ⟨heq, horth⟩
    rwa [← weierstrassVecOfForms_reconstruct Θ,
      complexMinkowski31Quad_weierstrassVecOfForms_eq_zero_iff] at h0
  have hΘeq : Θ = weierstrassVec φ ψ (reconstructDh Θ) := by
    rw [weierstrassVec_eq_weierstrassVecOfForms]
    have h3 : φ * ψ * reconstructDh Θ = reconstructPhiPsiDh Θ := by
      dsimp only [φ, ψ]; rw [div_mul_div_comm, div_mul_eq_mul_div, hrel, mul_div_mul_right _ _ hdh,
        mul_div_cancel_left₀ _ hdh]
    rw [div_mul_cancel₀ _ hdh, div_mul_cancel₀ _ hdh, h3, weierstrassVecOfForms_reconstruct]
  have hm := (minkowski31Quad_fderiv_one_of_wirtingerDeriv_eq_weierstrassVec hX hΘeq).1
  exact ⟨hΘeq, by rw [isSpacelike31_iff, hm] at hsp; linarith⟩

/-! #### `O(2) × O(1, 1)` Action and Vertical Normal Criterion -/
theorem reconstructPhiPsi_complexBlockO2O11_pos (θ μ s₂ : ℝ) (Θ : Fin 4 → ℂ) :
    reconstructPhiDh (complexBlockO2O11 θ μ 1 s₂ Θ) =
        Complex.exp ((θ : ℂ) * I) * reconstructPhiDh Θ ∧
      reconstructPsiDh (complexBlockO2O11 θ μ 1 s₂ Θ) =
        Complex.exp ((-θ : ℝ) * I) * reconstructPsiDh Θ := by
  refine ⟨?_, ?_⟩
  · simp only [reconstructPhiDh_def, complexBlockO2O11_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ofReal_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos,
      Complex.ofReal_sin]; linear_combination -(Complex.sin (θ : ℂ) * Θ 1 / 2) * I_sq
  · simp only [reconstructPsiDh_def, complexBlockO2O11_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, ofReal_one, one_mul, ofReal_neg, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    linear_combination -(Complex.sin (θ : ℂ) * Θ 1 / 2) * I_sq

theorem reconstructPhiPsi_complexBlockO2O11_neg (θ μ s₂ : ℝ) (Θ : Fin 4 → ℂ) :
    reconstructPhiDh (complexBlockO2O11 θ μ (-1) s₂ Θ) =
        Complex.exp ((θ : ℂ) * I) * reconstructPsiDh Θ ∧
      reconstructPsiDh (complexBlockO2O11 θ μ (-1) s₂ Θ) =
        Complex.exp ((-θ : ℝ) * I) * reconstructPhiDh Θ := by
  refine ⟨?_, ?_⟩
  · simp only [reconstructPhiDh_def, reconstructPsiDh_def, complexBlockO2O11_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_neg, ofReal_one, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    linear_combination (Complex.sin (θ : ℂ) * Θ 1 / 2) * I_sq
  · simp only [reconstructPsiDh_def, reconstructPhiDh_def, complexBlockO2O11_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_neg, ofReal_one, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    linear_combination (Complex.sin (θ : ℂ) * Θ 1 / 2) * I_sq

theorem reconstructDhPhiPsi_complexBlockO2O11_pos (θ μ s₁ : ℝ) (Θ : Fin 4 → ℂ) :
    reconstructDh (complexBlockO2O11 θ μ s₁ 1 Θ) = (μ : ℂ) * reconstructDh Θ ∧
      reconstructPhiPsiDh (complexBlockO2O11 θ μ s₁ 1 Θ) =
        (μ⁻¹ : ℂ) * reconstructPhiPsiDh Θ := by
  constructor <;>
    (simp only [reconstructDh_def, reconstructPhiPsiDh_def, complexBlockO2O11_apply,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ofReal_one, one_mul,
      ofReal_div, ofReal_add, ofReal_sub, ofReal_inv, ofReal_ofNat]; ring)

theorem reconstructDhPhiPsi_complexBlockO2O11_neg (θ μ s₁ : ℝ) (Θ : Fin 4 → ℂ) :
    reconstructDh (complexBlockO2O11 θ μ s₁ (-1) Θ) = (μ : ℂ) * reconstructPhiPsiDh Θ ∧
      reconstructPhiPsiDh (complexBlockO2O11 θ μ s₁ (-1) Θ) = (μ⁻¹ : ℂ) * reconstructDh Θ := by
  constructor <;>
    (simp only [reconstructDh_def, reconstructPhiPsiDh_def, complexBlockO2O11_apply,
      Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons, ofReal_neg,
      ofReal_one, ofReal_div, ofReal_add, ofReal_sub, ofReal_inv, ofReal_ofNat]; ring)

/-- When `φ * ψ = c ∈ ℝ`, `(0, 0, 1 + c, 1 - c)` is orthogonal to `Re` and `Im` of
`weierstrassVec φ ψ dh`. -/
theorem minkowski31Inner_re_weierstrassVec_of_mul_eq_real {φ ψ dh : ℂ} {c : ℝ}
    (h : φ * ψ = (c : ℂ)) :
    minkowski31Inner ![0, 0, 1 + c, 1 - c] (fun i ↦ (weierstrassVec φ ψ dh i).re) = 0 ∧
      minkowski31Inner ![0, 0, 1 + c, 1 - c] (fun i ↦ (weierstrassVec φ ψ dh i).im) = 0 := by
  simp only [minkowski31Inner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, weierstrassVec_two, weierstrassVec_three, h]
  constructor <;> simp <;> ring

/-- For `dh ≠ 0`, a nonzero vertical normal orthogonal to `Re` and `Im` of `weierstrassVec φ ψ dh`
exists iff `(φ * ψ).im = 0`. -/
theorem exists_vertical_normal_orthogonal_weierstrassVec_iff_im_eq_zero {φ ψ dh : ℂ}
    (hdh : dh ≠ 0) :
    (∃ n ∈ verticalLorentzPlane, n ≠ 0 ∧
        minkowski31Inner n (fun i ↦ (weierstrassVec φ ψ dh i).re) = 0 ∧
        minkowski31Inner n (fun i ↦ (weierstrassVec φ ψ dh i).im) = 0) ↔ (φ * ψ).im = 0 := by
  refine ⟨fun ⟨n, hn, hne, hre, him⟩ ↦ ?_, fun him ↦ ⟨![0, 0, 1 + (φ * ψ).re, 1 - (φ * ψ).re],
    ⟨rfl, rfl⟩, fun h0 ↦ by
      have h2 : (1 : ℝ) + (φ * ψ).re = 0 := congrFun h0 2
      have h3 : (1 : ℝ) - (φ * ψ).re = 0 := congrFun h0 3; linarith,
    minkowski31Inner_re_weierstrassVec_of_mul_eq_real (Complex.ext rfl (by simp [him]))⟩⟩
  have hc : (((n 2 - n 3 : ℝ) : ℂ) - ((n 2 + n 3 : ℝ) : ℂ) * (φ * ψ)) * dh = 0 := by
    have hid : (((n 2 - n 3 : ℝ) : ℂ) - ((n 2 + n 3 : ℝ) : ℂ) * (φ * ψ)) * dh =
        (n 2 : ℂ) * weierstrassVec φ ψ dh 2 - (n 3 : ℂ) * weierstrassVec φ ψ dh 3 := by
      simp only [weierstrassVec_two, weierstrassVec_three, ofReal_sub, ofReal_add]; ring
    rw [hid]; exact Complex.ext (by simpa [minkowski31Inner_apply, hn.1, hn.2] using hre)
      (by simpa [minkowski31Inner_apply, hn.1, hn.2] using him)
  have hlin : ((n 2 - n 3 : ℝ) : ℂ) = ((n 2 + n 3 : ℝ) : ℂ) * (φ * ψ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hdh)
  have hsum : n 2 + n 3 ≠ 0 := fun h0 ↦ hne <| by
    have hsub : n 2 - n 3 = 0 := by simpa [h0] using congrArg Complex.re hlin
    have ⟨h2, h3⟩ : n 2 = 0 ∧ n 3 = 0 := ⟨by linarith, by linarith⟩
    ext i; fin_cases i <;> first | exact hn.1 | exact hn.2 | exact h2 | exact h3
  have him' := congrArg Complex.im hlin
  simp only [ofReal_im, mul_im, ofReal_re, zero_mul, add_zero] at him'
  exact (mul_eq_zero.mp (by simpa [mul_im] using him'.symm :
    (n 2 + n 3) * (φ * ψ).im = 0)).resolve_left hsum
end WeierstrassRepresentation

/-! ### 3. Regularity Divisors and Weierstrass Periods -/
section DivisorsAndPeriods
/-- Complex conjugation extended to `OnePoint ℂ` by fixing `∞`. -/
def conjOnePoint : OnePoint ℂ → OnePoint ℂ := OnePoint.map (starRingEnd ℂ)

lemma conjOnePoint_def : conjOnePoint = OnePoint.map (starRingEnd ℂ) := rfl

@[simp, grind =] lemma conjOnePoint_infty : conjOnePoint (∞ : OnePoint ℂ) = ∞ := rfl

@[simp, grind =] lemma conjOnePoint_coe (z : ℂ) :
    conjOnePoint (z : OnePoint ℂ) = (↑(conj z) : OnePoint ℂ) := rfl

@[simp, grind =] lemma conjOnePoint_conjOnePoint (w : OnePoint ℂ) :
    conjOnePoint (conjOnePoint w) = w := by
  cases w with | infty => rfl | coe z => change (↑(conj (conj z)) : OnePoint ℂ) = ↑z; simp

lemma conjOnePoint_injective : Function.Injective conjOnePoint :=
  Function.LeftInverse.injective conjOnePoint_conjOnePoint

@[simp] lemma conjOnePoint_eq_iff {w₁ w₂ : OnePoint ℂ} :
    conjOnePoint w₁ = w₂ ↔ w₁ = conjOnePoint w₂ :=
  ⟨fun h ↦ by rw [← h, conjOnePoint_conjOnePoint], fun h ↦ by rw [h, conjOnePoint_conjOnePoint]⟩

/-- Pointwise values and vanishing/pole orders of a Weierstrass triple `(φ, ψ, dh)` on `M`. -/
@[ext]
structure WeierstrassDivisor (M : Type*) where
  /-- Value of `φ` in `ℂ ∪ {∞}`. -/
  φVal : M → OnePoint ℂ
  /-- Value of `ψ` in `ℂ ∪ {∞}`. -/
  ψVal : M → OnePoint ℂ
  /-- Vanishing/pole order of `φ`. -/
  ordPhi : M → ℤ
  /-- Vanishing/pole order of `ψ`. -/
  ordPsi : M → ℤ
  /-- Vanishing/pole order of `dh`. -/
  ordDh : M → ℤ
namespace WeierstrassDivisor
variable {M : Type*} (D : WeierstrassDivisor M) (p : M)
/-- Vanishing/pole order of `φ dh` at `p`. -/
def ordPhiDh : ℤ := D.ordPhi p + D.ordDh p

/-- Vanishing/pole order of `ψ dh` at `p`. -/
def ordPsiDh : ℤ := D.ordPsi p + D.ordDh p

/-- Vanishing/pole order of `φ ψ dh` at `p`. -/
def ordPhiPsiDh : ℤ := D.ordPhi p + D.ordPsi p + D.ordDh p

/-- Pole order `max 0 (-ordPhi p)` of `φ` at `p`. -/
def poleOrdPhi : ℤ := max 0 (-D.ordPhi p)

/-- Pole order `max 0 (-ordPsi p)` of `ψ` at `p`. -/
def poleOrdPsi : ℤ := max 0 (-D.ordPsi p)

lemma ordPhiDh_def : D.ordPhiDh p = D.ordPhi p + D.ordDh p := rfl

lemma ordPsiDh_def : D.ordPsiDh p = D.ordPsi p + D.ordDh p := rfl

lemma ordPhiPsiDh_def : D.ordPhiPsiDh p = D.ordPhi p + D.ordPsi p + D.ordDh p := rfl

lemma poleOrdPhi_def : D.poleOrdPhi p = max 0 (-D.ordPhi p) := rfl

lemma poleOrdPsi_def : D.poleOrdPsi p = max 0 (-D.ordPsi p) := rfl

/-- Regularity Condition 1: `φ(p) ≠ conj (ψ(p))` in `OnePoint ℂ`. -/
def IsRegularGauge : Prop := D.φVal p ≠ conjOnePoint (D.ψVal p)

/-- Regularity Condition 2: `ordDh p = poleOrdPhi p + poleOrdPsi p`. -/
def MatchesPoleOrder : Prop := D.ordDh p = D.poleOrdPhi p + D.poleOrdPsi p

/-- Holomorphicity of all four Weierstrass 1-forms at `p`. -/
def AreFourFormsHolomorphic : Prop :=
  0 ≤ D.ordDh p ∧ 0 ≤ D.ordPhiDh p ∧ 0 ≤ D.ordPsiDh p ∧ 0 ≤ D.ordPhiPsiDh p

/-- Non-existence of a common zero of the four Weierstrass 1-forms at `p`. -/
def HaveNoCommonZero : Prop :=
  D.ordDh p = 0 ∨ D.ordPhiDh p = 0 ∨ D.ordPsiDh p = 0 ∨ D.ordPhiPsiDh p = 0

@[simp, grind =] lemma isRegularGauge_iff :
    D.IsRegularGauge p ↔ D.φVal p ≠ conjOnePoint (D.ψVal p) := Iff.rfl

@[simp, grind =] lemma matchesPoleOrder_iff :
    D.MatchesPoleOrder p ↔ D.ordDh p = D.poleOrdPhi p + D.poleOrdPsi p := Iff.rfl

@[simp, grind =] lemma areFourFormsHolomorphic_iff : D.AreFourFormsHolomorphic p ↔
    0 ≤ D.ordDh p ∧ 0 ≤ D.ordPhiDh p ∧ 0 ≤ D.ordPsiDh p ∧ 0 ≤ D.ordPhiPsiDh p := Iff.rfl

@[simp, grind =] lemma haveNoCommonZero_iff : D.HaveNoCommonZero p ↔
    D.ordDh p = 0 ∨ D.ordPhiDh p = 0 ∨ D.ordPsiDh p = 0 ∨ D.ordPhiPsiDh p = 0 := Iff.rfl

theorem IsRegularGauge.not_both_infty {D : WeierstrassDivisor M} {p : M}
    (h : D.IsRegularGauge p) : ¬ (D.φVal p = ∞ ∧ D.ψVal p = ∞) :=
  fun ⟨h1, h2⟩ ↦ h (by simp [h1, h2])

/-- All four 1-forms are holomorphic with no common zero at `p` iff `MatchesPoleOrder` holds. -/
theorem areFourFormsHolomorphic_and_haveNoCommonZero_iff :
    D.AreFourFormsHolomorphic p ∧ D.HaveNoCommonZero p ↔ D.MatchesPoleOrder p := by
  simp only [areFourFormsHolomorphic_iff, haveNoCommonZero_iff, matchesPoleOrder_iff,
    ordPhiDh_def, ordPsiDh_def, ordPhiPsiDh_def, poleOrdPhi_def, poleOrdPsi_def]; omega

/-- Regular end predicate: `φ(p) ≠ conj ψ(p)` at the end `p`. -/
def IsRegularEnd : Prop := D.IsRegularGauge p

/-- Singular end predicate: `φ(p) = conj ψ(p)` at the end `p`. -/
def IsSingularEnd : Prop := ¬ D.IsRegularGauge p

@[simp, grind =] lemma isRegularEnd_iff : D.IsRegularEnd p ↔ D.IsRegularGauge p := Iff.rfl

@[simp, grind =] lemma isSingularEnd_iff : D.IsSingularEnd p ↔ ¬ D.IsRegularGauge p := Iff.rfl

/-- Maximum pole order among `dh, φ dh, ψ dh, φ ψ dh` at `p`. -/
def endMaxFormPoleOrder : ℤ :=
  max (max (-D.ordDh p) (-D.ordPhiDh p)) (max (-D.ordPsiDh p) (-D.ordPhiPsiDh p))

/-- Geometric end multiplicity `d_p = endMaxFormPoleOrder p - 1`. -/
def endMultiplicity : ℤ := D.endMaxFormPoleOrder p - 1

lemma endMaxFormPoleOrder_def : D.endMaxFormPoleOrder p =
    max (max (-D.ordDh p) (-D.ordPhiDh p)) (max (-D.ordPsiDh p) (-D.ordPhiPsiDh p)) := rfl

lemma endMultiplicity_def : D.endMultiplicity p = D.endMaxFormPoleOrder p - 1 := rfl

theorem endMaxFormPoleOrder_eq :
    D.endMaxFormPoleOrder p = -D.ordDh p + D.poleOrdPhi p + D.poleOrdPsi p := by
  simp only [endMaxFormPoleOrder_def, ordPhiDh_def, ordPsiDh_def, ordPhiPsiDh_def,
    poleOrdPhi_def, poleOrdPsi_def]; omega

theorem ordDh_add_one_add_endMultiplicity :
    D.ordDh p + 1 + D.endMultiplicity p = D.poleOrdPhi p + D.poleOrdPsi p := by
  rw [endMultiplicity_def, endMaxFormPoleOrder_eq]; omega
end WeierstrassDivisor
/-- Period integrals of `(φ dh, ψ dh, dh, φ ψ dh)` over a collection of cycles `Γ`. -/
@[ext]
structure WeierstrassPeriods (Γ : Type*) where
  /-- Period integral `∮_γ φ dh`. -/
  intPhiDh : Γ → ℂ
  /-- Period integral `∮_γ ψ dh`. -/
  intPsiDh : Γ → ℂ
  /-- Period integral `∮_γ dh`. -/
  intDh : Γ → ℂ
  /-- Period integral `∮_γ φ ψ dh`. -/
  intPhiPsiDh : Γ → ℂ
namespace WeierstrassPeriods
variable {Γ : Type*} (P : WeierstrassPeriods Γ)
/-- Horizontal period condition `∮_γ φ dh = -conj (∮_γ ψ dh)`. -/
def SatisfiesHorizontalPeriod : Prop := ∀ γ, P.intPhiDh γ = -conj (P.intPsiDh γ)

/-- Vertical period condition `Re (∮_γ dh) = Re (∮_γ φ ψ dh) = 0`. -/
def SatisfiesVerticalPeriod : Prop := ∀ γ, (P.intDh γ).re = 0 ∧ (P.intPhiPsiDh γ).re = 0

/-- Combined Weierstrass period closure condition. -/
def SatisfiesPeriodCond : Prop := P.SatisfiesHorizontalPeriod ∧ P.SatisfiesVerticalPeriod

@[simp, grind =] lemma satisfiesHorizontalPeriod_iff :
    P.SatisfiesHorizontalPeriod ↔ ∀ γ, P.intPhiDh γ = -conj (P.intPsiDh γ) := Iff.rfl

@[simp, grind =] lemma satisfiesVerticalPeriod_iff :
    P.SatisfiesVerticalPeriod ↔ ∀ γ, (P.intDh γ).re = 0 ∧ (P.intPhiPsiDh γ).re = 0 := Iff.rfl

@[simp, grind =] lemma satisfiesPeriodCond_iff :
    P.SatisfiesPeriodCond ↔ P.SatisfiesHorizontalPeriod ∧ P.SatisfiesVerticalPeriod := Iff.rfl

/-- Real period vector `2 Re ∮_γ Θ ∈ ℝ_1^4`. -/
def realPeriodVector (γ : Γ) : Fin 4 → ℝ := fun i ↦ 2 *
  (weierstrassVecOfForms (P.intPhiDh γ) (P.intPsiDh γ) (P.intDh γ) (P.intPhiPsiDh γ) i).re

@[simp, grind =] lemma realPeriodVector_apply (γ : Γ) (i : Fin 4) : P.realPeriodVector γ i = 2 *
    (weierstrassVecOfForms (P.intPhiDh γ) (P.intPsiDh γ) (P.intDh γ) (P.intPhiPsiDh γ) i).re := rfl

theorem realPeriodVector_eq_zero_iff : (∀ γ, P.realPeriodVector γ = 0) ↔ P.SatisfiesPeriodCond := by
  refine ⟨fun h ↦ ⟨fun γ ↦ ?_, fun γ ↦ ?_⟩, fun ⟨hh, hv⟩ γ ↦ ?_⟩
  · have h0 := congrFun (h γ) 0; have h1 := congrFun (h γ) 1
    apply Complex.ext <;> simp at h0 h1 ⊢ <;> linarith
  · have h2 := congrFun (h γ) 2; have h3 := congrFun (h γ) 3
    simp at h2 h3; exact ⟨by linarith, by linarith⟩
  · ext i; fin_cases i <;>
      simp [congrArg Complex.re (hh γ), congrArg Complex.im (hh γ), (hv γ).1, (hv γ).2]
end WeierstrassPeriods
end DivisorsAndPeriods

/-! ### 4. Spinor `SL(2, ℂ)` Lorentz Action and Real Dilations -/
section SL2CAction
/-- Spinor `2 × 2` matrix `[[Θ 3 - Θ 2, Θ 0 + i Θ 1], [Θ 0 - i Θ 1, Θ 3 + Θ 2]]`. -/
def spinorMatrix (Θ : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![Θ 3 - Θ 2, Θ 0 + I * Θ 1], ![Θ 0 - I * Θ 1, Θ 3 + Θ 2]]

/-- Inverse map recovering `Θ ∈ ℂ^4` from its spinor `2 × 2` matrix. -/
noncomputable def vecOfSpinorMatrix (H : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(H 0 1 + H 1 0) / 2, -I * (H 0 1 - H 1 0) / 2, (H 1 1 - H 0 0) / 2, (H 1 1 + H 0 0) / 2]

lemma vecOfSpinorMatrix_spinorMatrix (Θ : Fin 4 → ℂ) : vecOfSpinorMatrix (spinorMatrix Θ) = Θ := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vecOfSpinorMatrix, spinorMatrix,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] <;> ring_nf
  rw [I_sq]; ring

lemma spinorMatrix_vecOfSpinorMatrix (H : Matrix (Fin 2) (Fin 2) ℂ) :
    spinorMatrix (vecOfSpinorMatrix H) = H := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, spinorMatrix, vecOfSpinorMatrix, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] <;> ring_nf
  all_goals (rw [I_sq]; ring)

private lemma det_spinorMatrix (Θ : Fin 4 → ℂ) :
    (spinorMatrix Θ).det = -complexMinkowski31Quad Θ := by
  rw [Matrix.det_fin_two]; simp only [spinorMatrix, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, complexMinkowski31Quad_apply]; linear_combination Θ 1 ^ 2 * I_sq

private lemma spinorMatrix_weierstrassVec (φ ψ dh : ℂ) : spinorMatrix (weierstrassVec φ ψ dh) =
    Matrix.of ![![2 * φ * ψ * dh, 2 * φ * dh], ![2 * ψ * dh, 2 * dh]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, spinorMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, weierstrassVec_zero, weierstrassVec_one, weierstrassVec_two,
      weierstrassVec_three] <;> ring_nf
  all_goals (rw [I_sq]; ring)
variable (g : SpecialLinearGroup (Fin 2) ℂ)
/-- Möbius transformation of `φ` under `g ∈ SL(2, ℂ)`. -/
noncomputable def sl2Phi (φ : ℂ) : ℂ := (g.1 0 0 * φ + g.1 0 1) / (g.1 1 0 * φ + g.1 1 1)

/-- Conjugate Möbius transformation of `ψ` under `g ∈ SL(2, ℂ)`. -/
noncomputable def sl2Psi (ψ : ℂ) : ℂ :=
  (conj (g.1 0 0) * ψ + conj (g.1 0 1)) / (conj (g.1 1 0) * ψ + conj (g.1 1 1))

/-- Induced transformation of `dh` under `g ∈ SL(2, ℂ)`. -/
def sl2Dh (φ ψ dh : ℂ) : ℂ := (g.1 1 0 * φ + g.1 1 1) * (conj (g.1 1 0) * ψ + conj (g.1 1 1)) * dh

lemma sl2Phi_def (φ : ℂ) : sl2Phi g φ = (g.1 0 0 * φ + g.1 0 1) / (g.1 1 0 * φ + g.1 1 1) := rfl

lemma sl2Psi_def (ψ : ℂ) : sl2Psi g ψ =
    (conj (g.1 0 0) * ψ + conj (g.1 0 1)) / (conj (g.1 1 0) * ψ + conj (g.1 1 1)) := rfl

lemma sl2Dh_def (φ ψ dh : ℂ) :
    sl2Dh g φ ψ dh = (g.1 1 0 * φ + g.1 1 1) * (conj (g.1 1 0) * ψ + conj (g.1 1 1)) * dh := rfl

/-- Complexified Lorentz linear map induced by `g ∈ SL(2, ℂ)` via `H ↦ g H gᴴ`. -/
noncomputable def sl2ComplexLorentzMap : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun Θ := vecOfSpinorMatrix (g.1 * spinorMatrix Θ * g.1.conjTranspose)
  map_add' u v := by
    have h : spinorMatrix (u + v) = spinorMatrix u + spinorMatrix v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinorMatrix] <;> ring
    rw [h, Matrix.mul_add, Matrix.add_mul]; ext i; fin_cases i <;> simp [vecOfSpinorMatrix] <;> ring
  map_smul' c v := by
    have h : spinorMatrix (c • v) = c • spinorMatrix v := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spinorMatrix] <;> ring
    rw [h, Matrix.mul_smul, Matrix.smul_mul]
    ext i; fin_cases i <;> simp [vecOfSpinorMatrix] <;> ring

private lemma sl2ComplexLorentzMap_ofReal_im_zero (v : Fin 4 → ℝ) (i : Fin 4) :
    (sl2ComplexLorentzMap g (fun j ↦ (v j : ℂ)) i).im = 0 := by
  have hreal : (spinorMatrix (fun j ↦ (v j : ℂ))).conjTranspose =
      spinorMatrix (fun j ↦ (v j : ℂ)) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [spinorMatrix, Matrix.conjTranspose_apply]; ring
  set H := g.1 * spinorMatrix (fun j ↦ (v j : ℂ)) * g.1.conjTranspose
  have hH : H.conjTranspose = H := by
    simp only [H, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hreal,
      Matrix.mul_assoc]
  have hdiag : ∀ k : Fin 2, (H k k).im = 0 := fun k ↦ by
    have := congrArg Complex.im (congrFun (congrFun hH k) k)
    simp only [Matrix.conjTranspose_apply, star_def, conj_im] at this; linarith
  have h01 : H 1 0 = conj (H 0 1) := by
    simpa [Matrix.conjTranspose_apply, star_def] using (congrFun (congrFun hH 1) 0).symm
  change (vecOfSpinorMatrix H i).im = 0
  fin_cases i <;> simp [vecOfSpinorMatrix, h01, hdiag 0, hdiag 1]

/-- Real Lorentz linear map on `ℝ_1^4` induced by `g ∈ SL(2, ℂ)`. -/
noncomputable def sl2LorentzMap : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun v i := (sl2ComplexLorentzMap g (fun j ↦ (v j : ℂ)) i).re
  map_add' u v := by
    have h : (fun j ↦ ((u + v) j : ℂ)) = (fun j ↦ (u j : ℂ)) + fun j ↦ (v j : ℂ) :=
      funext fun _ ↦ ofReal_add _ _
    ext i; change (sl2ComplexLorentzMap g (fun j ↦ ((u + v) j : ℂ)) i).re = _; rw [h, map_add]; rfl
  map_smul' c v := by
    have h : (fun j ↦ ((c • v) j : ℂ)) = (c : ℂ) • fun j ↦ (v j : ℂ) :=
      funext fun _ ↦ ofReal_mul _ _
    ext i; change (sl2ComplexLorentzMap g (fun j ↦ ((c • v) j : ℂ)) i).re = _
    rw [h, map_smul]; simp

lemma sl2LorentzMap_apply (v : Fin 4 → ℝ) (i : Fin 4) :
    sl2LorentzMap g v i = (sl2ComplexLorentzMap g (fun j ↦ (v j : ℂ)) i).re := rfl

lemma sl2ComplexLorentzMap_ofReal (v : Fin 4 → ℝ) :
    sl2ComplexLorentzMap g (fun j ↦ (v j : ℂ)) = fun i ↦ (sl2LorentzMap g v i : ℂ) := by
  ext i; exact Complex.ext rfl (sl2ComplexLorentzMap_ofReal_im_zero g v i)

/-- The spinor map `sl2LorentzMap g` is a Lorentz transformation of `ℝ_1^4`. -/
theorem isLorentz31Transformation_sl2LorentzMap : IsLorentz31Transformation (sl2LorentzMap g) := by
  rw [isLorentz31Transformation_iff_quad]; intro v
  have hdet : (g.1 * spinorMatrix (fun j ↦ (v j : ℂ)) * g.1.conjTranspose).det =
      (spinorMatrix (fun j ↦ (v j : ℂ))).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, SpecialLinearGroup.det_coe]; simp
  rw [← spinorMatrix_vecOfSpinorMatrix (g.1 * _ * _), det_spinorMatrix, det_spinorMatrix,
    neg_inj] at hdet
  change complexMinkowski31Quad (sl2ComplexLorentzMap g fun j ↦ (v j : ℂ)) = _ at hdet
  rw [sl2ComplexLorentzMap_ofReal] at hdet
  simpa [complexMinkowski31Quad_apply, minkowski31Quad_apply, sq] using congrArg Complex.re hdet

/-- Compatibility of the `SL(2, ℂ)` action on `(φ, ψ, dh)` with `sl2ComplexLorentzMap g`. -/
theorem weierstrassVec_sl2_eq_sl2ComplexLorentzMap {φ ψ dh : ℂ}
    (hφ : g.1 1 0 * φ + g.1 1 1 ≠ 0) (hψ : conj (g.1 1 0) * ψ + conj (g.1 1 1) ≠ 0) :
    weierstrassVec (sl2Phi g φ) (sl2Psi g ψ) (sl2Dh g φ ψ dh) =
      sl2ComplexLorentzMap g (weierstrassVec φ ψ dh) := by
  have h1 : sl2Phi g φ * sl2Dh g φ ψ dh =
      (g.1 0 0 * φ + g.1 0 1) * (conj (g.1 1 0) * ψ + conj (g.1 1 1)) * dh := by
    rw [sl2Phi_def, sl2Dh_def, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hφ]
  have h2 : sl2Psi g ψ * sl2Dh g φ ψ dh =
      (g.1 1 0 * φ + g.1 1 1) * (conj (g.1 0 0) * ψ + conj (g.1 0 1)) * dh := by
    have hc := div_mul_cancel₀ (conj (g.1 0 0) * ψ + conj (g.1 0 1)) hψ
    rw [sl2Psi_def, sl2Dh_def]; linear_combination (g.1 1 0 * φ + g.1 1 1) * dh * hc
  have h3 : sl2Phi g φ * sl2Psi g ψ * sl2Dh g φ ψ dh =
      (g.1 0 0 * φ + g.1 0 1) * (conj (g.1 0 0) * ψ + conj (g.1 0 1)) * dh := by
    rw [mul_assoc, h2, sl2Phi_def, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hφ]
  have hsp : spinorMatrix (weierstrassVec (sl2Phi g φ) (sl2Psi g ψ) (sl2Dh g φ ψ dh)) =
      g.1 * spinorMatrix (weierstrassVec φ ψ dh) * g.1.conjTranspose := by
    rw [spinorMatrix_weierstrassVec, spinorMatrix_weierstrassVec]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, star_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination 2 * h3
    · linear_combination 2 * h1
    · linear_combination 2 * h2
    · rw [sl2Dh_def]; ring
  rw [← vecOfSpinorMatrix_spinorMatrix (weierstrassVec (sl2Phi g φ) (sl2Psi g ψ) _), hsp]; rfl

theorem sl2Phi_sub_conj_sl2Psi {φ ψ : ℂ}
    (hφ : g.1 1 0 * φ + g.1 1 1 ≠ 0) (hψ : conj (g.1 1 0) * ψ + conj (g.1 1 1) ≠ 0) :
    sl2Phi g φ - conj (sl2Psi g ψ) =
      (φ - conj ψ) / ((g.1 1 0 * φ + g.1 1 1) * (g.1 1 0 * conj ψ + g.1 1 1)) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hψ' : g.1 1 0 * conj ψ + g.1 1 1 ≠ 0 :=
    fun h0 ↦ hψ (by simpa using congrArg (starRingEnd ℂ) h0)
  simp only [sl2Phi_def, sl2Psi_def, map_div₀, map_add, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [div_sub_div _ _ hφ hψ']; congr 1; linear_combination (φ - conj ψ) * hdet

theorem sl2Phi_ne_conj_sl2Psi {φ ψ : ℂ} (hφ : g.1 1 0 * φ + g.1 1 1 ≠ 0)
    (hψ : conj (g.1 1 0) * ψ + conj (g.1 1 1) ≠ 0) (hreg : φ ≠ conj ψ) :
    sl2Phi g φ ≠ conj (sl2Psi g ψ) := by
  rw [← sub_ne_zero, sl2Phi_sub_conj_sl2Psi g hφ hψ]
  exact div_ne_zero (sub_ne_zero.mpr hreg)
    (mul_ne_zero hφ fun h0 ↦ hψ (by simpa using congrArg (starRingEnd ℂ) h0))

theorem weierstrassMetricFactor_sl2 {φ ψ dh : ℂ} (hφ : g.1 1 0 * φ + g.1 1 1 ≠ 0)
    (hψ : conj (g.1 1 0) * ψ + conj (g.1 1 1) ≠ 0) :
    weierstrassMetricFactor (sl2Phi g φ) (sl2Psi g ψ) (sl2Dh g φ ψ dh) =
      weierstrassMetricFactor φ ψ dh := by
  rw [weierstrassMetricFactor_def, weierstrassMetricFactor_def, sl2Phi_sub_conj_sl2Psi g hφ hψ,
    sl2Dh_def]
  have hnorm_eq : Complex.normSq (g.1 1 0 * conj ψ + g.1 1 1) =
      Complex.normSq (conj (g.1 1 0) * ψ + conj (g.1 1 1)) := by
    rw [← Complex.normSq_conj (g.1 1 0 * conj ψ + g.1 1 1)]; simp
  have hne : Complex.normSq (g.1 1 0 * φ + g.1 1 1) *
      Complex.normSq (conj (g.1 1 0) * ψ + conj (g.1 1 1)) ≠ 0 :=
    mul_ne_zero (Complex.normSq_pos.mpr hφ).ne' (Complex.normSq_pos.mpr hψ).ne'
  simp only [map_div₀, map_mul, hnorm_eq]
  linear_combination Complex.normSq dh * div_mul_cancel₀ (Complex.normSq (φ - conj ψ)) hne

/-- Induced `SL(2, ℂ)` action on `WeierstrassPeriods Γ`. -/
noncomputable def sl2Periods {Γ : Type*} (P : WeierstrassPeriods Γ) : WeierstrassPeriods Γ :=
  let Θ : Γ → Fin 4 → ℂ := fun γ ↦ sl2ComplexLorentzMap g
    (weierstrassVecOfForms (P.intPhiDh γ) (P.intPsiDh γ) (P.intDh γ) (P.intPhiPsiDh γ))
  ⟨fun γ ↦ reconstructPhiDh (Θ γ), fun γ ↦ reconstructPsiDh (Θ γ),
   fun γ ↦ reconstructDh (Θ γ), fun γ ↦ reconstructPhiPsiDh (Θ γ)⟩

theorem satisfiesPeriodCond_sl2Periods {Γ : Type*} {P : WeierstrassPeriods Γ}
    (hP : P.SatisfiesPeriodCond) : (sl2Periods g P).SatisfiesPeriodCond := by
  have hre : ∀ z : Fin 4 → ℂ,
      (fun i ↦ (sl2ComplexLorentzMap g z i).re) = sl2LorentzMap g (fun i ↦ (z i).re) := fun z ↦ by
    have hdec : z = (fun i ↦ ((z i).re : ℂ)) + I • (fun i ↦ ((z i).im : ℂ)) := by
      ext i; simpa [mul_comm] using (Complex.re_add_im (z i)).symm
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, sl2ComplexLorentzMap_ofReal, sl2ComplexLorentzMap_ofReal]; ext i; simp
  rw [← WeierstrassPeriods.realPeriodVector_eq_zero_iff] at hP ⊢; intro γ
  have hvec : (sl2Periods g P).realPeriodVector γ = sl2LorentzMap g (P.realPeriodVector γ) := by
    change (2 : ℝ) • _ = sl2LorentzMap g ((2 : ℝ) • _); rw [map_smul]; ext i
    simp only [sl2Periods, weierstrassVecOfForms_reconstruct, Pi.smul_apply, smul_eq_mul,
      congrFun (hre _) i]
  rw [hvec, hP γ, map_zero]

/-- Real dilation `dh ↦ r * dh` of the height differential. -/
def dilationDh (r : ℝ) (dh : ℂ) : ℂ := (r : ℂ) * dh

lemma dilationDh_def (r : ℝ) (dh : ℂ) : dilationDh r dh = (r : ℂ) * dh := rfl

lemma weierstrassVec_dilationDh (r : ℝ) (φ ψ dh : ℂ) :
    weierstrassVec φ ψ (dilationDh r dh) = (r : ℂ) • weierstrassVec φ ψ dh := by
  ext i; fin_cases i <;> simp [dilationDh_def] <;> ring

lemma weierstrassMetricFactor_dilationDh (r : ℝ) (φ ψ dh : ℂ) :
    weierstrassMetricFactor φ ψ (dilationDh r dh) = r ^ 2 * weierstrassMetricFactor φ ψ dh := by
  simp only [weierstrassMetricFactor_def, dilationDh_def, map_mul, Complex.normSq_ofReal]; ring

/-- Real dilation of `WeierstrassPeriods`. -/
def dilationPeriods {Γ : Type*} (r : ℝ) (P : WeierstrassPeriods Γ) : WeierstrassPeriods Γ :=
  ⟨fun γ ↦ (r : ℂ) * P.intPhiDh γ, fun γ ↦ (r : ℂ) * P.intPsiDh γ,
   fun γ ↦ (r : ℂ) * P.intDh γ, fun γ ↦ (r : ℂ) * P.intPhiPsiDh γ⟩

theorem satisfiesPeriodCond_dilationPeriods {Γ : Type*} (r : ℝ) {P : WeierstrassPeriods Γ}
    (hP : P.SatisfiesPeriodCond) : (dilationPeriods r P).SatisfiesPeriodCond :=
  ⟨fun γ ↦ by simp [dilationPeriods, hP.1 γ],
   fun γ ↦ by simp [dilationPeriods, (hP.2 γ).1, (hP.2 γ).2]⟩

/-- Explicit `SL(2, ℂ)` element normalizing any finite regular end `(z₀, w₀)` with `z₀ ≠ conj w₀`
to `(φ, ψ) = (0, ∞)`. -/
noncomputable def normalizeRegularEnd (z₀ w₀ : ℂ) (h : z₀ ≠ conj w₀) :
    SpecialLinearGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![1, -z₀], ![(z₀ - conj w₀)⁻¹, -((z₀ - conj w₀)⁻¹ * conj w₀)]], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hne : z₀ - conj w₀ ≠ 0 := sub_ne_zero.mpr h; field_simp [hne]; ring⟩

theorem normalizeRegularEnd_spec {z₀ w₀ : ℂ} (h : z₀ ≠ conj w₀) :
    sl2Phi (normalizeRegularEnd z₀ w₀ h) z₀ = 0 ∧
      conj ((normalizeRegularEnd z₀ w₀ h).1 1 0) * w₀ +
        conj ((normalizeRegularEnd z₀ w₀ h).1 1 1) = 0 ∧
      conj ((normalizeRegularEnd z₀ w₀ h).1 0 0) * w₀ +
        conj ((normalizeRegularEnd z₀ w₀ h).1 0 1) ≠ 0 := by
  refine ⟨by rw [sl2Phi_def]; simp [normalizeRegularEnd], by simp [normalizeRegularEnd], ?_⟩
  intro h0; apply h
  simp only [normalizeRegularEnd, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_one, one_mul, map_neg] at h0
  have h1 := congrArg (starRingEnd ℂ) (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0))
  simpa using h1.symm
end SL2CAction

/-! ### 5. Conformal Gaussian Curvature and Total Curvature Integrals -/
section ConformalCurvature
open InnerProductSpace MeasureTheory Filter Topology Gradient
/-- Isothermal Gaussian curvature `K(z) = -Δ(log E)(z) / (2 E(z))` of `ds² = E(z) (du² + dv²)`. -/
noncomputable def conformalGaussCurvature (E : ℂ → ℝ) (z : ℂ) : ℝ :=
  -(Δ (fun w ↦ Real.log (E w)) z) / (2 * E z)
/-- Gaussian curvature area density `(K dA)(z) = K(z) E(z)` with respect to `du dv`. -/
noncomputable def conformalCurvatureDensity (E : ℂ → ℝ) (z : ℂ) : ℝ :=
  conformalGaussCurvature E z * E z
/-- Total Gaussian curvature `∫_Ω K dA` as a Lebesgue integral over `Ω ⊆ ℂ`. -/
noncomputable def totalGaussCurvature (E : ℂ → ℝ) (Ω : Set ℂ) : ℝ :=
  ∫ z in Ω, conformalCurvatureDensity E z
theorem conformalCurvatureDensity_eq_neg_half_laplacian_log {E : ℂ → ℝ} {z : ℂ} (hE : E z ≠ 0) :
    conformalCurvatureDensity E z = -(Δ (fun w ↦ Real.log (E w)) z) / 2 := by
  unfold conformalCurvatureDensity conformalGaussCurvature; field_simp [hE]
private lemma laplacian_log_comp_normSq {u : ℂ → ℂ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) (huz : u z ≠ 0) :
    Δ (fun w ↦ Real.log (Complex.normSq (u w))) z =
      -(‖u z‖ ^ 2)⁻¹ ^ 2 * ‖∇ (fun w ↦ ‖u w‖ ^ 2) z‖ ^ 2 +
        (‖u z‖ ^ 2)⁻¹ * Δ (fun w ↦ ‖u w‖ ^ 2) z := by
  have hpos : 0 < ‖u z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr huz)
  have hdF : deriv Real.log =ᶠ[𝓝 (‖u z‖ ^ 2)] fun t ↦ t⁻¹ :=
    (lt_mem_nhds hpos).mono fun _ ht ↦ (Real.hasDerivAt_log ht.ne').deriv
  rw [show (fun w ↦ Real.log (Complex.normSq (u w))) = Real.log ∘ fun w ↦ ‖u w‖ ^ 2 by
      funext w; simp [Complex.sq_norm],
    (show ContDiffAt ℝ 2 Real.log (‖u z‖ ^ 2) from contDiffAt_id.log hpos.ne').laplacian_comp
      (q := fun w ↦ ‖u w‖ ^ 2) (hu.norm_sq ℝ),
    (Real.hasDerivAt_log hpos.ne').deriv, hdF.deriv_eq, (hasDerivAt_inv hpos.ne').deriv, inv_pow]
theorem laplacian_log_normSq_of_analyticAt {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hfz : f z ≠ 0) :
    Δ (fun w ↦ Real.log (Complex.normSq (f w))) z = 0 := by
  rw [laplacian_log_comp_normSq (hf.contDiffAt.restrict_scalars ℝ) hfz,
    TauCeti.norm_gradient_norm_sq_sq_of_differentiableAt hf.differentiableAt,
    TauCeti.laplacian_norm_sq_of_analyticAt hf]
  field_simp [(sq_pos_of_pos (norm_pos_iff.mpr hfz)).ne']; ring
private lemma laplacian_conj_of_analyticAt {ψ : ℂ → ℂ} {z : ℂ} (hψ : AnalyticAt ℂ ψ z) :
    Δ (fun w ↦ conj (ψ w)) z = 0 := by
  rw [show (fun w ↦ conj (ψ w)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ ψ from rfl,
    laplacian_eq_iteratedFDeriv_complexPlane]; dsimp only
  rw [Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
    (hψ.contDiffAt.restrict_scalars ℝ) le_rfl]
  change Complex.conjCLE (iteratedFDeriv ℝ 2 ψ z ![1, 1]) +
    Complex.conjCLE (iteratedFDeriv ℝ 2 ψ z ![I, I]) = 0
  rw [← map_add]; simpa [laplacian_eq_iteratedFDeriv_complexPlane] using
    congrArg Complex.conjCLE (show Δ ψ z = 0 from hψ.harmonicAt.2.self_of_nhds)
theorem laplacian_log_normSq_sub_conj_of_analyticAt {φ ψ : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ z) (hψ : AnalyticAt ℂ ψ z) (hreg : φ z ≠ conj (ψ z)) :
    Δ (fun w ↦ Real.log (Complex.normSq (φ w - conj (ψ w)))) z =
      8 * (deriv φ z * conj (deriv ψ z) / (φ z - conj (ψ z)) ^ 2).re := by
  set u : ℂ → ℂ := fun w ↦ φ w - conj (ψ w)
  have hcψR : ContDiffAt ℝ 2 (fun w ↦ conj (ψ w)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (hψ.contDiffAt.restrict_scalars ℝ)
  have hu : ContDiffAt ℝ 2 u z := (hφ.contDiffAt.restrict_scalars ℝ).sub hcψR
  have huz : u z ≠ 0 := sub_ne_zero.mpr hreg
  have hfd_cψ := (Complex.conjCLE.hasFDerivAt.comp z
    (hψ.differentiableAt.restrictScalars ℝ).hasFDerivAt).fderiv
  have hfd_u : fderiv ℝ u z = fderiv ℝ φ z - fderiv ℝ (fun w ↦ conj (ψ w)) z :=
    ((hφ.differentiableAt.restrictScalars ℝ).hasFDerivAt.sub
      (hcψR.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hφd := hφ.differentiableAt.fderiv_restrictScalars_eq_smul_deriv ℝ
  have hψd := hψ.differentiableAt.fderiv_restrictScalars_eq_smul_deriv ℝ
  have hu1 : fderiv ℝ u z 1 = deriv φ z - conj (deriv ψ z) := by
    simp [hfd_u, show fderiv ℝ (fun w ↦ conj (ψ w)) z = _ from hfd_cψ, hφd 1, hψd 1]
  have huI : fderiv ℝ u z I = I * (deriv φ z + conj (deriv ψ z)) := by
    simp only [hfd_u, sub_apply, show fderiv ℝ (fun w ↦ conj (ψ w)) z = _ from hfd_cψ,
      ContinuousLinearMap.comp_apply, hφd I, hψd I, smul_eq_mul, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, map_mul, conj_I]; ring
  have hΔu : Δ u z = 0 := by
    change Δ (φ - fun w ↦ conj (ψ w)) z = 0
    rw [(hφ.contDiffAt.restrict_scalars ℝ).laplacian_sub hcψR,
      show Δ φ z = 0 from hφ.harmonicAt.2.self_of_nhds, laplacian_conj_of_analyticAt hψ, sub_self]
  have hΔq : Δ (fun w ↦ ‖u w‖ ^ 2) z = 4 * (‖deriv φ z‖ ^ 2 + ‖deriv ψ z‖ ^ 2) := by
    rw [hu.laplacian_norm_sq Complex.orthonormalBasisOneI, hΔu, Fin.sum_univ_two]
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one, hu1,
      huI, inner_zero_right, norm_mul, norm_I, one_mul, Complex.sq_norm, Complex.normSq_apply,
      sub_re, sub_im, add_re, add_im, conj_re, conj_im]; ring
  have hgrad : ‖∇ (fun w ↦ ‖u w‖ ^ 2) z‖ ^ 2 = 4 * (‖u z‖ ^ 2 * (‖deriv φ z‖ ^ 2 +
      ‖deriv ψ z‖ ^ 2) - 2 * (conj (u z) ^ 2 * deriv φ z * conj (deriv ψ z)).re) := by
    rw [← Complex.orthonormalBasisOneI.sum_sq_inner_left,
      Finset.sum_congr rfl fun i _ ↦ by rw [inner_gradient_left],
      (hu.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv, Fin.sum_univ_two,
      Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.coe_orthonormalBasisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, hu1, huI, Complex.inner,
      Complex.normSq_apply, sq, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
      I_re, I_im]; ring
  have hdiv : (deriv φ z * conj (deriv ψ z) / u z ^ 2).re =
      (conj (u z) ^ 2 * deriv φ z * conj (deriv ψ z)).re / (‖u z‖ ^ 2) ^ 2 := by
    rw [show deriv φ z * conj (deriv ψ z) / u z ^ 2 =
      conj (u z) ^ 2 * deriv φ z * conj (deriv ψ z) / (((‖u z‖ ^ 2) ^ 2 : ℝ) : ℂ) by
        rw [ofReal_pow, show ((‖u z‖ ^ 2 : ℝ) : ℂ) = u z * conj (u z) by
          rw [Complex.mul_conj, Complex.sq_norm]]
        field_simp [huz, (by rwa [ne_eq, map_eq_zero] : conj (u z) ≠ 0)],
      Complex.div_ofReal_re]
  rw [laplacian_log_comp_normSq hu huz, hgrad, hΔq, hdiv]
  field_simp [(sq_pos_of_pos (norm_pos_iff.mpr huz)).ne']; ring
section WeierstrassCurv
variable {φ ψ f_h : ℂ → ℂ} {z : ℂ} (hφ : AnalyticAt ℂ φ z) (hψ : AnalyticAt ℂ ψ z)
  (hf : AnalyticAt ℂ f_h z) (hreg : φ z ≠ conj (ψ z)) (hfz : f_h z ≠ 0)
include hφ hψ hf hreg hfz
private lemma laplacian_log_weierstrassMetricFactor :
    Δ (fun w ↦ Real.log (4 * weierstrassMetricFactor (φ w) (ψ w) (f_h w))) z =
      8 * (deriv φ z * conj (deriv ψ z) / (φ z - conj (ψ z)) ^ 2).re := by
  have h1 : ContDiffAt ℝ 2 (fun w ↦ Complex.normSq (φ w - conj (ψ w))) z := by
    simpa [Complex.sq_norm] using ((hφ.contDiffAt.restrict_scalars ℝ).sub
      (Complex.conjCLE.contDiff.contDiffAt.comp z (hψ.contDiffAt.restrict_scalars ℝ))).norm_sq ℝ
  have h2 : ContDiffAt ℝ 2 (fun w ↦ Complex.normSq (f_h w)) z := by
    simpa [Complex.sq_norm] using (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ
  have h1p := Complex.normSq_pos.mpr (sub_ne_zero.mpr hreg); have h2p := Complex.normSq_pos.mpr hfz
  have hev : (fun w ↦ Real.log (4 * weierstrassMetricFactor (φ w) (ψ w) (f_h w))) =ᶠ[𝓝 z]
      ((fun _ ↦ Real.log 4) + fun w ↦ Real.log (Complex.normSq (φ w - conj (ψ w)))) +
        fun w ↦ Real.log (Complex.normSq (f_h w)) :=
    ((h1.continuousAt.eventually (lt_mem_nhds h1p)).and
      (h2.continuousAt.eventually (lt_mem_nhds h2p))).mono fun w ⟨hw1, hw2⟩ ↦ by
        simp only [Pi.add_apply, weierstrassMetricFactor_def]
        rw [Real.log_mul (by norm_num) (mul_pos hw1 hw2).ne', Real.log_mul hw1.ne' hw2.ne',
          add_assoc]
  rw [(laplacian_congr_nhds hev).eq_of_nhds,
    (show ContDiffAt ℝ 2 ((fun _ ↦ Real.log 4) +
      fun w ↦ Real.log (Complex.normSq (φ w - conj (ψ w)))) z from
      contDiffAt_const.add (h1.log h1p.ne')).laplacian_add (h2.log h2p.ne'),
    laplacian_log_normSq_of_analyticAt hf hfz, add_zero,
    contDiffAt_const.laplacian_add (h1.log h1p.ne'), laplacian_const, Pi.zero_apply, zero_add]
  exact laplacian_log_normSq_sub_conj_of_analyticAt hφ hψ hreg
theorem conformalCurvatureDensity_weierstrassMetricFactor :
    conformalCurvatureDensity (fun w ↦ 4 * weierstrassMetricFactor (φ w) (ψ w) (f_h w)) z =
      -4 * (deriv φ z * conj (deriv ψ z) / (φ z - conj (ψ z)) ^ 2).re := by
  rw [conformalCurvatureDensity_eq_neg_half_laplacian_log (mul_pos (by norm_num)
      ((weierstrassMetricFactor_pos_iff _ _ _).mpr ⟨hreg, hfz⟩)).ne',
    laplacian_log_weierstrassMetricFactor hφ hψ hf hreg hfz]; ring
/-- **Weierstrass Gaussian curvature**:
`K(z) = -Re(φ' conj(ψ') / (φ - conj ψ)²) / (|φ - conj ψ|² |f_h|²)`. -/
theorem conformalGaussCurvature_weierstrassMetricFactor :
    conformalGaussCurvature (fun w ↦ 4 * weierstrassMetricFactor (φ w) (ψ w) (f_h w)) z =
      -(deriv φ z * conj (deriv ψ z) / (φ z - conj (ψ z)) ^ 2).re /
        weierstrassMetricFactor (φ z) (ψ z) (f_h z) := by
  unfold conformalGaussCurvature; rw [laplacian_log_weierstrassMetricFactor hφ hψ hf hreg hfz]
  field_simp [((weierstrassMetricFactor_pos_iff _ _ _).mpr ⟨hreg, hfz⟩).ne']; ring
theorem conformalGaussCurvature_of_wirtingerDeriv_eq_weierstrassVec {X : ℂ → Fin 4 → ℝ}
    (hX : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ X w) (hΘ : ∀ᶠ w in 𝓝 z,
      TauCeti.wirtingerDeriv (fun y j ↦ (X y j : ℂ)) w 1 = weierstrassVec (φ w) (ψ w) (f_h w)) :
    conformalGaussCurvature (fun w ↦ minkowski31Quad (fderiv ℝ X w 1)) z =
      -(deriv φ z * conj (deriv ψ z) / (φ z - conj (ψ z)) ^ 2).re /
        weierstrassMetricFactor (φ z) (ψ z) (f_h z) := by
  have heq : (fun w ↦ minkowski31Quad (fderiv ℝ X w 1)) =ᶠ[𝓝 z]
      fun w ↦ 4 * weierstrassMetricFactor (φ w) (ψ w) (f_h w) :=
    (hX.and hΘ).mono fun _ ⟨hwX, hwΘ⟩ ↦
      (minkowski31Quad_fderiv_one_of_wirtingerDeriv_eq_weierstrassVec hwX hwΘ).1
  rw [conformalGaussCurvature, show minkowski31Quad (fderiv ℝ X z 1) =
      4 * weierstrassMetricFactor (φ z) (ψ z) (f_h z) from heq.self_of_nhds,
    (laplacian_congr_nhds (heq.mono fun _ hw ↦ congrArg Real.log hw)).eq_of_nhds]
  exact conformalGaussCurvature_weierstrassMetricFactor hφ hψ hf hreg hfz
end WeierstrassCurv
theorem conformalCurvatureDensity_classicalMinimal {φ f_h : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ z) (hφz : φ z ≠ 0) (hf : AnalyticAt ℂ f_h z) (hfz : f_h z ≠ 0) :
    conformalCurvatureDensity (fun w ↦ 4 * weierstrassMetricFactor (φ w) (-(φ w)⁻¹) (f_h w)) z =
      -(4 * ‖deriv φ z‖ ^ 2 / (1 + ‖φ z‖ ^ 2) ^ 2) := by
  have hcj : conj (φ z) ≠ 0 := by rwa [ne_eq, map_eq_zero]
  have hreg : φ z ≠ conj (-(φ z)⁻¹) := fun h ↦ by
    have hre := congrArg (Complex.re ∘ (· * conj (φ z))) h
    simp only [Function.comp_apply, map_neg, map_inv₀, neg_mul, inv_mul_cancel₀ hcj,
      Complex.mul_conj, ofReal_re, neg_re, one_re] at hre; linarith [Complex.normSq_nonneg (φ z)]
  rw [conformalCurvatureDensity_weierstrassMetricFactor hφ
    (show AnalyticAt ℂ (fun w ↦ -(φ w)⁻¹) z from (hφ.inv hφz).neg) hf hreg hfz]
  have hdψ : deriv (fun w ↦ -(φ w)⁻¹) z = deriv φ z / φ z ^ 2 := by
    have h := ((hφ.differentiableAt.hasDerivAt.inv hφz).neg).deriv
    change deriv (fun w ↦ -(φ w)⁻¹) z = _ at h; rw [h, neg_div, neg_neg]
  have hden : φ z - conj (-(φ z)⁻¹) = ((1 + ‖φ z‖ ^ 2 : ℝ) : ℂ) / conj (φ z) := by
    rw [map_neg, map_inv₀, sub_neg_eq_add]; field_simp [hcj]
    rw [Complex.mul_conj, Complex.sq_norm]; push_cast; ring
  have hpos : ((1 + ‖φ z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < _).ne'
  rw [hdψ, show deriv φ z * conj (deriv φ z / φ z ^ 2) / (φ z - conj (-(φ z)⁻¹)) ^ 2 =
      ((‖deriv φ z‖ ^ 2 / (1 + ‖φ z‖ ^ 2) ^ 2 : ℝ) : ℂ) by
    rw [hden, map_div₀, map_pow, ofReal_div, ofReal_pow, ofReal_pow]; field_simp [hcj, hpos]
    rw [Complex.mul_conj, ← Complex.sq_norm, ofReal_pow], ofReal_re]; ring
theorem conformalCurvatureDensity_classicalMinimal_nonpos {φ f_h : ℂ → ℂ} {z : ℂ}
    (hφ : AnalyticAt ℂ φ z) (hφz : φ z ≠ 0) (hf : AnalyticAt ℂ f_h z) (hfz : f_h z ≠ 0) :
    conformalCurvatureDensity
      (fun w ↦ 4 * weierstrassMetricFactor (φ w) (-(φ w)⁻¹) (f_h w)) z ≤ 0 :=
  conformalCurvatureDensity_classicalMinimal hφ hφz hf hfz ▸ neg_nonpos.mpr (by positivity)
theorem exists_pos_conformalGaussCurvature_weierstrass :
    0 < conformalGaussCurvature (fun w ↦ 4 * weierstrassMetricFactor w w 1) I ∧
      conformalGaussCurvature (fun w ↦ 4 * weierstrassMetricFactor w w 1) I = 1 / 16 := by
  have hval : conformalGaussCurvature (fun w ↦ 4 * weierstrassMetricFactor w w 1) I = 1 / 16 := by
    have hK := conformalGaussCurvature_weierstrassMetricFactor (φ := id) (ψ := id)
      (f_h := fun _ ↦ 1) (z := I) analyticAt_id analyticAt_id analyticAt_const
      (fun h ↦ by have := congrArg Complex.im h; norm_num at this) one_ne_zero
    change conformalGaussCurvature (fun w ↦ 4 * weierstrassMetricFactor w w 1) I = _ at hK
    rw [hK]; simp only [id_eq, map_one, conj_I, sub_neg_eq_add, weierstrassMetricFactor_def,
      mul_one, show (I + I) ^ 2 = (-4 : ℂ) by linear_combination 4 * I_sq,
      show Complex.normSq (I + I) = 4 by simp [Complex.normSq_apply]; norm_num]; norm_num
  exact ⟨by rw [hval]; norm_num, hval⟩
theorem enneperMetric_eq_weierstrassMetricFactor (d : ℕ) {w : ℂ} (hw : w ≠ 0) :
    4 * (1 + ‖w ^ d‖ ^ 2) ^ 2 = 4 * weierstrassMetricFactor (w ^ d) (-(w ^ d)⁻¹) (w ^ d) := by
  have hcj : conj (w ^ d) ≠ 0 := by rw [ne_eq, map_eq_zero]; exact pow_ne_zero d hw
  rw [weierstrassMetricFactor_def, map_neg, map_inv₀, sub_neg_eq_add,
    show w ^ d + (conj (w ^ d))⁻¹ = ((1 + ‖w ^ d‖ ^ 2 : ℝ) : ℂ) / conj (w ^ d) by
      field_simp [hcj]; rw [Complex.mul_conj, Complex.sq_norm]; push_cast; ring,
    map_div₀, Complex.normSq_ofReal, Complex.normSq_conj,
    div_mul_cancel₀ _ (Complex.normSq_pos.mpr (pow_ne_zero d hw)).ne', sq]
theorem conformalCurvatureDensity_enneper {d : ℕ} (hd : 1 ≤ d) (z : ℂ) :
    conformalCurvatureDensity (fun w ↦ 4 * (1 + ‖w ^ d‖ ^ 2) ^ 2) z =
      -(4 * (d : ℝ) ^ 2 * ‖z‖ ^ (2 * d - 2) / (1 + ‖z‖ ^ (2 * d)) ^ 2) := by
  rw [conformalCurvatureDensity_eq_neg_half_laplacian_log (by positivity)]
  have hfun : (fun w : ℂ ↦ Real.log (4 * (1 + ‖w ^ d‖ ^ 2) ^ 2)) = (fun _ ↦ Real.log 4) +
      ((fun w : ℂ ↦ Real.log (1 + ‖w ^ d‖ ^ 2)) + fun w : ℂ ↦ Real.log (1 + ‖w ^ d‖ ^ 2)) := by
    funext w; simp only [Pi.add_apply]
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  have hf : AnalyticAt ℂ (fun w : ℂ ↦ w ^ d) z := analyticAt_id.pow d
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (1 + ‖w ^ d‖ ^ 2)) z :=
    (contDiffAt_const.add ((hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ)).log (by positivity)
  rw [hfun, contDiffAt_const.laplacian_add (show ContDiffAt ℝ 2
      ((fun w : ℂ ↦ Real.log (1 + ‖w ^ d‖ ^ 2)) + fun w : ℂ ↦ Real.log (1 + ‖w ^ d‖ ^ 2)) z from
      hlog.add hlog), laplacian_const, Pi.zero_apply, zero_add, hlog.laplacian_add hlog,
    TauCeti.laplacian_log_one_add_norm_sq_of_analyticAt hf,
    show deriv (fun w : ℂ ↦ w ^ d) z = (d : ℂ) * z ^ (d - 1) by simp, norm_mul,
    Complex.norm_natCast, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul,
    show (d - 1) * 2 = 2 * d - 2 by omega, mul_comm d 2]; ring
/-- **Genuine total Gaussian curvature integral**: `∫_ℂ K dA = -4π d` for `d ≥ 1`. -/
theorem totalGaussCurvature_enneper {d : ℕ} (hd : 1 ≤ d) :
    totalGaussCurvature (fun w ↦ 4 * (1 + ‖w ^ d‖ ^ 2) ^ 2) Set.univ = -(4 * Real.pi * d) := by
  rw [totalGaussCurvature, setIntegral_univ,
    show (fun z : ℂ ↦ conformalCurvatureDensity (fun w ↦ 4 * (1 + ‖w ^ d‖ ^ 2) ^ 2) z) =
      fun z : ℂ ↦ -(4 * (d : ℝ) ^ 2 * ‖z‖ ^ (2 * d - 2) / (1 + ‖z‖ ^ (2 * d)) ^ 2) from
      funext (conformalCurvatureDensity_enneper hd), ← Complex.integral_comp_polarCoord_symm]
  set F : ℝ → ℝ := fun r ↦ -(4 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2)
  have hpolar : (∫ p in polarCoord.target,
      p.1 • -(4 * (d : ℝ) ^ 2 * ‖Complex.polarCoord.symm p‖ ^ (2 * d - 2) /
        (1 + ‖Complex.polarCoord.symm p‖ ^ (2 * d)) ^ 2)) =
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, F p.1 * (fun _ : ℝ ↦ (1 : ℝ)) p.2 :=
    setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1, smul_eq_mul, mul_one]
      have hpow : p.1 * p.1 ^ (2 * d - 2) = p.1 ^ (2 * d - 1) := by
        rw [mul_comm, ← pow_succ, show (2 * d - 2) + 1 = 2 * d - 1 by omega]
      dsimp only [F]; rw [← hpow]; ring
  have hrad : (∫ r in Set.Ioi (0 : ℝ), F r) = -(2 * (d : ℝ)) := by
    set g : ℝ → ℝ := fun r ↦ 2 * (d : ℝ) / (1 + r ^ (2 * d))
    have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (F r) r := fun r hr ↦ by
      have hr0 : 0 ≤ r := hr; have hpos : 0 < 1 + r ^ (2 * d) := by positivity
      convert (hasDerivAt_const r (2 * (d : ℝ))).div
        ((hasDerivAt_pow (2 * d) r).const_add (1 : ℝ)) hpos.ne' using 1; dsimp [F]; push_cast; ring
    have hnonpos : ∀ r ∈ Set.Ioi (0 : ℝ), F r ≤ 0 := fun r hr ↦ by
      have hr0 : 0 ≤ r := hr.out.le; dsimp [F]; exact neg_nonpos.mpr (by positivity)
    have htend : Tendsto g atTop (𝓝 0) := by
      simpa [g] using tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop (by omega)))
    rw [integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hnonpos htend,
      show g 0 = 2 * (d : ℝ) by simp [g, zero_pow (show 2 * d ≠ 0 by omega)], zero_sub]
  rw [hpolar, Measure.volume_eq_prod, setIntegral_prod_mul (f := F) (g := fun _ : ℝ ↦ (1 : ℝ)),
    hrad, show (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi by
      rw [setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; ring]; ring
end ConformalCurvature
/-! ### 6. Compact Riemann Surface Weierstrass Data, Jorge--Meeks, and Genus-1 One-End Bounds -/
section AlgebraicRiemannSurface
open TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
/-- Global algebraic Weierstrass data `(φ, ψ, dh, ends)` on a compact Riemann surface `X`. -/
structure AlgebraicWeierstrassData (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- First meromorphic Gauss map `φ : X → ℙ¹`. -/ φ : FiniteHolomorphicMap X (OnePoint ℂ)
  /-- Second meromorphic Gauss map `ψ : X → ℙ¹`. -/ ψ : FiniteHolomorphicMap X (OnePoint ℂ)
  /-- Meromorphic Weierstrass height 1-form `dh`. -/ dh : OneForm X
  /-- Finite set of punctures (ends) on `X`. -/ ends : Finset X
namespace AlgebraicWeierstrassData
section Basic
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (W : AlgebraicWeierstrassData X)
/-- Polar Weil divisor `φ^*[∞]` of `φ` on `X`. -/
noncomputable def poleDivisorPhi : WeilDivisor X :=
  divisorPullback W.φ (WeilDivisor.ofPoint (∞ : OnePoint ℂ))
/-- Polar Weil divisor `ψ^*[∞]` of `ψ` on `X`. -/
noncomputable def poleDivisorPsi : WeilDivisor X :=
  divisorPullback W.ψ (WeilDivisor.ofPoint (∞ : OnePoint ℂ))
private lemma poleOrd_of_map (f : FiniteHolomorphicMap X (OnePoint ℂ)) (x : X) :
    max (0 : ℤ) (-(open Classical in if f x = ∞ then -(localMultiplicity f x : ℤ)
      else if f x = ((0 : ℂ) : OnePoint ℂ) then (localMultiplicity f x : ℤ) else 0)) =
    (divisorPullback f (WeilDivisor.ofPoint (∞ : OnePoint ℂ))).coeff x := by
  classical
  rw [coeff_divisorPullback]; split_ifs with h1 <;> simp [h1, WeilDivisor.coeff_ofPoint_of_ne]
open Classical in
/-- Canonical extraction of pointwise `WeierstrassDivisor X` data from `W`. -/
noncomputable def toWeierstrassDivisor [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] :
    WeierstrassDivisor X where
  φVal := W.φ; ψVal := W.ψ; ordDh x := W.dh.divisor.coeff x
  ordPhi x := if W.φ x = ∞ then -(localMultiplicity W.φ x : ℤ)
    else if W.φ x = ((0 : ℂ) : OnePoint ℂ) then (localMultiplicity W.φ x : ℤ) else 0
  ordPsi x := if W.ψ x = ∞ then -(localMultiplicity W.ψ x : ℤ)
    else if W.ψ x = ((0 : ℂ) : OnePoint ℂ) then (localMultiplicity W.ψ x : ℤ) else 0
variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
lemma poleOrdPhi_toWeierstrassDivisor (x : X) :
    W.toWeierstrassDivisor.poleOrdPhi x = W.poleDivisorPhi.coeff x := poleOrd_of_map W.φ x
lemma poleOrdPsi_toWeierstrassDivisor (x : X) :
    W.toWeierstrassDivisor.poleOrdPsi x = W.poleDivisorPsi.coeff x := poleOrd_of_map W.ψ x
/-- Interior pole-order regularity: `ord_x(dh) = poleOrdPhi x + poleOrdPsi x` for `x ∉ W.ends`. -/
def HasInteriorPoleMatching : Prop := ∀ x, x ∉ W.ends → W.toWeierstrassDivisor.MatchesPoleOrder x
/-- Everywhere regular Weierstrass gauge: `φ(x) ≠ conj (ψ(x))` for all `x : X`. -/
def IsRegularEverywhere : Prop := ∀ x, W.toWeierstrassDivisor.IsRegularGauge x
theorem IsRegularEverywhere.not_both_poles {W : AlgebraicWeierstrassData X}
    (hreg : W.IsRegularEverywhere) (x : X) :
    W.toWeierstrassDivisor.poleOrdPhi x = 0 ∨ W.toWeierstrassDivisor.poleOrdPsi x = 0 := by
  rw [poleOrdPhi_toWeierstrassDivisor, poleOrdPsi_toWeierstrassDivisor, poleDivisorPhi,
    poleDivisorPsi, coeff_divisorPullback, coeff_divisorPullback]
  by_cases hφ : W.φ x = ∞
  · right; have hψ : W.ψ x ≠ ∞ := fun h ↦ (hreg x).not_both_infty ⟨hφ, h⟩
    rw [WeilDivisor.coeff_ofPoint_of_ne hψ, mul_zero]
  · left; rw [WeilDivisor.coeff_ofPoint_of_ne hφ, mul_zero]
lemma one_add_endMultiplicity_eq_coeff (p : X) :
    1 + W.toWeierstrassDivisor.endMultiplicity p =
      (W.poleDivisorPhi + W.poleDivisorPsi - W.dh.divisor).coeff p := by
  have h := W.toWeierstrassDivisor.ordDh_add_one_add_endMultiplicity p
  rw [poleOrdPhi_toWeierstrassDivisor, poleOrdPsi_toWeierstrassDivisor] at h
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_add]
  change W.dh.divisor.coeff p + 1 + W.toWeierstrassDivisor.endMultiplicity p = _ at h; linarith
end Basic
section CompactJorgeMeeks
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X]
/-- **Master Jorge--Meeks identity**: `deg φ + deg ψ = deg (div dh) + #ends + ∑ d_p`. -/
theorem degree_add_degree_eq_degree_dh_add_ends {W : AlgebraicWeierstrassData X}
    (hmatch : W.HasInteriorPoleMatching) :
    (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) =
      W.dh.divisor.degree + (W.ends.card : ℤ) +
        ∑ p ∈ W.ends, W.toWeierstrassDivisor.endMultiplicity p := by
  set D : WeilDivisor X := W.poleDivisorPhi + W.poleDivisorPsi - W.dh.divisor
  have hsupp : D.support ⊆ W.ends := fun x hx ↦ by
    by_contra hnot; have hm := hmatch x hnot
    rw [WeierstrassDivisor.matchesPoleOrder_iff, W.poleOrdPhi_toWeierstrassDivisor,
      W.poleOrdPsi_toWeierstrassDivisor] at hm
    refine (WeilDivisor.mem_support_iff.mp hx) ?_
    simp only [D, WeilDivisor.coeff_sub, WeilDivisor.coeff_add]
    change W.dh.divisor.coeff x = _ at hm; linarith
  have hdegD : D.degree = (W.ends.card : ℤ) +
      ∑ p ∈ W.ends, W.toWeierstrassDivisor.endMultiplicity p := by
    rw [WeilDivisor.degree_apply, Finset.sum_subset hsupp (fun x _ hx ↦ by
        simpa [WeilDivisor.mem_support_iff] using hx),
      Finset.sum_congr rfl fun p _ ↦ show D p = _ from (W.one_add_endMultiplicity_eq_coeff p).symm,
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdegD' : D.degree = (RiemannSurface.degree W.φ : ℤ) +
      (RiemannSurface.degree W.ψ : ℤ) - W.dh.divisor.degree := by
    simp only [D, map_sub, map_add, poleDivisorPhi, poleDivisorPsi, degree_divisorPullback_ofPoint]
  linarith
theorem degree_add_degree_eq_jorgeMeeks_sphere {W : AlgebraicWeierstrassData (OnePoint ℂ)}
    (hmer : ∀ x, W.dh.MeromorphicAt x) (hfin : ∀ x, W.dh.order x ≠ ⊤)
    (hmatch : W.HasInteriorPoleMatching) :
    (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) =
      -2 + (W.ends.card : ℤ) + ∑ p ∈ W.ends, W.toWeierstrassDivisor.endMultiplicity p := by
  rw [W.degree_add_degree_eq_degree_dh_add_ends hmatch,
    (isCanonicalDivisor_divisor hmer hfin).degree_eq_neg_two_of_sphere]
end CompactJorgeMeeks
section EulerCharJorgeMeeks
variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X] [FiniteCWType X] {W : AlgebraicWeierstrassData X}
  (hmer : ∀ x, W.dh.MeromorphicAt x) (hfin : ∀ x, W.dh.order x ≠ ⊤)
  (hmatch : W.HasInteriorPoleMatching)
include hmer hfin hmatch
theorem degree_add_degree_eq_neg_eulerChar_add_ends :
    (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) =
      -eulerChar X + (W.ends.card : ℤ) +
        ∑ p ∈ W.ends, W.toWeierstrassDivisor.endMultiplicity p := by
  rw [W.degree_add_degree_eq_degree_dh_add_ends hmatch,
    (isCanonicalDivisor_divisor hmer hfin).degree_eq_neg_eulerChar W.φ]
/-- **Genus-form Jorge--Meeks formula**: `deg φ + deg ψ = 2g - 2 + #ends + ∑ d_p`. -/
theorem degree_add_degree_eq_jorgeMeeks
    (heuler : eulerChar X = 2 - 2 * (RiemannSurface.genus X : ℤ)) :
    (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) =
      2 * (RiemannSurface.genus X : ℤ) - 2 + (W.ends.card : ℤ) +
        ∑ p ∈ W.ends, W.toWeierstrassDivisor.endMultiplicity p := by
  rw [W.degree_add_degree_eq_neg_eulerChar_add_ends hmer hfin hmatch, heuler]; ring
end EulerCharJorgeMeeks
section GenusOneTorus
theorem two_le_degree_of_nonneg_canonical {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {K : WeilDivisor X} (hK : IsCanonicalDivisor K) (hKdeg : 0 ≤ K.degree)
    (f : FiniteHolomorphicMap X (OnePoint ℂ)) : 2 ≤ RiemannSurface.degree f := by
  have hpos := degree_pos f; by_contra hlt; have hdeg1 : RiemannSurface.degree f = 1 := by omega
  have hunram : ∀ x : X, localMultiplicity f x = 1 := fun x ↦ by
    have hsum := degree_eq_fiber_sum f (f x); have hmp := localMultiplicity_pos f x
    have := Finset.single_le_sum (f := localMultiplicity f) (fun _ _ ↦ Nat.zero_le _)
      (show x ∈ (f.finite_fiber (f x)).toFinset by simp); omega
  have hrh := hK.degree_eq_neg_two_mul_degree_add_ramificationDegree f
  rw [hdeg1, (ramificationDegree_eq_zero_iff f).mpr hunram] at hrh; omega
theorem two_le_degree_of_torus (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : FiniteHolomorphicMap (AddAction.orbitRel.Quotient L ℂ) (OnePoint ℂ)) :
    2 ≤ RiemannSurface.degree f :=
  two_le_degree_of_nonneg_canonical isCanonicalDivisor_zero_torus (by simp) f
section TorusJM
variable {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  {W : AlgebraicWeierstrassData (AddAction.orbitRel.Quotient L ℂ)}
  (hmer : ∀ x, W.dh.MeromorphicAt x) (hfin : ∀ x, W.dh.order x ≠ ⊤)
  (hmatch : W.HasInteriorPoleMatching)
include hmer hfin hmatch
/-- **Genus-1 Jorge--Meeks formula on `ℂ / L`**: `deg φ + deg ψ = #ends + ∑ d_p`. -/
theorem degree_add_degree_eq_jorgeMeeks_torus :
    (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) =
      (W.ends.card : ℤ) + ∑ p ∈ W.ends, W.toWeierstrassDivisor.endMultiplicity p := by
  rw [W.degree_add_degree_eq_degree_dh_add_ends hmatch,
    degree_eq_zero_of_isCanonicalDivisor_torus (isCanonicalDivisor_divisor hmer hfin), zero_add]
section OneEnd
variable {p₀ : AddAction.orbitRel.Quotient L ℂ} (hends : W.ends = {p₀})
include hends
theorem degree_add_degree_eq_one_add_endMultiplicity_torus :
    (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) =
      1 + W.toWeierstrassDivisor.endMultiplicity p₀ := by
  rw [W.degree_add_degree_eq_jorgeMeeks_torus hmer hfin hmatch, hends]; simp
/-- **Genus-1 one-end sharp lower bound**: `deg φ + deg ψ ≥ 4` and `d_{p₀} ≥ 3`. -/
theorem three_le_endMultiplicity_of_torus_one_end :
    4 ≤ (RiemannSurface.degree W.φ : ℤ) + (RiemannSurface.degree W.ψ : ℤ) ∧
      3 ≤ W.toWeierstrassDivisor.endMultiplicity p₀ := by
  have := two_le_degree_of_torus L W.φ; have := two_le_degree_of_torus L W.ψ
  have := W.degree_add_degree_eq_one_add_endMultiplicity_torus hmer hfin hmatch hends; omega
/-- **Minimal genus-1 one-end characterization**: `d_{p₀} = 3 ↔ deg φ = 2 ∧ deg ψ = 2`. -/
theorem endMultiplicity_eq_three_iff_torus_one_end :
    W.toWeierstrassDivisor.endMultiplicity p₀ = 3 ↔
      RiemannSurface.degree W.φ = 2 ∧ RiemannSurface.degree W.ψ = 2 := by
  have := two_le_degree_of_torus L W.φ; have := two_le_degree_of_torus L W.ψ
  have := W.degree_add_degree_eq_one_add_endMultiplicity_torus hmer hfin hmatch hends; omega
theorem endMultiplicity_eq_two_mul_deg_sub_one_torus
    (heq : RiemannSurface.degree W.φ = RiemannSurface.degree W.ψ) :
    W.toWeierstrassDivisor.endMultiplicity p₀ = 2 * (RiemannSurface.degree W.φ : ℤ) - 1 := by
  have := W.degree_add_degree_eq_one_add_endMultiplicity_torus hmer hfin hmatch hends; omega
end OneEnd
end TorusJM
end GenusOneTorus
end AlgebraicWeierstrassData
/-- Explicit minimal genus-1 one-end Weierstrass data on `ℂ / L` from `℘` and `dz`. -/
noncomputable def torusMinimalOneEndData (L : PeriodPair) :
    AlgebraicWeierstrassData (AddAction.orbitRel.Quotient L.lattice ℂ) where
  φ := L.weierstrassSphereMap; ψ := L.weierstrassSphereMap
  dh := torusDifferential L.lattice; ends := {0}
theorem torusMinimalOneEndData_spec (L : PeriodPair) :
    (torusMinimalOneEndData L).HasInteriorPoleMatching ∧
      RiemannSurface.degree (torusMinimalOneEndData L).φ = 2 ∧
      RiemannSurface.degree (torusMinimalOneEndData L).ψ = 2 ∧
      (torusMinimalOneEndData L).toWeierstrassDivisor.endMultiplicity 0 = 3 := by
  have hmatch : (torusMinimalOneEndData L).HasInteriorPoleMatching := fun x hx ↦ by
    have hinf : L.weierstrassSphereMap x ≠ ∞ := by
      simpa [PeriodPair.weierstrassSphereMap_eq_infty_iff, torusMinimalOneEndData] using hx
    rw [WeierstrassDivisor.matchesPoleOrder_iff,
      (torusMinimalOneEndData L).poleOrdPhi_toWeierstrassDivisor,
      (torusMinimalOneEndData L).poleOrdPsi_toWeierstrassDivisor,
      AlgebraicWeierstrassData.poleDivisorPhi, AlgebraicWeierstrassData.poleDivisorPsi,
      coeff_divisorPullback, coeff_divisorPullback]
    change (torusDifferential L.lattice).divisor.coeff x = _
    simp [torusMinimalOneEndData, divisor_torusDifferential, WeilDivisor.coeff_ofPoint_of_ne hinf]
  have hd := L.degree_weierstrassSphereMap
  exact ⟨hmatch, hd, hd, ((torusMinimalOneEndData L).endMultiplicity_eq_three_iff_torus_one_end
    (fun x ↦ (holomorphicAt_torusDifferential x).meromorphicAt) (fun x ↦ by
      simp [torusMinimalOneEndData,
        (holomorphicAt_torusDifferential x).order_eq_zero (torusDifferential_apply_ne_zero x)])
    hmatch rfl).mpr ⟨hd, hd⟩⟩
end AlgebraicRiemannSurface
end PseudoEuclidean
