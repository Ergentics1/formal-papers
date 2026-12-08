module

public import PaperLib.Analysis.AnisotropicOrlicz.GFunction
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic and Semi-Symplectic Trudinger $G$-Functions

Canonical symplectic operators, symplectic Banach spaces, symplectic transformations,
symplectic and semi-symplectic anisotropic Trudinger $G$-functions on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`, the quadratic characterization via the symplectic group
`Matrix.symplecticGroup (Fin n) ℝ`, and concrete block-diagonal, separable, and semi-symplectic
witnesses.

## Main declarations

* `MeasureTheory.symplecticJ`, `symplecticJ_def`, `symplecticJ_apply`, `symplecticJ_apply_inl`,
  `symplecticJ_apply_inr`, `symplecticJ_symplecticJ`, `symplecticJ_symm_apply`,
  `symplecticJ_symm_toLinearMap`, `norm_symplecticJ`, `inner_symplecticJ_left`,
  `inner_symplecticJ_right`, `inner_symplecticJ_self`, `inner_symplecticJ_self_right`,
  `inner_symplecticJ_symplecticJ`.
* `MeasureTheory.IsSymplecticBanachSpace`, `isSymplecticBanachSpace_def`,
  `isSymplecticBanachSpace_iff`, `IsSymplecticBanachSpace.completeSpace`,
  `IsSymplecticBanachSpace.continuous`, `IsSymplecticBanachSpace.exists_bound`,
  `IsSymplecticBanachSpace.skew`, `IsSymplecticBanachSpace.nondegenerate`,
  `IsSymplecticBanachSpace.self_eq_zero`, `isSymplecticBanachSpace_of_bound`,
  `MeasureTheory.canonicalSymplecticForm`, `canonicalSymplecticForm_def`,
  `canonicalSymplecticForm_apply`, `isSymplecticBanachSpace_canonicalSymplecticForm`.
* `MeasureTheory.symplecticJacobianMatrix`, `symplecticJacobianMatrix_def`,
  `symplecticJacobianMatrix_apply`, `MeasureTheory.IsSymplecticTransformation`,
  `isSymplecticTransformation_def`, `isSymplecticTransformation_iff`,
  `isSymplecticTransformation_id`, `isSymplecticTransformation_symplecticJ`.
* `MeasureTheory.IsSymplecticGFunction`, `isSymplecticGFunction_def`,
  `isSymplecticGFunction_iff`, `IsSymplecticGFunction.isRealGFunction`,
  `IsSymplecticGFunction.gConj_symplecticJ`, `IsSymplecticGFunction.realGConj_symplecticJ`,
  `IsSymplecticGFunction.gConj_ne_top`, `IsSymplecticGFunction.coe_realGConj`,
  `IsSymplecticGFunction.realGConj`, `IsSymplecticGFunction.realGConj_realGConj`,
  `IsSymplecticGFunction.isSymplecticGFunction_realGConj`.
* `MeasureTheory.IsSemiSymplecticGFunction`, `isSemiSymplecticGFunction_def`,
  `isSemiSymplecticGFunction_iff`, `IsSemiSymplecticGFunction.isRealGFunction`,
  `IsSymplecticGFunction.isSemiSymplecticGFunction`, `IsSemiSymplecticGFunction.gConj_ne_top`,
  `IsSemiSymplecticGFunction.coe_realGConj`, `IsSemiSymplecticGFunction.realGConj`,
  `IsSemiSymplecticGFunction.realGConj_symplecticJ_le`.
* `MeasureTheory.quadG`, `quadG_def`, `quadG_apply`, `isRealGFunction_quadG`, `gConj_quadG`,
  `realGConj_quadG`, `isSymplecticGFunction_quadratic_iff`.
* `MeasureTheory.isSymplecticGFunction_blockDiag`, `MeasureTheory.sepSymplecticG`,
  `sepSymplecticG_def`, `sepSymplecticG_apply`,
  `MeasureTheory.isSymplecticGFunction_prod_add_realGConj`,
  `MeasureTheory.isSymplecticGFunction_half_norm_sq`, `MeasureTheory.isRealGFunction_norm_sq`,
  `MeasureTheory.gConj_norm_sq`, `MeasureTheory.realGConj_norm_sq`,
  `MeasureTheory.isSemiSymplecticGFunction_norm_sq`,
  `MeasureTheory.not_isSymplecticGFunction_two_mul_half_norm_sq`.
-/

open Bornology Filter Metric Set Topology
open scoped InnerProductSpace Matrix

namespace MeasureTheory

public noncomputable section

section SymplecticOperatorAndSpaces

private lemma neg_J_mulVec_inl (n : ℕ) (v : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    ((-Matrix.J (Fin n) ℝ).mulVec v) (Sum.inl i) = v (Sum.inr i) := by
  rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply]

private lemma neg_J_mulVec_inr (n : ℕ) (v : Fin n ⊕ Fin n → ℝ) (i : Fin n) :
    ((-Matrix.J (Fin n) ℝ).mulVec v) (Sum.inr i) = -v (Sum.inl i) := by
  rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp [Matrix.J, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]

private lemma neg_J_mul_J (n : ℕ) : (-Matrix.J (Fin n) ℝ) * Matrix.J (Fin n) ℝ = 1 := by
  rw [neg_mul, Matrix.J_squared, neg_neg]

private lemma J_mul_neg_J (n : ℕ) : Matrix.J (Fin n) ℝ * (-Matrix.J (Fin n) ℝ) = 1 := by
  rw [mul_neg, Matrix.J_squared, neg_neg]

/-- The canonical symplectic linear isometry `J(q, p) = (p, -q)` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`, induced by `-Matrix.J (Fin n) ℝ`. -/
@[expose] def symplecticJ (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun x := WithLp.toLp 2 ((-Matrix.J (Fin n) ℝ).mulVec x.ofLp)
  invFun x := WithLp.toLp 2 ((Matrix.J (Fin n) ℝ).mulVec x.ofLp)
  left_inv x := by
    simp only [Matrix.mulVec_mulVec, J_mul_neg_J, Matrix.one_mulVec, WithLp.toLp_ofLp]
  right_inv x := by
    simp only [Matrix.mulVec_mulVec, neg_J_mul_J, Matrix.one_mulVec, WithLp.toLp_ofLp]
  map_add' x y := by
    simp only [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul, RingHom.id_apply]
  norm_map' x := by
    change ‖WithLp.toLp 2 ((-Matrix.J (Fin n) ℝ).mulVec x.ofLp)‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 ((-Matrix.J (Fin n) ℝ).mulVec x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
        neg_J_mulVec_inl, neg_J_mulVec_inr, norm_neg]
      exact add_comm _ _
    nlinarith [norm_nonneg (WithLp.toLp 2 ((-Matrix.J (Fin n) ℝ).mulVec x.ofLp)), norm_nonneg x]

theorem symplecticJ_def (n : ℕ) :
    (symplecticJ n : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) =
      fun x ↦ WithLp.toLp 2 ((-Matrix.J (Fin n) ℝ).mulVec x.ofLp) := rfl

theorem symplecticJ_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticJ n x = WithLp.toLp 2 ((-Matrix.J (Fin n) ℝ).mulVec x.ofLp) := rfl

@[simp] theorem symplecticJ_apply_inl (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    (symplecticJ n x) (Sum.inl i) = x (Sum.inr i) :=
  neg_J_mulVec_inl n x.ofLp i

@[simp] theorem symplecticJ_apply_inr (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    (symplecticJ n x) (Sum.inr i) = -x (Sum.inl i) :=
  neg_J_mulVec_inr n x.ofLp i

@[simp] theorem symplecticJ_symplecticJ (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticJ n (symplecticJ n x) = -x := by
  ext (i | i) <;> simp

@[simp] theorem symplecticJ_symm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (symplecticJ n).symm x = -symplecticJ n x := by
  apply (symplecticJ n).injective
  simp

theorem symplecticJ_symm_toLinearMap (n : ℕ) :
    (symplecticJ n).symm.toLinearMap = -(symplecticJ n).toLinearMap := by
  ext x; simp

theorem norm_symplecticJ (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖symplecticJ n x‖ = ‖x‖ :=
  (symplecticJ n).norm_map x

theorem inner_symplecticJ_left (n : ℕ) (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪symplecticJ n x, y⟫_ℝ = -⟪x, symplecticJ n y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    symplecticJ_apply_inl, symplecticJ_apply_inr]
  rw [add_comm, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

theorem inner_symplecticJ_right (n : ℕ) (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, symplecticJ n y⟫_ℝ = -⟪symplecticJ n x, y⟫_ℝ := by
  rw [inner_symplecticJ_left, neg_neg]

@[simp] theorem inner_symplecticJ_self (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪symplecticJ n x, x⟫_ℝ = 0 := by
  have h := inner_symplecticJ_left n x x
  have hcomm : ⟪x, symplecticJ n x⟫_ℝ = ⟪symplecticJ n x, x⟫_ℝ := real_inner_comm _ _
  linarith

@[simp] theorem inner_symplecticJ_self_right (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, symplecticJ n x⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_symplecticJ_self]

theorem inner_symplecticJ_symplecticJ (n : ℕ) (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪symplecticJ n x, symplecticJ n y⟫_ℝ = ⟪x, y⟫_ℝ :=
  (symplecticJ n).inner_map_map x y

/-- A real normed space `X` equipped with a bilinear form `ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ` is a
*symplectic Banach space* (weak symplectic structure) if `X` is complete (`CompleteSpace X`),
`ω` is jointly continuous on `X × X` (equivalently, bounded), skew-symmetric (`ω u v = -ω v u`),
and weakly nondegenerate (`(∀ v, ω u v = 0) → u = 0`). -/
@[expose] def IsSymplecticBanachSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) : Prop :=
  CompleteSpace X ∧ Continuous (fun p : X × X ↦ ω p.1 p.2) ∧
    (∀ u v, ω u v = -ω v u) ∧ (∀ u, (∀ v, ω u v = 0) → u = 0)

theorem isSymplecticBanachSpace_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ) :
    IsSymplecticBanachSpace X ω =
      (CompleteSpace X ∧ Continuous (fun p : X × X ↦ ω p.1 p.2) ∧
        (∀ u v, ω u v = -ω v u) ∧ (∀ u, (∀ v, ω u v = 0) → u = 0)) := rfl

@[simp, grind =] theorem isSymplecticBanachSpace_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} :
    IsSymplecticBanachSpace X ω ↔
      CompleteSpace X ∧ Continuous (fun p : X × X ↦ ω p.1 p.2) ∧
        (∀ u v, ω u v = -ω v u) ∧ (∀ u, (∀ v, ω u v = 0) → u = 0) := Iff.rfl

theorem IsSymplecticBanachSpace.completeSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hω : IsSymplecticBanachSpace X ω) :
    CompleteSpace X :=
  hω.1

theorem IsSymplecticBanachSpace.continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hω : IsSymplecticBanachSpace X ω) :
    Continuous (fun p : X × X ↦ ω p.1 p.2) :=
  hω.2.1

theorem IsSymplecticBanachSpace.exists_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hω : IsSymplecticBanachSpace X ω) :
    ∃ C ≥ (0 : ℝ), ∀ u v, |ω u v| ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.1 (hω.continuous.continuousAt (x := (0, 0))) 1 zero_lt_one
  refine ⟨4 / δ ^ 2, by positivity, fun u v ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set a : ℝ := (δ / 2) / ‖u‖
  set b : ℝ := (δ / 2) / ‖v‖
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hau : ‖a • u‖ = δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos]
    dsimp [a]
    exact div_mul_cancel₀ _ hu_pos.ne'
  have hbv : ‖b • v‖ = δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos]
    dsimp [b]
    exact div_mul_cancel₀ _ hv_pos.ne'
  have hdist : dist (a • u, b • v) (0, 0) < δ := by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right, hau, hbv, max_self]
    linarith
  have hlt : |ω (a • u) (b • v)| < 1 := by
    have h := hball hdist
    simpa [Real.dist_eq] using h
  have hscale : |ω (a • u) (b • v)| = (a * b) * |ω u v| := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm b a, abs_mul, abs_of_pos (mul_pos ha_pos hb_pos)]
  rw [hscale] at hlt
  have hmul : |ω u v| < (a * b)⁻¹ := by
    calc |ω u v| = (a * b)⁻¹ * (a * b * |ω u v|) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_pos ha_pos hb_pos).ne', one_mul]
      _ < (a * b)⁻¹ * 1 := mul_lt_mul_of_pos_left hlt (inv_pos.2 (mul_pos ha_pos hb_pos))
      _ = (a * b)⁻¹ := mul_one _
  refine hmul.le.trans_eq ?_
  dsimp [a, b]
  field_simp [hδ.ne', hu_pos.ne', hv_pos.ne']
  ring

theorem IsSymplecticBanachSpace.skew {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hω : IsSymplecticBanachSpace X ω) (u v : X) :
    ω u v = -ω v u :=
  hω.2.2.1 u v

theorem IsSymplecticBanachSpace.nondegenerate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hω : IsSymplecticBanachSpace X ω) {u : X}
    (hu : ∀ v, ω u v = 0) : u = 0 :=
  hω.2.2.2 u hu

theorem IsSymplecticBanachSpace.self_eq_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} (hω : IsSymplecticBanachSpace X ω) (u : X) : ω u u = 0 := by
  have h := hω.skew u u
  linarith

/-- Constructor for `IsSymplecticBanachSpace` from completeness of `X` and a bilinear norm bound
`|ω u v| ≤ C * ‖u‖ * ‖v‖`. -/
theorem isSymplecticBanachSpace_of_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {ω : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {C : ℝ}
    (hbound : ∀ u v, |ω u v| ≤ C * ‖u‖ * ‖v‖) (hskew : ∀ u v, ω u v = -ω v u)
    (hnondeg : ∀ u, (∀ v, ω u v = 0) → u = 0) :
    IsSymplecticBanachSpace X ω := by
  have hbil : IsBoundedBilinearMap ℝ (fun p : X × X ↦ ω p.1 p.2) :=
    { add_left := fun x₁ x₂ y ↦ by simp
      smul_left := fun c x y ↦ by simp
      add_right := fun x y₁ y₂ ↦ by simp
      smul_right := fun c x y ↦ by simp
      bound := ⟨max C 1, by positivity, fun x y ↦ by
        rw [Real.norm_eq_abs]
        calc |ω x y| ≤ C * ‖x‖ * ‖y‖ := hbound x y
          _ ≤ max C 1 * ‖x‖ * ‖y‖ := by gcongr; exact le_max_left C 1⟩ }
  exact ⟨inferInstance, hbil.continuous, hskew, hnondeg⟩

/-- The canonical symplectic bilinear form `ω(u, v) = ⟪J u, v⟫` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
@[expose] def canonicalSymplecticForm (n : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ ⟪symplecticJ n u, v⟫_ℝ)
    (fun u₁ u₂ v ↦ by rw [map_add, inner_add_left])
    (fun c u v ↦ by rw [map_smul, real_inner_smul_left, smul_eq_mul])
    (fun u v₁ v₂ ↦ by rw [inner_add_right])
    (fun c u v ↦ by rw [real_inner_smul_right, smul_eq_mul])

theorem canonicalSymplecticForm_def (n : ℕ) :
    (fun u v ↦ canonicalSymplecticForm n u v) =
      fun u v ↦ ⟪symplecticJ n u, v⟫_ℝ := rfl

@[simp, grind =] theorem canonicalSymplecticForm_apply (n : ℕ)
    (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n u v = ⟪symplecticJ n u, v⟫_ℝ := rfl

/-- `EuclideanSpace ℝ (Fin n ⊕ Fin n)` equipped with `canonicalSymplecticForm n` is a symplectic
Banach space for every `n : ℕ`. -/
theorem isSymplecticBanachSpace_canonicalSymplecticForm (n : ℕ) :
    IsSymplecticBanachSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (canonicalSymplecticForm n) := by
  refine ⟨inferInstance, ?_, fun u v ↦ ?_, fun u hu ↦ ?_⟩
  · exact ((symplecticJ n).continuous.comp continuous_fst).inner continuous_snd
  · simp only [canonicalSymplecticForm_apply]
    rw [inner_symplecticJ_left, real_inner_comm]
  · have hself : ⟪symplecticJ n u, symplecticJ n u⟫_ℝ = 0 := hu (symplecticJ n u)
    rw [inner_symplecticJ_symplecticJ, real_inner_self_eq_norm_sq] at hself
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hself)

/-- The Jacobian matrix of a map `T` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)` at `x` in standard
coordinates. -/
@[expose] def symplecticJacobianMatrix {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  LinearMap.toMatrix'
    ((WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).toLinearMap.comp
      ((fderiv ℝ T x).toLinearMap.comp
        (WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).symm.toLinearMap))

theorem symplecticJacobianMatrix_def {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticJacobianMatrix T = fun x ↦
      LinearMap.toMatrix'
        ((WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).toLinearMap.comp
          ((fderiv ℝ T x).toLinearMap.comp
            (WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).symm.toLinearMap)) := rfl

@[simp, grind =] theorem symplecticJacobianMatrix_apply {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    symplecticJacobianMatrix T x =
      LinearMap.toMatrix'
        ((WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).toLinearMap.comp
          ((fderiv ℝ T x).toLinearMap.comp
            (WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).symm.toLinearMap)) := rfl

/-- A differentiable map `T` on an open set `Ω ⊆ EuclideanSpace ℝ (Fin n ⊕ Fin n)` is a
*symplectic transformation* if its Jacobian matrix belongs to `Matrix.symplecticGroup (Fin n) ℝ`
at every point `x ∈ Ω`. -/
@[expose] def IsSymplecticTransformation {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Prop :=
  IsOpen Ω ∧ DifferentiableOn ℝ T Ω ∧
    ∀ x ∈ Ω, symplecticJacobianMatrix T x ∈ Matrix.symplecticGroup (Fin n) ℝ

theorem isSymplecticTransformation_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
    (T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    IsSymplecticTransformation Ω T =
      (IsOpen Ω ∧ DifferentiableOn ℝ T Ω ∧
        ∀ x ∈ Ω, symplecticJacobianMatrix T x ∈ Matrix.symplecticGroup (Fin n) ℝ) := rfl

@[simp, grind =] theorem isSymplecticTransformation_iff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    {T : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    IsSymplecticTransformation Ω T ↔
      IsOpen Ω ∧ DifferentiableOn ℝ T Ω ∧
        ∀ x ∈ Ω, symplecticJacobianMatrix T x ∈ Matrix.symplecticGroup (Fin n) ℝ := Iff.rfl

/-- The identity map on any open subset of `EuclideanSpace ℝ (Fin n ⊕ Fin n)` is a symplectic
transformation. -/
theorem isSymplecticTransformation_id {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))}
    (hΩ : IsOpen Ω) : IsSymplecticTransformation Ω id := by
  refine ⟨hΩ, differentiableOn_id, fun x _ ↦ ?_⟩
  have hjac : symplecticJacobianMatrix (id : EuclideanSpace ℝ (Fin n ⊕ Fin n) → _) x = 1 := by
    rw [symplecticJacobianMatrix_apply, fderiv_id]
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  rw [hjac]
  exact one_mem _

/-- The canonical symplectic operator `symplecticJ n` on any open subset is a symplectic
transformation. -/
theorem isSymplecticTransformation_symplecticJ (n : ℕ)
    {Ω : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hΩ : IsOpen Ω) :
    IsSymplecticTransformation Ω (symplecticJ n) := by
  refine ⟨hΩ, (symplecticJ n).toContinuousLinearMap.differentiable.differentiableOn, fun x _ ↦ ?_⟩
  have hjac : symplecticJacobianMatrix (symplecticJ n) x = -Matrix.J (Fin n) ℝ := by
    change LinearMap.toMatrix'
      ((WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).toLinearMap.comp
        ((fderiv ℝ (symplecticJ n).toContinuousLinearMap x).toLinearMap.comp
          (WithLp.linearEquiv 2 ℝ ((Fin n ⊕ Fin n) → ℝ)).symm.toLinearMap)) =
      -Matrix.J (Fin n) ℝ
    rw [(symplecticJ n).toContinuousLinearMap.fderiv]
    ext i j
    simp [LinearMap.toMatrix'_apply, symplecticJ_apply]
  rw [hjac]
  exact SymplecticGroup.neg_mem (SymplecticGroup.J_mem (Fin n) ℝ)

end SymplecticOperatorAndSpaces

section SymplecticAndSemiSymplecticGFunctions

/-- A finite-valued Trudinger $G$-function `G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ` is a
*symplectic $G$-function* if its Legendre–Fenchel conjugate satisfies `G⋆(J u) = G(u)` in
`EReal` for every `u`. -/
@[expose] def IsSymplecticGFunction {n : ℕ} (G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) : Prop :=
  IsRealGFunction G ∧ ∀ u, gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) = (G u : EReal)

theorem isSymplecticGFunction_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) :
    IsSymplecticGFunction G =
      (IsRealGFunction G ∧
        ∀ u, gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) = (G u : EReal)) := rfl

@[simp, grind =] theorem isSymplecticGFunction_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} :
    IsSymplecticGFunction G ↔
      IsRealGFunction G ∧
        ∀ u, gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) = (G u : EReal) := Iff.rfl

/-- Every symplectic $G$-function is a finite-valued Trudinger $G$-function. -/
theorem IsSymplecticGFunction.isRealGFunction {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSymplecticGFunction G) : IsRealGFunction G :=
  hG.1

/-- The extended conjugate of a symplectic $G$-function satisfies `G⋆(J u) = G(u)`. -/
theorem IsSymplecticGFunction.gConj_symplecticJ {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSymplecticGFunction G)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) = (G u : EReal) :=
  hG.2 u

/-- The real conjugate of a symplectic $G$-function satisfies `G⋆_ℝ(J u) = G(u)`. -/
theorem IsSymplecticGFunction.realGConj_symplecticJ {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSymplecticGFunction G)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    MeasureTheory.realGConj G (symplecticJ n u) = G u := by
  rw [realGConj_apply, hG.gConj_symplecticJ u, EReal.toReal_coe]

/-- The Legendre–Fenchel conjugate of a symplectic $G$-function is finite everywhere. -/
theorem IsSymplecticGFunction.gConj_ne_top {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSymplecticGFunction G) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gConj (fun x ↦ (G x : EReal)) y ≠ ⊤ := by
  have hy : symplecticJ n (-symplecticJ n y) = y := by simp
  rw [← hy, hG.gConj_symplecticJ]
  exact EReal.coe_ne_top _

/-- For a symplectic $G$-function, `realGConj G` agrees with `gConj G` everywhere. -/
theorem IsSymplecticGFunction.coe_realGConj {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSymplecticGFunction G) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (MeasureTheory.realGConj G y : EReal) = gConj (fun x ↦ (G x : EReal)) y :=
  EReal.coe_toReal (hG.gConj_ne_top y) (hG.isRealGFunction.isGFunction.gConj.ne_bot y)

/-- The real Legendre–Fenchel conjugate of a symplectic $G$-function is a finite-valued
Trudinger $G$-function. -/
theorem IsSymplecticGFunction.realGConj {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSymplecticGFunction G) : IsRealGFunction (MeasureTheory.realGConj G) :=
  hG.isRealGFunction.realGConj_of_superlinear
    (hG.isRealGFunction.gConj_ne_top_iff_superlinear.1 hG.gConj_ne_top)

/-- Real biconjugation holds for every symplectic $G$-function: `realGConj (realGConj G) = G`. -/
theorem IsSymplecticGFunction.realGConj_realGConj {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSymplecticGFunction G) :
    MeasureTheory.realGConj (MeasureTheory.realGConj G) = G :=
  hG.isRealGFunction.realGConj_realGConj_of_superlinear
    (hG.isRealGFunction.gConj_ne_top_iff_superlinear.1 hG.gConj_ne_top)

/-- **Conjugation invariance**: the real Legendre–Fenchel conjugate of a symplectic $G$-function
is again a symplectic $G$-function. -/
theorem IsSymplecticGFunction.isSymplecticGFunction_realGConj {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSymplecticGFunction G) :
    IsSymplecticGFunction (MeasureTheory.realGConj G) := by
  refine ⟨hG.realGConj, fun u ↦ ?_⟩
  have hcoe : (fun x ↦ (MeasureTheory.realGConj G x : EReal)) =
      gConj (fun x ↦ (G x : EReal)) :=
    funext hG.coe_realGConj
  rw [hcoe, congrFun hG.isRealGFunction.isGFunction.gConj_gConj (symplecticJ n u),
    hG.coe_realGConj]
  have hu : symplecticJ n (-symplecticJ n u) = u := by simp
  conv_rhs => rw [← hu, hG.gConj_symplecticJ, hG.isRealGFunction.map_neg]

/-- A finite-valued Trudinger $G$-function `G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ` is a
*semi-symplectic $G$-function* if there exist constants `K > 0` and `C ≥ 0` such that
`G⋆(J u) ≤ G(K • u) + C` in `EReal` for every `u`. -/
@[expose] def IsSemiSymplecticGFunction {n : ℕ} (G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) : Prop :=
  IsRealGFunction G ∧ ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
    ∀ u, gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) ≤ ((G (K • u) + C : ℝ) : EReal)

theorem isSemiSymplecticGFunction_def {n : ℕ} (G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) :
    IsSemiSymplecticGFunction G =
      (IsRealGFunction G ∧ ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ u, gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) ≤ ((G (K • u) + C : ℝ) : EReal)) :=
  rfl

@[simp, grind =] theorem isSemiSymplecticGFunction_iff {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} :
    IsSemiSymplecticGFunction G ↔
      IsRealGFunction G ∧ ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        ∀ u, gConj (fun x ↦ (G x : EReal)) (symplecticJ n u) ≤ ((G (K • u) + C : ℝ) : EReal) :=
  Iff.rfl

/-- Every semi-symplectic $G$-function is a finite-valued Trudinger $G$-function. -/
theorem IsSemiSymplecticGFunction.isRealGFunction {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G) :
    IsRealGFunction G :=
  hG.1

/-- Every symplectic $G$-function is semi-symplectic with `K = 1` and `C = 0`. -/
theorem IsSymplecticGFunction.isSemiSymplecticGFunction {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSymplecticGFunction G) :
    IsSemiSymplecticGFunction G := by
  refine ⟨hG.isRealGFunction, 1, zero_lt_one, 0, le_rfl, fun u ↦ ?_⟩
  rw [hG.gConj_symplecticJ, one_smul, add_zero]

/-- The Legendre–Fenchel conjugate of a semi-symplectic $G$-function is finite everywhere. -/
theorem IsSemiSymplecticGFunction.gConj_ne_top {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gConj (fun x ↦ (G x : EReal)) y ≠ ⊤ := by
  obtain ⟨K, _, C, _, hbound⟩ := hG.2
  have hy : symplecticJ n (-symplecticJ n y) = y := by simp
  rw [← hy]
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound (-symplecticJ n y))

/-- For a semi-symplectic $G$-function, `realGConj G` agrees with `gConj G` everywhere. -/
theorem IsSemiSymplecticGFunction.coe_realGConj {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (MeasureTheory.realGConj G y : EReal) = gConj (fun x ↦ (G x : EReal)) y :=
  EReal.coe_toReal (hG.gConj_ne_top y) (hG.isRealGFunction.isGFunction.gConj.ne_bot y)

/-- The real Legendre–Fenchel conjugate of a semi-symplectic $G$-function is a finite-valued
Trudinger $G$-function. -/
theorem IsSemiSymplecticGFunction.realGConj {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G) :
    IsRealGFunction (MeasureTheory.realGConj G) :=
  hG.isRealGFunction.realGConj_of_superlinear
    (hG.isRealGFunction.gConj_ne_top_iff_superlinear.1 hG.gConj_ne_top)

/-- Real-valued semi-symplectic bound: `realGConj G (symplecticJ n u) ≤ G (K • u) + C`. -/
theorem IsSemiSymplecticGFunction.realGConj_symplecticJ_le {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G) :
    ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ u, MeasureTheory.realGConj G (symplecticJ n u) ≤ G (K • u) + C := by
  obtain ⟨K, hK, C, hC, hbound⟩ := hG.2
  refine ⟨K, hK, C, hC, fun u ↦ ?_⟩
  have h := hbound u
  rwa [← hG.coe_realGConj, EReal.coe_le_coe_iff] at h

end SymplecticAndSemiSymplecticGFunctions

section QuadraticCharacterization

/-- The quadratic functional `quadG A x = (1 / 2) * ⟪A x, x⟫` associated with a matrix
`A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ`. -/
@[expose] def quadG {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A.mulVec x.ofLp), x⟫_ℝ

theorem quadG_def {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    quadG A = fun x ↦ (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A.mulVec x.ofLp), x⟫_ℝ := rfl

@[simp, grind =] theorem quadG_apply {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    quadG A x = (1 / 2 : ℝ) * ⟪WithLp.toLp 2 (A.mulVec x.ofLp), x⟫_ℝ := rfl

private lemma inner_toLp_mulVec_eq_dotProduct {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (M.mulVec x.ofLp), y⟫_ℝ = y.ofLp ⬝ᵥ (M.mulVec x.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

private lemma inner_toLp_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (M.mulVec x.ofLp), y⟫_ℝ = ⟪WithLp.toLp 2 (M.mulVec y.ofLp), x⟫_ℝ := by
  rw [inner_toLp_mulVec_eq_dotProduct, inner_toLp_mulVec_eq_dotProduct, dotProduct_comm,
    ← Matrix.vecMul_transpose, hM.eq, ← Matrix.dotProduct_mulVec]

private lemma quadG_sub_eq {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    quadG A (x - y) = quadG A x - ⟪WithLp.toLp 2 (A.mulVec y.ofLp), x⟫_ℝ + quadG A y := by
  simp only [quadG_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, WithLp.toLp_sub,
    inner_sub_left, inner_sub_right]
  rw [inner_toLp_mulVec_symm hA x y]
  ring

private lemma quadG_smul {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    quadG A (c • x) = c ^ 2 * quadG A x := by
  simp only [quadG_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

private lemma continuous_quadG {n : ℕ} (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Continuous (quadG A) := by
  let L : EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    { toFun := fun x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)
      map_add' := fun x y ↦ by simp [WithLp.ofLp_add, Matrix.mulVec_add, WithLp.toLp_add]
      map_smul' := fun c x ↦ by
        simp [WithLp.ofLp_smul, Matrix.mulVec_smul, WithLp.toLp_smul] }
  exact continuous_const.mul (L.continuous_of_finiteDimensional.inner continuous_id)

/-- For any positive-definite matrix `A`, `quadG A` is a finite-valued Trudinger $G$-function. -/
theorem isRealGFunction_quadG {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : A.PosDef) : IsRealGFunction (quadG A) := by
  have hAsymm : A.IsSymm := hA.isHermitian
  have hnn : ∀ x, 0 ≤ quadG A x := fun x ↦ by
    rw [quadG_apply, inner_toLp_mulVec_eq_dotProduct]
    exact mul_nonneg (by norm_num) (hA.posSemidef.dotProduct_mulVec_nonneg x.ofLp)
  have hconv : ConvexOn ℝ Set.univ (quadG A) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hdiff : a * quadG A x + b * quadG A y - quadG A (a • x + b • y) =
        a * b * quadG A (x - y) := by
      simp only [quadG_apply, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, WithLp.toLp_add,
        WithLp.toLp_smul, WithLp.toLp_sub, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [inner_toLp_mulVec_symm hAsymm x y]
      have ha2 : a - a ^ 2 = a * b := by linear_combination -a * hab
      have hb2 : b - b ^ 2 = a * b := by linear_combination -b * hab
      linear_combination (1 / 2 * ⟪WithLp.toLp 2 (A.mulVec x.ofLp), x⟫_ℝ) * ha2 +
        (1 / 2 * ⟪WithLp.toLp 2 (A.mulVec y.ofLp), y⟫_ℝ) * hb2
    linarith [mul_nonneg (mul_nonneg ha hb) (hnn (x - y))]
  have htend : Tendsto (quadG A) (cobounded (EuclideanSpace ℝ (Fin n ⊕ Fin n))) atTop := by
    by_cases hn : n = 0
    · subst hn
      have h0 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin 0)) 0)ᶜ ∈ cobounded _ :=
        (Metric.hasBasis_cobounded_compl_closedBall _).mem_iff.2 ⟨0, trivial, Subset.rfl⟩
      exact Filter.tendsto_atTop.2 fun B ↦ Filter.mem_of_superset h0 fun x hx ↦
        absurd (by simp [Subsingleton.elim x 0]) hx
    have : NeZero n := ⟨hn⟩
    let u₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.single (Sum.inl 0) 1
    have hu₁_mem : u₁ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
      simp [u₁]
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1).exists_isMinOn
        ⟨u₁, hu₁_mem⟩ (continuous_quadG A).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
      have : u₀ = 0 := WithLp.ofLp_injective 2 h
      rw [this, norm_zero] at hu₀_norm
      norm_num at hu₀_norm
    have hc₀_pos : 0 < quadG A u₀ := by
      rw [quadG_apply, inner_toLp_mulVec_eq_dotProduct]
      exact mul_pos (by norm_num) (hA.dotProduct_mulVec_pos hu₀_ne)
    have hlow : ∀ x : EuclideanSpace ℝ (Fin n ⊕ Fin n), quadG A u₀ * ‖x‖ ^ 2 ≤ quadG A x := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
      set u : EuclideanSpace ℝ (Fin n ⊕ Fin n) := ‖x‖⁻¹ • x
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      have hx_eq : x = ‖x‖ • u := by
        dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      calc
        quadG A u₀ * ‖x‖ ^ 2 ≤ quadG A u * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hu₀_min hu_mem) (sq_nonneg _)
        _ = ‖x‖ ^ 2 * quadG A u := by ring
        _ = quadG A (‖x‖ • u) := (quadG_smul A ‖x‖ u).symm
        _ = quadG A x := by rw [← hx_eq]
    refine tendsto_atTop_mono hlow ?_
    exact ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_norm_cobounded_atTop).const_mul_atTop hc₀_pos
  exact isRealGFunction_of_convexOn hconv htend (by simp)
    (fun x ↦ by simp [Matrix.mulVec_neg, WithLp.toLp_neg, inner_neg_left])

/-- Extended Legendre–Fenchel conjugate of a positive-definite quadratic form:
`gConj (quadG A) y = quadG A⁻¹ y`. -/
theorem gConj_quadG {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef)
    (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gConj (fun x ↦ (quadG A x : EReal)) y = (quadG A⁻¹ y : EReal) := by
  have hAsymm : A.IsSymm := hA.isHermitian
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit)
  set z : EuclideanSpace ℝ (Fin n ⊕ Fin n) := WithLp.toLp 2 (A⁻¹.mulVec y.ofLp)
  have hAz : WithLp.toLp 2 (A.mulVec z.ofLp) = y := by
    simp [z, Matrix.mulVec_mulVec, hAAinv, WithLp.toLp_ofLp]
  have hquad_z : quadG A z = quadG A⁻¹ y := by
    rw [quadG_apply, hAz, real_inner_comm, quadG_apply]
  rw [gConj_apply]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hnn : 0 ≤ quadG A (x - z) := (isRealGFunction_quadG hA).nonneg (x - z)
    rw [quadG_sub_eq hAsymm x z, hAz, hquad_z, real_inner_comm] at hnn
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ _) (fun x ↦ (quadG A x : EReal)) z y
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
    have hnn : 0 = quadG A (z - z) := by simp
    rw [quadG_sub_eq hAsymm z z, hAz, hquad_z, real_inner_comm] at hnn
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hsub

/-- Real Legendre–Fenchel conjugate of a positive-definite quadratic form:
`realGConj (quadG A) = quadG A⁻¹`. -/
theorem realGConj_quadG {n : ℕ} {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    MeasureTheory.realGConj (quadG A) = quadG A⁻¹ := by
  ext y
  rw [realGConj_apply, gConj_quadG hA y, EReal.toReal_coe]

private lemma symm_matrix_eq_of_dotProduct_mulVec_eq {ι : Type*} [Fintype ι]
    {B A : Matrix ι ι ℝ} (hB : B.IsSymm) (hA : A.IsSymm)
    (hquad : ∀ v : ι → ℝ, v ⬝ᵥ (B.mulVec v) = v ⬝ᵥ (A.mulVec v)) : B = A := by
  classical
  ext i j
  have hdiag (k : ι) : B k k = A k k := by
    have hk := hquad (Pi.single k 1)
    simpa [Matrix.mulVec, dotProduct_single] using hk
  have hsum := hquad (Pi.single i 1 + Pi.single j 1)
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct, one_mul,
    Matrix.mulVec, dotProduct_single, mul_one] at hsum
  have hBji : B j i = B i j := congrFun (congrFun hB i) j
  have hAji : A j i = A i j := congrFun (congrFun hA i) j
  linarith [hdiag i, hdiag j]

/-- **Quadratic characterization**: for a positive-definite matrix `A`, `quadG A` is a symplectic
$G$-function if and only if `A` belongs to `Matrix.symplecticGroup (Fin n) ℝ`. -/
theorem isSymplecticGFunction_quadratic_iff {n : ℕ}
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hA : A.PosDef) :
    IsSymplecticGFunction (quadG A) ↔ A ∈ Matrix.symplecticGroup (Fin n) ℝ := by
  have hAsymm : A.IsSymm := hA.isHermitian
  have hAinv_symm : A⁻¹.IsSymm := hA.inv.isHermitian
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit)
  set J₀ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := -Matrix.J (Fin n) ℝ
  have hJ₀T : J₀ᵀ = -J₀ := by simp [J₀, Matrix.J_transpose]
  have hJ₀sq : J₀ * J₀ = -1 := by simp [J₀, Matrix.J_squared]
  have hBsymm : (J₀ᵀ * A⁻¹ * J₀).IsSymm := by
    dsimp only [J₀]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hAinv_symm.eq, Matrix.transpose_neg, Matrix.J_transpose, neg_neg, Matrix.mul_assoc]
  have hquad_J : ∀ u : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      quadG A⁻¹ (symplecticJ n u) =
        (1 / 2 : ℝ) * u.ofLp ⬝ᵥ ((J₀ᵀ * A⁻¹ * J₀).mulVec u.ofLp) := fun u ↦ by
    rw [quadG_apply, symplecticJ_apply, inner_toLp_mulVec_eq_dotProduct]
    congr 1
    dsimp only [J₀]
    conv_lhs => arg 1; rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec]
    congr 1
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [isSymplecticGFunction_iff]
  refine ⟨fun ⟨_, hconj⟩ ↦ ?_, fun hSp ↦ ⟨isRealGFunction_quadG hA, fun u ↦ ?_⟩⟩
  · have hmat : J₀ᵀ * A⁻¹ * J₀ = A := by
      refine symm_matrix_eq_of_dotProduct_mulVec_eq hBsymm hAsymm fun v ↦ ?_
      have hu := hconj (WithLp.toLp 2 v)
      rw [gConj_quadG hA, EReal.coe_eq_coe_iff, hquad_J, quadG_apply,
        inner_toLp_mulVec_eq_dotProduct] at hu
      linarith
    rw [SymplecticGroup.mem_iff]
    have h1 : A * J₀ * Aᵀ = J₀ := by
      calc
        A * J₀ * Aᵀ = A * J₀ * A := by rw [hAsymm.eq]
        _ = A * J₀ * (J₀ᵀ * A⁻¹ * J₀) := by conv_lhs => arg 2; rw [← hmat]
        _ = A * J₀ * ((-J₀) * A⁻¹ * J₀) := by rw [hJ₀T]
        _ = A * (J₀ * (-J₀)) * A⁻¹ * J₀ := by simp only [Matrix.mul_assoc]
        _ = A * (-(J₀ * J₀)) * A⁻¹ * J₀ := by
          dsimp only [J₀]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg]
        _ = A * A⁻¹ * J₀ := by rw [hJ₀sq, neg_neg, Matrix.mul_one]
        _ = J₀ := by rw [hAAinv, Matrix.one_mul]
    simpa [J₀, Matrix.mul_neg, Matrix.neg_mul] using h1
  · rw [gConj_quadG hA, EReal.coe_eq_coe_iff, hquad_J, quadG_apply,
      inner_toLp_mulVec_eq_dotProduct]
    have hsp1 : A * Matrix.J (Fin n) ℝ * Aᵀ = Matrix.J (Fin n) ℝ :=
      SymplecticGroup.mem_iff.1 hSp
    have hmat : J₀ᵀ * A⁻¹ * J₀ = A := by
      have hAJ : A * Matrix.J (Fin n) ℝ * A = Matrix.J (Fin n) ℝ := by
        simpa [hAsymm.eq] using hsp1
      have hJA : Matrix.J (Fin n) ℝ * A = A⁻¹ * Matrix.J (Fin n) ℝ := by
        calc
          Matrix.J (Fin n) ℝ * A = (A⁻¹ * A) * Matrix.J (Fin n) ℝ * A := by
            rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hA.isUnit),
              Matrix.one_mul]
          _ = A⁻¹ * (A * Matrix.J (Fin n) ℝ * A) := by simp only [Matrix.mul_assoc]
          _ = A⁻¹ * Matrix.J (Fin n) ℝ := by rw [hAJ]
      calc
        J₀ᵀ * A⁻¹ * J₀ = (-Matrix.J (Fin n) ℝ) * A⁻¹ * Matrix.J (Fin n) ℝ := by
          simp [J₀, Matrix.J_transpose]
        _ = (-Matrix.J (Fin n) ℝ) * (A⁻¹ * Matrix.J (Fin n) ℝ) := by rw [Matrix.mul_assoc]
        _ = (-Matrix.J (Fin n) ℝ) * (Matrix.J (Fin n) ℝ * A) := by rw [← hJA]
        _ = ((-Matrix.J (Fin n) ℝ) * Matrix.J (Fin n) ℝ) * A := by rw [Matrix.mul_assoc]
        _ = A := by rw [neg_J_mul_J, Matrix.one_mul]
    rw [hmat]

end QuadraticCharacterization

section SymplecticWitnesses

/-- **Block-diagonal symplectic witness**: for any symmetric positive-definite matrix
`C : Matrix (Fin n) (Fin n) ℝ`, `quadG (Matrix.fromBlocks C 0 0 C⁻¹)` is a symplectic
$G$-function. -/
theorem isSymplecticGFunction_blockDiag {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hCsymm : C.IsSymm) (hC : C.PosDef) :
    IsSymplecticGFunction (quadG (Matrix.fromBlocks C 0 0 C⁻¹)) := by
  have hCinv : C⁻¹.PosDef := hC.inv
  have hCinv_symm : C⁻¹.IsSymm := hCinv.isHermitian
  have hCCinv : C * C⁻¹ = 1 :=
    Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).1 hC.isUnit)
  have hM_symm : (Matrix.fromBlocks C 0 0 C⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, Matrix.transpose_zero, hCsymm.eq,
      hCinv_symm.eq]
  have hM_posDef : (Matrix.fromBlocks C 0 0 C⁻¹).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_symm fun v hv ↦ ?_
    have hdot : v ⬝ᵥ ((Matrix.fromBlocks C 0 0 C⁻¹).mulVec v) =
        (v ∘ Sum.inl) ⬝ᵥ (C.mulVec (v ∘ Sum.inl)) +
          (v ∘ Sum.inr) ⬝ᵥ (C⁻¹.mulVec (v ∘ Sum.inr)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
        Function.comp_apply]
    have hnn1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ (C.mulVec (v ∘ Sum.inl)) := by
      simpa using hC.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have hnn2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ (C⁻¹.mulVec (v ∘ Sum.inr)) := by
      simpa using hCinv.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    simp only [star_trivial]
    rw [hdot]
    by_cases h1 : v ∘ Sum.inl = 0
    · have h2 : v ∘ Sum.inr ≠ 0 := fun h2 ↦ hv (funext fun x ↦ match x with
        | Sum.inl i => congrFun h1 i
        | Sum.inr i => congrFun h2 i)
      have hpos2 : 0 < (v ∘ Sum.inr) ⬝ᵥ (C⁻¹.mulVec (v ∘ Sum.inr)) := by
        simpa using hCinv.dotProduct_mulVec_pos h2
      linarith
    · have hpos1 : 0 < (v ∘ Sum.inl) ⬝ᵥ (C.mulVec (v ∘ Sum.inl)) := by
        simpa using hC.dotProduct_mulVec_pos h1
      linarith
  refine (isSymplecticGFunction_quadratic_iff hM_posDef).2 ?_
  exact SymplecticGroup.fromBlocks_diagonal_mem (by rw [hCsymm.eq, hCCinv])

/-- Separable phase-space potential `(q, p) ↦ φ q + realGConj φ p` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)` built from a finite-valued $G$-function
`φ : EuclideanSpace ℝ (Fin n) → ℝ`. -/
@[expose] def sepSymplecticG {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ℝ :=
  φ (EuclideanSpace.sumEquivProd u).1 + MeasureTheory.realGConj φ (EuclideanSpace.sumEquivProd u).2

theorem sepSymplecticG_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    sepSymplecticG φ = fun u ↦
      φ (EuclideanSpace.sumEquivProd u).1 +
        MeasureTheory.realGConj φ (EuclideanSpace.sumEquivProd u).2 := rfl

@[simp, grind =] theorem sepSymplecticG_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    sepSymplecticG φ u =
      φ (EuclideanSpace.sumEquivProd u).1 +
        MeasureTheory.realGConj φ (EuclideanSpace.sumEquivProd u).2 := rfl

private lemma sumEquivProd_fst_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    (EuclideanSpace.sumEquivProd u).1 i = u (Sum.inl i) := rfl

private lemma sumEquivProd_snd_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (i : Fin n) :
    (EuclideanSpace.sumEquivProd u).2 i = u (Sum.inr i) := rfl

private lemma sumEquivProd_symplecticJ {n : ℕ} (u : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    EuclideanSpace.sumEquivProd (symplecticJ n u) =
      ((EuclideanSpace.sumEquivProd u).2, -(EuclideanSpace.sumEquivProd u).1) := by
  ext i <;> simp

private lemma inner_sumEquivProd {n : ℕ} (x y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪x, y⟫_ℝ =
      ⟪(EuclideanSpace.sumEquivProd x).1, (EuclideanSpace.sumEquivProd y).1⟫_ℝ +
        ⟪(EuclideanSpace.sumEquivProd x).2, (EuclideanSpace.sumEquivProd y).2⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_sum_type,
    sumEquivProd_fst_apply, sumEquivProd_snd_apply]

/-- **Separable symplectic witness**: if `φ : EuclideanSpace ℝ (Fin n) → ℝ` is a finite-valued
$G$-function whose conjugate `gConj φ` is finite everywhere, then
`u ↦ φ u₁ + realGConj φ u₂` is a symplectic $G$-function on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isSymplecticGFunction_prod_add_realGConj {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsRealGFunction φ) (hfin : ∀ y, gConj (fun x ↦ (φ x : EReal)) y ≠ ⊤) :
    IsSymplecticGFunction (sepSymplecticG φ) := by
  have hsup : Tendsto (fun x ↦ φ x / ‖x‖) (cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
    hφ.gConj_ne_top_iff_superlinear.1 hfin
  have hψ : IsRealGFunction (MeasureTheory.realGConj φ) := hφ.realGConj_of_superlinear hsup
  have hbiconj : MeasureTheory.realGConj (MeasureTheory.realGConj φ) = φ :=
    hφ.realGConj_realGConj_of_superlinear hsup
  have hψ_fin : ∀ y, gConj (fun x ↦ (MeasureTheory.realGConj φ x : EReal)) y ≠ ⊤ := by
    intro y
    have hcoe : (fun x ↦ (MeasureTheory.realGConj φ x : EReal)) =
        gConj (fun x ↦ (φ x : EReal)) :=
      funext (hφ.coe_realGConj_of_superlinear hsup)
    rw [hcoe, congrFun hφ.isGFunction.gConj_gConj y]
    exact EReal.coe_ne_top _
  have hψ_sup : Tendsto (fun x ↦ MeasureTheory.realGConj φ x / ‖x‖)
      (cobounded (EuclideanSpace ℝ (Fin n))) atTop :=
    hψ.gConj_ne_top_iff_superlinear.1 hψ_fin
  let L₁ : EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
      EuclideanSpace.sumEquivProd.toLinearEquiv.toLinearMap
  let L₂ : EuclideanSpace ℝ (Fin n ⊕ Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).comp
      EuclideanSpace.sumEquivProd.toLinearEquiv.toLinearMap
  have hreal : IsRealGFunction (sepSymplecticG φ) := by
    have hconv : ConvexOn ℝ Set.univ (sepSymplecticG φ) := by
      convert (hφ.convexOn.comp_linearMap L₁).add (hψ.convexOn.comp_linearMap L₂) using 1
      · simp
      · ext u; simp [L₁, L₂]
    have htend : Tendsto (sepSymplecticG φ)
        (cobounded (EuclideanSpace ℝ (Fin n ⊕ Fin n))) atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      obtain ⟨R₁, -, hR₁⟩ := (Metric.hasBasis_cobounded_compl_closedBall
        (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.mp
        (hφ.tendsto_cobounded.eventually (eventually_ge_atTop B))
      obtain ⟨R₂, -, hR₂⟩ := (Metric.hasBasis_cobounded_compl_closedBall
        (0 : EuclideanSpace ℝ (Fin n))).eventually_iff.mp
        (hψ.tendsto_cobounded.eventually (eventually_ge_atTop B))
      set R : ℝ := 2 * (max (max R₁ R₂) 0 + 1)
      filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with u hu
      have hnorm_sq : ‖u‖ ^ 2 =
          ‖(EuclideanSpace.sumEquivProd u).1‖ ^ 2 + ‖(EuclideanSpace.sumEquivProd u).2‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, sumEquivProd_fst_apply,
          sumEquivProd_snd_apply]
      have hsum_norm : ‖u‖ ≤
          ‖(EuclideanSpace.sumEquivProd u).1‖ + ‖(EuclideanSpace.sumEquivProd u).2‖ := by
        nlinarith [norm_nonneg u, norm_nonneg (EuclideanSpace.sumEquivProd u).1,
          norm_nonneg (EuclideanSpace.sumEquivProd u).2]
      simp only [sepSymplecticG_apply]
      rcases le_or_gt (R / 2) ‖(EuclideanSpace.sumEquivProd u).1‖ with h1 | h1
      · have hnot1 : (EuclideanSpace.sumEquivProd u).1 ∉
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₁ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le]
          dsimp only [R] at h1
          linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 0]
        linarith [hR₁ hnot1, hψ.nonneg (EuclideanSpace.sumEquivProd u).2]
      · have h2 : R / 2 ≤ ‖(EuclideanSpace.sumEquivProd u).2‖ := by linarith
        have hnot2 : (EuclideanSpace.sumEquivProd u).2 ∉
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₂ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le]
          dsimp only [R] at h2
          linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 0]
        linarith [hR₂ hnot2, hφ.nonneg (EuclideanSpace.sumEquivProd u).1]
    exact isRealGFunction_of_convexOn hconv htend
      (by simp only [sepSymplecticG_apply, map_zero, Prod.fst_zero, Prod.snd_zero,
        hφ.map_zero, hψ.map_zero, add_zero])
      (fun u ↦ by simp only [sepSymplecticG_apply, map_neg, Prod.fst_neg, Prod.snd_neg,
        hφ.map_neg, hψ.map_neg])
  refine ⟨hreal, fun u ↦ ?_⟩
  rw [gConj_apply]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    rw [inner_sumEquivProd x (symplecticJ n u), sumEquivProd_symplecticJ]
    have h1 := hφ.inner_le_add_gConj (EuclideanSpace.sumEquivProd x).1
      (hfin (EuclideanSpace.sumEquivProd u).2)
    have h2 := hψ.inner_le_add_gConj (EuclideanSpace.sumEquivProd x).2
      (hψ_fin (-(EuclideanSpace.sumEquivProd u).1))
    rw [hbiconj, hφ.map_neg] at h2
    simp only [sepSymplecticG_apply]
    linarith
  · rw [Metric.cobounded_eq_cocompact] at hsup hψ_sup
    obtain ⟨q₀, hq₀⟩ := TauCeti.exists_fenchelConjugate_eq_of_superlinear hφ.continuous hsup
      (EuclideanSpace.sumEquivProd u).2
    obtain ⟨p₀, hp₀⟩ := TauCeti.exists_fenchelConjugate_eq_of_superlinear hψ.continuous hψ_sup
      (-(EuclideanSpace.sumEquivProd u).1)
    set x₀ : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.sumEquivProd.symm (q₀, p₀)
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ _)
      (fun x ↦ (sepSymplecticG φ x : EReal)) x₀ (symplecticJ n u)
    rw [innerₗ_apply_apply, ← EReal.coe_sub] at hsub
    have hval : ⟪x₀, symplecticJ n u⟫_ℝ - sepSymplecticG φ x₀ = sepSymplecticG φ u := by
      have hx₀ : EuclideanSpace.sumEquivProd x₀ = (q₀, p₀) :=
        EuclideanSpace.sumEquivProd.apply_symm_apply (q₀, p₀)
      rw [inner_sumEquivProd x₀ (symplecticJ n u), sumEquivProd_symplecticJ, sepSymplecticG_apply,
        sepSymplecticG_apply, hx₀]
      have hq₀' : ⟪q₀, (EuclideanSpace.sumEquivProd u).2⟫_ℝ - φ q₀ =
          MeasureTheory.realGConj φ (EuclideanSpace.sumEquivProd u).2 := by
        rw [realGConj_apply, gConj_apply, hq₀, EReal.toReal_coe]
      have hp₀' : ⟪p₀, -(EuclideanSpace.sumEquivProd u).1⟫_ℝ - MeasureTheory.realGConj φ p₀ =
          φ (EuclideanSpace.sumEquivProd u).1 := by
        have hp₀'' : ⟪p₀, -(EuclideanSpace.sumEquivProd u).1⟫_ℝ - MeasureTheory.realGConj φ p₀ =
            MeasureTheory.realGConj (MeasureTheory.realGConj φ)
              (-(EuclideanSpace.sumEquivProd u).1) := by
          conv_rhs => rw [realGConj_apply, gConj_apply, hp₀, EReal.toReal_coe]
        rwa [hbiconj, hφ.map_neg] at hp₀''
      linarith
    rwa [hval] at hsub

/-- **Standard quadratic symplectic witness**: `x ↦ (1 / 2) * ‖x‖ ^ 2` is a symplectic
$G$-function on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isSymplecticGFunction_half_norm_sq (n : ℕ) :
    IsSymplecticGFunction (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨isRealGFunction_half_norm_sq, fun u ↦ ?_⟩
  rw [gConj_half_norm_sq, norm_symplecticJ]

/-- The scaled quadratic `x ↦ ‖x‖ ^ 2` is a finite-valued Trudinger $G$-function on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
theorem isRealGFunction_norm_sq (n : ℕ) :
    IsRealGFunction (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖x‖ ^ 2) := by
  have h := (isRealGFunction_half_norm_sq (E := EuclideanSpace ℝ (Fin n ⊕ Fin n)))
  refine ⟨fun x ↦ sq_nonneg ‖x‖, ?_, ?_, by simp, fun x ↦ by simp,
    1, zero_lt_one, 1, fun x hx ↦ ?_⟩
  · have hconv := h.convexOn.smul (by norm_num : (0 : ℝ) ≤ 2)
    convert hconv using 1
    ext x
    simp only [smul_eq_mul]; ring
  · have htend := h.tendsto_cobounded.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    convert htend using 1
    ext x
    ring
  · nlinarith [norm_nonneg x]

/-- Extended Legendre–Fenchel conjugate of `x ↦ ‖x‖ ^ 2`:
`gConj (fun x ↦ ‖x‖ ^ 2) y = (1 / 4) * ‖y‖ ^ 2`. -/
theorem gConj_norm_sq (n : ℕ) (y : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    gConj (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) y =
      (((1 / 4 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  rw [gConj_apply]
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun x ↦ ?_) ?_
  · rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - (1 / 2 : ℝ) • y‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      real_inner_smul_right] at hsq
    linarith
  · have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ _)
      (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) ((1 / 2 : ℝ) • y) y
    rw [innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← EReal.coe_sub] at hsub
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hsub

/-- Real Legendre–Fenchel conjugate of `x ↦ ‖x‖ ^ 2`:
`realGConj (fun x ↦ ‖x‖ ^ 2) y = (1 / 4) * ‖y‖ ^ 2`. -/
theorem realGConj_norm_sq (n : ℕ) :
    MeasureTheory.realGConj (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖x‖ ^ 2) =
      fun y ↦ (1 / 4 : ℝ) * ‖y‖ ^ 2 := by
  ext y
  rw [realGConj_apply, gConj_norm_sq, EReal.toReal_coe]

/-- `x ↦ ‖x‖ ^ 2` is a semi-symplectic $G$-function with scaling constant `K = 1 / 2` and
additive constant `C = 0`. -/
theorem isSemiSymplecticGFunction_norm_sq (n : ℕ) :
    IsSemiSymplecticGFunction (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖x‖ ^ 2) := by
  refine ⟨isRealGFunction_norm_sq n, 1 / 2, by norm_num, 0, le_rfl, fun u ↦ ?_⟩
  dsimp only
  rw [gConj_norm_sq, norm_symplecticJ, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  exact EReal.coe_le_coe_iff.2 (by linarith)

/-- **Negative separation witness**: for `n ≥ 1`, `x ↦ ‖x‖ ^ 2` is semi-symplectic yet fails to be
a symplectic $G$-function because `G⋆(J u) = (1 / 4) * ‖u‖ ^ 2 ≠ ‖u‖ ^ 2` for `u ≠ 0`. -/
theorem not_isSymplecticGFunction_two_mul_half_norm_sq (n : ℕ) [NeZero n] :
    ¬ IsSymplecticGFunction (fun x : EuclideanSpace ℝ (Fin n ⊕ Fin n) ↦ ‖x‖ ^ 2) := by
  rintro ⟨_, hconj⟩
  let u : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.single (Sum.inl 0) 1
  have hu_norm : ‖u‖ = 1 := by simp [u]
  have h1 := hconj u
  dsimp only at h1
  rw [gConj_norm_sq, norm_symplecticJ, hu_norm, EReal.coe_eq_coe_iff] at h1
  norm_num at h1

end SymplecticWitnesses

end

end MeasureTheory
