/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CommutantInjectivity
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupCrossed

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Crossed-Product Operators and Block-Matrix Injectivity

This module develops the operator-theoretic infrastructure for discrete unitary crossed products
`unitaryCrossedVNA M U` acting on `CrossedSpace G K = lp (fun _ : G ↦ K) 2` and proves that the
entrywise block von Neumann algebra `crossedBlockVNA M` preserves injectivity
(`VonNeumannAlgebra.IsInjective.crossedBlockVNA`).

The invariant-mean averaging step proving injectivity of discrete amenable unitary crossed
products (`VonNeumannAlgebra.IsInjective.unitaryCrossedVNA`) and Haagerup's dyadic crossed
product (`VonNeumannAlgebra.IsInjective.crossedVNA`) is completed in the companion module
`PaperLib.Analysis.OperatorAlgebraClassification.AmenableCrossedInjectivity`.

## Main declarations

- `VonNeumannAlgebra.CrossedSpace`: $\ell^2(G, K)$.
- `VonNeumannAlgebra.crossedIncl`, `VonNeumannAlgebra.crossedCoord`,
  `VonNeumannAlgebra.crossedEntry`: coordinate inclusions, projections, and matrix entries.
- `VonNeumannAlgebra.crossedDiagConst`, `VonNeumannAlgebra.crossedDiag`:
  diagonal operators on `CrossedSpace G K`.
- `VonNeumannAlgebra.crossedLeftShift`, `VonNeumannAlgebra.unitaryCrossedRep`,
  `VonNeumannAlgebra.unitaryCrossedVNA`: discrete unitary crossed product $M \rtimes_U G$.
- `VonNeumannAlgebra.crossedRightAct`,
  `VonNeumannAlgebra.crossedRightAct_mem_commutant_unitaryCrossedVNA`: right-regular conjugate
  action commuting with `unitaryCrossedVNA`.
- `VonNeumannAlgebra.crossedBlockVNA`, `VonNeumannAlgebra.mem_crossedBlockVNA_iff`,
  `VonNeumannAlgebra.unitaryCrossedVNA_le_crossedBlockVNA`,
  `VonNeumannAlgebra.crossedRightAct_conj_mem_crossedBlockVNA`: entrywise block von Neumann
  algebra $M_G(M)$ containing $M \rtimes_U G$ and normalized by `crossedRightAct`.
- `VonNeumannAlgebra.IsInjective.crossedBlockVNA`: injectivity permanence for
  `crossedBlockVNA M`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter

namespace VonNeumannAlgebra

/-! ### Section 1: Crossed-Product Hilbert Space and Operators -/

section CrossedOps

/-- Hilbert space $\ell^2(G, K)$ supporting a discrete group crossed product. -/
abbrev CrossedSpace (G K : Type*) [NormedAddCommGroup K] := lp (fun _ : G ↦ K) 2

variable {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]

section DecidableCoord

variable [DecidableEq G]

omit [Group G] in
/-- Coordinate inclusion $\iota_g : K \hookrightarrow \ell^2(G, K)$. -/
def crossedIncl (g : G) : K →L[ℂ] CrossedSpace G K :=
  lp.singleContinuousLinearMap ℂ (fun _ : G ↦ K) 2 g

omit [Group G] in
@[simp] theorem crossedIncl_apply (g : G) (x : K) :
    crossedIncl g x = lp.single (E := fun _ : G ↦ K) 2 g x := rfl

omit [Group G] in
/-- Norm preservation for `crossedIncl`. -/
theorem norm_crossedIncl_apply (g : G) (x : K) : ‖crossedIncl g x‖ = ‖x‖ :=
  lp.norm_single (E := fun _ : G ↦ K) (p := 2) (by norm_num) g x

omit [Group G] in
/-- Operator norm bound `‖crossedIncl g‖ ≤ 1`. -/
theorem norm_crossedIncl_le (g : G) : ‖crossedIncl (G := G) (K := K) g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, norm_crossedIncl_apply]

omit [Group G] in
/-- Inner product with `crossedIncl g x` on the left. -/
theorem inner_crossedIncl_left (g : G) (x : K) (ξ : CrossedSpace G K) :
    ⟪crossedIncl g x, ξ⟫_ℂ = ⟪x, ξ g⟫_ℂ :=
  lp.inner_single_left g x ξ

omit [Group G] in
/-- Inner product with `crossedIncl g x` on the right. -/
theorem inner_crossedIncl_right (g : G) (x : K) (ξ : CrossedSpace G K) :
    ⟪ξ, crossedIncl g x⟫_ℂ = ⟪ξ g, x⟫_ℂ :=
  lp.inner_single_right g x ξ

end DecidableCoord

/-- Coordinate projection $P_g : \ell^2(G, K) \to K$. -/
def crossedCoord (g : G) : CrossedSpace G K →L[ℂ] K :=
  lp.evalCLM ℂ (fun _ : G ↦ K) 2 g

omit [Group G] in
@[simp] theorem crossedCoord_apply (g : G) (ξ : CrossedSpace G K) :
    crossedCoord g ξ = ξ g := rfl

omit [Group G] in
/-- Operator norm bound `‖crossedCoord g‖ ≤ 1`. -/
theorem norm_crossedCoord_le (g : G) : ‖crossedCoord (G := G) (K := K) g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa only [crossedCoord_apply, one_mul] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ξ g

omit [Group G] in
/-- Evaluation of `crossedCoord g (crossedIncl l x)` via Kronecker delta. -/
theorem crossedCoord_crossedIncl_apply [DecidableEq G] (g l : G) (x : K) :
    crossedCoord g (crossedIncl l x) = if g = l then x else 0 := by
  simp only [crossedCoord_apply, crossedIncl_apply, lp.single_apply, Pi.single_apply]

/-- The `(g, l)` matrix entry $P_g T \iota_l \in \mathcal{B}(K)$ of `T`. -/
def crossedEntry [DecidableEq G] (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (g l : G) :
    K →L[ℂ] K :=
  crossedCoord g ∘L T ∘L crossedIncl l

omit [Group G] in
@[simp] theorem crossedEntry_apply [DecidableEq G]
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (g l : G) (x : K) :
    crossedEntry T g l x = T (crossedIncl l x) g := rfl

omit [Group G] in
@[simp] theorem crossedEntry_zero [DecidableEq G] (g l : G) :
    crossedEntry (0 : CrossedSpace G K →L[ℂ] CrossedSpace G K) g l = 0 := by
  ext x; simp

omit [Group G] in
@[simp] theorem crossedEntry_add [DecidableEq G]
    (A B : CrossedSpace G K →L[ℂ] CrossedSpace G K) (g l : G) :
    crossedEntry (A + B) g l = crossedEntry A g l + crossedEntry B g l := by
  ext x; simp

omit [Group G] in
@[simp] theorem crossedEntry_sub [DecidableEq G]
    (A B : CrossedSpace G K →L[ℂ] CrossedSpace G K) (g l : G) :
    crossedEntry (A - B) g l = crossedEntry A g l - crossedEntry B g l := by
  ext x; simp

omit [Group G] in
@[simp] theorem crossedEntry_smul [DecidableEq G]
    (c : ℂ) (A : CrossedSpace G K →L[ℂ] CrossedSpace G K) (g l : G) :
    crossedEntry (c • A) g l = c • crossedEntry A g l := by
  ext x; simp

omit [Group G] in
/-- Extensionality by `crossedEntry`. -/
theorem ext_crossedEntry [DecidableEq G] {A B : CrossedSpace G K →L[ℂ] CrossedSpace G K}
    (h : ∀ g l : G, crossedEntry A g l = crossedEntry B g l) : A = B := by
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun l ↦ ?_
  ext x g; exact DFunLike.congr_fun (h g l) x

/-- Constant diagonal operator `lp.ampliation G 2 A` on `CrossedSpace G K`. -/
abbrev crossedDiagConst (A : K →L[ℂ] K) : CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  lp.ampliation G 2 A

omit [Group G] in
/-- Pointwise action of `crossedDiagConst A`. -/
theorem crossedDiagConst_apply (A : K →L[ℂ] K) (ξ : CrossedSpace G K) (g : G) :
    crossedDiagConst A ξ g = A (ξ g) :=
  lp.ampliation_apply_apply A ξ g

omit [Group G] in
/-- Matrix entries of `crossedDiagConst A`. -/
theorem crossedEntry_crossedDiagConst [DecidableEq G] (A : K →L[ℂ] K) (g l : G) :
    crossedEntry (crossedDiagConst (G := G) A) g l = if g = l then A else 0 := by
  ext x
  rw [crossedEntry_apply, crossedDiagConst_apply, crossedIncl_apply, lp.single_apply,
    Pi.single_apply]
  by_cases h : g = l <;> simp [h]

omit [Group G] in
/-- `T` commutes with `crossedDiagConst B` iff every `crossedEntry T g l` commutes with `B`. -/
theorem commute_crossedDiagConst_iff [DecidableEq G]
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (B : K →L[ℂ] K) :
    T * crossedDiagConst B = crossedDiagConst B * T ↔
      ∀ g l : G, crossedEntry T g l * B = B * crossedEntry T g l := by
  refine ⟨fun h g l ↦ ?_, fun h ↦ ext_crossedEntry fun g l ↦ ?_⟩
  · ext x
    have h1 := congrArg (fun A : CrossedSpace G K →L[ℂ] CrossedSpace G K ↦
      crossedEntry A g l x) h
    simpa only [crossedEntry_apply, mul_apply_eq_comp, crossedIncl_apply,
      lp.ampliation_single, lp.ampliation_apply_apply] using h1
  · ext x
    simp only [crossedEntry_apply, mul_apply_eq_comp, crossedIncl_apply,
      lp.ampliation_single, lp.ampliation_apply_apply]
    exact DFunLike.congr_fun (h g l) x

omit [Group G] [InnerProductSpace ℂ K] in
lemma norm_sq_crossedSpace (ξ : CrossedSpace G K) :
    HasSum (fun g : G ↦ ‖ξ g‖ ^ 2) (‖ξ‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) ξ

omit [Group G] in
lemma memℓp_crossedDiag (T : G → (K →L[ℂ] K)) (M : ℝ) (hT : ∀ g, ‖T g‖ ≤ M)
    (ξ : CrossedSpace G K) : Memℓp (fun g ↦ T g (ξ g)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  refine ((norm_sq_crossedSpace ξ).summable.mul_left (M ^ 2)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun g ↦ ?_
  have hle : ‖T g (ξ g)‖ ≤ M * ‖ξ g‖ :=
    (T g).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hT g) (norm_nonneg _))
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

omit [Group G] in
lemma norm_crossedDiag_mk_le (T : G → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) (ξ : CrossedSpace G K) :
    ‖(⟨fun g ↦ T g (ξ g), memℓp_crossedDiag T M hT ξ⟩ : CrossedSpace G K)‖ ≤ M * ‖ξ‖ := by
  let η : CrossedSpace G K := ⟨fun g ↦ T g (ξ g), memℓp_crossedDiag T M hT ξ⟩
  have hsq : ‖η‖ ^ 2 ≤ (M * ‖ξ‖) ^ 2 := by
    have hle : ∀ g : G, ‖η g‖ ^ 2 ≤ M ^ 2 * ‖ξ g‖ ^ 2 := fun g ↦ by
      have hb : ‖T g (ξ g)‖ ≤ M * ‖ξ g‖ :=
        (T g).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hT g) (norm_nonneg _))
      simpa [η, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
    simpa [mul_pow] using
      hasSum_le hle (norm_sq_crossedSpace η) ((norm_sq_crossedSpace ξ).mul_left (M ^ 2))
  nlinarith [norm_nonneg η, mul_nonneg hM (norm_nonneg ξ)]

/-- Bounded diagonal operator `(crossedDiag T M hM hT ξ) g = T g (ξ g)`. -/
def crossedDiag (T : G → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ g, ‖T g‖ ≤ M) :
    CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨fun g ↦ T g (ξ g), memℓp_crossedDiag T M hT ξ⟩
      map_add' := fun ξ η ↦ lp.ext <| funext fun g ↦ map_add (T g) (ξ g) (η g)
      map_smul' := fun c ξ ↦ lp.ext <| funext fun g ↦ map_smul (T g) c (ξ g) }
    M (norm_crossedDiag_mk_le T M hM hT)

omit [Group G] in
@[simp] theorem crossedDiag_apply (T : G → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ g, ‖T g‖ ≤ M) (ξ : CrossedSpace G K) (g : G) :
    crossedDiag T M hM hT ξ g = T g (ξ g) := rfl

/-- Left regular translation unitary $(\lambda_h \xi)(g) = \xi(h^{-1} g)$ on `CrossedSpace G K`.
-/
def crossedLeftShiftEquiv (h : G) : CrossedSpace G K ≃ₗᵢ[ℂ] CrossedSpace G K where
  toFun ξ := ⟨fun g ↦ ξ (h⁻¹ * g),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (((Equiv.mulLeft h⁻¹).summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num)))⟩
  invFun ξ := ⟨fun g ↦ ξ (h * g),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (((Equiv.mulLeft h).summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ξ := lp.ext <| funext fun g ↦ by simp
  right_inv ξ := lp.ext <| funext fun g ↦ by simp
  norm_map' ξ := by
    let η : CrossedSpace G K := ⟨fun g ↦ ξ (h⁻¹ * g),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
        (((Equiv.mulLeft h⁻¹).summable_iff (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
          ((lp.memℓp ξ).summable (by norm_num)))⟩
    change ‖η‖ = ‖ξ‖
    have hsq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 :=
      (norm_sq_crossedSpace η).unique ((Equiv.mulLeft h⁻¹).hasSum_iff.mpr (norm_sq_crossedSpace ξ))
    nlinarith [norm_nonneg η, norm_nonneg ξ]

/-- Left regular translation operator $\lambda_h \in \mathcal{B}(\ell^2(G, K))$. -/
def crossedLeftShift (h : G) : CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  (crossedLeftShiftEquiv h).toLinearIsometry.toContinuousLinearMap

@[simp] theorem crossedLeftShift_apply (h : G) (ξ : CrossedSpace G K) (g : G) :
    crossedLeftShift h ξ g = ξ (h⁻¹ * g) := rfl

@[simp] theorem crossedLeftShift_one : crossedLeftShift (G := G) (K := K) 1 = 1 := by
  ext ξ g; simp

theorem crossedLeftShift_mul (h₁ h₂ : G) :
    crossedLeftShift (G := G) (K := K) (h₁ * h₂) =
      crossedLeftShift h₁ * crossedLeftShift h₂ := by
  ext ξ g; simp [mul_assoc]

theorem crossedLeftShift_incl [DecidableEq G] (h l : G) (v : K) :
    crossedLeftShift h (crossedIncl l v) = crossedIncl (h * l) v := by
  ext g
  rw [crossedLeftShift_apply, crossedIncl_apply, crossedIncl_apply, lp.single_apply,
    lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hg : g = h * l
  · subst hg; simp
  · have hne : h⁻¹ * g ≠ l := fun heq ↦ hg (eq_mul_of_inv_mul_eq heq)
    simp [hg, hne]

section CompleteCrossedOps

variable [CompleteSpace K]

omit [Group G] in
theorem star_crossedDiag (T : G → (K →L[ℂ] K)) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ g, ‖T g‖ ≤ M) :
    star (crossedDiag T M hM hT) =
      crossedDiag (fun g ↦ star (T g)) M hM (fun g ↦ by rw [norm_star]; exact hT g) := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : G ↦ K) _ _).unique
    ((lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : G ↦ K) _ _).congr_fun fun g ↦ ?_)
  rw [crossedDiag_apply, crossedDiag_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

omit [Group G] in
theorem star_crossedDiagConst (A : K →L[ℂ] K) :
    star (crossedDiagConst (G := G) A) = crossedDiagConst (star A) := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  refine (lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : G ↦ K) _ _).unique
    ((lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : G ↦ K) _ _).congr_fun fun g ↦ ?_)
  rw [crossedDiagConst_apply, crossedDiagConst_apply, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

@[simp] theorem star_crossedLeftShift (h : G) :
    star (crossedLeftShift (G := G) (K := K) h) = crossedLeftShift h⁻¹ := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h1 := (crossedLeftShiftEquiv (G := G) (K := K) h).inner_map_map (crossedLeftShift h⁻¹ ξ) η
  have h2 : crossedLeftShiftEquiv (G := G) (K := K) h (crossedLeftShift h⁻¹ ξ) = ξ :=
    lp.ext <| funext fun g ↦ by change ξ ((h⁻¹)⁻¹ * (h⁻¹ * g)) = ξ g; simp
  rwa [h2] at h1

theorem crossedLeftShift_mem_unitary (h : G) :
    crossedLeftShift (G := G) (K := K) h ∈
      unitary (CrossedSpace G K →L[ℂ] CrossedSpace G K) := by
  rw [Unitary.mem_iff, star_crossedLeftShift, ← crossedLeftShift_mul, ← crossedLeftShift_mul,
    inv_mul_cancel, mul_inv_cancel, crossedLeftShift_one]
  exact ⟨rfl, rfl⟩

private lemma unitary_mul_star_of_hom (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (g : G) :
    U g * star (U g) = 1 ∧ star (U g) * U g = 1 := by
  rw [hU_star, ← hU_mul, ← hU_mul, mul_inv_cancel, inv_mul_cancel, hU_one]
  exact ⟨rfl, rfl⟩

/-- Representation $\pi(x)$ acting on $\ell^2(G, K)$ by $(\pi(x)\xi)(g) = U_{g^{-1}} x U_g (\xi g)$.
-/
def unitaryCrossedRep (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    (K →L[ℂ] K) →⋆ₐ[ℂ] (CrossedSpace G K →L[ℂ] CrossedSpace G K) where
  toFun x := crossedDiag (fun g ↦ U g⁻¹ * x * U g) ‖x‖ (norm_nonneg x) fun g ↦ by
    have hu := unitary_mul_star_of_hom U hU_one hU_mul hU_star
    have hn1 : ‖U g⁻¹‖ ≤ 1 := opNorm_le_one_of_unitary (hu g⁻¹).2
    have hn2 : ‖U g‖ ≤ 1 := opNorm_le_one_of_unitary (hu g).2
    calc ‖U g⁻¹ * x * U g‖
        ≤ ‖U g⁻¹ * x‖ * ‖U g‖ := norm_mul_le _ _
      _ ≤ ‖U g⁻¹‖ * ‖x‖ * ‖U g‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ 1 * ‖x‖ * 1 := by gcongr
      _ = ‖x‖ := by ring
  map_one' := by
    ext ξ g
    rw [crossedDiag_apply, mul_one, ← hU_star,
      (unitary_mul_star_of_hom U hU_one hU_mul hU_star g).2]
    rfl
  map_mul' x y := by
    ext ξ g
    have hmid : U g * U g⁻¹ = 1 := by
      rw [← hU_star]; exact (unitary_mul_star_of_hom U hU_one hU_mul hU_star g).1
    have hassoc : U g⁻¹ * (x * y) * U g = (U g⁻¹ * x * U g) * (U g⁻¹ * y * U g) := by
      calc U g⁻¹ * (x * y) * U g
          = U g⁻¹ * x * 1 * y * U g := by simp only [mul_one, mul_assoc]
        _ = U g⁻¹ * x * (U g * U g⁻¹) * y * U g := by rw [hmid]
        _ = _ := by simp only [mul_assoc]
    change (U g⁻¹ * (x * y) * U g) (ξ g) = ((U g⁻¹ * x * U g) * (U g⁻¹ * y * U g)) (ξ g)
    rw [hassoc]
  map_zero' := by ext ξ g; simp
  map_add' x y := by ext ξ g; simp [mul_add, add_mul]
  commutes' c := by
    ext ξ g
    have hmid : U g⁻¹ * U g = 1 := by
      rw [← hU_star]; exact (unitary_mul_star_of_hom U hU_one hU_mul hU_star g).2
    simp only [Algebra.algebraMap_eq_smul_one, crossedDiag_apply, smul_apply, lp.coeFn_smul,
      Pi.smul_apply, one_apply_eq_self, mul_smul_comm, smul_mul_assoc, mul_one, hmid]
  map_star' x := by
    rw [star_crossedDiag]; ext ξ g
    simp only [crossedDiag_apply, star_mul, hU_star, inv_inv, mul_assoc]

@[simp] theorem unitaryCrossedRep_apply (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (x : K →L[ℂ] K)
    (ξ : CrossedSpace G K) (g : G) :
    unitaryCrossedRep U hU_one hU_mul hU_star x ξ g = (U g⁻¹ * x * U g) (ξ g) := rfl

theorem crossedEntry_unitaryCrossedRep_mul_leftShift [DecidableEq G] (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (x : K →L[ℂ] K) (h g l : G) :
    crossedEntry (unitaryCrossedRep U hU_one hU_mul hU_star x * crossedLeftShift h) g l =
      if g = h * l then U g⁻¹ * x * U g else 0 := by
  ext v
  rw [crossedEntry_apply, mul_apply_eq_comp, unitaryCrossedRep_apply, crossedLeftShift_incl,
    crossedIncl_apply, lp.single_apply, Pi.single_apply]
  by_cases hgl : g = h * l
  · subst hgl; simp
  · simp [hgl]

/-- Generators of the discrete unitary crossed product $M \rtimes_U G$. -/
def unitaryCrossedGenSet (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    Set (CrossedSpace G K →L[ℂ] CrossedSpace G K) :=
  (unitaryCrossedRep U hU_one hU_mul hU_star '' (M : Set (K →L[ℂ] K))) ∪
    Set.range (crossedLeftShift (G := G) (K := K))

/-- Discrete unitary crossed product $M \rtimes_U G$ on `CrossedSpace G K`. -/
def unitaryCrossedVNA (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    VonNeumannAlgebra (CrossedSpace G K) :=
  VonNeumannAlgebra.adjoin (unitaryCrossedGenSet M U hU_one hU_mul hU_star)

/-- Definitional unfolding of `unitaryCrossedGenSet`. -/
theorem unitaryCrossedGenSet_def (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    unitaryCrossedGenSet M U hU_one hU_mul hU_star =
      (unitaryCrossedRep U hU_one hU_mul hU_star '' (M : Set (K →L[ℂ] K))) ∪
        Set.range (crossedLeftShift (G := G) (K := K)) := rfl

/-- Definitional unfolding of `unitaryCrossedVNA`. -/
theorem unitaryCrossedVNA_def (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    unitaryCrossedVNA M U hU_one hU_mul hU_star =
      VonNeumannAlgebra.adjoin (unitaryCrossedGenSet M U hU_one hU_mul hU_star) := rfl

theorem unitaryCrossedRep_mem_unitaryCrossedVNA (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) {x : K →L[ℂ] K} (hx : x ∈ M) :
    unitaryCrossedRep U hU_one hU_mul hU_star x ∈ unitaryCrossedVNA M U hU_one hU_mul hU_star :=
  VonNeumannAlgebra.subset_adjoin _ (Or.inl ⟨x, hx, rfl⟩)

theorem crossedLeftShift_mem_unitaryCrossedVNA (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (h : G) :
    crossedLeftShift (G := G) (K := K) h ∈ unitaryCrossedVNA M U hU_one hU_mul hU_star :=
  VonNeumannAlgebra.subset_adjoin _ (Or.inr ⟨h, rfl⟩)

/-- Right-shift-conjugate unitary $(\tilde{\rho}_k \xi)(g) = U_k(\xi(g k))$ on `CrossedSpace G K`.
-/
def crossedRightActEquiv (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    CrossedSpace G K ≃ₗᵢ[ℂ] CrossedSpace G K where
  toFun ξ := ⟨fun g ↦ U k (ξ (g * k)),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <| by
      have hbase := ((Equiv.mulRight k).summable_iff
        (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num))
      refine hbase.congr fun g ↦ ?_
      have hu := (unitary_mul_star_of_hom U hU_one hU_mul hU_star k).2
      change ‖ξ (g * k)‖ ^ (2 : ℝ≥0∞).toReal = ‖U k (ξ (g * k))‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_eq_of_unitary_apply hu]⟩
  invFun ξ := ⟨fun g ↦ U k⁻¹ (ξ (g * k⁻¹)),
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <| by
      have hbase := ((Equiv.mulRight k⁻¹).summable_iff
        (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp ξ).summable (by norm_num))
      refine hbase.congr fun g ↦ ?_
      have hu := (unitary_mul_star_of_hom U hU_one hU_mul hU_star k⁻¹).2
      change ‖ξ (g * k⁻¹)‖ ^ (2 : ℝ≥0∞).toReal = ‖U k⁻¹ (ξ (g * k⁻¹))‖ ^ (2 : ℝ≥0∞).toReal
      rw [norm_eq_of_unitary_apply hu]⟩
  map_add' ξ η := lp.ext <| funext fun g ↦ map_add (U k) _ _
  map_smul' c ξ := lp.ext <| funext fun g ↦ map_smul (U k) c _
  left_inv ξ := lp.ext <| funext fun g ↦ by
    change (U k⁻¹ * U k) (ξ ((g * k⁻¹) * k)) = ξ g
    rw [← hU_mul, inv_mul_cancel, hU_one, inv_mul_cancel_right]; rfl
  right_inv ξ := lp.ext <| funext fun g ↦ by
    change (U k * U k⁻¹) (ξ ((g * k) * k⁻¹)) = ξ g
    rw [← hU_mul, mul_inv_cancel, hU_one, mul_inv_cancel_right]; rfl
  norm_map' ξ := by
    let η : CrossedSpace G K := ⟨fun g ↦ U k (ξ (g * k)),
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <| by
        have hbase := ((Equiv.mulRight k).summable_iff
          (f := fun g : G ↦ ‖ξ g‖ ^ (2 : ℝ≥0∞).toReal)).mpr
          ((lp.memℓp ξ).summable (by norm_num))
        refine hbase.congr fun g ↦ ?_
        have hu := (unitary_mul_star_of_hom U hU_one hU_mul hU_star k).2
        change ‖ξ (g * k)‖ ^ (2 : ℝ≥0∞).toReal = ‖U k (ξ (g * k))‖ ^ (2 : ℝ≥0∞).toReal
        rw [norm_eq_of_unitary_apply hu]⟩
    change ‖η‖ = ‖ξ‖
    have hu := (unitary_mul_star_of_hom U hU_one hU_mul hU_star k).2
    have hsum1 : HasSum (fun g : G ↦ ‖η g‖ ^ 2) (‖η‖ ^ 2) := norm_sq_crossedSpace η
    have hsum2 : HasSum (fun g : G ↦ ‖U k (ξ (g * k))‖ ^ 2) (‖ξ‖ ^ 2) := by
      have hb := (Equiv.mulRight k).hasSum_iff.mpr (norm_sq_crossedSpace ξ)
      refine hb.congr_fun fun g ↦ ?_
      symm
      change ‖ξ (g * k)‖ ^ 2 = ‖U k (ξ (g * k))‖ ^ 2
      rw [norm_eq_of_unitary_apply hu]
    have hsq : ‖η‖ ^ 2 = ‖ξ‖ ^ 2 := hsum1.unique hsum2
    nlinarith [norm_nonneg η, norm_nonneg ξ]

/-- Right-shift-conjugate unitary operator $\tilde{\rho}_k \in \mathcal{B}(\ell^2(G, K))$. -/
def crossedRightAct (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    CrossedSpace G K →L[ℂ] CrossedSpace G K :=
  (crossedRightActEquiv U hU_one hU_mul hU_star k).toLinearIsometry.toContinuousLinearMap

@[simp] theorem crossedRightAct_apply (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) (ξ : CrossedSpace G K) (g : G) :
    crossedRightAct U hU_one hU_mul hU_star k ξ g = U k (ξ (g * k)) := rfl

@[simp] theorem crossedRightAct_one (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) :
    crossedRightAct U hU_one hU_mul hU_star 1 = 1 := by
  ext ξ g; simp [hU_one]

theorem crossedRightAct_mul (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k₁ k₂ : G) :
    crossedRightAct U hU_one hU_mul hU_star (k₁ * k₂) =
      crossedRightAct U hU_one hU_mul hU_star k₁ *
        crossedRightAct U hU_one hU_mul hU_star k₂ := by
  ext ξ g
  simp only [mul_apply_eq_comp, crossedRightAct_apply, hU_mul, mul_assoc]

@[simp] theorem star_crossedRightAct (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    star (crossedRightAct U hU_one hU_mul hU_star k) =
      crossedRightAct U hU_one hU_mul hU_star k⁻¹ := by
  ext1 ξ; apply ext_inner_right ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have h1 := (crossedRightActEquiv U hU_one hU_mul hU_star k).inner_map_map
    (crossedRightAct U hU_one hU_mul hU_star k⁻¹ ξ) η
  have h2 : crossedRightActEquiv U hU_one hU_mul hU_star k
      (crossedRightAct U hU_one hU_mul hU_star k⁻¹ ξ) = ξ := by
    ext g
    change (U k * U k⁻¹) (ξ ((g * k) * k⁻¹)) = ξ g
    rw [← hU_mul, mul_inv_cancel, hU_one, mul_inv_cancel_right]; rfl
  rwa [h2] at h1

theorem crossedRightAct_incl [DecidableEq G] (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k l : G) (v : K) :
    crossedRightAct U hU_one hU_mul hU_star k (crossedIncl l v) =
      crossedIncl (l * k⁻¹) (U k v) := by
  ext g
  rw [crossedRightAct_apply, crossedIncl_apply, crossedIncl_apply, lp.single_apply,
    lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases hg : g = l * k⁻¹
  · subst hg; simp
  · have hne : g * k ≠ l := fun heq ↦ hg (eq_mul_inv_of_mul_eq heq)
    simp [hg, hne]

theorem crossedEntry_conj_crossedRightAct [DecidableEq G] (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (k : G) (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (g l : G) :
    crossedEntry (crossedRightAct U hU_one hU_mul hU_star k * T *
        crossedRightAct U hU_one hU_mul hU_star k⁻¹) g l =
      U k * crossedEntry T (g * k) (l * k) * U k⁻¹ := by
  ext v
  simp only [crossedEntry_apply, mul_apply_eq_comp, crossedRightAct_apply,
    crossedRightAct_incl, inv_inv]

private lemma mem_commutant_adjoin_iff' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (s : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    T ∈ (VonNeumannAlgebra.adjoin s).commutant ↔
      ∀ a ∈ s, a * T = T * a ∧ star a * T = T * star a := by
  rw [← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant_adjoin, Set.mem_centralizer_iff]
  constructor
  · intro h a ha
    refine ⟨h a (Or.inl ha), h (star a) (Or.inr ?_)⟩
    rw [Set.mem_star, star_star]; exact ha
  · rintro h a (ha | ha)
    · exact (h a ha).1
    · rw [Set.mem_star] at ha
      simpa using (h (star a) ha).2

theorem crossedRightAct_mem_commutant_unitaryCrossedVNA (M : VonNeumannAlgebra K)
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹) (k : G) :
    crossedRightAct U hU_one hU_mul hU_star k ∈
      (unitaryCrossedVNA M U hU_one hU_mul hU_star).commutant := by
  rw [unitaryCrossedVNA, mem_commutant_adjoin_iff']
  have hcomm : ∀ a ∈ unitaryCrossedGenSet M U hU_one hU_mul hU_star,
      a * crossedRightAct U hU_one hU_mul hU_star k =
        crossedRightAct U hU_one hU_mul hU_star k * a := by
    intro T hT
    rw [unitaryCrossedGenSet] at hT
    rcases hT with ⟨x, _, rfl⟩ | ⟨h, rfl⟩
    · ext ξ g
      have heq : U k * (U (g * k)⁻¹ * x * U (g * k)) = (U g⁻¹ * x * U g) * U k := by
        have h1 : U k * U (g * k)⁻¹ = U g⁻¹ := by
          rw [← hU_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        calc U k * (U (g * k)⁻¹ * x * U (g * k))
            = (U k * U (g * k)⁻¹) * x * U (g * k) := by simp only [mul_assoc]
          _ = U g⁻¹ * x * (U g * U k) := by rw [h1, hU_mul]
          _ = (U g⁻¹ * x * U g) * U k := by simp only [mul_assoc]
      change (U g⁻¹ * x * U g) (U k (ξ (g * k))) =
        U k ((U (g * k)⁻¹ * x * U (g * k)) (ξ (g * k)))
      change ((U g⁻¹ * x * U g) * U k) (ξ (g * k)) =
        (U k * (U (g * k)⁻¹ * x * U (g * k))) (ξ (g * k))
      rw [heq]
    · ext ξ g
      simp only [mul_apply_eq_comp, crossedLeftShift_apply, crossedRightAct_apply, mul_assoc]
  intro a ha
  refine ⟨hcomm a ha, ?_⟩
  rw [unitaryCrossedGenSet] at ha
  rcases ha with ⟨x, hx, rfl⟩ | ⟨h, rfl⟩
  · rw [← map_star]
    exact hcomm _ (Or.inl ⟨star x, star_mem hx, rfl⟩)
  · rw [star_crossedLeftShift]
    exact hcomm _ (Or.inr ⟨h⁻¹, rfl⟩)

end CompleteCrossedOps

end CrossedOps

/-! ### Section 2: Entrywise Block Von Neumann Algebra `crossedBlockVNA` -/

section CrossedBlock

variable {G K : Type*} [Group G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Entrywise block von Neumann algebra $M_G(M) = \{T \in \mathcal{B}(\ell^2(G, K)) \mid
\forall g\,l,\, T_{g,l} \in M\}$. -/
def crossedBlockVNA (M : VonNeumannAlgebra K) : VonNeumannAlgebra (CrossedSpace G K) :=
  (VonNeumannAlgebra.adjoin (crossedDiagConst '' (M.commutant : Set (K →L[ℂ] K)))).commutant

omit [Group G] in
theorem mem_crossedBlockVNA_iff [DecidableEq G] {M : VonNeumannAlgebra K}
    {T : CrossedSpace G K →L[ℂ] CrossedSpace G K} :
    T ∈ crossedBlockVNA M ↔ ∀ g l : G, crossedEntry T g l ∈ M := by
  rw [crossedBlockVNA, mem_commutant_adjoin_iff']
  refine ⟨fun h g l ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [← M.commutant_commutant, mem_commutant_iff]
    intro B hB
    exact (((commute_crossedDiagConst_iff T B).mp
      (h (crossedDiagConst B) ⟨B, hB, rfl⟩).1.symm) g l).symm
  · rcases ha with ⟨B, hB, ha⟩
    rw [← ha]
    constructor
    · rw [eq_comm, commute_crossedDiagConst_iff]
      intro g l
      exact mem_commutant_iff.mp hB (crossedEntry T g l) (h g l)
    · rw [star_crossedDiagConst, eq_comm, commute_crossedDiagConst_iff]
      intro g l
      exact mem_commutant_iff.mp (star_mem hB) (crossedEntry T g l) (h g l)

theorem unitaryCrossedVNA_le_crossedBlockVNA (M : VonNeumannAlgebra K) (U : G → (K →L[ℂ] K))
    (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M) :
    unitaryCrossedVNA M U hU_one hU_mul hU_star ≤ crossedBlockVNA M := by
  classical
  rw [unitaryCrossedVNA, adjoin_le_iff]
  intro T hT
  rw [unitaryCrossedGenSet] at hT
  rcases hT with ⟨x, hx, rfl⟩ | ⟨h, rfl⟩
  · rw [SetLike.mem_coe, mem_crossedBlockVNA_iff]
    intro g l
    by_cases hgl : g = l
    · subst hgl
      have heq : crossedEntry (unitaryCrossedRep U hU_one hU_mul hU_star x) g g =
          U g⁻¹ * x * U g := by
        ext v; simp [crossedEntry_apply, unitaryCrossedRep_apply]
      rw [heq]
      simpa using hU_M g⁻¹ x hx
    · have heq : crossedEntry (unitaryCrossedRep U hU_one hU_mul hU_star x) g l = 0 := by
        ext v
        simp only [crossedEntry_apply, unitaryCrossedRep_apply, crossedIncl_apply, lp.single_apply,
          Pi.single_apply, hgl, ↓reduceIte, map_zero, zero_apply]
      rw [heq]; exact M.zero_mem
  · rw [SetLike.mem_coe, mem_crossedBlockVNA_iff]
    intro g l
    have heq : crossedEntry (crossedLeftShift (G := G) (K := K) h) g l =
        if g = h * l then 1 else 0 := by
      ext v
      rw [crossedEntry_apply, crossedLeftShift_apply, crossedIncl_apply, lp.single_apply,
        Pi.single_apply]
      by_cases hgl : g = h * l
      · subst hgl; simp
      · have hne : h⁻¹ * g ≠ l := fun heq ↦ hgl (eq_mul_of_inv_mul_eq heq)
        simp [hgl, hne]
    rw [heq]; split_ifs <;> [exact M.one_mem; exact M.zero_mem]

theorem crossedRightAct_conj_mem_crossedBlockVNA {M : VonNeumannAlgebra K}
    (U : G → (K →L[ℂ] K)) (hU_one : U 1 = 1) (hU_mul : ∀ g h : G, U (g * h) = U g * U h)
    (hU_star : ∀ g : G, star (U g) = U g⁻¹)
    (hU_M : ∀ (g : G) (x : K →L[ℂ] K), x ∈ M → U g * x * U g⁻¹ ∈ M)
    (k : G) {T : CrossedSpace G K →L[ℂ] CrossedSpace G K} (hT : T ∈ crossedBlockVNA M) :
    crossedRightAct U hU_one hU_mul hU_star k * T *
        crossedRightAct U hU_one hU_mul hU_star k⁻¹ ∈ crossedBlockVNA M := by
  classical
  rw [mem_crossedBlockVNA_iff] at hT ⊢
  intro g l
  rw [crossedEntry_conj_crossedRightAct]
  exact hU_M k _ (hT (g * k) (l * k))

private def finsetIncl [DecidableEq G] (F : Finset G) :
    Hn K F.card →L[ℂ] CrossedSpace G K :=
  ∑ f : F, crossedIncl f.1 ∘L PiLp.proj 2 (fun _ : Fin F.card ↦ K) (F.equivFin f)

private def finsetCoord (F : Finset G) :
    CrossedSpace G K →L[ℂ] Hn K F.card :=
  ∑ f : F,
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin F.card ↦ K)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.single ℂ (fun _ : Fin F.card ↦ K) (F.equivFin f)) ∘L
      crossedCoord f.1

omit [Group G] [CompleteSpace K] in
private lemma finsetIncl_apply [DecidableEq G] (F : Finset G) (w : Hn K F.card) (g : G) :
    finsetIncl F w g = if hg : g ∈ F then w (F.equivFin ⟨g, hg⟩) else 0 := by
  dsimp only [finsetIncl]
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]
  have hterm (f : F) :
      ((crossedIncl f.1 ∘L PiLp.proj 2 (fun _ : Fin F.card ↦ K) (F.equivFin f)) w) g =
        if f.1 = g then w (F.equivFin f) else 0 := by
    simp only [ContinuousLinearMap.comp_apply, crossedIncl_apply, lp.single_apply,
      Pi.single_apply, PiLp.proj_apply]
    by_cases hfg : f.1 = g
    · subst hfg; simp
    · have hne : g ≠ f.1 := Ne.symm hfg
      simp [hfg, hne]
  simp_rw [hterm]
  by_cases hg : g ∈ F
  · simp only [hg, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨g, hg⟩]
    · simp
    · intro b _ hb; have hne : b.1 ≠ g := fun h ↦ hb (Subtype.ext h); simp [hne]
    · intro hb; exact (hb (Finset.mem_univ _)).elim
  · simp only [hg, ↓reduceDIte]
    rw [Finset.sum_eq_zero]
    intro b _; have hne : b.1 ≠ g := fun h ↦ hg (h ▸ b.2); simp [hne]

omit [Group G] [CompleteSpace K] in
private lemma finsetCoord_apply (F : Finset G) (ξ : CrossedSpace G K)
    (i : Fin F.card) :
    finsetCoord F ξ i = ξ ((F.equivFin.symm i).1) := by
  simp only [finsetCoord, sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, crossedCoord_apply,
    ContinuousLinearEquiv.coe_coe]
  have hterm (f : F) :
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin F.card ↦ K)).symm
        (Pi.single (M := fun _ : Fin F.card ↦ K) (F.equivFin f) (ξ f.1))).ofLp i =
        if i = F.equivFin f then ξ f.1 else 0 := by
    change Pi.single (M := fun _ : Fin F.card ↦ K) (F.equivFin f) (ξ f.1) i = _
    simp [Pi.single_apply]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (F.equivFin.symm i)]
  · simp
  · intro b _ hb
    have hne : i ≠ F.equivFin b := fun h ↦ hb (F.equivFin.injective (by simp [h]))
    simp [hne]
  · intro hb; exact (hb (Finset.mem_univ _)).elim

omit [Group G] in
private lemma adjoint_finsetIncl [DecidableEq G] (F : Finset G) :
    (finsetIncl (K := K) F).adjoint = finsetCoord F := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ w
  have hsum_eq : ⟪finsetIncl F w, ξ⟫_ℂ =
      ∑ f : F, ⟪w (F.equivFin f), ξ f.1⟫_ℂ := by
    have h1 := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : G ↦ K) (finsetIncl F w) ξ
    have hfin : ∀ g : G, g ∉ F → ⟪finsetIncl F w g, ξ g⟫_ℂ = 0 := fun g hg ↦ by
      rw [finsetIncl_apply]; simp [hg]
    rw [h1.tsum_eq.symm, tsum_eq_sum hfin, ← Finset.sum_coe_sort F]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [finsetIncl_apply]; simp [f.2]
  rw [← inner_conj_symm ξ (finsetIncl F w), hsum_eq, PiLp.inner_apply, ← F.equivFin.sum_comp,
    map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [finsetCoord_apply, Equiv.symm_apply_apply, inner_conj_symm]

omit [Group G] in
private lemma adjoint_finsetCoord [DecidableEq G] (F : Finset G) :
    (finsetCoord (K := K) F).adjoint = finsetIncl F := by
  rw [← adjoint_finsetIncl, ContinuousLinearMap.adjoint_adjoint]

omit [Group G] [CompleteSpace K] in
private lemma finsetCoord_comp_finsetIncl [DecidableEq G] (F : Finset G) :
    finsetCoord (K := K) F ∘L finsetIncl F = 1 := by
  ext w i
  rw [ContinuousLinearMap.comp_apply, finsetCoord_apply, finsetIncl_apply]
  simp [(F.equivFin.symm i).2]

omit [Group G] [CompleteSpace K] in
private lemma norm_finsetIncl_le [DecidableEq G] (F : Finset G) :
    ‖finsetIncl (K := K) F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  have hsq : ‖finsetIncl F w‖ ^ 2 = ‖w‖ ^ 2 := by
    have h1 : HasSum (fun g : G ↦ ‖finsetIncl F w g‖ ^ 2) (‖finsetIncl F w‖ ^ 2) :=
      norm_sq_crossedSpace (finsetIncl F w)
    have hfin : ∀ g : G, g ∉ F → ‖finsetIncl F w g‖ ^ 2 = 0 := fun g hg ↦ by
      rw [finsetIncl_apply]; simp [hg]
    rw [← h1.tsum_eq, tsum_eq_sum hfin, ← Finset.sum_coe_sort F]
    have h2 : ∑ f : F, ‖finsetIncl F w f.1‖ ^ 2 = ∑ i : Fin F.card, ‖w i‖ ^ 2 := by
      rw [← F.equivFin.sum_comp]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [finsetIncl_apply]; simp [f.2]
    rw [h2, PiLp.norm_sq_eq_of_L2]
  nlinarith [norm_nonneg (finsetIncl F w), norm_nonneg w]

omit [Group G] in
private lemma norm_finsetCoord_le (F : Finset G) :
    ‖finsetCoord (K := K) F‖ ≤ 1 := by
  classical
  rw [← adjoint_finsetIncl, LinearIsometryEquiv.norm_map]
  exact norm_finsetIncl_le F

omit [Group G] [CompleteSpace K] in
private lemma finsetProj_apply [DecidableEq G] (F : Finset G) (ξ : CrossedSpace G K) (g : G) :
    (finsetIncl F ∘L finsetCoord F) ξ g = if g ∈ F then ξ g else 0 := by
  rw [ContinuousLinearMap.comp_apply, finsetIncl_apply]
  split_ifs with hg
  · rw [finsetCoord_apply, Equiv.symm_apply_apply]
  · rfl

omit [Group G] [CompleteSpace K] in
private lemma tendsto_finsetProj [DecidableEq G] (ξ : CrossedSpace G K) :
    Tendsto (fun F : Finset G ↦ (finsetIncl F ∘L finsetCoord F) ξ) atTop (𝓝 ξ) := by
  have heq (F : Finset G) :
      (finsetIncl F ∘L finsetCoord F) ξ =
        ∑ g ∈ F, lp.single (E := fun _ : G ↦ K) 2 g (ξ g) := by
    ext g
    rw [finsetProj_apply, lp.coeFn_sum, Finset.sum_apply]
    simp [lp.single_apply, Pi.single_apply]
  simp_rw [heq]
  exact lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ

private def cpComp' {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) : A →CP C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' _ M hM := by
    have h1 := f.map_cstarMatrix_nonneg M hM
    have h2 := g.map_cstarMatrix_nonneg (M.map f) h1
    convert h2 using 1
    ext i j
    rfl

private lemma cpComp'_apply {A B C : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) (a : A) : cpComp' g f a = g (f a) := rfl

private def matrixCP (E0 : (K →L[ℂ] K) →CP (K →L[ℂ] K)) (n : ℕ) :
    (Hn K n →L[ℂ] Hn K n) →CP (Hn K n →L[ℂ] Hn K n) where
  toLinearMap :=
    { toFun := fun T ↦ matrixOp (fun i j ↦ E0 (T.piLpEntry i j))
      map_add' := fun T S ↦ by
        rw [← matrixOp_add]; congr 1; ext i j x
        have hadd : (T + S).piLpEntry i j = T.piLpEntry i j + S.piLpEntry i j := by
          ext y; simp
        change E0 ((T + S).piLpEntry i j) x = (E0 (T.piLpEntry i j) + E0 (S.piLpEntry i j)) x
        rw [hadd, map_add]
      map_smul' := fun c T ↦ by
        rw [RingHom.id_apply, ← matrixOp_smul]; congr 1; ext i j x
        have hsm : (c • T).piLpEntry i j = c • T.piLpEntry i j := by ext y; simp
        change E0 ((c • T).piLpEntry i j) x = (c • E0 (T.piLpEntry i j)) x
        rw [hsm, map_smul] }
  map_cstarMatrix_nonneg' k Y hY := by
    rw [PaperLib.CStarMatrix.clm_nonneg_iff] at hY ⊢
    intro v
    let e : Fin (k * n) ≃ Fin k × Fin n := finProdFinEquiv.symm
    let Z : CStarMatrix (Fin (k * n)) (Fin (k * n)) (K →L[ℂ] K) :=
      CStarMatrix.ofMatrix fun r s ↦ (Y (e r).1 (e s).1).piLpEntry (e r).2 (e s).2
    have hZ_apply (r s : Fin (k * n)) :
        Z r s = (Y (e r).1 (e s).1).piLpEntry (e r).2 (e s).2 := rfl
    have hZ : 0 ≤ Z := by
      rw [PaperLib.CStarMatrix.clm_nonneg_iff]; intro w
      let u : Fin k → Hn K n := fun p ↦ WithLp.toLp 2 (fun i ↦ w (e.symm (p, i)))
      have heq : (∑ r : Fin (k * n), ∑ s : Fin (k * n), ⟪w r, Z r s (w s)⟫_ℂ) =
          ∑ p : Fin k, ∑ q : Fin k, ⟪u p, Y p q (u q)⟫_ℂ := by
        rw [← e.symm.sum_comp]
        simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [PiLp.inner_apply, (Y p q).apply_eq_sum_piLpEntry, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [hZ_apply, u, ContinuousLinearMap.piLpEntry_apply]
      rw [heq]; exact hY u
    have hEZ : 0 ≤ Z.map E0 := E0.map_cstarMatrix_nonneg Z hZ
    have hval := (PaperLib.CStarMatrix.clm_nonneg_iff.mp hEZ) (fun r ↦ v (e r).1 (e r).2)
    have heq2 : (∑ r : Fin (k * n), ∑ s : Fin (k * n),
        ⟪v (e r).1 (e r).2, (Z.map E0) r s (v (e s).1 (e s).2)⟫_ℂ) =
        ∑ p : Fin k, ∑ q : Fin k,
          ⟪v p, matrixOp (fun i j ↦ E0 ((Y p q).piLpEntry i j)) (v q)⟫_ℂ := by
      rw [← e.symm.sum_comp]
      simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [PiLp.inner_apply, matrixOp_apply, inner_sum, CStarMatrix.map_apply,
        hZ_apply, e.apply_symm_apply]
    rwa [heq2] at hval

private lemma matrixCP_apply (E0 : (K →L[ℂ] K) →CP (K →L[ℂ] K)) (n : ℕ)
    (T : Hn K n →L[ℂ] Hn K n) :
    matrixCP E0 n T = matrixOp (fun i j ↦ E0 (T.piLpEntry i j)) := rfl

omit [Group G] [CompleteSpace K] in
private lemma crossedEntry_finsetLift [DecidableEq G] (F : Finset G)
    (B : Hn K F.card →L[ℂ] Hn K F.card) (g l : G) :
    crossedEntry (finsetIncl F ∘L (B ∘L finsetCoord F)) g l =
      if hg : g ∈ F then
        if hl : l ∈ F then B.piLpEntry (F.equivFin ⟨g, hg⟩) (F.equivFin ⟨l, hl⟩) else 0
      else 0 := by
  ext v
  rw [crossedEntry_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hcoord : finsetCoord F (crossedIncl l v) =
      if hl : l ∈ F then PiLp.single 2 (F.equivFin ⟨l, hl⟩) v else (0 : Hn K F.card) := by
    refine PiLp.ext fun (i : Fin F.card) ↦ ?_
    rw [finsetCoord_apply, crossedIncl_apply, lp.single_apply]
    by_cases hl : l ∈ F
    · simp only [hl, ↓reduceDIte, PiLp.single_apply, Pi.single_apply]
      by_cases hi : i = F.equivFin ⟨l, hl⟩
      · subst hi; simp
      · have hne : (F.equivFin.symm i).1 ≠ l := fun heq ↦ hi <|
          F.equivFin.symm.injective (Subtype.ext (by simp [heq]))
        simp [hi, hne]
    · have hne : (F.equivFin.symm i).1 ≠ l := fun heq ↦ hl (heq ▸ (F.equivFin.symm i).2)
      simp [hl, hne]
  rw [hcoord]
  by_cases hg : g ∈ F <;> by_cases hl : l ∈ F
  · simp [hg, hl, finsetIncl_apply, ContinuousLinearMap.piLpEntry_apply]
  · simp [hg, hl]
  · simp [hg, hl, finsetIncl_apply]
  · simp [hg, hl]

omit [Group G] [CompleteSpace K] in
private lemma piLpEntry_finsetCompress [DecidableEq G] (F : Finset G)
    (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) (i j : Fin F.card) :
    (finsetCoord F ∘L (T ∘L finsetIncl F)).piLpEntry i j =
      crossedEntry T (F.equivFin.symm i).1 (F.equivFin.symm j).1 := by
  ext v
  rw [ContinuousLinearMap.piLpEntry_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, finsetCoord_apply, crossedEntry_apply]
  refine congrArg (fun ξ ↦ T ξ (F.equivFin.symm i).1) ?_
  ext g
  rw [finsetIncl_apply, crossedIncl_apply, lp.single_apply, Pi.single_apply]
  by_cases hg : g ∈ F
  · simp only [hg, ↓reduceDIte, PiLp.single_apply]
    by_cases hgj : g = (F.equivFin.symm j).1
    · have hj : F.equivFin ⟨g, hg⟩ = j := by
        apply F.equivFin.symm.injective; ext; simpa using hgj
      simp [hgj]
    · have hj : F.equivFin ⟨g, hg⟩ ≠ j := fun heq ↦ hgj (by rw [← heq]; simp)
      simp [hgj, hj]
  · have hne : g ≠ (F.equivFin.symm j).1 := fun h ↦ hg (h ▸ (F.equivFin.symm j).2)
    simp [hg, hne]

omit [Group G] in
/-- **Block-matrix injectivity:** if `M` is injective, then `crossedBlockVNA M` is injective. -/
theorem IsInjective.crossedBlockVNA (M : VonNeumannAlgebra K) (hM : M.IsInjective) :
    (crossedBlockVNA (G := G) M).IsInjective := by
  classical
  obtain ⟨E⟩ := isInjective_iff_nonempty_subtype.mp hM
  let E0 : (K →L[ℂ] K) →CP (K →L[ℂ] K) :=
    cpComp' (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
      M.toStarSubalgebra.subtype) E.toCompletelyPositiveMap
  have hE0_one : E0 1 = 1 := congrArg Subtype.val (E.map_inclusion ⟨1, M.one_mem⟩)
  let Φ (F : Finset G) :
      (CrossedSpace G K →L[ℂ] CrossedSpace G K) →CP
        (CrossedSpace G K →L[ℂ] CrossedSpace G K) :=
    cpComp' (cpConj (finsetCoord (G := G) (K := K) F))
      (cpComp' (matrixCP E0 F.card) (cpConj (finsetIncl (G := G) (K := K) F)))
  have hΦ_apply (F : Finset G) (T : CrossedSpace G K →L[ℂ] CrossedSpace G K) :
      Φ F T = finsetIncl F ∘L
        (matrixCP E0 F.card (finsetCoord F ∘L (T ∘L finsetIncl F)) ∘L finsetCoord F) := by
    simp only [Φ, cpComp'_apply, cpConj_apply, adjoint_finsetCoord, adjoint_finsetIncl]
  refine PaperLib.VonNeumannAlgebra.isInjective_of_cp_wot_approx Φ
    (fun F T ↦ ?_) (fun F T ↦ ?_) (fun b hb ξ η ↦ ?_)
  · rw [mem_crossedBlockVNA_iff, hΦ_apply]
    intro g l
    rw [crossedEntry_finsetLift]
    split_ifs with hg hl
    · rw [matrixCP_apply, piLpEntry_matrixOp]
      exact (E ((finsetCoord F ∘L (T ∘L finsetIncl F)).piLpEntry _ _)).2
    · exact M.zero_mem
    · exact M.zero_mem
  · have hnorm_Φ1 : ‖Φ F 1‖ ≤ 1 := by
      rw [hΦ_apply, show (1 : CrossedSpace G K →L[ℂ] CrossedSpace G K) ∘L finsetIncl F =
        finsetIncl F from rfl]
      have hmid : finsetCoord (G := G) (K := K) F ∘L finsetIncl F = 1 :=
        finsetCoord_comp_finsetIncl F
      have hmat1 : matrixCP E0 F.card (1 : Hn K F.card →L[ℂ] Hn K F.card) = 1 := by
        rw [matrixCP_apply]
        conv_rhs => rw [← matrixOp_piLpEntry (1 : Hn K F.card →L[ℂ] Hn K F.card)]
        congr 1; funext i j
        rw [← matrixOp_one, piLpEntry_matrixOp]
        by_cases hij : i = j
        · subst hij; simp [hE0_one]
        · simp [hij]
      rw [hmid, hmat1, show (1 : Hn K F.card →L[ℂ] Hn K F.card) ∘L finsetCoord F =
        finsetCoord F from rfl]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        (mul_le_mul (norm_finsetIncl_le F) (norm_finsetCoord_le F)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact ((Φ F).norm_apply_le T).trans <|
      (mul_le_mul_of_nonneg_right hnorm_Φ1 (norm_nonneg T)).trans_eq (one_mul _)
  · have hΦ_b (F : Finset G) :
        Φ F b = (finsetIncl F ∘L finsetCoord F) ∘L (b ∘L (finsetIncl F ∘L finsetCoord F)) := by
      rw [hΦ_apply]
      have hmat : matrixCP E0 F.card (finsetCoord F ∘L (b ∘L finsetIncl F)) =
          finsetCoord F ∘L (b ∘L finsetIncl F) := by
        rw [matrixCP_apply]
        conv_rhs => rw [← matrixOp_piLpEntry (finsetCoord F ∘L (b ∘L finsetIncl F))]
        congr 1; funext i j
        rw [piLpEntry_finsetCompress]
        exact congrArg Subtype.val
          (E.map_inclusion ⟨crossedEntry b _ _, mem_crossedBlockVNA_iff.mp hb _ _⟩)
      rw [hmat]; rfl
    have hadj (F : Finset G) :
        (finsetIncl (G := G) (K := K) F ∘L finsetCoord F).adjoint =
          finsetIncl F ∘L finsetCoord F := by
      rw [ContinuousLinearMap.adjoint_comp, adjoint_finsetCoord, adjoint_finsetIncl]
    have hinner (F : Finset G) :
        ⟪ξ, Φ F b η⟫_ℂ =
          ⟪(finsetIncl F ∘L finsetCoord F) ξ, b ((finsetIncl F ∘L finsetCoord F) η)⟫_ℂ := by
      rw [hΦ_b]
      change ⟪ξ, (finsetIncl F ∘L finsetCoord F) (b ((finsetIncl F ∘L finsetCoord F) η))⟫_ℂ = _
      rw [← ContinuousLinearMap.adjoint_inner_left, hadj]
    simp_rw [hinner]
    exact (tendsto_finsetProj ξ).inner (b.continuous.tendsto _ |>.comp (tendsto_finsetProj η))

end CrossedBlock

end VonNeumannAlgebra
