module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Multiterm Sylvester Operators, Frobenius Positive Definiteness, and Two-Sided Galerkin Projections

Kronecker, Frobenius-inner-product, and variational Galerkin theory for finite multiterm Sylvester
operators `X ↦ ∑ i, A i * X * B i` and two-sided Petrov–Galerkin projections on matrices.

## Main declarations

* **Operator & Fredholm**: `Matrix.multitermSylvesterMap`, `Matrix.multitermSylvesterKronecker`,
  `Matrix.vec_multitermSylvesterMap`, `Matrix.conj_vecLinearEquiv_multitermSylvesterMap`,
  `Matrix.multitermSylvesterMap_bijective_tfae`.
* **Frobenius adjoint & symmetry**:
  `PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left`,
  `PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_right`,
  `Matrix.frobenius_inner_eq_dotProduct_vec`, `Matrix.frobenius_inner_twoSided_mul`,
  `Matrix.frobenius_inner_multitermSylvesterMap_adjoint`,
  `Matrix.frobenius_inner_multitermSylvesterMap_selfAdjoint`,
  `Matrix.isSymm_multitermSylvesterKronecker`, `Matrix.isSymm_of_injective_map_isSymm`.
* **Frobenius SPD & solvability**: `Matrix.injective_of_frobenius_inner_pos`,
  `Matrix.existsUnique_of_frobenius_inner_pos`, `Matrix.posDef_kronecker_iff_frobenius_inner`,
  `Matrix.posDef_multitermSylvesterKronecker_iff`,
  `Matrix.posDef_multitermSylvesterKronecker_of_posSemidef`,
  `Matrix.existsUnique_multitermSylvester`, `Matrix.existsUnique_multitermSylvester_of_posSemidef`.
* **Energy norm, gradient & Galerkin**: `Matrix.opEnergyQuad`, `Matrix.opEnergyNorm`,
  `Matrix.symmQuadFunctional`, `Matrix.symmQuadFunctional_add_smul`,
  `Matrix.hasGradientAt_symmQuadFunctional`, `Matrix.symmQuadFunctional_sub_eq_opEnergyQuad`,
  `Matrix.opEnergyQuad_sub_eq_add_of_galerkin`, `Matrix.galerkin_minimization_tfae`,
  `Matrix.twoSidedProjOp`, `Matrix.twoSidedMul_injective`, `Matrix.twoSidedGalerkin_pythagorean`,
  `Matrix.twoSidedGalerkin_tfae`, `Matrix.existsUnique_twoSidedGalerkin_prod`,
  `Matrix.existsUnique_twoSidedGalerkin_coeff`.
* **Witnesses**: `Matrix.existsUnique_multitermSylvester_two_one_fin_two`,
  `Matrix.not_injective_twoSidedProjOp_rankOne_fin_two`,
  `Matrix.exists_multitermSylvester_fin_two_witnesses`.
-/

@[expose] public section

namespace Matrix

open scoped Kronecker

/-! ### 1. Multiterm Sylvester linear operator and Kronecker vectorization -/

section MultitermKronecker

variable {ι m n R : Type*} [Fintype ι] [CommSemiring R]

/-- Kronecker matrix `∑ i, (B i)ᵀ ⊗ₖ A i` representing `Matrix.multitermSylvesterMap A B`. -/
def multitermSylvesterKronecker (A : ι → Matrix m m R) (B : ι → Matrix n n R) :
    Matrix (n × m) (n × m) R := ∑ i, (B i)ᵀ ⊗ₖ A i

/-- Definitional expansion of `Matrix.multitermSylvesterKronecker`. -/
theorem multitermSylvesterKronecker_def (A : ι → Matrix m m R) (B : ι → Matrix n n R) :
    multitermSylvesterKronecker A B = ∑ i, (B i)ᵀ ⊗ₖ A i := rfl

@[simp, grind =]
theorem multitermSylvesterKronecker_apply (A : ι → Matrix m m R) (B : ι → Matrix n n R)
    (ij kl : n × m) :
    multitermSylvesterKronecker A B ij kl = ∑ i, B i kl.1 ij.1 * A i ij.2 kl.2 := by
  simp [multitermSylvesterKronecker_def, Matrix.sum_apply]

@[simp, grind =]
theorem multitermSylvesterKronecker_zero_left (B : ι → Matrix n n R) :
    multitermSylvesterKronecker (fun _ ↦ (0 : Matrix m m R)) B = 0 := by
  simp [multitermSylvesterKronecker_def]

@[simp, grind =]
theorem multitermSylvesterKronecker_zero_right (A : ι → Matrix m m R) :
    multitermSylvesterKronecker A (fun _ ↦ (0 : Matrix n n R)) = 0 := by
  simp [multitermSylvesterKronecker_def]

@[simp, grind =]
theorem multitermSylvesterKronecker_of_isEmpty [IsEmpty ι] (A : ι → Matrix m m R)
    (B : ι → Matrix n n R) : multitermSylvesterKronecker A B = 0 := by
  simp [multitermSylvesterKronecker_def]

/-- Transposing `Matrix.multitermSylvesterKronecker A B` transposes each `A i` and `B i`. -/
theorem transpose_multitermSylvesterKronecker (A : ι → Matrix m m R) (B : ι → Matrix n n R) :
    (multitermSylvesterKronecker A B)ᵀ =
      multitermSylvesterKronecker (fun i ↦ (A i)ᵀ) (fun i ↦ (B i)ᵀ) := by
  simp [multitermSylvesterKronecker_def, transpose_sum, transpose_kronecker]

end MultitermKronecker

section MultitermOperator

variable {ι m n R : Type*} [Fintype ι] [Fintype m] [Fintype n] [CommSemiring R]

/-- The multiterm Sylvester linear operator `X ↦ ∑ i, A i * X * B i` on `Matrix m n R`. -/
def multitermSylvesterMap (A : ι → Matrix m m R) (B : ι → Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R where
  toFun X := ∑ i, A i * X * B i
  map_add' X Y := by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Definitional expansion of `Matrix.multitermSylvesterMap`. -/
theorem multitermSylvesterMap_def (A : ι → Matrix m m R) (B : ι → Matrix n n R) :
    (multitermSylvesterMap A B : Matrix m n R → Matrix m n R) = fun X ↦ ∑ i, A i * X * B i := rfl

@[simp, grind =]
theorem multitermSylvesterMap_apply (A : ι → Matrix m m R) (B : ι → Matrix n n R)
    (X : Matrix m n R) : multitermSylvesterMap A B X = ∑ i, A i * X * B i := rfl

@[simp, grind =]
theorem multitermSylvesterMap_zero_left (B : ι → Matrix n n R) :
    multitermSylvesterMap (fun _ ↦ (0 : Matrix m m R)) B = 0 := by ext X i j; simp

@[simp, grind =]
theorem multitermSylvesterMap_zero_right (A : ι → Matrix m m R) :
    multitermSylvesterMap A (fun _ ↦ (0 : Matrix n n R)) = 0 := by ext X i j; simp

@[simp, grind =]
theorem multitermSylvesterMap_of_isEmpty [IsEmpty ι] (A : ι → Matrix m m R)
    (B : ι → Matrix n n R) : multitermSylvesterMap A B = 0 := by ext X i j; simp

/-- Vectorization identity:
`(multitermSylvesterMap A B X).vec = multitermSylvesterKronecker A B *ᵥ X.vec`. -/
theorem vec_multitermSylvesterMap (A : ι → Matrix m m R) (B : ι → Matrix n n R) (X : Matrix m n R) :
    (multitermSylvesterMap A B X).vec = multitermSylvesterKronecker A B *ᵥ X.vec := by
  have hvec_sum : ∀ f : ι → Matrix m n R, (∑ i, f i).vec = ∑ i, (f i).vec := fun f ↦ by
    ext ⟨j, k⟩; simp [Matrix.sum_apply]
  rw [multitermSylvesterMap_apply, hvec_sum, multitermSylvesterKronecker_def, sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [kronecker_mulVec_vec, transpose_transpose]

/-- Conjugating `Matrix.multitermSylvesterMap A B` by `Matrix.vecLinearEquiv R m n` yields
`(multitermSylvesterKronecker A B).mulVecLin`. -/
theorem conj_vecLinearEquiv_multitermSylvesterMap (A : ι → Matrix m m R) (B : ι → Matrix n n R) :
    (vecLinearEquiv R m n).conj (multitermSylvesterMap A B) =
      (multitermSylvesterKronecker A B).mulVecLin := LinearMap.ext fun _ ↦ by
  rw [LinearEquiv.conj_apply_apply, coe_vecLinearEquiv, vec_multitermSylvesterMap, mulVecLin_apply,
    ← coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]

end MultitermOperator
section MultitermFredholm

variable {ι m n K : Type*} [Fintype ι] [Fintype m] [Fintype n] [Field K]

/-- Five-way Fredholm equivalence for `Matrix.multitermSylvesterMap A B` over any field `K`. -/
theorem multitermSylvesterMap_bijective_tfae [DecidableEq m] [DecidableEq n]
    (A : ι → Matrix m m K) (B : ι → Matrix n n K) :
    List.TFAE
      [Function.Bijective (multitermSylvesterMap A B),
       Function.Injective (multitermSylvesterMap A B),
       Function.Surjective (multitermSylvesterMap A B),
       ∀ X : Matrix m n K, multitermSylvesterMap A B X = 0 → X = 0,
       IsUnit (multitermSylvesterKronecker A B).det] := by
  let e := vecLinearEquiv K m n
  have hconj := conj_vecLinearEquiv_multitermSylvesterMap A B
  tfae_have 1 → 2 := fun h ↦ h.1
  tfae_have 2 → 3 := fun h ↦ LinearMap.injective_iff_surjective.mp h
  tfae_have 3 → 1 := fun h ↦ ⟨LinearMap.injective_iff_surjective.mpr h, h⟩
  tfae_have 2 ↔ 4 := by rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; simp [LinearMap.mem_ker]
  tfae_have 2 ↔ 5 := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit, ← coe_mulVecLin, ← hconj]
    exact ⟨fun hinj u v huv ↦ e.symm.injective
      (hinj (e.injective (by simpa [LinearEquiv.conj_apply_apply] using huv))),
      fun hinj X Y hXY ↦ e.injective (hinj (by
        simp only [e, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, hXY]))⟩
  tfae_finish

end MultitermFredholm

/-! ### 2. Frobenius inner product, adjointness, and symmetry preservation -/

end Matrix

namespace PaperLib.NumericalAnalysis.LinearAlgebra

open _root_.Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Left matrix multiplication adjoint identity: `⟪A * X, Y⟫_ℝ = ⟪X, Aᵀ * Y⟫_ℝ`. -/
theorem frobenius_real_inner_mul_left {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix p m ℝ) (X : Matrix m n ℝ) (Y : Matrix p n ℝ) : ⟪A * X, Y⟫_ℝ = ⟪X, Aᵀ * Y⟫_ℝ := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_mul, Matrix.mul_assoc]

/-- Right matrix multiplication adjoint identity: `⟪X * B, Y⟫_ℝ = ⟪X, Y * Bᵀ⟫_ℝ`. -/
theorem frobenius_real_inner_mul_right {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (X : Matrix m n ℝ) (B : Matrix n p ℝ) (Y : Matrix m p ℝ) : ⟪X * B, Y⟫_ℝ = ⟪X, Y * Bᵀ⟫_ℝ := by
  simp only [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
    transpose_mul]
  rw [Matrix.mul_assoc Bᵀ, trace_mul_comm Bᵀ, Matrix.mul_assoc]

end PaperLib.NumericalAnalysis.LinearAlgebra

namespace Matrix

open scoped Kronecker

section FrobeniusAdjoint

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- Real Frobenius inner product equals dot product of vectorized matrices:
`⟪X, Y⟫_ℝ = X.vec ⬝ᵥ Y.vec`. -/
theorem frobenius_inner_eq_dotProduct_vec {m n : Type*} [Fintype m] [Fintype n]
    (X Y : Matrix m n ℝ) : ⟪X, Y⟫_ℝ = X.vec ⬝ᵥ Y.vec := by
  rw [frobenius_real_inner_eq_sum_mul, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; rfl

/-- Two-sided factor adjoint identity: `⟪P_l * α * P_rᵀ, R⟫_ℝ = ⟪α, P_lᵀ * R * P_r⟫_ℝ`. -/
theorem frobenius_inner_twoSided_mul {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Fintype q] (P_l : Matrix m p ℝ) (α : Matrix p q ℝ) (P_r : Matrix n q ℝ) (R : Matrix m n ℝ) :
    ⟪P_l * α * P_rᵀ, R⟫_ℝ = ⟪α, P_lᵀ * R * P_r⟫_ℝ := by
  rw [PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_right, transpose_transpose,
    PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left, Matrix.mul_assoc]

/-- Frobenius adjoint of `Matrix.multitermSylvesterMap A B` is
`Matrix.multitermSylvesterMap (fun i ↦ (A i)ᵀ) (fun i ↦ (B i)ᵀ)`. -/
theorem frobenius_inner_multitermSylvesterMap_adjoint {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (X Y : Matrix m n ℝ) :
    ⟪multitermSylvesterMap A B X, Y⟫_ℝ =
      ⟪X, multitermSylvesterMap (fun i ↦ (A i)ᵀ) (fun i ↦ (B i)ᵀ) Y⟫_ℝ := by
  simp only [multitermSylvesterMap_apply, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_right,
      PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left, Matrix.mul_assoc]

/-- If every `A i`, `B i` is symmetric, `Matrix.multitermSylvesterMap A B` is Frobenius
self-adjoint. -/
theorem frobenius_inner_multitermSylvesterMap_selfAdjoint {ι m n : Type*}
    [Fintype ι] [Fintype m] [Fintype n] {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ i, (B i).IsSymm) (X Y : Matrix m n ℝ) :
    ⟪multitermSylvesterMap A B X, Y⟫_ℝ = ⟪X, multitermSylvesterMap A B Y⟫_ℝ := by
  rw [frobenius_inner_multitermSylvesterMap_adjoint]; simp only [(hA _).eq, (hB _).eq]

/-- If every `A i`, `B i` is symmetric, `Matrix.multitermSylvesterKronecker A B` is symmetric. -/
theorem isSymm_multitermSylvesterKronecker {ι m n R : Type*}
    [Fintype ι] [CommSemiring R] {A : ι → Matrix m m R} {B : ι → Matrix n n R}
    (hA : ∀ i, (A i).IsSymm) (hB : ∀ i, (B i).IsSymm) :
    (multitermSylvesterKronecker A B).IsSymm := by
  rw [IsSymm, transpose_multitermSylvesterKronecker]; simp only [(hA _).eq, (hB _).eq]

end FrobeniusAdjoint
section SymmetryPreservation

/-- **Lyapunov symmetry preservation**: if an injective `K`-linear endomorphism `L` on finite square
matrices preserves `IsSymm`, and `L X = C` with `C.IsSymm`, then `X.IsSymm`. -/
theorem isSymm_of_injective_map_isSymm {m K : Type*} [Finite m] [Field K]
    {L : Matrix m m K →ₗ[K] Matrix m m K}
    (hInj : Function.Injective L) (hMap : ∀ Y : Matrix m m K, Y.IsSymm → (L Y).IsSymm)
    {X C : Matrix m m K} (hEq : L X = C) (hC : C.IsSymm) : X.IsSymm := by
  let S : Submodule K (Matrix m m K) :=
    { carrier := {Y | Y.IsSymm}, zero_mem' := isSymm_zero,
      add_mem' := fun h₁ h₂ ↦ h₁.add h₂, smul_mem' := fun c _ h ↦ h.smul c }
  let L_S : S →ₗ[K] S := L.restrict (p := S) (q := S) fun Y hY ↦ hMap Y hY
  have hL_S_inj : Function.Injective L_S := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (hInj (congrArg Subtype.val h))
  obtain ⟨⟨X', hX'⟩, hLX'⟩ := (LinearMap.injective_iff_surjective.mp hL_S_inj) ⟨C, hC⟩
  exact (hInj (hEq.trans (congrArg Subtype.val hLX').symm)) ▸ hX'

/-- Specialization of `Matrix.isSymm_of_injective_map_isSymm` to `Matrix.multitermSylvesterMap`. -/
theorem isSymm_of_multitermSylvesterMap_eq {ι m K : Type*} [Fintype ι] [Fintype m] [Field K]
    {A B : ι → Matrix m m K} (hInj : Function.Injective (multitermSylvesterMap A B))
    (hMap : ∀ Y : Matrix m m K, Y.IsSymm → (multitermSylvesterMap A B Y).IsSymm)
    {X C : Matrix m m K} (hEq : multitermSylvesterMap A B X = C) (hC : C.IsSymm) : X.IsSymm :=
  isSymm_of_injective_map_isSymm hInj hMap hEq hC

end SymmetryPreservation

/-! ### 3. Frobenius positive definiteness and unique solvability -/

section FrobeniusSPD

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A real linear operator `L` with `∀ X ≠ 0, 0 < ⟪X, L X⟫_ℝ` is injective. -/
theorem injective_of_frobenius_inner_pos {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPos : ∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, L X⟫_ℝ) : Function.Injective L := by
  intro X Y hXY; by_contra hne
  have hlt := hPos (X - Y) (sub_ne_zero.mpr hne)
  rw [map_sub, hXY, sub_self, inner_zero_right] at hlt; exact lt_irrefl 0 hlt

/-- A real linear operator `L` with `∀ X ≠ 0, 0 < ⟪X, L X⟫_ℝ` is bijective. -/
theorem bijective_of_frobenius_inner_pos {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPos : ∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, L X⟫_ℝ) : Function.Bijective L :=
  let hinj := injective_of_frobenius_inner_pos hPos
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Every real linear operator `L` with `∀ X ≠ 0, 0 < ⟪X, L X⟫_ℝ` makes `L X = C` uniquely
solvable for every `C`. -/
theorem existsUnique_of_frobenius_inner_pos {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPos : ∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, L X⟫_ℝ) (C : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, L X = C := (bijective_of_frobenius_inner_pos hPos).existsUnique C

/-- Frobenius self-adjointness of `L` is equivalent to symmetry of any matrix `M` representing `L`
under vectorization. -/
theorem frobenius_inner_selfAdjoint_iff_isSymm_kronecker
    {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ} {M : Matrix (n × m) (n × m) ℝ}
    (hvec : ∀ X : Matrix m n ℝ, (L X).vec = M *ᵥ X.vec) :
    (∀ X Y : Matrix m n ℝ, ⟪L X, Y⟫_ℝ = ⟪X, L Y⟫_ℝ) ↔ M.IsSymm := by
  have heq : ∀ X Y : Matrix m n ℝ,
      ⟪L X, Y⟫_ℝ = ⟪X, L Y⟫_ℝ ↔ X.vec ⬝ᵥ (Mᵀ *ᵥ Y.vec) = X.vec ⬝ᵥ (M *ᵥ Y.vec) := fun X Y ↦ by
    rw [frobenius_inner_eq_dotProduct_vec, frobenius_inner_eq_dotProduct_vec, hvec X, hvec Y,
      ← vecMul_transpose, ← dotProduct_mulVec]
  refine ⟨fun hSymm ↦ ?_, fun hM X Y ↦ (heq X Y).mpr (by rw [hM.eq])⟩
  classical
  ext p q
  have hXY := (heq ((vecLinearEquiv ℝ m n).symm (Pi.single p 1))
    ((vecLinearEquiv ℝ m n).symm (Pi.single q 1))).mp (hSymm _ _)
  have h1 : ∀ r, ((vecLinearEquiv ℝ m n).symm (Pi.single r (1 : ℝ))).vec = Pi.single r 1 :=
    fun r ↦ by simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ m n).apply_symm_apply _
  rw [h1 p, h1 q] at hXY
  simpa [dotProduct_single, single_dotProduct, mulVec_single] using hXY

/-- A matrix `M` representing `L` under vectorization is `PosDef` iff `L` is Frobenius
self-adjoint and strictly positive. -/
theorem posDef_kronecker_iff_frobenius_inner
    {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ} {M : Matrix (n × m) (n × m) ℝ}
    (hvec : ∀ X : Matrix m n ℝ, (L X).vec = M *ᵥ X.vec) :
    M.PosDef ↔
      (∀ X Y : Matrix m n ℝ, ⟪L X, Y⟫_ℝ = ⟪X, L Y⟫_ℝ) ∧
        (∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, L X⟫_ℝ) := by
  rw [posDef_iff_dotProduct_mulVec, isHermitian_iff_isSymm,
    ← frobenius_inner_selfAdjoint_iff_isSymm_kronecker hvec]
  refine and_congr_right fun _ ↦ ⟨fun hPos X hX ↦ ?_, fun hPos v hv ↦ ?_⟩
  · have hXvec : X.vec ≠ 0 := fun h0 ↦
      hX ((vecLinearEquiv ℝ m n).injective (by simpa [coe_vecLinearEquiv] using h0))
    rw [frobenius_inner_eq_dotProduct_vec, hvec X]
    simpa only [star_trivial] using hPos hXvec
  · have hXvec : ((vecLinearEquiv ℝ m n).symm v).vec = v := by
      simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ m n).apply_symm_apply v
    have hpos := hPos ((vecLinearEquiv ℝ m n).symm v) fun h0 ↦ hv (by rw [← hXvec, h0, vec_zero])
    rwa [frobenius_inner_eq_dotProduct_vec, hvec _, hXvec] at hpos

/-- Characterization of `PosDef` for `Matrix.multitermSylvesterKronecker A B`. -/
theorem posDef_multitermSylvesterKronecker_iff {ι : Type*} [Fintype ι]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) :
    (multitermSylvesterKronecker A B).PosDef ↔
      (∀ X Y : Matrix m n ℝ,
        ⟪multitermSylvesterMap A B X, Y⟫_ℝ = ⟪X, multitermSylvesterMap A B Y⟫_ℝ) ∧
        (∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, multitermSylvesterMap A B X⟫_ℝ) :=
  posDef_kronecker_iff_frobenius_inner (vec_multitermSylvesterMap A B)

omit [Fintype m] [Fintype n] in
/-- Sufficient SPD criterion: if every `A i`, `B i` is `PosSemidef` and at least one pair
`(A i₀, B i₀)` is `PosDef`, then `Matrix.multitermSylvesterKronecker A B` is `PosDef`. -/
theorem posDef_multitermSylvesterKronecker_of_posSemidef {ι : Type*} [Fintype ι]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hA_psd : ∀ i, (A i).PosSemidef) (hB_psd : ∀ i, (B i).PosSemidef)
    (h_pd : ∃ i, (A i).PosDef ∧ (B i).PosDef) :
    (multitermSylvesterKronecker A B).PosDef := by
  classical
  obtain ⟨i₀, hAi₀, hBi₀⟩ := h_pd
  rw [multitermSylvesterKronecker_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  exact (hBi₀.transpose.kronecker hAi₀).add_posSemidef
    (posSemidef_sum _ fun i _ ↦ (hB_psd i).transpose.kronecker (hA_psd i))

/-- Unique solvability of `∑ i, A i * X * B i = C` under strict Frobenius positivity. -/
theorem existsUnique_multitermSylvester {ι : Type*} [Fintype ι]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hPos : ∀ X : Matrix m n ℝ, X ≠ 0 → 0 < ⟪X, multitermSylvesterMap A B X⟫_ℝ)
    (C : Matrix m n ℝ) : ∃! X : Matrix m n ℝ, multitermSylvesterMap A B X = C :=
  existsUnique_of_frobenius_inner_pos hPos C

/-- Unique solvability of `∑ i, A i * X * B i = C` when every `A i`, `B i` is `PosSemidef` and
at least one pair `(A i₀, B i₀)` is `PosDef`. -/
theorem existsUnique_multitermSylvester_of_posSemidef {ι : Type*} [Fintype ι]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ}
    (hA_psd : ∀ i, (A i).PosSemidef) (hB_psd : ∀ i, (B i).PosSemidef)
    (h_pd : ∃ i, (A i).PosDef ∧ (B i).PosDef) (C : Matrix m n ℝ) :
    ∃! X : Matrix m n ℝ, multitermSylvesterMap A B X = C :=
  existsUnique_multitermSylvester
    ((posDef_multitermSylvesterKronecker_iff A B).mp
      (posDef_multitermSylvesterKronecker_of_posSemidef hA_psd hB_psd h_pd)).2 C

end FrobeniusSPD

/-! ### 4. Operator energy norm, quadratic functional gradient, and two-sided Galerkin -/

section OpEnergyAndQuad

open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem frobenius_inner_smul_right (c : ℝ) (X Y : Matrix m n ℝ) :
    ⟪X, c • Y⟫_ℝ = c * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm]

/-- Operator-induced quadratic energy form `⟪X, L X⟫_ℝ`. -/
noncomputable def opEnergyQuad (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) : ℝ :=
  ⟪X, L X⟫_ℝ

/-- Definitional expansion of `Matrix.opEnergyQuad`. -/
theorem opEnergyQuad_def (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) :
    opEnergyQuad L X = ⟪X, L X⟫_ℝ := rfl

@[simp, grind =]
theorem opEnergyQuad_apply (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) :
    opEnergyQuad L X = ⟪X, L X⟫_ℝ := rfl

@[grind =]
theorem opEnergyQuad_zero (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) : opEnergyQuad L 0 = 0 := by simp

@[grind =]
theorem opEnergyQuad_smul (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (c : ℝ) (X : Matrix m n ℝ) :
    opEnergyQuad L (c • X) = c ^ 2 * opEnergyQuad L X := by
  simp only [opEnergyQuad_apply, map_smul, frobenius_inner_smul_left, frobenius_inner_smul_right,
    conj_trivial]; ring

@[grind =]
theorem opEnergyQuad_neg (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) :
    opEnergyQuad L (-X) = opEnergyQuad L X := by
  simp only [opEnergyQuad_apply, map_neg, inner_neg_left, inner_neg_right, neg_neg]

theorem opEnergyQuad_add {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ) (X Y : Matrix m n ℝ) :
    opEnergyQuad L (X + Y) = opEnergyQuad L X + 2 * ⟪X, L Y⟫_ℝ + opEnergyQuad L Y := by
  simp only [opEnergyQuad_apply, map_add, inner_add_left, inner_add_right]
  linarith [hSymm X Y, real_inner_comm Y (L X)]

theorem opEnergyQuad_sub {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ) (X Y : Matrix m n ℝ) :
    opEnergyQuad L (X - Y) = opEnergyQuad L X - 2 * ⟪X, L Y⟫_ℝ + opEnergyQuad L Y := by
  simp only [opEnergyQuad_apply, map_sub, inner_sub_left, inner_sub_right]
  linarith [hSymm X Y, real_inner_comm Y (L X)]

/-- Operator-induced energy norm `Real.sqrt (⟪X, L X⟫_ℝ)`. -/
noncomputable def opEnergyNorm (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) : ℝ :=
  Real.sqrt (⟪X, L X⟫_ℝ)

/-- Definitional expansion of `Matrix.opEnergyNorm`. -/
theorem opEnergyNorm_def (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) :
    opEnergyNorm L X = Real.sqrt (⟪X, L X⟫_ℝ) := rfl

@[simp, grind =]
theorem opEnergyNorm_apply (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) :
    opEnergyNorm L X = Real.sqrt (⟪X, L X⟫_ℝ) := rfl

@[grind =]
theorem opEnergyNorm_zero (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) : opEnergyNorm L 0 = 0 := by simp

theorem opEnergyNorm_nonneg (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (X : Matrix m n ℝ) :
    0 ≤ opEnergyNorm L X := Real.sqrt_nonneg _

theorem opEnergyNorm_sq {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ} {X : Matrix m n ℝ}
    (hX : 0 ≤ ⟪X, L X⟫_ℝ) : (opEnergyNorm L X) ^ 2 = opEnergyQuad L X := Real.sq_sqrt hX

theorem opEnergyNorm_le_iff_opEnergyQuad_le {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    {X Y : Matrix m n ℝ} (hY : 0 ≤ ⟪Y, L Y⟫_ℝ) :
    opEnergyNorm L X ≤ opEnergyNorm L Y ↔ opEnergyQuad L X ≤ opEnergyQuad L Y :=
  Real.sqrt_le_sqrt_iff hY

/-- Symmetric quadratic energy functional `(1 / 2) * ⟪X, L X⟫_ℝ - ⟪X, C⟫_ℝ`. -/
noncomputable def symmQuadFunctional (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (C X : Matrix m n ℝ) : ℝ := (1 / 2 : ℝ) * ⟪X, L X⟫_ℝ - ⟪X, C⟫_ℝ

/-- Definitional expansion of `Matrix.symmQuadFunctional`. -/
theorem symmQuadFunctional_def (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (C X : Matrix m n ℝ) :
    symmQuadFunctional L C X = (1 / 2 : ℝ) * ⟪X, L X⟫_ℝ - ⟪X, C⟫_ℝ := rfl

@[simp, grind =]
theorem symmQuadFunctional_apply (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (C X : Matrix m n ℝ) :
    symmQuadFunctional L C X = (1 / 2 : ℝ) * ⟪X, L X⟫_ℝ - ⟪X, C⟫_ℝ := rfl

@[grind =]
theorem symmQuadFunctional_zero (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ) (C : Matrix m n ℝ) :
    symmQuadFunctional L C 0 = 0 := by simp

/-- Directional Taylor expansion of `Matrix.symmQuadFunctional L C` along `X + t • D`. -/
theorem symmQuadFunctional_add_smul {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    (C X D : Matrix m n ℝ) (t : ℝ) :
    symmQuadFunctional L C (X + t • D) =
      symmQuadFunctional L C X + t * ⟪L X - C, D⟫_ℝ + (t ^ 2 / 2) * opEnergyQuad L D := by
  simp only [symmQuadFunctional_apply, opEnergyQuad_apply, map_add, map_smul, inner_add_left,
    inner_add_right, inner_sub_left, frobenius_inner_smul_left, frobenius_inner_smul_right,
    conj_trivial]
  rw [← hSymm X D, real_inner_comm (L X) D, real_inner_comm C D]; ring

/-- The Frobenius gradient of `Matrix.symmQuadFunctional L C` at `X` is `L X - C` when `L` is
Frobenius self-adjoint. -/
theorem hasGradientAt_symmQuadFunctional {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ) (C X : Matrix m n ℝ) :
    HasGradientAt (symmQuadFunctional L C) (L X - C) X := by
  classical
  have _ : CompleteSpace (Matrix m n ℝ) := inferInstanceAs (CompleteSpace (m → n → ℝ))
  let K : ℝ := ∑ i, ∑ j, ‖L (Matrix.single i j (1 : ℝ))‖
  have hK : ∀ H : Matrix m n ℝ, ‖L H‖ ≤ K * ‖H‖ := fun H ↦ by
    have hL_eq : L H = ∑ i, ∑ j, H i j • L (Matrix.single i j (1 : ℝ)) := by
      have hdecomp : H = ∑ i, ∑ j, H i j • Matrix.single i j (1 : ℝ) := by
        ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
      conv_lhs => rw [hdecomp]
      simp only [map_sum, map_smul]
    rw [hL_eq, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm ‖L _‖ ‖H‖]
    exact mul_le_mul_of_nonneg_right
      ((Real.norm_eq_abs (H i j)).symm ▸ norm_apply_le_frobenius_norm H i j) (norm_nonneg _)
  rw [hasGradientAt_iff_isLittleO]
  have hrem : (fun Y : Matrix m n ℝ ↦
      symmQuadFunctional L C Y - symmQuadFunctional L C X - ⟪L X - C, Y - X⟫_ℝ) =
      fun Y ↦ (1 / 2 : ℝ) * ⟪Y - X, L (Y - X)⟫_ℝ := by
    ext Y; have h := symmQuadFunctional_add_smul hSymm C X (Y - X) 1
    rw [one_smul, add_sub_cancel, one_pow] at h; rw [h]; simp only [opEnergyQuad_apply]; ring
  have hbigO : (fun Y : Matrix m n ℝ ↦ (1 / 2 : ℝ) * ⟪Y - X, L (Y - X)⟫_ℝ) =O[𝓝 X]
      (fun Y ↦ ‖Y - X‖ * ‖Y - X‖) := by
    refine Asymptotics.IsBigO.of_bound ((1 / 2 : ℝ) * K) (Filter.Eventually.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (by norm_num)
    rw [← mul_assoc K, mul_comm K ‖Y - X‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  have h1 : (fun Y : Matrix m n ℝ ↦ ‖Y - X‖) =o[𝓝 X] (fun _ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_iff_norm_sub_tendsto_zero.mp Filter.tendsto_id)
  rw [hrem]; exact hbigO.trans_isLittleO (by
    simpa only [one_mul, Asymptotics.isLittleO_norm_right] using
      h1.mul_isBigO (Asymptotics.isBigO_refl (fun Y ↦ ‖Y - X‖) (𝓝 X)))

/-- Relating `symmQuadFunctional L C Z - symmQuadFunctional L C X_*` to
`(1 / 2) * opEnergyQuad L (X_* - Z)` when `L X_* = C`. -/
theorem symmQuadFunctional_sub_eq_opEnergyQuad {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    {C X_star : Matrix m n ℝ} (hSol : L X_star = C) (Z : Matrix m n ℝ) :
    symmQuadFunctional L C Z - symmQuadFunctional L C X_star =
      (1 / 2 : ℝ) * opEnergyQuad L (X_star - Z) := by
  have h := symmQuadFunctional_add_smul hSymm C X_star (Z - X_star) 1
  rw [one_smul, add_sub_cancel, hSol, sub_self, inner_zero_left, mul_zero, add_zero, one_pow] at h
  have hneg : opEnergyQuad L (Z - X_star) = opEnergyQuad L (X_star - Z) := by
    rw [show Z - X_star = -(X_star - Z) by abel, opEnergyQuad_neg]
  linarith

end OpEnergyAndQuad

section GalerkinGeneral

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Pythagorean energy identity on `X + W`**: if `L X_* = C`, `Z_gal - X ∈ W`, `Z - X ∈ W`, and
`⟪C - L Z_gal, w⟫_ℝ = 0` for `w ∈ W`, then
`opEnergyQuad L (X_* - Z) = opEnergyQuad L (X_* - Z_gal) + opEnergyQuad L (Z_gal - Z)`. -/
theorem opEnergyQuad_sub_eq_add_of_galerkin {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    {C X_star X Z_gal Z : Matrix m n ℝ} (hSol : L X_star = C)
    (W : Submodule ℝ (Matrix m n ℝ)) (hZ_gal : Z_gal - X ∈ W) (hZ : Z - X ∈ W)
    (hOrth : ∀ w ∈ W, ⟪C - L Z_gal, w⟫_ℝ = 0) :
    opEnergyQuad L (X_star - Z) = opEnergyQuad L (X_star - Z_gal) + opEnergyQuad L (Z_gal - Z) := by
  have hmem : Z_gal - Z ∈ W := by
    rw [show Z_gal - Z = (Z_gal - X) - (Z - X) by abel]; exact W.sub_mem hZ_gal hZ
  have horth : ⟪X_star - Z_gal, L (Z_gal - Z)⟫_ℝ = 0 := by
    rw [← hSymm, map_sub, hSol]; exact hOrth (Z_gal - Z) hmem
  rw [show X_star - Z = (X_star - Z_gal) + (Z_gal - Z) by abel, opEnergyQuad_add hSymm, horth,
    mul_zero, add_zero]

/-- **General affine-subspace variational Galerkin equivalence**: minimizing
`symmQuadFunctional L C`, Galerkin orthogonality to `W`, minimizing `opEnergyNorm L (X_* - Z)`, and
minimizing `opEnergyQuad L (X_* - Z)` over `X + W` are equivalent. -/
theorem galerkin_minimization_tfae {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    (hNonneg : ∀ U : Matrix m n ℝ, 0 ≤ ⟪U, L U⟫_ℝ)
    {C X_star X Z_gal : Matrix m n ℝ} (hSol : L X_star = C)
    (W : Submodule ℝ (Matrix m n ℝ)) (hZ_gal : Z_gal - X ∈ W) :
    List.TFAE
      [∀ Z : Matrix m n ℝ, Z - X ∈ W → symmQuadFunctional L C Z_gal ≤ symmQuadFunctional L C Z,
       ∀ w ∈ W, ⟪C - L Z_gal, w⟫_ℝ = 0,
       ∀ Z : Matrix m n ℝ, Z - X ∈ W →
         opEnergyNorm L (X_star - Z_gal) ≤ opEnergyNorm L (X_star - Z),
       ∀ Z : Matrix m n ℝ, Z - X ∈ W →
         opEnergyQuad L (X_star - Z_gal) ≤ opEnergyQuad L (X_star - Z)] := by
  tfae_have 2 → 4 := fun hOrth Z hZ ↦ by
    rw [opEnergyQuad_sub_eq_add_of_galerkin hSymm hSol W hZ_gal hZ hOrth]
    exact le_add_of_nonneg_right (hNonneg _)
  tfae_have 4 ↔ 3 := forall₂_congr fun Z _ ↦
    (opEnergyNorm_le_iff_opEnergyQuad_le (hNonneg (X_star - Z))).symm
  tfae_have 4 ↔ 1 := forall₂_congr fun Z _ ↦ by
    have h1 := symmQuadFunctional_sub_eq_opEnergyQuad hSymm hSol Z_gal
    have h2 := symmQuadFunctional_sub_eq_opEnergyQuad hSymm hSol Z
    constructor <;> intro h <;> linarith
  tfae_have 1 → 2 := fun hMin w hw ↦ by
    set a := ⟪L Z_gal - C, w⟫_ℝ; set b := opEnergyQuad L w
    have hb : 0 ≤ b := hNonneg w
    let t := -a / (b + 1)
    have hle := hMin (Z_gal + t • w) (by
      rw [show (Z_gal + t • w) - X = (Z_gal - X) + t • w by abel]
      exact W.add_mem hZ_gal (W.smul_mem t hw))
    rw [symmQuadFunctional_add_smul hSymm] at hle
    have hineq : 0 ≤ -(a ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) := by
      have hval : a * t + (b / 2) * t ^ 2 = -(a ^ 2 * (b + 2)) / (2 * (b + 1) ^ 2) := by
        dsimp only [t]; have hne : b + 1 ≠ 0 := by linarith
        field_simp; ring
      linarith
    have hden : 0 < 2 * (b + 1) ^ 2 := by positivity
    have hnum : 0 ≤ -(a ^ 2 * (b + 2)) := by
      simpa [div_mul_cancel₀ _ hden.ne'] using mul_le_mul_of_nonneg_right hineq hden.le
    have ha0 : a = 0 := by nlinarith [sq_nonneg a]
    rw [show C - L Z_gal = -(L Z_gal - C) by abel, inner_neg_left]; exact neg_eq_zero.mpr ha0
  tfae_finish

end GalerkinGeneral

section TwoSidedGalerkin

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- The two-sided factor linear map `α ↦ P_l * α * P_rᵀ` from `Matrix p q R` to `Matrix m n R`. -/
def twoSidedMulLinearMap (R : Type*) {m n p q : Type*} [CommSemiring R] [Fintype p] [Fintype q]
    (P_l : Matrix m p R) (P_r : Matrix n q R) : Matrix p q R →ₗ[R] Matrix m n R where
  toFun α := P_l * α * P_rᵀ
  map_add' α β := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c α := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp, grind =]
theorem twoSidedMulLinearMap_apply {R m n p q : Type*} [CommSemiring R] [Fintype p] [Fintype q]
    (P_l : Matrix m p R) (P_r : Matrix n q R) (α : Matrix p q R) :
    twoSidedMulLinearMap R P_l P_r α = P_l * α * P_rᵀ := rfl

/-- Unconditional injectivity of `α ↦ P_l * α * P_rᵀ` when `P_l.mulVec` and `P_r.mulVec` are
injective over a commutative semiring. -/
theorem twoSidedMul_injective {R m n p q : Type*} [CommSemiring R] [Fintype p] [Fintype q]
    {P_l : Matrix m p R} {P_r : Matrix n q R}
    (hPl : Function.Injective P_l.mulVec) (hPr : Function.Injective P_r.mulVec) :
    Function.Injective (fun α : Matrix p q R ↦ P_l * α * P_rᵀ) := by
  intro α₁ α₂ h; dsimp only at h
  have hvec : (P_r ⊗ₖ P_l) *ᵥ α₁.vec = (P_r ⊗ₖ P_l) *ᵥ α₂.vec := by
    rw [kronecker_mulVec_vec, kronecker_mulVec_vec, h]
  exact vec_inj.mp (mulVec_kronecker_injective hPr hPl hvec)

private lemma forall_sub_mem_twoSided_iff {R m n p q : Type*} [CommRing R] [Fintype p] [Fintype q]
    (X : Matrix m n R) (P_l : Matrix m p R) (P_r : Matrix n q R) (Q : Matrix m n R → Prop) :
    (∀ Z : Matrix m n R, Z - X ∈ LinearMap.range (twoSidedMulLinearMap R P_l P_r) → Q Z) ↔
      ∀ α : Matrix p q R, Q (X + P_l * α * P_rᵀ) := by
  refine ⟨fun h α ↦ h _ ⟨α, by rw [twoSidedMulLinearMap_apply, add_sub_cancel_left]⟩,
    fun h Z ⟨α, hα⟩ ↦ ?_⟩
  rw [twoSidedMulLinearMap_apply] at hα
  rw [show Z = X + P_l * α * P_rᵀ by rw [hα]; abel]; exact h α

section TwoSidedProjOp

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The two-sided projected linear operator `α ↦ P_lᵀ * L (P_l * α * P_rᵀ) * P_r` on
`Matrix p q ℝ`. -/
def twoSidedProjOp (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) : Matrix p q ℝ →ₗ[ℝ] Matrix p q ℝ where
  toFun α := P_lᵀ * L (P_l * α * P_rᵀ) * P_r
  map_add' α β := by simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' c α := by simp only [Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

/-- Definitional expansion of `Matrix.twoSidedProjOp`. -/
theorem twoSidedProjOp_def (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) :
    (twoSidedProjOp L P_l P_r : Matrix p q ℝ → Matrix p q ℝ) =
      fun α ↦ P_lᵀ * L (P_l * α * P_rᵀ) * P_r := rfl

@[simp, grind =]
theorem twoSidedProjOp_apply (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) (α : Matrix p q ℝ) :
    twoSidedProjOp L P_l P_r α = P_lᵀ * L (P_l * α * P_rᵀ) * P_r := rfl

/-- Frobenius inner product with `Matrix.twoSidedProjOp` pulls back to `L` on `P_l * α * P_rᵀ`. -/
theorem frobenius_inner_twoSidedProjOp (L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) (α β : Matrix p q ℝ) :
    ⟪α, twoSidedProjOp L P_l P_r β⟫_ℝ = ⟪P_l * α * P_rᵀ, L (P_l * β * P_rᵀ)⟫_ℝ := by
  rw [twoSidedProjOp_apply, frobenius_inner_twoSided_mul]

/-- Self-adjointness of `Matrix.twoSidedProjOp L P_l P_r` when `L` is Frobenius self-adjoint. -/
theorem frobenius_inner_twoSidedProjOp_selfAdjoint {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) (α β : Matrix p q ℝ) :
    ⟪twoSidedProjOp L P_l P_r α, β⟫_ℝ = ⟪α, twoSidedProjOp L P_l P_r β⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_twoSidedProjOp, frobenius_inner_twoSidedProjOp,
    ← hSymm, real_inner_comm]

/-- Nonnegativity of `Matrix.twoSidedProjOp L P_l P_r` when `L` is Frobenius nonnegative. -/
theorem frobenius_inner_twoSidedProjOp_nonneg {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hNonneg : ∀ U : Matrix m n ℝ, 0 ≤ ⟪U, L U⟫_ℝ)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) (α : Matrix p q ℝ) :
    0 ≤ ⟪α, twoSidedProjOp L P_l P_r α⟫_ℝ := by
  rw [frobenius_inner_twoSidedProjOp]; exact hNonneg _

/-- Strict positivity of `Matrix.twoSidedProjOp L P_l P_r` when `L` is strictly Frobenius positive
and `P_l.mulVec`, `P_r.mulVec` are injective. -/
theorem frobenius_inner_twoSidedProjOp_pos {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPos : ∀ U : Matrix m n ℝ, U ≠ 0 → 0 < ⟪U, L U⟫_ℝ) {P_l : Matrix m p ℝ} {P_r : Matrix n q ℝ}
    (hPl : Function.Injective P_l.mulVec) (hPr : Function.Injective P_r.mulVec)
    {α : Matrix p q ℝ} (hα : α ≠ 0) : 0 < ⟪α, twoSidedProjOp L P_l P_r α⟫_ℝ := by
  rw [frobenius_inner_twoSidedProjOp]
  exact hPos _ fun h0 ↦ hα (twoSidedMul_injective hPl hPr (by simpa using h0))

/-- **Pythagorean energy identity on a two-sided factor subspace**: if `L X_* = C` and
`P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0`, then
`opEnergyQuad L (X_* - (X + P_l * α * P_rᵀ)) =
  opEnergyQuad L (X_* - (X + P_l * α₀ * P_rᵀ)) + opEnergyQuad L (P_l * (α₀ - α) * P_rᵀ)`. -/
theorem twoSidedGalerkin_pythagorean {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    {C X_star X : Matrix m n ℝ} (hSol : L X_star = C)
    (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) {α₀ : Matrix p q ℝ}
    (hGal : P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0) (α : Matrix p q ℝ) :
    opEnergyQuad L (X_star - (X + P_l * α * P_rᵀ)) =
      opEnergyQuad L (X_star - (X + P_l * α₀ * P_rᵀ)) +
        opEnergyQuad L (P_l * (α₀ - α) * P_rᵀ) := by
  let W := LinearMap.range (twoSidedMulLinearMap ℝ P_l P_r)
  have hOrth : ∀ w ∈ W, ⟪C - L (X + P_l * α₀ * P_rᵀ), w⟫_ℝ = 0 := by
    rintro w ⟨β, rfl⟩
    rw [twoSidedMulLinearMap_apply, real_inner_comm, frobenius_inner_twoSided_mul, hGal,
      inner_zero_right]
  have hpyth := opEnergyQuad_sub_eq_add_of_galerkin hSymm hSol W
    (Z_gal := X + P_l * α₀ * P_rᵀ) (Z := X + P_l * α * P_rᵀ)
    ⟨α₀, by rw [twoSidedMulLinearMap_apply, add_sub_cancel_left]⟩
    ⟨α, by rw [twoSidedMulLinearMap_apply, add_sub_cancel_left]⟩ hOrth
  have hdiff : (X + P_l * α₀ * P_rᵀ) - (X + P_l * α * P_rᵀ) = P_l * (α₀ - α) * P_rᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  rwa [hdiff] at hpyth

/-- **Two-sided Galerkin variational equivalence**: minimizing `symmQuadFunctional L C` over
`{X + P_l * α * P_rᵀ | α}`, Galerkin orthogonality `P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0`,
and minimizing `opEnergyNorm L` over `{X + P_l * α * P_rᵀ | α}` are equivalent. -/
theorem twoSidedGalerkin_tfae {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    (hNonneg : ∀ U : Matrix m n ℝ, 0 ≤ ⟪U, L U⟫_ℝ) {C X_star X : Matrix m n ℝ}
    (hSol : L X_star = C) (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) (α₀ : Matrix p q ℝ) :
    List.TFAE
      [∀ α : Matrix p q ℝ, symmQuadFunctional L C (X + P_l * α₀ * P_rᵀ) ≤
          symmQuadFunctional L C (X + P_l * α * P_rᵀ),
       P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0,
       ∀ α : Matrix p q ℝ, opEnergyNorm L (X_star - (X + P_l * α₀ * P_rᵀ)) ≤
          opEnergyNorm L (X_star - (X + P_l * α * P_rᵀ))] := by
  let W := LinearMap.range (twoSidedMulLinearMap ℝ P_l P_r)
  have hbase := galerkin_minimization_tfae hSymm hNonneg hSol W
    (X := X) (Z_gal := X + P_l * α₀ * P_rᵀ)
    ⟨α₀, by rw [twoSidedMulLinearMap_apply, add_sub_cancel_left]⟩
  have h1 : (∀ w ∈ W, ⟪C - L (X + P_l * α₀ * P_rᵀ), w⟫_ℝ = 0) ↔
      P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0 := by
    refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
    · have hself := h (P_l * (P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r) * P_rᵀ)
        ⟨P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r, rfl⟩
      rwa [real_inner_comm, frobenius_inner_twoSided_mul, inner_self_eq_zero] at hself
    · obtain ⟨β, rfl⟩ := hw
      rw [twoSidedMulLinearMap_apply, real_inner_comm, frobenius_inner_twoSided_mul, h,
        inner_zero_right]
  tfae_have 1 ↔ 2 :=
    ((forall_sub_mem_twoSided_iff X P_l P_r _).symm.trans (hbase.out 1 2)).trans h1
  tfae_have 2 ↔ 3 :=
    (h1.symm.trans (hbase.out 2 3)).trans (forall_sub_mem_twoSided_iff X P_l P_r _)
  tfae_finish

/-- Unconditional existence of a two-sided Galerkin coefficient `α₀` for arbitrary factors
`P_l`, `P_r` when `L` is Frobenius SPD. -/
theorem exists_twoSidedGalerkin_coeff {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    (hPos : ∀ U : Matrix m n ℝ, U ≠ 0 → 0 < ⟪U, L U⟫_ℝ)
    (C X : Matrix m n ℝ) (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) :
    ∃ α₀ : Matrix p q ℝ, P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0 := by
  let T := twoSidedProjOp L P_l P_r
  let rhs : Matrix p q ℝ := P_lᵀ * (C - L X) * P_r
  have hcond : ∀ α : Matrix p q ℝ, P_lᵀ * (C - L (X + P_l * α * P_rᵀ)) * P_r = 0 ↔ T α = rhs :=
    fun α ↦ by
      simp only [T, rhs, twoSidedProjOp_apply, map_add, sub_add_eq_sub_sub, Matrix.mul_sub,
        Matrix.sub_mul]
      rw [sub_eq_zero, eq_comm]
  suffices hmem : rhs ∈ LinearMap.range T by
    obtain ⟨α₀, hα₀⟩ := hmem; exact ⟨α₀, (hcond α₀).mpr hα₀⟩
  let e := WithLp.linearEquiv 2 ℝ (q × p → ℝ)
  let Teuc : EuclideanSpace ℝ (q × p) →ₗ[ℝ] EuclideanSpace ℝ (q × p) :=
    e.symm.toLinearMap ∘ₗ ((vecLinearEquiv ℝ p q).conj T) ∘ₗ e.toLinearMap
  have hinner_euc : ∀ u v : EuclideanSpace ℝ (q × p),
      ⟪u, v⟫_ℝ = ⟪(vecLinearEquiv ℝ p q).symm (WithLp.ofLp u),
        (vecLinearEquiv ℝ p q).symm (WithLp.ofLp v)⟫_ℝ := fun u v ↦ by
    have hvec : ∀ z : EuclideanSpace ℝ (q × p),
        ((vecLinearEquiv ℝ p q).symm (WithLp.ofLp z)).vec = WithLp.ofLp z := fun z ↦ by
      simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ p q).apply_symm_apply (WithLp.ofLp z)
    rw [frobenius_inner_eq_dotProduct_vec, hvec u, hvec v, PiLp.inner_apply]
    simp only [dotProduct, RCLike.inner_apply', conj_trivial]
  let rhs_euc : EuclideanSpace ℝ (q × p) := e.symm ((vecLinearEquiv ℝ p q) rhs)
  let proj := (LinearMap.range Teuc).starProjection rhs_euc
  let w_euc := rhs_euc - proj
  have hw_orth : w_euc ∈ (LinearMap.range Teuc)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal rhs_euc
  let w : Matrix p q ℝ := (vecLinearEquiv ℝ p q).symm (WithLp.ofLp w_euc)
  have hTw : T w = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    have h0 : ⟪Teuc (e.symm ((vecLinearEquiv ℝ p q) (T w))), w_euc⟫_ℝ = 0 := hw_orth _ ⟨_, rfl⟩
    rw [hinner_euc, show (vecLinearEquiv ℝ p q).symm
        (WithLp.ofLp (Teuc (e.symm ((vecLinearEquiv ℝ p q) (T w))))) = T (T w) by
        simp [Teuc, e, LinearEquiv.conj_apply_apply],
      show (vecLinearEquiv ℝ p q).symm (WithLp.ofLp w_euc) = w from rfl,
      frobenius_inner_twoSidedProjOp_selfAdjoint hSymm] at h0
    simpa only [real_inner_comm] using h0
  have hPw : P_l * w * P_rᵀ = 0 := by
    by_contra hne
    have hlt := hPos _ hne; have heq := frobenius_inner_twoSidedProjOp L P_l P_r w w
    rw [hTw, inner_zero_right] at heq; linarith
  have hrhs_w : ⟪rhs_euc, w_euc⟫_ℝ = 0 := by
    rw [hinner_euc,
      show (vecLinearEquiv ℝ p q).symm (WithLp.ofLp rhs_euc) = rhs by simp [rhs_euc, e],
      show (vecLinearEquiv ℝ p q).symm (WithLp.ofLp w_euc) = w from rfl,
      show rhs = P_lᵀ * (C - L X) * P_r from rfl, real_inner_comm,
      ← frobenius_inner_twoSided_mul, hPw, inner_zero_left]
  have hw0 : w_euc = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ),
      show ⟪w_euc, w_euc⟫_ℝ = ⟪rhs_euc, w_euc⟫_ℝ - ⟪proj, w_euc⟫_ℝ by
        simp only [w_euc, inner_sub_left], hrhs_w, hw_orth proj (Submodule.coe_mem _), sub_zero]
  obtain ⟨u₀, hu₀⟩ : rhs_euc ∈ LinearMap.range Teuc := by
    rw [show rhs_euc = proj from sub_eq_zero.mp hw0]; exact Submodule.coe_mem _
  exact ⟨(vecLinearEquiv ℝ p q).symm (WithLp.ofLp u₀), by
    simpa [Teuc, e, LinearEquiv.conj_apply_apply, rhs_euc] using
      congrArg (fun v ↦ (vecLinearEquiv ℝ p q).symm (WithLp.ofLp v)) hu₀⟩

/-- Uniqueness of the two-sided Galerkin product `P_l * α₀ * P_rᵀ` even for rank-deficient
factors. -/
theorem twoSidedGalerkin_prod_eq_of_orthog {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPos : ∀ U : Matrix m n ℝ, U ≠ 0 → 0 < ⟪U, L U⟫_ℝ)
    {C X : Matrix m n ℝ} {P_l : Matrix m p ℝ} {P_r : Matrix n q ℝ} {α₀ α₁ : Matrix p q ℝ}
    (h₀ : P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0)
    (h₁ : P_lᵀ * (C - L (X + P_l * α₁ * P_rᵀ)) * P_r = 0) : P_l * α₀ * P_rᵀ = P_l * α₁ * P_rᵀ := by
  have hdiff : P_lᵀ * L (P_l * (α₀ - α₁) * P_rᵀ) * P_r = 0 := by
    simpa only [sub_zero, ← Matrix.mul_sub, ← Matrix.sub_mul, sub_sub_sub_cancel_left,
      ← map_sub, add_sub_add_left_eq_sub] using congrArg₂ (· - ·) h₁ h₀
  have hinner : ⟪P_l * (α₀ - α₁) * P_rᵀ, L (P_l * (α₀ - α₁) * P_rᵀ)⟫_ℝ = 0 := by
    rw [← frobenius_inner_twoSidedProjOp, twoSidedProjOp_apply, hdiff, inner_zero_right]
  have hzero : P_l * (α₀ - α₁) * P_rᵀ = 0 := by by_contra hne; exact (hPos _ hne).ne' hinner
  simpa only [Matrix.mul_sub, Matrix.sub_mul, sub_eq_zero] using hzero

/-- **Unconditional existence and uniqueness of `Z₀ = P_l * α₀ * P_rᵀ`** for arbitrary factors
`P_l`, `P_r` under Frobenius SPD `L`. -/
theorem existsUnique_twoSidedGalerkin_prod {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hSymm : ∀ U V : Matrix m n ℝ, ⟪L U, V⟫_ℝ = ⟪U, L V⟫_ℝ)
    (hPos : ∀ U : Matrix m n ℝ, U ≠ 0 → 0 < ⟪U, L U⟫_ℝ)
    (C X : Matrix m n ℝ) (P_l : Matrix m p ℝ) (P_r : Matrix n q ℝ) :
    ∃! Z₀ : Matrix m n ℝ,
      (∃ α₀ : Matrix p q ℝ, Z₀ = P_l * α₀ * P_rᵀ) ∧ P_lᵀ * (C - L (X + Z₀)) * P_r = 0 := by
  obtain ⟨α₀, hα₀⟩ := exists_twoSidedGalerkin_coeff hSymm hPos C X P_l P_r
  refine ⟨P_l * α₀ * P_rᵀ, ⟨⟨α₀, rfl⟩, hα₀⟩, ?_⟩
  rintro Z ⟨⟨α₁, rfl⟩, hα₁⟩; exact (twoSidedGalerkin_prod_eq_of_orthog hPos hα₀ hα₁).symm

/-- Under full-column-rank factors (`Function.Injective P_l.mulVec` and
`Function.Injective P_r.mulVec`), the two-sided Galerkin coefficient `α₀` exists uniquely. -/
theorem existsUnique_twoSidedGalerkin_coeff {L : Matrix m n ℝ →ₗ[ℝ] Matrix m n ℝ}
    (hPos : ∀ U : Matrix m n ℝ, U ≠ 0 → 0 < ⟪U, L U⟫_ℝ)
    (C X : Matrix m n ℝ) {P_l : Matrix m p ℝ} {P_r : Matrix n q ℝ}
    (hPl : Function.Injective P_l.mulVec) (hPr : Function.Injective P_r.mulVec) :
    ∃! α₀ : Matrix p q ℝ, P_lᵀ * (C - L (X + P_l * α₀ * P_rᵀ)) * P_r = 0 := by
  have hcond : ∀ α : Matrix p q ℝ, P_lᵀ * (C - L (X + P_l * α * P_rᵀ)) * P_r = 0 ↔
      twoSidedProjOp L P_l P_r α = P_lᵀ * (C - L X) * P_r := fun α ↦ by
    simp only [twoSidedProjOp_apply, map_add, sub_add_eq_sub_sub, Matrix.mul_sub, Matrix.sub_mul]
    rw [sub_eq_zero, eq_comm]
  simpa only [hcond] using existsUnique_of_frobenius_inner_pos
    (fun _ hα ↦ frobenius_inner_twoSidedProjOp_pos hPos hPl hPr hα) (P_lᵀ * (C - L X) * P_r)

end TwoSidedProjOp
end TwoSidedGalerkin

/-! ### 5. Nontrivial `Fin 2` positive and sharpness witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius InnerProductSpace

/-- **Positive `Fin 2` witness**: `A₀ = 2 • 1, B₀ = 1, A₁ = 1, B₁ = 1` gives a `PosDef` Kronecker
matrix and unique solution `(1 / 3 : ℝ) • C`. -/
theorem existsUnique_multitermSylvester_two_one_fin_two (C : Matrix (Fin 2) (Fin 2) ℝ) :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
    (multitermSylvesterKronecker A B).PosDef ∧
      (∃! X : Matrix (Fin 2) (Fin 2) ℝ, multitermSylvesterMap A B X = C) ∧
      multitermSylvesterMap A B ((1 / 3 : ℝ) • C) = C := by
  intro A B
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  have h2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := h1.smul zero_lt_two
  have hA : ∀ i, (A i).PosSemidef := fun i ↦ by
    fin_cases i <;> simp [A, h2.posSemidef, h1.posSemidef]
  have hB : ∀ i, (B i).PosSemidef := fun i ↦ by fin_cases i <;> exact h1.posSemidef
  refine ⟨posDef_multitermSylvesterKronecker_of_posSemidef hA hB ⟨0, h2, h1⟩,
    existsUnique_multitermSylvester_of_posSemidef hA hB ⟨0, h2, h1⟩ C, ?_⟩
  ext i j
  simp only [multitermSylvesterMap_apply, Fin.sum_univ_two, A, B, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]; ring

/-- **Sharpness witness on `Fin 2`**: rank-1 `P_l` with duplicate columns `(1, 0)ᵀ` and `P_r = 1`
gives a nonzero kernel element in `twoSidedProjOp` even for Frobenius SPD `L`. -/
theorem not_injective_twoSidedProjOp_rankOne_fin_two :
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1]
    let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
    let P_l : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let α₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
    α₀ ≠ 0 ∧ ¬ Function.Injective P_l.mulVec ∧
      twoSidedProjOp (multitermSylvesterMap A B) P_l (1 : Matrix (Fin 2) (Fin 2) ℝ) α₀ = 0 ∧
      ¬ Function.Injective
        (twoSidedProjOp (multitermSylvesterMap A B) P_l (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro A B P_l α₀
  have hne : α₀ ≠ 0 := fun h0 ↦ by simpa [α₀] using congr_fun₂ h0 0 0
  have hprod0 : P_l * α₀ * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0 := by
    rw [transpose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P_l, α₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hP : ¬ Function.Injective P_l.mulVec := fun hinj ↦ by
    have hv0 : P_l *ᵥ ![1, -1] = P_l *ᵥ 0 := by
      ext i; fin_cases i <;> simp [P_l, mulVec, dotProduct, Fin.sum_univ_two]
    simpa using congr_fun (hinj hv0) 0
  have hker : twoSidedProjOp (multitermSylvesterMap A B)
      P_l (1 : Matrix (Fin 2) (Fin 2) ℝ) α₀ = 0 := by
    rw [twoSidedProjOp_apply, hprod0, map_zero, Matrix.mul_zero, Matrix.zero_mul]
  exact ⟨hne, hP, hker, fun hinj ↦ hne (hinj (hker.trans (map_zero _).symm))⟩

/-- Combined `[Nontrivial]` positive and sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_multitermSylvester_fin_two_witnesses :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℝ) ∧
      (∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ,
        (multitermSylvesterKronecker A B).PosDef ∧
          ∀ C : Matrix (Fin 2) (Fin 2) ℝ, ∃! X, multitermSylvesterMap A B X = C) ∧
      (∃ (L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
        (P_l P_r α₀ : Matrix (Fin 2) (Fin 2) ℝ),
        (∀ X : Matrix (Fin 2) (Fin 2) ℝ, X ≠ 0 → 0 < ⟪X, L X⟫_ℝ) ∧
          α₀ ≠ 0 ∧ twoSidedProjOp L P_l P_r α₀ = 0) := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![(2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), 1]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, 1]
  exact ⟨⟨⟨0, 1, fun h ↦ zero_ne_one (α := ℝ) (by simpa using congr_fun₂ h 0 0)⟩⟩,
    ⟨A, B, (existsUnique_multitermSylvester_two_one_fin_two 0).1,
      fun C ↦ (existsUnique_multitermSylvester_two_one_fin_two C).2.1⟩,
    ⟨multitermSylvesterMap A B, Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0, 1,
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1,
      ((posDef_multitermSylvesterKronecker_iff A B).mp
        (existsUnique_multitermSylvester_two_one_fin_two 0).1).2,
      not_injective_twoSidedProjOp_rankOne_fin_two.1,
      not_injective_twoSidedProjOp_rankOne_fin_two.2.2.1⟩⟩

end Witnesses

end Matrix
