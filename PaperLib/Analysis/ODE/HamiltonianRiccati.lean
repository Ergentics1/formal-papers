module

public import PaperLib.Analysis.ODE.Wronskian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamiltonian Matrix Systems, Symplectic Propagators, Brockett LFTs, and Matrix Riccati Equations

Algebraic and analytic theory of real matrix Hamiltonian systems, symplectic Dyson propagators,
Brockett linear fractional transformations (LFTs), matrix Riccati and Lyapunov--Riccati ODEs, and
the Chen--Georgiou--Pavon controllability and conjugate-point non-escape theorems on `[0, 1]`.

## Main declarations

* `Matrix.hamiltonianBlock`, `Matrix.IsHamiltonianGenerator`,
  `Matrix.isHamiltonianGenerator_hamiltonianBlock_iff`, and block symplectic identities.
* `Matrix.dysonSeriesLeft_mem_symplecticGroup`, `Matrix.dysonSeriesLeft_mem_symplecticGroup_Icc`,
  `Matrix.linearPropagator_mem_symplecticGroup`,
  `Matrix.det_dysonSeriesLeft_of_isHamiltonianGenerator`.
* `Matrix.brockettLFT`, `Matrix.isSymm_brockettLFT`, `Matrix.brockettLFT_sub_eq`,
  `Matrix.hasFDerivAt_brockettLFT`, `Matrix.hasDerivWithinAt_inv`,
  `Matrix.hasDerivWithinAt_brockettLFT_riccati`,
  `Matrix.hasDerivAt_brockettLFT_dysonSeriesLeft_riccati`,
  `Matrix.hasDerivWithinAt_dualLFT_riccati`, `Matrix.hasDerivWithinAt_lyapunov_inv_sub`,
  `Matrix.hasDerivWithinAt_lyapunov_inv_sub_riccati`.
* `Matrix.timeVaryingControllabilityGramian`,
  `Matrix.posSemidef_timeVaryingControllabilityGramian`,
  `Matrix.timeVaryingControllabilityGramian_congr_Icc`,
  `Matrix.isUnit_hamiltonianSTM_toBlocks₁₂_of_controllabilityGramian_posDef`,
  `Matrix.isUnit_hamiltonian_state_Icc_of_neg_posDef`.
* `Matrix.doubleIntegratorA`, `Matrix.doubleIntegratorB`, `Matrix.doubleIntegratorHamiltonian`,
  `Matrix.doubleIntegratorSTM`, `Matrix.isUnit_doubleIntegrator_state_Icc_neg_one`,
  `Matrix.exists_doubleIntegrator_finite_time_escape`.
-/

public section

open Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology

namespace Matrix

/-! ### Hamiltonian Block Generators and Symplectic Block Algebra -/

section HamiltonianAlgebra

variable {n R : Type*}

/-- The canonical `2 × 2` block Hamiltonian matrix `fromBlocks A (-B) (-Q) (-Aᵀ)`. -/
def hamiltonianBlock [Neg R] (A B Q : Matrix n n R) : Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks A (-B) (-Q) (-Aᵀ)

/-- Unfolded `Matrix.fromBlocks` definition of `Matrix.hamiltonianBlock`. -/
theorem hamiltonianBlock_def [Neg R] (A B Q : Matrix n n R) :
    hamiltonianBlock A B Q = Matrix.fromBlocks A (-B) (-Q) (-Aᵀ) := by rfl

@[simp, grind =] theorem hamiltonianBlock_toBlocks₁₁ [Neg R] (A B Q : Matrix n n R) :
    (hamiltonianBlock A B Q).toBlocks₁₁ = A := by rfl

@[simp, grind =] theorem hamiltonianBlock_toBlocks₁₂ [Neg R] (A B Q : Matrix n n R) :
    (hamiltonianBlock A B Q).toBlocks₁₂ = -B := by rfl

@[simp, grind =] theorem hamiltonianBlock_toBlocks₂₁ [Neg R] (A B Q : Matrix n n R) :
    (hamiltonianBlock A B Q).toBlocks₂₁ = -Q := by rfl

@[simp, grind =] theorem hamiltonianBlock_toBlocks₂₂ [Neg R] (A B Q : Matrix n n R) :
    (hamiltonianBlock A B Q).toBlocks₂₂ = -Aᵀ := by rfl

@[simp] theorem hamiltonianBlock_zero [AddGroup R] :
    hamiltonianBlock (0 : Matrix n n R) 0 0 = 0 := by
  rw [hamiltonianBlock_def, neg_zero, transpose_zero, neg_zero, fromBlocks_zero]

/-- Transpose of a Hamiltonian block matrix. -/
theorem hamiltonianBlock_transpose [AddGroup R] (A B Q : Matrix n n R) :
    (hamiltonianBlock A B Q)ᵀ = Matrix.fromBlocks Aᵀ (-Qᵀ) (-Bᵀ) (-A) := by
  rw [hamiltonianBlock_def, fromBlocks_transpose, transpose_neg, transpose_neg, transpose_neg,
    transpose_transpose]

/-- Every Hamiltonian block matrix `fromBlocks A (-B) (-Q) (-Aᵀ)` is traceless. -/
@[simp] theorem trace_hamiltonianBlock [Fintype n] [Ring R] (A B Q : Matrix n n R) :
    (hamiltonianBlock A B Q).trace = 0 := by
  simp [hamiltonianBlock_def, trace, diag, Fintype.sum_sum_type]

/-- Predicate asserting that `M` belongs to the symplectic Lie algebra `sp(2n, R)`, defined by
`Mᵀ * J n R + J n R * M = 0`. -/
def IsHamiltonianGenerator [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix (n ⊕ n) (n ⊕ n) R) : Prop :=
  Mᵀ * Matrix.J n R + Matrix.J n R * M = 0

/-- Unfolded identity for `Matrix.IsHamiltonianGenerator`. -/
theorem isHamiltonianGenerator_def [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    IsHamiltonianGenerator M ↔ Mᵀ * Matrix.J n R + Matrix.J n R * M = 0 := by rfl

@[simp, grind =] theorem isHamiltonianGenerator_iff [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    IsHamiltonianGenerator M ↔ Mᵀ * Matrix.J n R + Matrix.J n R * M = 0 := by rfl

section CommRingGen
variable [Fintype n] [DecidableEq n] [CommRing R]

private theorem J_conj_add_eq_zero {X Y : Matrix (n ⊕ n) (n ⊕ n) R}
    (h : X * Matrix.J n R + Matrix.J n R * Y = 0) :
    Y * Matrix.J n R + Matrix.J n R * X = 0 := by
  have h1 : Matrix.J n R * (X * Matrix.J n R) * Matrix.J n R = -(Matrix.J n R * X) := by
    rw [Matrix.mul_assoc (Matrix.J n R), Matrix.mul_assoc X, Matrix.J_squared, Matrix.mul_neg,
      Matrix.mul_one, Matrix.mul_neg]
  have h2 : Matrix.J n R * (Matrix.J n R * Y) * Matrix.J n R = -(Y * Matrix.J n R) := by
    rw [← Matrix.mul_assoc (Matrix.J n R) (Matrix.J n R), Matrix.J_squared, neg_mul,
      Matrix.one_mul, neg_mul]
  have h' := congrArg (fun Z ↦ Matrix.J n R * Z * Matrix.J n R) h
  rwa [mul_add, add_mul, Matrix.mul_zero, Matrix.zero_mul, h1, h2, ← neg_add, neg_eq_zero,
    add_comm] at h'

/-- Equivalent dual form of `IsHamiltonianGenerator`: `M * J + J * Mᵀ = 0`. -/
theorem isHamiltonianGenerator_iff_mul_J_add_J_mul_transpose (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    IsHamiltonianGenerator M ↔ M * Matrix.J n R + Matrix.J n R * Mᵀ = 0 :=
  ⟨fun h ↦ J_conj_add_eq_zero ((isHamiltonianGenerator_iff M).1 h),
   fun h ↦ (isHamiltonianGenerator_iff M).2 (J_conj_add_eq_zero h)⟩

theorem isHamiltonianGenerator_transpose_iff (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    IsHamiltonianGenerator Mᵀ ↔ IsHamiltonianGenerator M := by
  rw [isHamiltonianGenerator_iff, transpose_transpose,
    isHamiltonianGenerator_iff_mul_J_add_J_mul_transpose]

theorem isHamiltonianGenerator_zero :
    IsHamiltonianGenerator (0 : Matrix (n ⊕ n) (n ⊕ n) R) := by simp [isHamiltonianGenerator_iff]

theorem IsHamiltonianGenerator.neg {M : Matrix (n ⊕ n) (n ⊕ n) R}
    (hM : IsHamiltonianGenerator M) : IsHamiltonianGenerator (-M) := by
  rw [isHamiltonianGenerator_iff] at hM ⊢; rw [transpose_neg, neg_mul, mul_neg, ← neg_add, hM,
    neg_zero]

theorem IsHamiltonianGenerator.add {M₁ M₂ : Matrix (n ⊕ n) (n ⊕ n) R}
    (hM₁ : IsHamiltonianGenerator M₁) (hM₂ : IsHamiltonianGenerator M₂) :
    IsHamiltonianGenerator (M₁ + M₂) := by
  rw [isHamiltonianGenerator_iff] at hM₁ hM₂ ⊢
  calc (M₁ + M₂)ᵀ * Matrix.J n R + Matrix.J n R * (M₁ + M₂)
      = (M₁ᵀ * Matrix.J n R + Matrix.J n R * M₁) + (M₂ᵀ * Matrix.J n R + Matrix.J n R * M₂) := by
          rw [transpose_add, add_mul, mul_add]; abel
    _ = 0 := by rw [hM₁, hM₂, add_zero]

theorem IsHamiltonianGenerator.smul {M : Matrix (n ⊕ n) (n ⊕ n) R} (c : R)
    (hM : IsHamiltonianGenerator M) : IsHamiltonianGenerator (c • M) := by
  rw [isHamiltonianGenerator_iff] at hM ⊢
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hM, smul_zero]

/-- A block matrix `hamiltonianBlock A B Q` lies in `sp(2n, R)` iff both `B` and `Q` are
symmetric. -/
theorem isHamiltonianGenerator_hamiltonianBlock_iff (A B Q : Matrix n n R) :
    IsHamiltonianGenerator (hamiltonianBlock A B Q) ↔ B.IsSymm ∧ Q.IsSymm := by
  rw [isHamiltonianGenerator_iff, hamiltonianBlock_transpose, hamiltonianBlock_def, Matrix.J,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add, ← fromBlocks_zero, fromBlocks_inj]
  simp only [mul_zero, mul_one, mul_neg, neg_mul, zero_mul, one_mul, zero_add, add_zero, neg_zero,
    neg_neg, neg_add_cancel, true_and]
  exact ⟨fun ⟨hQ, hB⟩ ↦ ⟨add_neg_eq_zero.1 hB, neg_add_eq_zero.1 hQ⟩,
    fun ⟨hB, hQ⟩ ↦ ⟨by rw [hQ.eq, neg_add_cancel], by rw [hB.eq, add_neg_cancel]⟩⟩

end CommRingGen

section SymplecticBlocks

variable [Fintype n] [DecidableEq n] [CommRing R] {Φ : Matrix (n ⊕ n) (n ⊕ n) R}

/-- For a symplectic matrix `Φ`, `Φ₁₁ᵀ * Φ₂₁` is symmetric. -/
theorem symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₁_isSymm
    (hΦ : Φ ∈ symplecticGroup n R) : (Φ.toBlocks₁₁ᵀ * Φ.toBlocks₂₁).IsSymm := by
  have h := (SymplecticGroup.fromBlocks_mem_iff.1 (Φ.fromBlocks_toBlocks.symm ▸ hΦ)).1
  rw [Matrix.IsSymm, transpose_mul, transpose_transpose, h]

/-- For a symplectic matrix `Φ`, `Φ₁₂ᵀ * Φ₂₂` is symmetric. -/
theorem symplecticGroup_toBlocks₁₂_transpose_mul_toBlocks₂₂_isSymm
    (hΦ : Φ ∈ symplecticGroup n R) : (Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₂).IsSymm := by
  have h := (SymplecticGroup.fromBlocks_mem_iff.1 (Φ.fromBlocks_toBlocks.symm ▸ hΦ)).2.1
  rw [Matrix.IsSymm, transpose_mul, transpose_transpose, h]

/-- For a symplectic matrix `Φ`, `Φ₁₁ᵀ * Φ₂₂ - Φ₂₁ᵀ * Φ₁₂ = 1`. -/
theorem symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₂_sub
    (hΦ : Φ ∈ symplecticGroup n R) :
    Φ.toBlocks₁₁ᵀ * Φ.toBlocks₂₂ - Φ.toBlocks₂₁ᵀ * Φ.toBlocks₁₂ = 1 :=
  (SymplecticGroup.fromBlocks_mem_iff.1 (Φ.fromBlocks_toBlocks.symm ▸ hΦ)).2.2

/-- For a symplectic matrix `Φ`, `Φ₂₂ᵀ * Φ₁₁ - Φ₁₂ᵀ * Φ₂₁ = 1`. -/
theorem symplecticGroup_toBlocks₂₂_transpose_mul_toBlocks₁₁_sub
    (hΦ : Φ ∈ symplecticGroup n R) :
    Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₁ - Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₁ = 1 := by
  have h := congrArg Matrix.transpose (symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₂_sub hΦ)
  simpa only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] using h

/-- For a symplectic matrix `Φ`, `Φ₁₁ * Φ₁₂ᵀ` is symmetric. -/
theorem symplecticGroup_toBlocks₁₁_mul_toBlocks₁₂_transpose_isSymm
    (hΦ : Φ ∈ symplecticGroup n R) : (Φ.toBlocks₁₁ * Φ.toBlocks₁₂ᵀ).IsSymm := by
  have h := symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₁_isSymm
    (SymplecticGroup.transpose_mem hΦ)
  change (Φ.toBlocks₁₁ᵀᵀ * Φ.toBlocks₁₂ᵀ).IsSymm at h; rwa [transpose_transpose] at h

/-- For a symplectic matrix `Φ`, `Φ₂₁ * Φ₂₂ᵀ` is symmetric. -/
theorem symplecticGroup_toBlocks₂₁_mul_toBlocks₂₂_transpose_isSymm
    (hΦ : Φ ∈ symplecticGroup n R) : (Φ.toBlocks₂₁ * Φ.toBlocks₂₂ᵀ).IsSymm := by
  have h := symplecticGroup_toBlocks₁₂_transpose_mul_toBlocks₂₂_isSymm
    (SymplecticGroup.transpose_mem hΦ)
  change (Φ.toBlocks₂₁ᵀᵀ * Φ.toBlocks₂₂ᵀ).IsSymm at h; rwa [transpose_transpose] at h

/-- For a symplectic matrix `Φ`, `Φ₁₁ * Φ₂₂ᵀ - Φ₁₂ * Φ₂₁ᵀ = 1`. -/
theorem symplecticGroup_toBlocks₁₁_mul_toBlocks₂₂_transpose_sub
    (hΦ : Φ ∈ symplecticGroup n R) :
    Φ.toBlocks₁₁ * Φ.toBlocks₂₂ᵀ - Φ.toBlocks₁₂ * Φ.toBlocks₂₁ᵀ = 1 := by
  have h := symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₂_sub
    (SymplecticGroup.transpose_mem hΦ)
  change Φ.toBlocks₁₁ᵀᵀ * Φ.toBlocks₂₂ᵀ - Φ.toBlocks₁₂ᵀᵀ * Φ.toBlocks₂₁ᵀ = 1 at h
  rwa [transpose_transpose, transpose_transpose] at h

/-- For a symplectic matrix `Φ`, `Φ₂₂ * Φ₁₁ᵀ - Φ₂₁ * Φ₁₂ᵀ = 1`. -/
theorem symplecticGroup_toBlocks₂₂_mul_toBlocks₁₁_transpose_sub
    (hΦ : Φ ∈ symplecticGroup n R) :
    Φ.toBlocks₂₂ * Φ.toBlocks₁₁ᵀ - Φ.toBlocks₂₁ * Φ.toBlocks₁₂ᵀ = 1 := by
  have h := congrArg Matrix.transpose (symplecticGroup_toBlocks₁₁_mul_toBlocks₂₂_transpose_sub hΦ)
  simpa only [transpose_sub, transpose_mul, transpose_transpose, transpose_one] using h

/-- If `Φ ∈ symplecticGroup n R` and `Φ₁₂` is a unit, then `Φ₁₂⁻¹ * Φ₁₁` is symmetric. -/
theorem symplecticGroup_toBlocks₁₂_inv_mul_toBlocks₁₁_isSymm
    (hΦ : Φ ∈ symplecticGroup n R) (h12 : IsUnit Φ.toBlocks₁₂) :
    (Φ.toBlocks₁₂⁻¹ * Φ.toBlocks₁₁).IsSymm := by
  have h12d : IsUnit Φ.toBlocks₁₂.det := (isUnit_iff_isUnit_det _).1 h12
  have h12Td : IsUnit Φ.toBlocks₁₂ᵀ.det := by rwa [det_transpose]
  have hsym : Φ.toBlocks₁₂ * Φ.toBlocks₁₁ᵀ = Φ.toBlocks₁₁ * Φ.toBlocks₁₂ᵀ := by
    simpa only [transpose_mul, transpose_transpose] using
      (symplecticGroup_toBlocks₁₁_mul_toBlocks₁₂_transpose_isSymm hΦ).eq
  rw [Matrix.IsSymm, transpose_mul, transpose_nonsing_inv]
  calc Φ.toBlocks₁₁ᵀ * Φ.toBlocks₁₂ᵀ⁻¹
      = Φ.toBlocks₁₂⁻¹ * (Φ.toBlocks₁₂ * Φ.toBlocks₁₁ᵀ) * Φ.toBlocks₁₂ᵀ⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ h12d, Matrix.one_mul]
    _ = Φ.toBlocks₁₂⁻¹ * Φ.toBlocks₁₁ := by
          rw [hsym, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ h12Td, Matrix.mul_one]

/-- If `Φ ∈ symplecticGroup n R` and `Φ₁₂` is a unit, then `Φ₂₂ * Φ₁₂⁻¹` is symmetric. -/
theorem symplecticGroup_toBlocks₂₂_mul_toBlocks₁₂_inv_isSymm
    (hΦ : Φ ∈ symplecticGroup n R) (h12 : IsUnit Φ.toBlocks₁₂) :
    (Φ.toBlocks₂₂ * Φ.toBlocks₁₂⁻¹).IsSymm := by
  have h12d : IsUnit Φ.toBlocks₁₂.det := (isUnit_iff_isUnit_det _).1 h12
  have h12Td : IsUnit Φ.toBlocks₁₂ᵀ.det := by rwa [det_transpose]
  have hsym : Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₂ = Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₂ := by
    simpa only [transpose_mul, transpose_transpose] using
      (symplecticGroup_toBlocks₁₂_transpose_mul_toBlocks₂₂_isSymm hΦ).eq
  rw [Matrix.IsSymm, transpose_mul, transpose_nonsing_inv]
  calc Φ.toBlocks₁₂ᵀ⁻¹ * Φ.toBlocks₂₂ᵀ
      = Φ.toBlocks₁₂ᵀ⁻¹ * (Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₂) * Φ.toBlocks₁₂⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ h12d, Matrix.mul_one]
    _ = Φ.toBlocks₂₂ * Φ.toBlocks₁₂⁻¹ := by
          rw [hsym, ← Matrix.mul_assoc, nonsing_inv_mul _ h12Td, Matrix.one_mul]

end SymplecticBlocks

end HamiltonianAlgebra

/-! ### Brockett Linear Fractional Transformations (Algebraic Theory) -/

section BrockettLFTAlgebra

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- **Brockett linear fractional transformation (LFT)**:
`brockettLFT Φ Y = (Φ₂₁ + Φ₂₂ * Y) * (Φ₁₁ + Φ₁₂ * Y)⁻¹`. -/
noncomputable def brockettLFT (Φ : Matrix (n ⊕ n) (n ⊕ n) R) (Y : Matrix n n R) : Matrix n n R :=
  (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y) * (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)⁻¹

/-- Unfolded formula for `Matrix.brockettLFT`. -/
theorem brockettLFT_def (Φ : Matrix (n ⊕ n) (n ⊕ n) R) (Y : Matrix n n R) :
    brockettLFT Φ Y = (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y) * (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)⁻¹ := by
  rfl

@[simp] theorem brockettLFT_one (Y : Matrix n n R) :
    brockettLFT (1 : Matrix (n ⊕ n) (n ⊕ n) R) Y = Y := by
  simp [brockettLFT_def, ← fromBlocks_one]

private theorem symplectic_lft_cross_identity {Φ : Matrix (n ⊕ n) (n ⊕ n) R}
    (hΦ : Φ ∈ symplecticGroup n R) (Y Y' : Matrix n n R) :
    (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y')ᵀ * (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y) -
      (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y')ᵀ * (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y) = Y'ᵀ - Y := by
  have h11 : Φ.toBlocks₂₁ᵀ * Φ.toBlocks₁₁ = Φ.toBlocks₁₁ᵀ * Φ.toBlocks₂₁ := by
    simpa only [transpose_mul, transpose_transpose] using
      (symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₁_isSymm hΦ).eq
  have h22 : Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₂ = Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₂ := by
    simpa only [transpose_mul, transpose_transpose] using
      (symplecticGroup_toBlocks₁₂_transpose_mul_toBlocks₂₂_isSymm hΦ).eq
  have ht2 : Y'ᵀ * Φ.toBlocks₂₂ᵀ * (Φ.toBlocks₁₂ * Y) -
      Y'ᵀ * Φ.toBlocks₁₂ᵀ * (Φ.toBlocks₂₂ * Y) = 0 := by
    rw [Matrix.mul_assoc Y'ᵀ, Matrix.mul_assoc Y'ᵀ, ← Matrix.mul_assoc Φ.toBlocks₂₂ᵀ, h22,
      Matrix.mul_assoc Φ.toBlocks₁₂ᵀ, sub_self]
  have ht3 : Y'ᵀ * Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₁ - Y'ᵀ * Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₁ = Y'ᵀ := by
    rw [Matrix.mul_assoc Y'ᵀ, Matrix.mul_assoc Y'ᵀ, ← mul_sub,
      symplecticGroup_toBlocks₂₂_transpose_mul_toBlocks₁₁_sub hΦ, Matrix.mul_one]
  have ht4 : Φ.toBlocks₂₁ᵀ * (Φ.toBlocks₁₂ * Y) - Φ.toBlocks₁₁ᵀ * (Φ.toBlocks₂₂ * Y) = -Y := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← sub_mul, ← neg_sub (Φ.toBlocks₁₁ᵀ * Φ.toBlocks₂₂),
      symplecticGroup_toBlocks₁₁_transpose_mul_toBlocks₂₂_sub hΦ, neg_mul, Matrix.one_mul]
  simp only [transpose_add, transpose_mul, mul_add, add_mul]
  calc Φ.toBlocks₂₁ᵀ * Φ.toBlocks₁₁ + Y'ᵀ * Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₁ +
          (Φ.toBlocks₂₁ᵀ * (Φ.toBlocks₁₂ * Y) + Y'ᵀ * Φ.toBlocks₂₂ᵀ * (Φ.toBlocks₁₂ * Y)) -
        (Φ.toBlocks₁₁ᵀ * Φ.toBlocks₂₁ + Y'ᵀ * Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₁ +
          (Φ.toBlocks₁₁ᵀ * (Φ.toBlocks₂₂ * Y) + Y'ᵀ * Φ.toBlocks₁₂ᵀ * (Φ.toBlocks₂₂ * Y)))
      = (Φ.toBlocks₂₁ᵀ * Φ.toBlocks₁₁ - Φ.toBlocks₁₁ᵀ * Φ.toBlocks₂₁) +
          (Φ.toBlocks₂₁ᵀ * (Φ.toBlocks₁₂ * Y) - Φ.toBlocks₁₁ᵀ * (Φ.toBlocks₂₂ * Y)) +
          (Y'ᵀ * Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₁ - Y'ᵀ * Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₁) +
          (Y'ᵀ * Φ.toBlocks₂₂ᵀ * (Φ.toBlocks₁₂ * Y) -
            Y'ᵀ * Φ.toBlocks₁₂ᵀ * (Φ.toBlocks₂₂ * Y)) := by abel
    _ = Y'ᵀ - Y := by rw [sub_eq_zero.2 h11, ht4, ht3, ht2]; abel

/-- Left-inverse-transpose formula for `Matrix.brockettLFT`. -/
theorem brockettLFT_eq_transpose_inv_mul {Φ : Matrix (n ⊕ n) (n ⊕ n) R} {Y : Matrix n n R}
    (hΦ : Φ ∈ symplecticGroup n R) (hY : Y.IsSymm)
    (hX : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)) :
    brockettLFT Φ Y =
      ((Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)ᵀ)⁻¹ * (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y)ᵀ := by
  set X := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y; set Z := Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y
  have hXd : IsUnit X.det := (isUnit_iff_isUnit_det X).1 hX
  have hXTd : IsUnit Xᵀ.det := by rwa [det_transpose]
  have hcross : Zᵀ * X = Xᵀ * Z := sub_eq_zero.1 <| by
    simpa only [hY.eq, sub_self] using symplectic_lft_cross_identity hΦ Y Y
  rw [brockettLFT_def]
  calc Z * X⁻¹ = Xᵀ⁻¹ * (Xᵀ * Z) * X⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hXTd, Matrix.one_mul]
    _ = Xᵀ⁻¹ * Zᵀ := by
          rw [← hcross, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hXd, Matrix.mul_one]

/-- **Symmetry preservation of Brockett's LFT.** -/
theorem isSymm_brockettLFT {Φ : Matrix (n ⊕ n) (n ⊕ n) R} {Y : Matrix n n R}
    (hΦ : Φ ∈ symplecticGroup n R) (hY : Y.IsSymm)
    (hX : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)) :
    (brockettLFT Φ Y).IsSymm := by
  rw [Matrix.IsSymm]
  conv_lhs => rw [brockettLFT_eq_transpose_inv_mul hΦ hY hX]
  rw [brockettLFT_def, transpose_mul, transpose_nonsing_inv, transpose_transpose,
    transpose_transpose]

/-- **Exact difference identity for Brockett's LFT (symmetric target `Y'`).** -/
theorem brockettLFT_sub_eq {Φ : Matrix (n ⊕ n) (n ⊕ n) R} {Y Y' : Matrix n n R}
    (hΦ : Φ ∈ symplecticGroup n R) (hY' : Y'.IsSymm)
    (hX : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y))
    (hX' : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y')) :
    brockettLFT Φ Y' - brockettLFT Φ Y =
      ((Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y')ᵀ)⁻¹ * (Y' - Y) *
        (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)⁻¹ := by
  set X := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y; set Z := Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y
  set X' := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y'; set Z' := Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y'
  have h1 : X'ᵀ⁻¹ * (Z'ᵀ * X) * X⁻¹ = X'ᵀ⁻¹ * Z'ᵀ := by
    rw [Matrix.mul_assoc X'ᵀ⁻¹, Matrix.mul_assoc Z'ᵀ,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det X).1 hX), Matrix.mul_one]
  have h2 : X'ᵀ⁻¹ * (X'ᵀ * Z) * X⁻¹ = Z * X⁻¹ := by
    rw [← Matrix.mul_assoc X'ᵀ⁻¹,
      nonsing_inv_mul _ (by rw [det_transpose]; exact (isUnit_iff_isUnit_det X').1 hX'),
      Matrix.one_mul]
  rw [brockettLFT_eq_transpose_inv_mul hΦ hY' hX', brockettLFT_def, ← h1, ← h2, ← sub_mul,
    ← mul_sub]
  simpa only [hY'.eq] using congrArg (fun M ↦ X'ᵀ⁻¹ * M * X⁻¹)
    (symplectic_lft_cross_identity hΦ Y Y')

/-- **Exact difference identity for Brockett's LFT (symmetric basepoint `Y`, arbitrary `Y'`).** -/
theorem brockettLFT_sub_eq_of_isSymm_left {Φ : Matrix (n ⊕ n) (n ⊕ n) R} {Y Y' : Matrix n n R}
    (hΦ : Φ ∈ symplecticGroup n R) (hY : Y.IsSymm)
    (hX : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y))
    (hX' : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y')) :
    brockettLFT Φ Y' - brockettLFT Φ Y =
      ((Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)ᵀ)⁻¹ * (Y' - Y) *
        (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y')⁻¹ := by
  set X := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y; set Z := Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y
  set X' := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y'; set Z' := Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y'
  have h1 : Xᵀ⁻¹ * (Xᵀ * Z') * X'⁻¹ = Z' * X'⁻¹ := by
    rw [← Matrix.mul_assoc Xᵀ⁻¹,
      nonsing_inv_mul _ (by rw [det_transpose]; exact (isUnit_iff_isUnit_det X).1 hX),
      Matrix.one_mul]
  have h2 : Xᵀ⁻¹ * (Zᵀ * X') * X'⁻¹ = Xᵀ⁻¹ * Zᵀ := by
    rw [Matrix.mul_assoc Xᵀ⁻¹, Matrix.mul_assoc Zᵀ,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det X').1 hX'), Matrix.mul_one]
  have hcross : Xᵀ * Z' - Zᵀ * X' = Y' - Y := by
    simpa only [neg_sub, hY.eq] using congrArg Neg.neg (symplectic_lft_cross_identity hΦ Y' Y)
  rw [brockettLFT_eq_transpose_inv_mul hΦ hY hX, brockettLFT_def, ← h1, ← h2, ← sub_mul,
    ← mul_sub, hcross]

/-- **Comparison identity with the boundary symplectic gain**:
`Φ₂₂ * Φ₁₂⁻¹ - brockettLFT Φ Y = (Φ₁₂ᵀ)⁻¹ * (Φ₁₁ + Φ₁₂ * Y)⁻¹`. -/
theorem symplectic_boundary_sub_brockettLFT {Φ : Matrix (n ⊕ n) (n ⊕ n) R}
    {Y : Matrix n n R} (hΦ : Φ ∈ symplecticGroup n R) (h12 : IsUnit Φ.toBlocks₁₂)
    (hX : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)) :
    Φ.toBlocks₂₂ * Φ.toBlocks₁₂⁻¹ - brockettLFT Φ Y =
      (Φ.toBlocks₁₂ᵀ)⁻¹ * (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)⁻¹ := by
  set X := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y; set Z := Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y
  have hsym22 : Φ.toBlocks₂₂ * Φ.toBlocks₁₂⁻¹ = Φ.toBlocks₁₂ᵀ⁻¹ * Φ.toBlocks₂₂ᵀ := by
    simpa only [transpose_mul, transpose_nonsing_inv] using
      (symplecticGroup_toBlocks₂₂_mul_toBlocks₁₂_inv_isSymm hΦ h12).eq.symm
  have h22_12 : Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₂ = Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₂ := by
    simpa only [transpose_mul, transpose_transpose] using
      (symplecticGroup_toBlocks₁₂_transpose_mul_toBlocks₂₂_isSymm hΦ).eq
  have hmid : Φ.toBlocks₂₂ᵀ * X - Φ.toBlocks₁₂ᵀ * Z = 1 := by
    calc Φ.toBlocks₂₂ᵀ * (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y) -
            Φ.toBlocks₁₂ᵀ * (Φ.toBlocks₂₁ + Φ.toBlocks₂₂ * Y)
        = (Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₁ - Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₁) +
            (Φ.toBlocks₂₂ᵀ * Φ.toBlocks₁₂ - Φ.toBlocks₁₂ᵀ * Φ.toBlocks₂₂) * Y := by
              rw [mul_add, mul_add, sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]; abel
      _ = 1 := by
            rw [symplecticGroup_toBlocks₂₂_transpose_mul_toBlocks₁₁_sub hΦ, h22_12, sub_self,
              Matrix.zero_mul, add_zero]
  have h1 : Φ.toBlocks₁₂ᵀ⁻¹ * (Φ.toBlocks₂₂ᵀ * X) * X⁻¹ = Φ.toBlocks₁₂ᵀ⁻¹ * Φ.toBlocks₂₂ᵀ := by
    rw [Matrix.mul_assoc Φ.toBlocks₁₂ᵀ⁻¹, Matrix.mul_assoc Φ.toBlocks₂₂ᵀ,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det X).1 hX), Matrix.mul_one]
  have h2 : Φ.toBlocks₁₂ᵀ⁻¹ * (Φ.toBlocks₁₂ᵀ * Z) * X⁻¹ = Z * X⁻¹ := by
    rw [← Matrix.mul_assoc Φ.toBlocks₁₂ᵀ⁻¹,
      nonsing_inv_mul _ (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).1 h12),
      Matrix.one_mul]
  rw [hsym22, brockettLFT_def, ← h1, ← h2, ← sub_mul, ← mul_sub, hmid, Matrix.mul_one]

end BrockettLFTAlgebra

/-! ### Real Matrix Analysis under `Matrix.Norms.Operator` -/

section RealMatrixAnalysis

attribute [local instance] Matrix.linftyOpTopologicalSpace

section Helpers

private noncomputable def evalMatrixCLM {n m : Type*} [Fintype n] [Fintype m] (i : n) (j : m) :
    Matrix n m ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      Matrix n m ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def quadFormCLM {n : Type*} [Fintype n] (v : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  ({ toFun := fun A ↦ v ⬝ᵥ (A *ᵥ v)
     map_add' := fun A B ↦ by simp only [add_mulVec, dotProduct_add]
     map_smul' := fun c A ↦ by
       simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, RingHom.id_apply] } :
      Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private theorem eq_sum_smul_single {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (M : Matrix n m ℝ) :
    M = ∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ) := by
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single M

private theorem continuous_finset_sum' {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem hasDerivWithinAt_matrix_iff {n m : Type*} [Fintype n] [Fintype m]
    {X : ℝ → Matrix n m ℝ} {X' : Matrix n m ℝ} {I : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' I t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) I t := by
  classical
  refine ⟨fun h i j ↦ (evalMatrixCLM i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) I t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  rwa [show (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ)) = X from
    funext fun s ↦ (eq_sum_smul_single (X s)).symm, ← eq_sum_smul_single X'] at hd

private theorem hasDerivAt_matrix_iff {n m : Type*} [Fintype n] [Fintype m]
    {X : ℝ → Matrix n m ℝ} {X' : Matrix n m ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔ ∀ i j, HasDerivAt (fun s ↦ X s i j) (X' i j) t := by
  simp only [← hasDerivWithinAt_univ, hasDerivWithinAt_matrix_iff]

private theorem hasDerivWithinAt_transpose {n m : Type*} [Fintype n] [Fintype m]
    {X : ℝ → Matrix n m ℝ} {X' : Matrix n m ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' I t) : HasDerivWithinAt (fun s ↦ (X s)ᵀ) X'ᵀ I t :=
  hasDerivWithinAt_matrix_iff.2 fun i j ↦ hasDerivWithinAt_matrix_iff.1 hX j i

private theorem hasDerivAt_transpose {n m : Type*} [Fintype n] [Fintype m]
    {X : ℝ → Matrix n m ℝ} {X' : Matrix n m ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ (X s)ᵀ) X'ᵀ t :=
  hasDerivAt_matrix_iff.2 fun i j ↦ hasDerivAt_matrix_iff.1 hX j i

private theorem hasDerivAt_matrix_mulVec {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} {A' : Matrix n m ℝ} {v : ℝ → m → ℝ} {v' : m → ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ A s *ᵥ v s) (A' *ᵥ v t + A t *ᵥ v') t := by
  rw [hasDerivAt_pi]; intro i
  simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_matrix_iff.1 hA i j).fun_mul (hasDerivAt_pi.1 hv j)

private theorem hasDerivAt_dotProduct {n : Type*} [Fintype n]
    {u v : ℝ → n → ℝ} {u' v' : n → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.1 hu i).fun_mul (hasDerivAt_pi.1 hv i)

private theorem isConst_on_Icc_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f 0 t) {t : ℝ} (ht : t ∈ Icc a b) : f t = f a := by
  have hsub : uIcc a t ⊆ Icc a b := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun _ ↦ (0 : E))
    (fun x hx ↦ hf x (hsub hx)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint; exact sub_eq_zero.1 hint.symm

private theorem continuous_matrix_entry {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} (hA : Continuous A) (i : n) (j : m) : Continuous (fun t ↦ A t i j) :=
  (evalMatrixCLM i j).continuous.comp hA

private theorem continuous_of_entries {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} (hA : ∀ i j, Continuous (fun t ↦ A t i j)) : Continuous A := by
  classical
  rw [show A = fun t ↦ ∑ i, ∑ j, A t i j • Matrix.single i j (1 : ℝ) from
    funext fun t ↦ eq_sum_smul_single (A t)]
  exact continuous_finset_sum' _ fun i _ ↦ continuous_finset_sum' _ fun j _ ↦
    (hA i j).smul continuous_const

private theorem continuous_matrix_mul_op {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    {A : ℝ → Matrix n m ℝ} {B : ℝ → Matrix m p ℝ} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun t ↦ A t * B t) :=
  continuous_of_entries fun i j ↦ continuous_finset_sum' _ fun k _ ↦
    (continuous_matrix_entry hA i k).mul (continuous_matrix_entry hB k j)

private theorem continuous_matrix_transpose_op {n m : Type*} [Fintype n] [Fintype m]
    {A : ℝ → Matrix n m ℝ} (hA : Continuous A) : Continuous (fun t ↦ (A t)ᵀ) :=
  continuous_of_entries fun i j ↦ continuous_matrix_entry hA j i

private theorem continuous_quad_form {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {v : ℝ → n → ℝ} (hM : Continuous M) (hv : Continuous v) :
    Continuous (fun t ↦ v t ⬝ᵥ (M t *ᵥ v t)) :=
  continuous_finset_sum' _ fun i _ ↦ ((continuous_apply i).comp hv).mul
    (continuous_finset_sum' _ fun j _ ↦ (continuous_matrix_entry hM i j).mul
      ((continuous_apply j).comp hv))

private theorem continuous_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {R : ℝ → Matrix n n ℝ} (hR : Continuous R) (hRu : ∀ t, IsUnit (R t)) :
    Continuous (fun t ↦ (R t)⁻¹) := by
  rw [show (fun t ↦ (R t)⁻¹) = Ring.inverse ∘ R from
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse (R s)]
  exact continuous_iff_continuousAt.2 fun t ↦
    ((hRu t).unit_spec ▸ NormedRing.inverse_continuousAt (hRu t).unit).comp hR.continuousAt

private theorem continuous_hamiltonianBlock {n : Type*} [Fintype n]
    {A S Q : ℝ → Matrix n n ℝ} (hA : Continuous A) (hS : Continuous S) (hQ : Continuous Q) :
    Continuous (fun t ↦ hamiltonianBlock (A t) (S t) (Q t)) := by
  refine continuous_of_entries fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · simpa only [hamiltonianBlock_def, fromBlocks_apply₁₁] using continuous_matrix_entry hA i j
  · simpa only [hamiltonianBlock_def, fromBlocks_apply₁₂, Matrix.neg_apply, Function.comp_def] using
      continuous_neg.comp (continuous_matrix_entry hS i j)
  · simpa only [hamiltonianBlock_def, fromBlocks_apply₂₁, Matrix.neg_apply, Function.comp_def] using
      continuous_neg.comp (continuous_matrix_entry hQ i j)
  · simpa only [hamiltonianBlock_def, fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.transpose_apply,
      Function.comp_def] using continuous_neg.comp (continuous_matrix_entry hA j i)

private theorem hasDerivAt_symplectic_form_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ} (hM : Continuous M) {s : ℝ}
    (hHs : IsHamiltonianGenerator (M s)) :
    HasDerivAt (fun τ ↦ (TauCeti.dysonSeriesLeft M τ)ᵀ * Matrix.J n ℝ *
      TauCeti.dysonSeriesLeft M τ) 0 s := by
  have hΦ := TauCeti.hasDerivAt_dysonSeriesLeft hM s
  refine (((hasDerivAt_transpose hΦ).mul_const (Matrix.J n ℝ)).mul hΦ).congr_deriv ?_
  calc (M s * TauCeti.dysonSeriesLeft M s)ᵀ * Matrix.J n ℝ * TauCeti.dysonSeriesLeft M s +
          (TauCeti.dysonSeriesLeft M s)ᵀ * Matrix.J n ℝ * (M s * TauCeti.dysonSeriesLeft M s)
      = (TauCeti.dysonSeriesLeft M s)ᵀ * ((M s)ᵀ * Matrix.J n ℝ + Matrix.J n ℝ * M s) *
          TauCeti.dysonSeriesLeft M s := by
            rw [transpose_mul, mul_add, add_mul]; simp only [Matrix.mul_assoc]
    _ = 0 := by rw [(isHamiltonianGenerator_iff _).1 hHs, Matrix.mul_zero, Matrix.zero_mul]

private theorem hasDerivAt_hamiltonian_blocks {n : Type*} [Fintype n] [DecidableEq n]
    {A S Q : ℝ → Matrix n n ℝ}
    (hM : Continuous (fun s ↦ hamiltonianBlock (A s) (S s) (Q s))) (t : ℝ) :
    let Φ := TauCeti.dysonSeriesLeft (fun s ↦ hamiltonianBlock (A s) (S s) (Q s))
    HasDerivAt (fun s ↦ (Φ s).toBlocks₁₁) (A t * (Φ t).toBlocks₁₁ - S t * (Φ t).toBlocks₂₁) t ∧
    HasDerivAt (fun s ↦ (Φ s).toBlocks₁₂) (A t * (Φ t).toBlocks₁₂ - S t * (Φ t).toBlocks₂₂) t ∧
    HasDerivAt (fun s ↦ (Φ s).toBlocks₂₁) (-Q t * (Φ t).toBlocks₁₁ - (A t)ᵀ * (Φ t).toBlocks₂₁) t ∧
    HasDerivAt (fun s ↦ (Φ s).toBlocks₂₂) (-Q t * (Φ t).toBlocks₁₂ - (A t)ᵀ * (Φ t).toBlocks₂₂) t :=
by
  let Φ := TauCeti.dysonSeriesLeft (fun s ↦ hamiltonianBlock (A s) (S s) (Q s))
  have hΦ : HasDerivAt Φ (hamiltonianBlock (A t) (S t) (Q t) * Φ t) t :=
    TauCeti.hasDerivAt_dysonSeriesLeft hM t
  have hmul : hamiltonianBlock (A t) (S t) (Q t) * Φ t = Matrix.fromBlocks
      (A t * (Φ t).toBlocks₁₁ - S t * (Φ t).toBlocks₂₁)
      (A t * (Φ t).toBlocks₁₂ - S t * (Φ t).toBlocks₂₂)
      (-Q t * (Φ t).toBlocks₁₁ - (A t)ᵀ * (Φ t).toBlocks₂₁)
      (-Q t * (Φ t).toBlocks₁₂ - (A t)ᵀ * (Φ t).toBlocks₂₂) := by
    nth_rw 1 [← (Φ t).fromBlocks_toBlocks]
    simp only [hamiltonianBlock_def, fromBlocks_multiply, neg_mul, sub_eq_add_neg]
  refine ⟨hasDerivAt_matrix_iff.2 fun i j ↦ ?_, hasDerivAt_matrix_iff.2 fun i j ↦ ?_,
    hasDerivAt_matrix_iff.2 fun i j ↦ ?_, hasDerivAt_matrix_iff.2 fun i j ↦ ?_⟩
  · simpa only [toBlocks₁₁, of_apply, hmul, fromBlocks_apply₁₁] using
      hasDerivAt_matrix_iff.1 hΦ (Sum.inl i) (Sum.inl j)
  · simpa only [toBlocks₁₂, of_apply, hmul, fromBlocks_apply₁₂] using
      hasDerivAt_matrix_iff.1 hΦ (Sum.inl i) (Sum.inr j)
  · simpa only [toBlocks₂₁, of_apply, hmul, fromBlocks_apply₂₁] using
      hasDerivAt_matrix_iff.1 hΦ (Sum.inr i) (Sum.inl j)
  · simpa only [toBlocks₂₂, of_apply, hmul, fromBlocks_apply₂₂] using
      hasDerivAt_matrix_iff.1 hΦ (Sum.inr i) (Sum.inr j)

end Helpers

/-! ### Symplectic Dyson Propagators -/

section SymplecticPropagators

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Symplecticity of the left Dyson propagator on `[0, 1]`.** -/
theorem dysonSeriesLeft_mem_symplecticGroup_Icc {M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : Continuous M) (hH : ∀ t ∈ Icc (0 : ℝ) 1, IsHamiltonianGenerator (M t))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : TauCeti.dysonSeriesLeft M t ∈ symplecticGroup n ℝ := by
  rw [SymplecticGroup.mem_iff']
  simpa only [TauCeti.dysonSeriesLeft_zero, transpose_one, Matrix.one_mul, Matrix.mul_one] using
    isConst_on_Icc_of_hasDerivAt_zero (fun s hs ↦ hasDerivAt_symplectic_form_zero hM (hH s hs)) ht

/-- **Symplecticity of the left Dyson propagator on `ℝ`.** -/
theorem dysonSeriesLeft_mem_symplecticGroup {M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : Continuous M) (hH : ∀ t, IsHamiltonianGenerator (M t)) (t : ℝ) :
    TauCeti.dysonSeriesLeft M t ∈ symplecticGroup n ℝ := by
  rw [SymplecticGroup.mem_iff']
  have hd := fun s ↦ hasDerivAt_symplectic_form_zero hM (hH s)
  simpa only [TauCeti.dysonSeriesLeft_zero, transpose_one, Matrix.one_mul, Matrix.mul_one] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- **Symplecticity of the two-parameter Hamiltonian propagator on `ℝ`.** -/
theorem linearPropagator_mem_symplecticGroup {M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : Continuous M) (hH : ∀ t, IsHamiltonianGenerator (M t)) (t s : ℝ) :
    TauCeti.linearPropagator M t s ∈ symplecticGroup n ℝ := by
  have hs := dysonSeriesLeft_mem_symplecticGroup hM hH s
  have hinv : TauCeti.dysonSeries (-M) s = (TauCeti.dysonSeriesLeft M s)⁻¹ :=
    (Matrix.inv_eq_left_inv (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hM s)).symm
  rw [TauCeti.linearPropagator_def, hinv]
  exact (symplecticGroup n ℝ).mul_mem (dysonSeriesLeft_mem_symplecticGroup hM hH t) <|
    SymplecticGroup.coe_inv' (⟨TauCeti.dysonSeriesLeft M s, hs⟩ : symplecticGroup n ℝ) ▸
      (⟨TauCeti.dysonSeriesLeft M s, hs⟩ : symplecticGroup n ℝ)⁻¹.2

/-- Every left Dyson propagator generated by a continuous Hamiltonian matrix path has det `1`. -/
theorem det_dysonSeriesLeft_of_isHamiltonianGenerator {M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ}
    (hM : Continuous M) (hH : ∀ t, IsHamiltonianGenerator (M t)) (t : ℝ) :
    (TauCeti.dysonSeriesLeft M t).det = 1 :=
  SymplecticGroup.det_eq_one (dysonSeriesLeft_mem_symplecticGroup hM hH t)

end SymplecticPropagators

/-! ### Brockett Fréchet Derivative, Matrix Riccati ODEs, and Lyapunov--Riccati Duality -/

section BrockettCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Fréchet derivative of Brockett's LFT** at any symmetric `Y` with invertible `Φ₁₁ + Φ₁₂ * Y`
and symplectic `Φ`. -/
theorem hasFDerivAt_brockettLFT {Φ : Matrix (n ⊕ n) (n ⊕ n) ℝ} {Y : Matrix n n ℝ}
    (hΦ : Φ ∈ symplecticGroup n ℝ) (hY : Y.IsSymm)
    (hX : IsUnit (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)) :
    HasFDerivAt (brockettLFT Φ)
      (ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ)
        ((Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)ᵀ)⁻¹ (Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y)⁻¹) Y := by
  set X := Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y
  set L := ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) Xᵀ⁻¹ X⁻¹
  let g : Matrix n n ℝ → Matrix n n ℝ := fun Y' ↦ Φ.toBlocks₁₁ + Φ.toBlocks₁₂ * Y'
  have hg_cont : Continuous g := continuous_const.add (continuous_const.mul continuous_id)
  have hg_unit : ∀ᶠ Y' in 𝓝 Y, IsUnit (g Y') := (Units.isOpen.preimage hg_cont).mem_nhds hX
  have hshift : Filter.Tendsto (fun Δ : Matrix n n ℝ ↦ Y + Δ) (𝓝 0) (𝓝 Y) := by
    have hc : Continuous (fun Δ : Matrix n n ℝ ↦ Y + Δ) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto
  have hinv_tendsto : Filter.Tendsto (fun Y' ↦ (g Y')⁻¹ - X⁻¹) (𝓝 Y) (𝓝 0) := by
    have hinv_at : ContinuousAt Ring.inverse X :=
      hX.unit_spec ▸ NormedRing.inverse_continuousAt hX.unit
    have hcont : ContinuousAt (fun Y' ↦ Ring.inverse (g Y')) Y :=
      (show ContinuousAt Ring.inverse (g Y) from hinv_at).comp hg_cont.continuousAt
    have h1 : Filter.Tendsto (fun Y' ↦ (g Y')⁻¹) (𝓝 Y) (𝓝 X⁻¹) := by
      simpa only [← Matrix.nonsing_inv_eq_ringInverse,
        show Ring.inverse (g Y) = X⁻¹ from (Matrix.nonsing_inv_eq_ringInverse X).symm]
        using hcont.tendsto
    simpa only [sub_self] using h1.sub (tendsto_const_nhds (x := X⁻¹))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro c hc
  have hnorm_tendsto : Filter.Tendsto (fun Δ ↦ ‖Xᵀ⁻¹‖ * ‖(g (Y + Δ))⁻¹ - X⁻¹‖) (𝓝 0) (𝓝 0) := by
    have hcomp : Filter.Tendsto (fun Δ ↦ ‖(g (Y + Δ))⁻¹ - X⁻¹‖) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using (hinv_tendsto.comp hshift).norm
    simpa only [mul_zero] using (tendsto_const_nhds (x := ‖Xᵀ⁻¹‖)).mul hcomp
  filter_upwards [hshift.eventually hg_unit, hnorm_tendsto.eventually (Iio_mem_nhds hc)]
    with Δ hΔu hΔc
  have hdiff : brockettLFT Φ (Y + Δ) - brockettLFT Φ Y - L Δ =
      Xᵀ⁻¹ * Δ * ((g (Y + Δ))⁻¹ - X⁻¹) := by
    rw [brockettLFT_sub_eq_of_isSymm_left hΦ hY hX hΔu, add_sub_cancel_left]
    change Xᵀ⁻¹ * Δ * (g (Y + Δ))⁻¹ - Xᵀ⁻¹ * Δ * X⁻¹ = _; rw [mul_sub]
  rw [hdiff]
  calc ‖Xᵀ⁻¹ * Δ * ((g (Y + Δ))⁻¹ - X⁻¹)‖
      ≤ ‖Xᵀ⁻¹ * Δ‖ * ‖(g (Y + Δ))⁻¹ - X⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖Xᵀ⁻¹‖ * ‖Δ‖) * ‖(g (Y + Δ))⁻¹ - X⁻¹‖ := by gcongr; exact norm_mul_le _ _
    _ = (‖Xᵀ⁻¹‖ * ‖(g (Y + Δ))⁻¹ - X⁻¹‖) * ‖Δ‖ := by ring
    _ ≤ c * ‖Δ‖ := by gcongr

/-- **Derivative of matrix inversion**: `(X⁻¹)'(t) = -(X t)⁻¹ * X' * (X t)⁻¹`. -/
theorem hasDerivWithinAt_inv {X : ℝ → Matrix n n ℝ} {X' : Matrix n n ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X X' I t) (hXu : IsUnit (X t)) :
    HasDerivWithinAt (fun s ↦ (X s)⁻¹) (-(X t)⁻¹ * X' * (X t)⁻¹) I t := by
  rw [show (fun s ↦ (X s)⁻¹) = Ring.inverse ∘ X from
    funext fun s ↦ Matrix.nonsing_inv_eq_ringInverse (X s)]
  obtain ⟨u, hu⟩ := hXu
  have hF : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℝ) (↑u⁻¹) (↑u⁻¹)) (X t) :=
    hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u
  have hval : ((u⁻¹ : (Matrix n n ℝ)ˣ) : Matrix n n ℝ) = (X t)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  refine (hF.comp_hasDerivWithinAt t hX).congr_deriv ?_
  simp only [FunLike.coe_neg, Pi.neg_apply, ContinuousLinearMap.mulLeftRight_apply, hval, neg_mul]

/-- **Primal matrix Riccati ODE**: if `X' = A X - S Y`, `Y' = -Q X - Aᵀ Y`, and `IsUnit (X t)`,
then `P s := Y s * (X s)⁻¹` satisfies `P' = -(Aᵀ P + P A - P S P + Q)`. -/
theorem hasDerivWithinAt_brockettLFT_riccati {X Y A S Q : ℝ → Matrix n n ℝ} {I : Set ℝ} {t : ℝ}
    (hX : HasDerivWithinAt X (A t * X t - S t * Y t) I t)
    (hY : HasDerivWithinAt Y (-Q t * X t - (A t)ᵀ * Y t) I t)
    (hXu : IsUnit (X t)) :
    HasDerivWithinAt (fun s ↦ Y s * (X s)⁻¹)
      (-((A t)ᵀ * (Y t * (X t)⁻¹) + (Y t * (X t)⁻¹) * A t -
        (Y t * (X t)⁻¹) * S t * (Y t * (X t)⁻¹) + Q t)) I t := by
  have hXd : IsUnit (X t).det := (isUnit_iff_isUnit_det _).1 hXu
  refine (hY.mul (hasDerivWithinAt_inv hX hXu)).congr_deriv ?_
  calc (-Q t * X t - (A t)ᵀ * Y t) * (X t)⁻¹ + Y t * (-(X t)⁻¹ * (A t * X t - S t * Y t) * (X t)⁻¹)
      = -Q t * (X t * (X t)⁻¹) - (A t)ᵀ * (Y t * (X t)⁻¹) -
          (Y t * (X t)⁻¹) * (A t * (X t * (X t)⁻¹)) + (Y t * (X t)⁻¹) * S t * (Y t * (X t)⁻¹) := by
            simp only [sub_mul, mul_sub, neg_mul, mul_neg, Matrix.mul_assoc]; abel
    _ = -((A t)ᵀ * (Y t * (X t)⁻¹) + (Y t * (X t)⁻¹) * A t -
          (Y t * (X t)⁻¹) * S t * (Y t * (X t)⁻¹) + Q t) := by
            rw [mul_nonsing_inv _ hXd, Matrix.mul_one, Matrix.mul_one]; abel

/-- **Matrix Riccati ODE along a Hamiltonian Dyson propagator**: `s ↦ brockettLFT (Φ s) Y₀` solves
`P' = -(Aᵀ P + P A - P S P + Q)` at every `t` where `Φ₁₁(t) + Φ₁₂(t) Y₀` is invertible. -/
theorem hasDerivAt_brockettLFT_dysonSeriesLeft_riccati {A S Q : ℝ → Matrix n n ℝ}
    (hA : Continuous A) (hS : Continuous S) (hQ : Continuous Q) (Y₀ : Matrix n n ℝ) {t : ℝ}
    (hXu : IsUnit ((TauCeti.dysonSeriesLeft
        (fun s ↦ hamiltonianBlock (A s) (S s) (Q s)) t).toBlocks₁₁ +
      (TauCeti.dysonSeriesLeft
        (fun s ↦ hamiltonianBlock (A s) (S s) (Q s)) t).toBlocks₁₂ * Y₀)) :
    let Φ := TauCeti.dysonSeriesLeft (fun τ ↦ hamiltonianBlock (A τ) (S τ) (Q τ))
    HasDerivAt (fun s ↦ brockettLFT (Φ s) Y₀)
      (-((A t)ᵀ * brockettLFT (Φ t) Y₀ + brockettLFT (Φ t) Y₀ * A t -
        brockettLFT (Φ t) Y₀ * S t * brockettLFT (Φ t) Y₀ + Q t)) t := by
  dsimp only
  let Φ := TauCeti.dysonSeriesLeft (fun τ ↦ hamiltonianBlock (A τ) (S τ) (Q τ))
  let X : ℝ → Matrix n n ℝ := fun s ↦ (Φ s).toBlocks₁₁ + (Φ s).toBlocks₁₂ * Y₀
  let Y : ℝ → Matrix n n ℝ := fun s ↦ (Φ s).toBlocks₂₁ + (Φ s).toBlocks₂₂ * Y₀
  obtain ⟨h11, h12, h21, h22⟩ :=
    hasDerivAt_hamiltonian_blocks (continuous_hamiltonianBlock hA hS hQ) t
  have hX : HasDerivAt X (A t * X t - S t * Y t) t := (h11.add (h12.mul_const Y₀)).congr_deriv (by
    dsimp only [X, Y]; simp only [mul_add, sub_mul, Matrix.mul_assoc]; abel)
  have hY : HasDerivAt Y (-Q t * X t - (A t)ᵀ * Y t) t := (h21.add (h22.mul_const Y₀)).congr_deriv
    (by dsimp only [X, Y]; simp only [mul_add, sub_mul, Matrix.mul_assoc]; abel)
  exact hasDerivWithinAt_univ.1 <| hasDerivWithinAt_brockettLFT_riccati
    (X := X) (Y := Y) (A := A) (S := S) (Q := Q) hX.hasDerivWithinAt hY.hasDerivWithinAt hXu

/-- **Dual LFT Riccati ODE**: for `H s := -((Xh s)ᵀ)⁻¹ * (Yh s)ᵀ` with `Xh' = A Xh - S Yh`,
`Yh' = -Qh Xh - Aᵀ Yh`, `IsUnit (Xh t)`, and symmetric `S t, Qh t`,
`H' = -(Aᵀ H + H A + H S H - Qh)`. -/
theorem hasDerivWithinAt_dualLFT_riccati {Xh Yh A S Qh : ℝ → Matrix n n ℝ} {I : Set ℝ} {t : ℝ}
    (hXh : HasDerivWithinAt Xh (A t * Xh t - S t * Yh t) I t)
    (hYh : HasDerivWithinAt Yh (-Qh t * Xh t - (A t)ᵀ * Yh t) I t)
    (hXhu : IsUnit (Xh t)) (hS : (S t).IsSymm) (hQh : (Qh t).IsSymm) :
    HasDerivWithinAt (fun s ↦ -((Xh s)ᵀ)⁻¹ * (Yh s)ᵀ)
      (-((A t)ᵀ * (-((Xh t)ᵀ)⁻¹ * (Yh t)ᵀ) + (-((Xh t)ᵀ)⁻¹ * (Yh t)ᵀ) * A t +
        (-((Xh t)ᵀ)⁻¹ * (Yh t)ᵀ) * S t * (-((Xh t)ᵀ)⁻¹ * (Yh t)ᵀ) - Qh t)) I t := by
  have hXhTu : IsUnit (Xh t)ᵀ := (Matrix.isUnit_transpose (Xh t)).2 hXhu
  have hXhTd : IsUnit (Xh t)ᵀ.det := (isUnit_iff_isUnit_det _).1 hXhTu
  have hU : HasDerivWithinAt (fun s ↦ (Xh s)ᵀ) ((Xh t)ᵀ * (A t)ᵀ - (Yh t)ᵀ * S t) I t :=
    (hasDerivWithinAt_transpose hXh).congr_deriv (by
      rw [transpose_sub, transpose_mul, transpose_mul, hS.eq])
  have hV : HasDerivWithinAt (fun s ↦ (Yh s)ᵀ) (-(Xh t)ᵀ * Qh t - (Yh t)ᵀ * A t) I t :=
    (hasDerivWithinAt_transpose hYh).congr_deriv (by
      rw [transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose,
        hQh.eq, mul_neg, neg_mul])
  refine ((hasDerivWithinAt_inv hU hXhTu).neg.mul hV).congr_deriv ?_
  set U := (Xh t)ᵀ; set V := (Yh t)ᵀ; set H := -U⁻¹ * V
  calc -(-U⁻¹ * (U * (A t)ᵀ - V * S t) * U⁻¹) * V + (-U⁻¹) * (-U * Qh t - V * A t)
      = (U⁻¹ * U) * (A t)ᵀ * (U⁻¹ * V) - (U⁻¹ * V) * S t * (U⁻¹ * V) +
          (U⁻¹ * U) * Qh t + (U⁻¹ * V) * A t := by
            simp only [neg_mul, mul_neg, neg_neg, mul_sub, sub_mul, Matrix.mul_assoc]; abel
    _ = -((A t)ᵀ * H + H * A t + H * S t * H - Qh t) := by
            rw [nonsing_inv_mul _ hXhTd, Matrix.one_mul, Matrix.one_mul]
            simp only [H, neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]; abel

/-- **General Lyapunov--Riccati inverse-difference derivative.** -/
theorem hasDerivWithinAt_lyapunov_inv_sub {Sigma P : ℝ → Matrix n n ℝ}
    {A_cl D P' : Matrix n n ℝ} {I : Set ℝ} {t : ℝ}
    (hSigma : HasDerivWithinAt Sigma (A_cl * Sigma t + Sigma t * A_clᵀ + D) I t)
    (hSigmau : IsUnit (Sigma t)) (hP : HasDerivWithinAt P P' I t) :
    HasDerivWithinAt (fun s ↦ (Sigma s)⁻¹ - P s)
      (-((Sigma t)⁻¹ * A_cl + A_clᵀ * (Sigma t)⁻¹ + (Sigma t)⁻¹ * D * (Sigma t)⁻¹) - P') I t := by
  have hSigmad : IsUnit (Sigma t).det := (isUnit_iff_isUnit_det _).1 hSigmau
  refine ((hasDerivWithinAt_inv hSigma hSigmau).sub hP).congr_deriv ?_
  calc -(Sigma t)⁻¹ * (A_cl * Sigma t + Sigma t * A_clᵀ + D) * (Sigma t)⁻¹ - P'
      = -((Sigma t)⁻¹ * A_cl * (Sigma t * (Sigma t)⁻¹) +
          ((Sigma t)⁻¹ * Sigma t) * A_clᵀ * (Sigma t)⁻¹ + (Sigma t)⁻¹ * D * (Sigma t)⁻¹) - P' := by
            simp only [mul_add, add_mul, neg_mul, Matrix.mul_assoc]; abel
    _ = -((Sigma t)⁻¹ * A_cl + A_clᵀ * (Sigma t)⁻¹ + (Sigma t)⁻¹ * D * (Sigma t)⁻¹) - P' := by
            rw [mul_nonsing_inv _ hSigmad, nonsing_inv_mul _ hSigmad, Matrix.mul_one,
              Matrix.one_mul]

/-- **Closed-loop Lyapunov--Riccati duality**: for `H := Sigma⁻¹ - P`,
`H' = -(Aᵀ H + H A + H S H - Q)`. -/
theorem hasDerivWithinAt_lyapunov_inv_sub_riccati {Sigma P : ℝ → Matrix n n ℝ}
    {A S Q : Matrix n n ℝ} {I : Set ℝ} {t : ℝ}
    (hSigma : HasDerivWithinAt Sigma ((A - S * P t) * Sigma t + Sigma t * (A - S * P t)ᵀ + S) I t)
    (hSigmau : IsUnit (Sigma t))
    (hP : HasDerivWithinAt P (-(Aᵀ * P t + P t * A - P t * S * P t + Q)) I t)
    (hS : S.IsSymm) (hPs : (P t).IsSymm) :
    HasDerivWithinAt (fun s ↦ (Sigma s)⁻¹ - P s)
      (-(Aᵀ * ((Sigma t)⁻¹ - P t) + ((Sigma t)⁻¹ - P t) * A +
        ((Sigma t)⁻¹ - P t) * S * ((Sigma t)⁻¹ - P t) - Q)) I t := by
  refine (hasDerivWithinAt_lyapunov_inv_sub hSigma hSigmau hP).congr_deriv ?_
  set H := (Sigma t)⁻¹ - P t
  have hinv : (Sigma t)⁻¹ = H + P t := by simp only [H, sub_add_cancel]
  have hAclT : (A - S * P t)ᵀ = Aᵀ - P t * S := by rw [transpose_sub, transpose_mul, hPs.eq, hS.eq]
  rw [hAclT, hinv]; simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_assoc]; abel

end BrockettCalculus

/-! ### Controllability Gramian and Chen--Georgiou--Pavon Non-Escape Theorems -/

section ControllabilityGramian
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The **finite-horizon time-varying controllability Gramian** of `(A, B)` on `[t₀, t₁]`. -/
noncomputable def timeVaryingControllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t₀ t₁ : ℝ) : Matrix n n ℝ :=
  ∫ s in t₀..t₁,
    TauCeti.linearPropagator A t₁ s * B s * (B s)ᵀ * (TauCeti.linearPropagator A t₁ s)ᵀ

/-- Unfolded integral formula for `Matrix.timeVaryingControllabilityGramian`. -/
theorem timeVaryingControllabilityGramian_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t₀ t₁ : ℝ) :
    timeVaryingControllabilityGramian A B t₀ t₁ = ∫ s in t₀..t₁,
      TauCeti.linearPropagator A t₁ s * B s * (B s)ᵀ * (TauCeti.linearPropagator A t₁ s)ᵀ := by rfl

@[simp] theorem timeVaryingControllabilityGramian_self (A : ℝ → Matrix n n ℝ)
    (B : ℝ → Matrix n m ℝ) (t : ℝ) :
    timeVaryingControllabilityGramian A B t t = 0 := by
  rw [timeVaryingControllabilityGramian_def, intervalIntegral.integral_same]

/-- The time-varying controllability Gramian is symmetric for all `A, B, t₀, t₁`. -/
theorem isSymm_timeVaryingControllabilityGramian (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ)
    (t₀ t₁ : ℝ) :
    (timeVaryingControllabilityGramian A B t₀ t₁).IsSymm := by
  set f : ℝ → Matrix n n ℝ := fun s ↦
    TauCeti.linearPropagator A t₁ s * B s * (B s)ᵀ * (TauCeti.linearPropagator A t₁ s)ᵀ
  have hfT : ∀ s, (f s)ᵀ = f s := fun s ↦ by
    simp only [f, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [Matrix.IsSymm, timeVaryingControllabilityGramian_def]
  by_cases hint : IntervalIntegrable f MeasureTheory.volume t₀ t₁
  · ext i j
    change evalMatrixCLM j i (∫ s in t₀..t₁, f s) = evalMatrixCLM i j (∫ s in t₀..t₁, f s)
    rw [← (evalMatrixCLM j i).intervalIntegral_comp_comm hint,
      ← (evalMatrixCLM i j).intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change f s j i = f s i j; exact congrFun (congrFun (hfT s) i) j
  · rw [intervalIntegral.integral_undef hint, transpose_zero]

/-- Quadratic-form integral identity for `Matrix.timeVaryingControllabilityGramian`. -/
theorem dotProduct_timeVaryingControllabilityGramian_mulVec {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} (hA : Continuous A) (hB : Continuous B) (t₀ t₁ : ℝ) (v : n → ℝ) :
    v ⬝ᵥ (timeVaryingControllabilityGramian A B t₀ t₁ *ᵥ v) =
      ∫ s in t₀..t₁, ((B s)ᵀ *ᵥ ((TauCeti.linearPropagator A t₁ s)ᵀ *ᵥ v)) ⬝ᵥ
        ((B s)ᵀ *ᵥ ((TauCeti.linearPropagator A t₁ s)ᵀ *ᵥ v)) := by
  have hΦ_cont : Continuous (fun s ↦ TauCeti.linearPropagator A t₁ s) :=
    (TauCeti.continuous_linearPropagator hA).comp (continuous_const.prodMk continuous_id)
  have hf_cont : Continuous (fun s ↦
      TauCeti.linearPropagator A t₁ s * B s * (B s)ᵀ * (TauCeti.linearPropagator A t₁ s)ᵀ) :=
    continuous_matrix_mul_op (continuous_matrix_mul_op (continuous_matrix_mul_op hΦ_cont hB)
      (continuous_matrix_transpose_op hB)) (continuous_matrix_transpose_op hΦ_cont)
  rw [timeVaryingControllabilityGramian_def]
  change quadFormCLM v (∫ s in t₀..t₁, _) = _
  rw [← (quadFormCLM v).intervalIntegral_comp_comm (hf_cont.intervalIntegrable t₀ t₁)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change v ⬝ᵥ ((TauCeti.linearPropagator A t₁ s * B s * (B s)ᵀ *
    (TauCeti.linearPropagator A t₁ s)ᵀ) *ᵥ v) = _
  rw [Matrix.mul_assoc (TauCeti.linearPropagator A t₁ s * B s), ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_mul, ← Matrix.mulVec_mulVec]

/-- For continuous `A, B` and `t₀ ≤ t₁`, `timeVaryingControllabilityGramian A B t₀ t₁` is positive
semidefinite. -/
theorem posSemidef_timeVaryingControllabilityGramian {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} (hA : Continuous A) (hB : Continuous B) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (timeVaryingControllabilityGramian A B t₀ t₁).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact (isSymm_timeVaryingControllabilityGramian A B t₀ t₁).eq, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_timeVaryingControllabilityGramian_mulVec hA hB t₀ t₁ v]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _

/-- Interval congruence of `Matrix.timeVaryingControllabilityGramian` on `Icc t₀ t₁`. -/
theorem timeVaryingControllabilityGramian_congr_Icc {A₁ A₂ : ℝ → Matrix n n ℝ}
    {B₁ B₂ : ℝ → Matrix n m ℝ} (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) {t₀ t₁ : ℝ}
    (ht : t₀ ≤ t₁) (hAeq : Set.EqOn A₁ A₂ (Icc t₀ t₁)) (hBeq : Set.EqOn B₁ B₂ (Icc t₀ t₁)) :
    timeVaryingControllabilityGramian A₁ B₁ t₀ t₁ =
      timeVaryingControllabilityGramian A₂ B₂ t₀ t₁ := by
  rw [timeVaryingControllabilityGramian_def, timeVaryingControllabilityGramian_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  have hprop : TauCeti.linearPropagator A₁ t₁ s = TauCeti.linearPropagator A₂ t₁ s := by
    let g : ℝ → Matrix n n ℝ := fun τ ↦
      TauCeti.linearPropagator A₁ t₁ τ * TauCeti.linearPropagator A₂ τ s
    have hgd : ∀ τ ∈ Icc s t₁, HasDerivAt g 0 τ := fun τ hτ ↦ by
      refine ((TauCeti.hasDerivAt_linearPropagator_right hA₁ t₁ τ).mul
        (TauCeti.hasDerivAt_linearPropagator_left hA₂ τ s)).congr_deriv ?_
      rw [hAeq ⟨hs.1.trans hτ.1, hτ.2⟩, neg_mul, Matrix.mul_assoc, neg_add_cancel]
    have heq := isConst_on_Icc_of_hasDerivAt_zero hgd ⟨hs.2, le_rfl⟩
    simpa only [g, TauCeti.linearPropagator_self hA₁ t₁, TauCeti.linearPropagator_self hA₂ s,
      Matrix.one_mul, Matrix.mul_one] using heq.symm
  rw [hprop, hBeq hs]

end ControllabilityGramian

section ChenGeorgiouPavon

private theorem hasDerivAt_hamiltonian_vec {n : Type*} [Fintype n] [DecidableEq n]
    {A S Q : ℝ → Matrix n n ℝ}
    (hM : Continuous (fun t ↦ hamiltonianBlock (A t) (S t) (Q t))) (v w : n → ℝ) (t : ℝ) :
    let Φ := TauCeti.dysonSeriesLeft (fun s ↦ hamiltonianBlock (A s) (S s) (Q s))
    HasDerivAt (fun s ↦ (Φ s).toBlocks₁₁ *ᵥ v + (Φ s).toBlocks₁₂ *ᵥ w)
      (A t *ᵥ ((Φ t).toBlocks₁₁ *ᵥ v + (Φ t).toBlocks₁₂ *ᵥ w) -
        S t *ᵥ ((Φ t).toBlocks₂₁ *ᵥ v + (Φ t).toBlocks₂₂ *ᵥ w)) t ∧
    HasDerivAt (fun s ↦ (Φ s).toBlocks₂₁ *ᵥ v + (Φ s).toBlocks₂₂ *ᵥ w)
      (-Q t *ᵥ ((Φ t).toBlocks₁₁ *ᵥ v + (Φ t).toBlocks₁₂ *ᵥ w) -
        (A t)ᵀ *ᵥ ((Φ t).toBlocks₂₁ *ᵥ v + (Φ t).toBlocks₂₂ *ᵥ w)) t := by
  obtain ⟨h11, h12, h21, h22⟩ := hasDerivAt_hamiltonian_blocks hM t
  have mulC {X : ℝ → Matrix n n ℝ} {X' : Matrix n n ℝ} (h : HasDerivAt X X' t) (u : n → ℝ) :
      HasDerivAt (fun s ↦ X s *ᵥ u) (X' *ᵥ u) t :=
    (hasDerivAt_matrix_mulVec h (hasDerivAt_const t u)).congr_deriv (by
      rw [Matrix.mulVec_zero, add_zero])
  refine ⟨((mulC h11 v).add (mulC h12 w)).congr_deriv ?_,
    ((mulC h21 v).add (mulC h22 w)).congr_deriv ?_⟩ <;>
    (simp only [sub_mulVec, mulVec_add, Matrix.mulVec_mulVec]; abel)

private theorem dotProduct_mulVec_transpose_eq {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    (u v : n → ℝ) : (M *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (Mᵀ *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem hasDerivAt_hamiltonian_pair_dotProduct {n : Type*} [Fintype n]
    {A S Q : ℝ → Matrix n n ℝ} {x y : ℝ → n → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A t *ᵥ x t - S t *ᵥ y t) t)
    (hy : HasDerivAt y (-Q t *ᵥ x t - (A t)ᵀ *ᵥ y t) t) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ y s) (-(y t ⬝ᵥ (S t *ᵥ y t) + x t ⬝ᵥ (Q t *ᵥ x t))) t := by
  refine (hasDerivAt_dotProduct hx hy).congr_deriv ?_
  rw [sub_dotProduct, dotProduct_sub, neg_mulVec, dotProduct_neg,
    dotProduct_mulVec_transpose_eq (A t), dotProduct_comm (S t *ᵥ y t)]; ring

private theorem hasDerivAt_hamiltonian_symplectic_wronskian {n : Type*} [Fintype n]
    {A S Q : ℝ → Matrix n n ℝ} {x y z p : ℝ → n → ℝ} {t : ℝ}
    (hS : (S t).IsSymm) (hQ : (Q t).IsSymm)
    (hx : HasDerivAt x (A t *ᵥ x t - S t *ᵥ y t) t)
    (hy : HasDerivAt y (-Q t *ᵥ x t - (A t)ᵀ *ᵥ y t) t)
    (hz : HasDerivAt z (A t *ᵥ z t - S t *ᵥ p t) t)
    (hp : HasDerivAt p (-Q t *ᵥ z t - (A t)ᵀ *ᵥ p t) t) :
    HasDerivAt (fun s ↦ z s ⬝ᵥ y s - p s ⬝ᵥ x s) 0 t := by
  refine ((hasDerivAt_dotProduct hz hy).sub (hasDerivAt_dotProduct hp hx)).congr_deriv ?_
  rw [sub_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_sub, neg_mulVec, neg_mulVec,
    dotProduct_neg, neg_dotProduct, dotProduct_mulVec_transpose_eq (A t),
    dotProduct_mulVec_transpose_eq (A t)ᵀ, transpose_transpose,
    dotProduct_mulVec_transpose_eq (S t), hS.eq, dotProduct_mulVec_transpose_eq (Q t), hQ.eq]; ring

private theorem hamiltonian_energy_nonneg {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {B : Matrix n m ℝ} {R : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (x y : n → ℝ) :
    0 ≤ y ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ y) + x ⬝ᵥ (Q *ᵥ x) := by
  have h1 : 0 ≤ y ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ y) := by
    rw [show y ⬝ᵥ ((B * R⁻¹ * Bᵀ) *ᵥ y) = (Bᵀ *ᵥ y) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ y)) by
      simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]]
    simpa only [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ y)
  exact add_nonneg h1 (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x)

private theorem continuous_controlWeight {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hB : Continuous B) (hR : Continuous R) (hR_unit : ∀ t, IsUnit (R t)) :
    Continuous (fun t ↦ B t * (R t)⁻¹ * (B t)ᵀ) :=
  continuous_matrix_mul_op (continuous_matrix_mul_op hB (continuous_inv_of_isUnit hR hR_unit))
    (continuous_matrix_transpose_op hB)

private theorem hamiltonian_energy_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hQ : Continuous Q) (hB : Continuous B) (hR : Continuous R) (hR_unit : ∀ t, IsUnit (R t))
    (hQ_psd : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc (0 : ℝ) 1, (R t).PosDef)
    {u q : ℝ → n → ℝ} {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hode : ∀ t, HasDerivAt u (A t *ᵥ u t - (B t * (R t)⁻¹ * (B t)ᵀ) *ᵥ q t) t ∧
      HasDerivAt q (-Q t *ᵥ u t - (A t)ᵀ *ᵥ q t) t) :
    u b ⬝ᵥ q b ≤ u a ⬝ᵥ q a := by
  let S : ℝ → Matrix n n ℝ := fun t ↦ B t * (R t)⁻¹ * (B t)ᵀ
  let F : ℝ → ℝ := fun t ↦ q t ⬝ᵥ (S t *ᵥ q t) + u t ⬝ᵥ (Q t *ᵥ u t)
  have hF_c : Continuous F :=
    (continuous_quad_form (continuous_controlWeight hB hR hR_unit)
      (continuous_iff_continuousAt.2 fun t ↦ (hode t).2.continuousAt)).add
      (continuous_quad_form hQ (continuous_iff_continuousAt.2 fun t ↦ (hode t).1.continuousAt))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ u t ⬝ᵥ q t)
    (f' := fun t ↦ -F t)
    (fun t _ ↦ hasDerivAt_hamiltonian_pair_dotProduct (A := A) (S := S) (Q := Q)
      (hode t).1 (hode t).2) (hF_c.neg.intervalIntegrable a b)
  have hnn : 0 ≤ ∫ t in a..b, F t := intervalIntegral.integral_nonneg hab fun t ht ↦
    hamiltonian_energy_nonneg (hQ_psd t ⟨ha0.trans ht.1, ht.2.trans hb1⟩)
      (hR_pd t ⟨ha0.trans ht.1, ht.2.trans hb1⟩) (u t) (q t)
  rw [intervalIntegral.integral_neg] at hftc; linarith

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Chen--Georgiou--Pavon invertibility of `Φ₁₂(1)` under controllability.** -/
theorem isUnit_hamiltonianSTM_toBlocks₁₂_of_controllabilityGramian_posDef
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hA : Continuous A) (hQ : Continuous Q) (hB : Continuous B) (hR : Continuous R)
    (hR_unit : ∀ t, IsUnit (R t))
    (hQ_psd : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc (0 : ℝ) 1, (R t).PosDef)
    (hW_pd : (timeVaryingControllabilityGramian A B 0 1).PosDef) :
    IsUnit (TauCeti.dysonSeriesLeft
      (fun t ↦ hamiltonianBlock (A t) (B t * (R t)⁻¹ * (B t)ᵀ) (Q t)) 1).toBlocks₁₂ := by
  let S : ℝ → Matrix n n ℝ := fun t ↦ B t * (R t)⁻¹ * (B t)ᵀ
  have hS_c : Continuous S := continuous_controlWeight hB hR hR_unit
  let M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ hamiltonianBlock (A t) (S t) (Q t)
  have hM : Continuous M := continuous_hamiltonianBlock hA hS_c hQ
  let Φ := TauCeti.dysonSeriesLeft M
  refine Matrix.mulVec_injective_iff_isUnit.1 fun v₁ v₂ hv ↦ ?_
  suffices hker : ∀ v : n → ℝ, (Φ 1).toBlocks₁₂ *ᵥ v = 0 → v = 0 by
    exact sub_eq_zero.1 (hker (v₁ - v₂) (by rw [mulVec_sub, hv, sub_self]))
  intro v hv0
  let x : ℝ → n → ℝ := fun t ↦ (Φ t).toBlocks₁₂ *ᵥ v
  let y : ℝ → n → ℝ := fun t ↦ (Φ t).toBlocks₂₂ *ᵥ v
  have hode : ∀ t, HasDerivAt x (A t *ᵥ x t - S t *ᵥ y t) t ∧
      HasDerivAt y (-Q t *ᵥ x t - (A t)ᵀ *ᵥ y t) t := fun t ↦ by
    simpa only [x, y, Matrix.mulVec_zero, zero_add] using hasDerivAt_hamiltonian_vec hM 0 v t
  let E : ℝ → ℝ := fun t ↦ y t ⬝ᵥ (S t *ᵥ y t) + x t ⬝ᵥ (Q t *ᵥ x t)
  have hE_c : Continuous E :=
    (continuous_quad_form hS_c (continuous_iff_continuousAt.2 fun t ↦ (hode t).2.continuousAt)).add
      (continuous_quad_form hQ (continuous_iff_continuousAt.2 fun t ↦ (hode t).1.continuousAt))
  have hE_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ E t := fun t ht ↦
    hamiltonian_energy_nonneg (hQ_psd t ht) (hR_pd t ht) (x t) (y t)
  have hx0 : x 0 = 0 := by simp [x, Φ, TauCeti.dysonSeriesLeft_zero, ← fromBlocks_one]
  have hint0 : ∫ t in (0 : ℝ)..1, E t = 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ x t ⬝ᵥ y t)
      (f' := fun t ↦ -E t) (fun t _ ↦ hasDerivAt_hamiltonian_pair_dotProduct (A := A) (S := S)
        (Q := Q) (hode t).1 (hode t).2) (hE_c.neg.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_neg, show x 1 = 0 from hv0, hx0, zero_dotProduct,
      zero_dotProduct, sub_self, neg_eq_zero] at hftc; exact hftc
  have hE_zero : ∀ t ∈ Icc (0 : ℝ) 1, E t = 0 := fun t ht ↦ by
    by_contra hne
    have hlt := intervalIntegral.integral_pos zero_lt_one hE_c.continuousOn
      (fun s hs ↦ hE_nn s (Ioc_subset_Icc_self hs))
      ⟨t, ht, lt_of_le_of_ne (hE_nn t ht) (Ne.symm hne)⟩; linarith
  have hBy_zero : ∀ t ∈ Icc (0 : ℝ) 1, (B t)ᵀ *ᵥ y t = 0 := fun t ht ↦ by
    have hEt := hE_zero t ht
    have hQnn : 0 ≤ x t ⬝ᵥ (Q t *ᵥ x t) := by
      simpa only [star_trivial] using (hQ_psd t ht).dotProduct_mulVec_nonneg (x t)
    have hrew : y t ⬝ᵥ (S t *ᵥ y t) = ((B t)ᵀ *ᵥ y t) ⬝ᵥ ((R t)⁻¹ *ᵥ ((B t)ᵀ *ᵥ y t)) := by
      simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 (hR_pd t ht).inv).2 hne
    simp only [star_trivial] at hpos; dsimp only [E] at hEt; linarith
  have hx_zero : ∀ t ∈ Icc (0 : ℝ) 1, x t = 0 := fun t ht ↦ by
    have hgd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ TauCeti.linearPropagator A 0 τ *ᵥ x τ) 0 s := fun s hs ↦ by
      have hSy : S s *ᵥ y s = 0 := by
        simp only [S, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hBy_zero s hs, Matrix.mulVec_zero]
      refine (hasDerivAt_matrix_mulVec (TauCeti.hasDerivAt_linearPropagator_right hA 0 s)
        (by simpa only [hSy, sub_zero] using (hode s).1)).congr_deriv ?_
      rw [neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
    have hgt0 : TauCeti.linearPropagator A 0 t *ᵥ x t = 0 := by
      simpa only [hx0, Matrix.mulVec_zero] using isConst_on_Icc_of_hasDerivAt_zero hgd ht
    exact (Matrix.mulVec_injective_iff_isUnit.2 (TauCeti.isUnit_linearPropagator hA 0 t))
      (by rwa [Matrix.mulVec_zero])
  have hy_rep : ∀ t ∈ Icc (0 : ℝ) 1,
      y t = (TauCeti.linearPropagator A 1 t)ᵀ *ᵥ y 1 := fun t ht ↦ by
    have hwd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun τ ↦ (TauCeti.linearPropagator A τ 1)ᵀ *ᵥ y τ) 0 s := fun s hs ↦ by
      have h1 : HasDerivAt (fun τ ↦ (TauCeti.linearPropagator A τ 1)ᵀ)
          ((TauCeti.linearPropagator A s 1)ᵀ * (A s)ᵀ) s := by
        simpa only [transpose_mul] using
          hasDerivAt_transpose (TauCeti.hasDerivAt_linearPropagator_left hA s 1)
      have hy' : HasDerivAt y (-((A s)ᵀ *ᵥ y s)) s := by
        simpa only [hx_zero s hs, Matrix.mulVec_zero, zero_sub] using (hode s).2
      refine (hasDerivAt_matrix_mulVec h1 hy').congr_deriv ?_
      rw [Matrix.mulVec_neg, ← Matrix.mulVec_mulVec, add_neg_cancel]
    have hwt : (TauCeti.linearPropagator A t 1)ᵀ *ᵥ y t = y 1 := by
      have heq := (isConst_on_Icc_of_hasDerivAt_zero hwd ht).trans
        (isConst_on_Icc_of_hasDerivAt_zero hwd ⟨zero_le_one, le_rfl⟩).symm
      simpa only [TauCeti.linearPropagator_self hA 1, transpose_one, Matrix.one_mulVec] using heq
    have hinv_T : (TauCeti.linearPropagator A 1 t)ᵀ * (TauCeti.linearPropagator A t 1)ᵀ = 1 := by
      rw [← transpose_mul, TauCeti.linearPropagator_mul_swap hA t 1, transpose_one]
    calc y t = ((TauCeti.linearPropagator A 1 t)ᵀ * (TauCeti.linearPropagator A t 1)ᵀ) *ᵥ y t := by
            rw [hinv_T, Matrix.one_mulVec]
      _ = (TauCeti.linearPropagator A 1 t)ᵀ *ᵥ y 1 := by rw [← Matrix.mulVec_mulVec, hwt]
  have hy1_zero : y 1 = 0 := by
    have hquad : y 1 ⬝ᵥ (timeVaryingControllabilityGramian A B 0 1 *ᵥ y 1) = 0 := by
      rw [dotProduct_timeVaryingControllabilityGramian_mulVec hA hB 0 1 (y 1)]
      have hzero : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          ((B s)ᵀ *ᵥ ((TauCeti.linearPropagator A 1 s)ᵀ *ᵥ y 1)) ⬝ᵥ
            ((B s)ᵀ *ᵥ ((TauCeti.linearPropagator A 1 s)ᵀ *ᵥ y 1)) = 0 := fun s hs ↦ by
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [← hy_rep s hs, hBy_zero s hs, zero_dotProduct]
      rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hW_pd).2 hne
    simp only [star_trivial] at hpos; linarith
  have hy0 : y 0 = v := by simp [y, Φ, TauCeti.dysonSeriesLeft_zero, ← fromBlocks_one]
  rw [← hy0, hy_rep 0 ⟨le_rfl, zero_le_one⟩, hy1_zero, Matrix.mulVec_zero]

/-- **Chen--Georgiou--Pavon conjugate-point non-escape theorem.** Note that `hneg` automatically
implies symmetry of `Y₀` because `Φ₁₂(1)⁻¹ * Φ₁₁(1)` is symmetric by symplecticity of `Φ(1)`. -/
theorem isUnit_hamiltonian_state_Icc_of_neg_posDef
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    (hA : Continuous A) (hQ : Continuous Q) (hB : Continuous B) (hR : Continuous R)
    (hR_unit : ∀ t, IsUnit (R t))
    (hQ_psd : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).PosSemidef)
    (hR_pd : ∀ t ∈ Icc (0 : ℝ) 1, (R t).PosDef)
    (hΦ12 : IsUnit (TauCeti.dysonSeriesLeft
      (fun t ↦ hamiltonianBlock (A t) (B t * (R t)⁻¹ * (B t)ᵀ) (Q t)) 1).toBlocks₁₂)
    {Y₀ : Matrix n n ℝ}
    (hneg : (-((TauCeti.dysonSeriesLeft
        (fun t ↦ hamiltonianBlock (A t) (B t * (R t)⁻¹ * (B t)ᵀ) (Q t)) 1).toBlocks₁₂⁻¹ *
      (TauCeti.dysonSeriesLeft
        (fun t ↦ hamiltonianBlock (A t) (B t * (R t)⁻¹ * (B t)ᵀ) (Q t)) 1).toBlocks₁₁ +
      Y₀)).PosDef) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      IsUnit ((TauCeti.dysonSeriesLeft
          (fun s ↦ hamiltonianBlock (A s) (B s * (R s)⁻¹ * (B s)ᵀ) (Q s)) t).toBlocks₁₁ +
        (TauCeti.dysonSeriesLeft
          (fun s ↦ hamiltonianBlock (A s) (B s * (R s)⁻¹ * (B s)ᵀ) (Q s)) t).toBlocks₁₂ * Y₀) := by
  let S : ℝ → Matrix n n ℝ := fun t ↦ B t * (R t)⁻¹ * (B t)ᵀ
  let M : ℝ → Matrix (n ⊕ n) (n ⊕ n) ℝ := fun t ↦ hamiltonianBlock (A t) (S t) (Q t)
  have hM : Continuous M :=
    continuous_hamiltonianBlock hA (continuous_controlWeight hB hR hR_unit) hQ
  have hS_symm : ∀ t ∈ Icc (0 : ℝ) 1, (S t).IsSymm := fun t ht ↦ by
    have hRs : (R t)⁻¹ᵀ = (R t)⁻¹ := by
      have h := (hR_pd t ht).inv.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hRs, ← Matrix.mul_assoc]
  have hQ_symm : ∀ t ∈ Icc (0 : ℝ) 1, (Q t).IsSymm := fun t ht ↦ by
    have h := (hQ_psd t ht).isHermitian
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let Φ := TauCeti.dysonSeriesLeft M
  have hΦ1_symp : Φ 1 ∈ symplecticGroup n ℝ :=
    dysonSeriesLeft_mem_symplecticGroup_Icc hM
      (fun t ht ↦ (isHamiltonianGenerator_hamiltonianBlock_iff _ _ _).2
        ⟨hS_symm t ht, hQ_symm t ht⟩) ⟨zero_le_one, le_rfl⟩
  set N := (Φ 1).toBlocks₁₂⁻¹ * (Φ 1).toBlocks₁₁ + Y₀
  have hNu : IsUnit N := (IsUnit.neg_iff N).1 hneg.isUnit
  have h12d : IsUnit (Φ 1).toBlocks₁₂.det := (isUnit_iff_isUnit_det _).1 hΦ12
  have hX1_eq : (Φ 1).toBlocks₁₁ + (Φ 1).toBlocks₁₂ * Y₀ = (Φ 1).toBlocks₁₂ * N := by
    simp only [N, mul_add, ← Matrix.mul_assoc, mul_nonsing_inv _ h12d, Matrix.one_mul]
  have hX1u : IsUnit ((Φ 1).toBlocks₁₁ + (Φ 1).toBlocks₁₂ * Y₀) := hX1_eq ▸ hΦ12.mul hNu
  intro t₁ ht₁; by_contra hnotu
  have hex : ∃ v : n → ℝ, v ≠ 0 ∧ ((Φ t₁).toBlocks₁₁ + (Φ t₁).toBlocks₁₂ * Y₀) *ᵥ v = 0 := by
    by_contra hall; push Not at hall
    apply hnotu; refine Matrix.mulVec_injective_iff_isUnit.1 fun v₁ v₂ hv ↦ ?_
    by_contra hne; exact hall (v₁ - v₂) (sub_ne_zero.2 hne) (by rw [mulVec_sub, hv, sub_self])
  obtain ⟨v, hv_ne, hXt1_v⟩ := hex
  let x : ℝ → n → ℝ := fun t ↦ (Φ t).toBlocks₁₁ *ᵥ v + (Φ t).toBlocks₁₂ *ᵥ (Y₀ *ᵥ v)
  let y : ℝ → n → ℝ := fun t ↦ (Φ t).toBlocks₂₁ *ᵥ v + (Φ t).toBlocks₂₂ *ᵥ (Y₀ *ᵥ v)
  have hxt1 : x t₁ = 0 := by simpa only [x, add_mulVec, Matrix.mulVec_mulVec] using hXt1_v
  have hx1_eq : x 1 = ((Φ 1).toBlocks₁₁ + (Φ 1).toBlocks₁₂ * Y₀) *ᵥ v := by
    simp only [x, add_mulVec, Matrix.mulVec_mulVec]
  have hy1_eq : y 1 = ((Φ 1).toBlocks₂₁ + (Φ 1).toBlocks₂₂ * Y₀) *ᵥ v := by
    simp only [y, add_mulVec, Matrix.mulVec_mulVec]
  have hx1_ne : x 1 ≠ 0 := fun h0 ↦ hv_ne <|
    (Matrix.mulVec_injective_iff_isUnit.2 hX1u) (by rw [← hx1_eq, h0, Matrix.mulVec_zero])
  let c : n → ℝ := (Φ 1).toBlocks₁₂⁻¹ *ᵥ x 1
  have hc_ne : c ≠ 0 := fun h0 ↦ hx1_ne <| by
    calc x 1 = ((Φ 1).toBlocks₁₂ * (Φ 1).toBlocks₁₂⁻¹) *ᵥ x 1 := by
            rw [mul_nonsing_inv _ h12d, Matrix.one_mulVec]
      _ = (Φ 1).toBlocks₁₂ *ᵥ c := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  let z : ℝ → n → ℝ := fun t ↦ (Φ t).toBlocks₁₂ *ᵥ c
  let p : ℝ → n → ℝ := fun t ↦ (Φ t).toBlocks₂₂ *ᵥ c
  have hz0 : z 0 = 0 := by simp [z, Φ, TauCeti.dysonSeriesLeft_zero, ← fromBlocks_one]
  have hz1 : z 1 = x 1 := by
    simp only [z, c, Matrix.mulVec_mulVec, mul_nonsing_inv _ h12d, Matrix.one_mulVec]
  have hxy_ode := fun t ↦ hasDerivAt_hamiltonian_vec hM v (Y₀ *ᵥ v) t
  have hzp_ode : ∀ t, HasDerivAt z (A t *ᵥ z t - S t *ᵥ p t) t ∧
      HasDerivAt p (-Q t *ᵥ z t - (A t)ᵀ *ᵥ p t) t := fun t ↦ by
    simpa only [z, p, Matrix.mulVec_zero, zero_add] using hasDerivAt_hamiltonian_vec hM 0 c t
  have hwronsk : z t₁ ⬝ᵥ y t₁ = x 1 ⬝ᵥ y 1 - x 1 ⬝ᵥ p 1 := by
    have hwd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ z s ⬝ᵥ y s - p s ⬝ᵥ x s) 0 t :=
      fun t ht ↦ hasDerivAt_hamiltonian_symplectic_wronskian (hS_symm t ht) (hQ_symm t ht)
        (hxy_ode t).1 (hxy_ode t).2 (hzp_ode t).1 (hzp_ode t).2
    have heq := (isConst_on_Icc_of_hasDerivAt_zero hwd ht₁).trans
      (isConst_on_Icc_of_hasDerivAt_zero hwd ⟨zero_le_one, le_rfl⟩).symm
    rwa [hxt1, dotProduct_zero, sub_zero, hz1, dotProduct_comm (p 1) (x 1)] at heq
  have hI1 : z t₁ ⬝ᵥ p t₁ ≤ 0 := by
    simpa only [hz0, zero_dotProduct] using
      hamiltonian_energy_le hQ hB hR hR_unit hQ_psd hR_pd le_rfl ht₁.1 ht₁.2 hzp_ode
  have hI2 : z t₁ ⬝ᵥ y t₁ - z t₁ ⬝ᵥ p t₁ ≤ 0 := by
    have hle := hamiltonian_energy_le hQ hB hR hR_unit hQ_psd hR_pd ht₁.1 ht₁.2 le_rfl
      (u := fun t ↦ x t - z t) (q := fun t ↦ y t - p t) fun t ↦
        ⟨((hxy_ode t).1.sub (hzp_ode t).1).congr_deriv (by simp only [mulVec_sub]; abel),
         ((hxy_ode t).2.sub (hzp_ode t).2).congr_deriv (by simp only [mulVec_sub]; abel)⟩
    rw [hz1, sub_self, zero_dotProduct, hxt1, zero_sub, neg_dotProduct, dotProduct_sub] at hle
    linarith
  have hdiff_neg : x 1 ⬝ᵥ p 1 - x 1 ⬝ᵥ y 1 < 0 := by
    have hy1 : y 1 = brockettLFT (Φ 1) Y₀ *ᵥ x 1 := by
      rw [brockettLFT_def, hx1_eq, hy1_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hX1u), Matrix.mul_one]
    have hmat : (Φ 1).toBlocks₂₂ * (Φ 1).toBlocks₁₂⁻¹ - brockettLFT (Φ 1) Y₀ =
        (Φ 1).toBlocks₁₂ᵀ⁻¹ * N⁻¹ * (Φ 1).toBlocks₁₂⁻¹ := by
      rw [symplectic_boundary_sub_brockettLFT hΦ1_symp hΦ12 hX1u, hX1_eq,
        Matrix.mul_inv_rev, Matrix.mul_assoc]
    have hneg_inv : (-N)⁻¹ = -N⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [neg_mul, mul_neg, neg_neg, mul_nonsing_inv _ ((isUnit_iff_isUnit_det N).1 hNu)]
    have hquad : x 1 ⬝ᵥ p 1 - x 1 ⬝ᵥ y 1 = -(c ⬝ᵥ ((-N)⁻¹ *ᵥ c)) := by
      calc x 1 ⬝ᵥ p 1 - x 1 ⬝ᵥ y 1
          = x 1 ⬝ᵥ (((Φ 1).toBlocks₂₂ * (Φ 1).toBlocks₁₂⁻¹ - brockettLFT (Φ 1) Y₀) *ᵥ x 1) := by
              rw [show p 1 = ((Φ 1).toBlocks₂₂ * (Φ 1).toBlocks₁₂⁻¹) *ᵥ x 1 by
                    simp only [p, c, Matrix.mulVec_mulVec], hy1, sub_mulVec, dotProduct_sub]
        _ = x 1 ⬝ᵥ (((Φ 1).toBlocks₁₂ᵀ⁻¹ * N⁻¹ * (Φ 1).toBlocks₁₂⁻¹) *ᵥ x 1) := by rw [hmat]
        _ = c ⬝ᵥ (N⁻¹ *ᵥ c) := by
              rw [Matrix.mul_assoc (Φ 1).toBlocks₁₂ᵀ⁻¹, ← Matrix.mulVec_mulVec,
                ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                transpose_nonsing_inv, transpose_transpose]
        _ = -(c ⬝ᵥ ((-N)⁻¹ *ᵥ c)) := by rw [hneg_inv, neg_mulVec, dotProduct_neg, neg_neg]
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.1 hneg.inv).2 hc_ne
    simp only [star_trivial] at hpos; linarith
  linarith

end ChenGeorgiouPavon

/-! ### Nontrivial `Fin 2` Double-Integrator Witnesses and Finite-Time Escape Counterexample -/

section DoubleIntegratorWitnesses

/-- The `2 × 2` double-integrator dynamics matrix `[[0, 1], [0, 0]]`. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0

/-- Unfolded `Matrix.of` formula for `Matrix.doubleIntegratorA`. -/
theorem doubleIntegratorA_def :
    doubleIntegratorA = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

@[simp, grind =] theorem doubleIntegratorA_apply (i j : Fin 2) :
    doubleIntegratorA i j = if i = 0 ∧ j = 1 then (1 : ℝ) else 0 := by rfl

/-- The `2 × 1` double-integrator input matrix `[[0], [1]]`. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then (1 : ℝ) else 0

/-- Unfolded `Matrix.of` formula for `Matrix.doubleIntegratorB`. -/
theorem doubleIntegratorB_def :
    doubleIntegratorB = Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 1 then (1 : ℝ) else 0 := by
  rfl

@[simp, grind =] theorem doubleIntegratorB_apply (i : Fin 2) (j : Fin 1) :
    doubleIntegratorB i j = if i = 1 then (1 : ℝ) else 0 := by rfl

/-- The `4 × 4` Hamiltonian generator matrix of the 2D double integrator (`Q = 0`, `R = 1`). -/
noncomputable def doubleIntegratorHamiltonian : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  hamiltonianBlock doubleIntegratorA
    (doubleIntegratorB * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * doubleIntegratorBᵀ) 0

/-- Unfolded definition of `Matrix.doubleIntegratorHamiltonian`. -/
theorem doubleIntegratorHamiltonian_def :
    doubleIntegratorHamiltonian = hamiltonianBlock doubleIntegratorA
      (doubleIntegratorB * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ * doubleIntegratorBᵀ) 0 := by rfl

/-- `doubleIntegratorHamiltonian` lies in `sp(4, ℝ)`. -/
theorem isHamiltonianGenerator_doubleIntegratorHamiltonian :
    IsHamiltonianGenerator doubleIntegratorHamiltonian := by
  rw [doubleIntegratorHamiltonian_def, isHamiltonianGenerator_hamiltonianBlock_iff]
  exact ⟨by rw [Matrix.IsSymm, inv_one, Matrix.mul_one, transpose_mul, transpose_transpose],
    isSymm_zero⟩

/-- Negative witness on `Fin 2`: `1 ∉ sp(4, ℝ)`. -/
theorem exists_not_isHamiltonianGenerator_fin_two :
    ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, ¬ IsHamiltonianGenerator M := by
  refine ⟨1, fun h ↦ ?_⟩
  rw [isHamiltonianGenerator_iff, transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  have h0 := congrFun (congrFun h (Sum.inr 0)) (Sum.inl 0); simp [Matrix.J] at h0

/-- Explicit closed-form polynomial transition matrix `Φ(t)` of the 2D double integrator. -/
noncomputable def doubleIntegratorSTM (t : ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then t else 0)
    (Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then t ^ 3 / 6 else if i = 0 ∧ j = 1 then -(t ^ 2 / 2)
      else if i = 1 ∧ j = 0 then t ^ 2 / 2 else -t)
    0 (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else if i = 1 ∧ j = 0 then -t else 0)

/-- Unfolded block formula for `Matrix.doubleIntegratorSTM`. -/
theorem doubleIntegratorSTM_def (t : ℝ) :
    doubleIntegratorSTM t = Matrix.fromBlocks
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then t else 0)
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then t ^ 3 / 6 else if i = 0 ∧ j = 1 then -(t ^ 2 / 2)
        else if i = 1 ∧ j = 0 then t ^ 2 / 2 else -t)
      0 (Matrix.of fun i j : Fin 2 ↦
        if i = j then (1 : ℝ) else if i = 1 ∧ j = 0 then -t else 0) := by rfl

/-- The left Dyson propagator of `doubleIntegratorHamiltonian` equals `doubleIntegratorSTM`. -/
theorem dysonSeriesLeft_doubleIntegratorHamiltonian_eq (t : ℝ) :
    TauCeti.dysonSeriesLeft (fun _ ↦ doubleIntegratorHamiltonian) t = doubleIntegratorSTM t := by
  have h0 : doubleIntegratorSTM 0 = 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [doubleIntegratorSTM_def]
  have hmul : ∀ s : ℝ, doubleIntegratorHamiltonian * doubleIntegratorSTM s = Matrix.fromBlocks
      (Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0)
      (Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then s ^ 2 / 2 else if i = 0 ∧ j = 1 then -s
        else if i = 1 ∧ j = 0 then s else -1)
      0 (Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (-1 : ℝ) else 0) := fun s ↦ by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [doubleIntegratorSTM_def, doubleIntegratorHamiltonian_def, hamiltonianBlock_def,
        Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
  have hd : ∀ s : ℝ,
      HasDerivAt doubleIntegratorSTM (doubleIntegratorHamiltonian * doubleIntegratorSTM s) s := by
    intro s; rw [hmul s]; refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp only [doubleIntegratorSTM_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, and_true, and_false, ↓reduceIte, zero_ne_one, one_ne_zero]
    all_goals first
      | exact hasDerivAt_const s _ | exact hasDerivAt_id s | exact (hasDerivAt_id s).fun_neg
      | exact (((hasDerivAt_pow 3 s).div_const 6).congr_deriv (by ring))
      | exact (((hasDerivAt_pow 2 s).div_const 2).fun_neg.congr_deriv (by ring))
      | exact (((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by ring))
  simpa only [h0, Matrix.mul_one] using (TauCeti.eq_dysonSeriesLeft_mul continuous_const hd t).symm

/-- Every value `doubleIntegratorSTM t` lies in `symplecticGroup (Fin 2) ℝ`. -/
theorem doubleIntegratorSTM_mem_symplecticGroup (t : ℝ) :
    doubleIntegratorSTM t ∈ symplecticGroup (Fin 2) ℝ := by
  rw [← dysonSeriesLeft_doubleIntegratorHamiltonian_eq t]
  exact dysonSeriesLeft_mem_symplecticGroup continuous_const
    (fun _ ↦ isHamiltonianGenerator_doubleIntegratorHamiltonian) t

/-- Positive-definiteness of the double-integrator controllability Gramian on `[0, 1]`. -/
theorem posDef_controllabilityGramian_doubleIntegrator :
    (timeVaryingControllabilityGramian (fun _ ↦ doubleIntegratorA)
      (fun _ ↦ doubleIntegratorB) 0 1).PosDef := by
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Matrix.of fun i j ↦ if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then t else 0
  have hP_dyson : ∀ t : ℝ, TauCeti.dysonSeriesLeft (fun _ ↦ doubleIntegratorA) t = P t := fun t ↦ by
    have h0 : P 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    have hmul : ∀ s : ℝ, doubleIntegratorA * P s = doubleIntegratorA := fun s ↦ by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Matrix.mul_apply, Fin.sum_univ_two, doubleIntegratorA_apply]
    have hd : ∀ s : ℝ, HasDerivAt P (doubleIntegratorA * P s) s := fun s ↦ by
      rw [hmul s]; refine hasDerivAt_matrix_iff.2 fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp only [P, of_apply, doubleIntegratorA_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          and_true, and_false, ↓reduceIte, zero_ne_one, one_ne_zero]
      all_goals first | exact hasDerivAt_const s _ | exact hasDerivAt_id s
    simpa only [h0, Matrix.mul_one] using
      (TauCeti.eq_dysonSeriesLeft_mul continuous_const hd t).symm
  have hP_prop : ∀ s : ℝ,
      TauCeti.linearPropagator (fun _ ↦ doubleIntegratorA) 1 s = P (1 - s) := fun s ↦ by
    have hmul : P (1 - s) * P s = P 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    have hinv : TauCeti.dysonSeries (-(fun _ : ℝ ↦ doubleIntegratorA)) s = (P s)⁻¹ := by
      rw [← hP_dyson s]
      exact (Matrix.inv_eq_left_inv
        (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft continuous_const s)).symm
    have hPs_det : IsUnit (P s).det := by
      rw [show (P s).det = 1 by rw [Matrix.det_fin_two]; simp [P]]; exact isUnit_one
    rw [TauCeti.linearPropagator_def, hP_dyson 1, hinv, ← hmul, Matrix.mul_assoc,
      mul_nonsing_inv _ hPs_det, Matrix.mul_one]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             exact (isSymm_timeVaryingControllabilityGramian _ _ 0 1).eq, fun v hv ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_timeVaryingControllabilityGramian_mulVec continuous_const continuous_const 0 1 v]
  have hsimp : ∀ s : ℝ,
      (doubleIntegratorBᵀ *ᵥ ((TauCeti.linearPropagator (fun _ ↦ doubleIntegratorA) 1 s)ᵀ *ᵥ v)) ⬝ᵥ
        (doubleIntegratorBᵀ *ᵥ ((TauCeti.linearPropagator (fun _ ↦ doubleIntegratorA) 1 s)ᵀ *ᵥ v)) =
      ((1 - s) * v 0 + v 1) ^ 2 := fun s ↦ by
    rw [hP_prop s]; simp [dotProduct, mulVec, Fin.sum_univ_two, P]; ring
  simp_rw [hsimp]
  refine intervalIntegral.integral_pos zero_lt_one
    ((((continuous_const.sub continuous_id).mul continuous_const).add continuous_const).pow 2
      |>.continuousOn) (fun s _ ↦ sq_nonneg _) ?_
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := fun h0 ↦ hv <| by ext i; fin_cases i <;> assumption
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by
      simpa only [sub_zero, one_mul, h1, add_zero] using sq_pos_of_ne_zero h0⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
      simpa only [sub_self, zero_mul, zero_add] using sq_pos_of_ne_zero h1⟩

/-- Invertibility of `(doubleIntegratorSTM 1).toBlocks₁₂`. -/
theorem isUnit_doubleIntegratorSTM_one_toBlocks₁₂ :
    IsUnit (doubleIntegratorSTM 1).toBlocks₁₂ := by
  rw [← dysonSeriesLeft_doubleIntegratorHamiltonian_eq 1, doubleIntegratorHamiltonian_def]
  exact isUnit_hamiltonianSTM_toBlocks₁₂_of_controllabilityGramian_posDef
    continuous_const continuous_const continuous_const continuous_const
    (fun _ ↦ isUnit_one) (fun _ _ ↦ Matrix.PosSemidef.zero) (fun _ _ ↦ Matrix.PosDef.one)
    posDef_controllabilityGramian_doubleIntegrator

private def doubleIntegratorPhi12Inv : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (-12 : ℝ) else if i = 0 ∧ j = 1 then 6
    else if i = 1 ∧ j = 0 then -6 else 2

private theorem doubleIntegratorSTM_one_toBlocks₁₂_inv :
    (doubleIntegratorSTM 1).toBlocks₁₂⁻¹ = doubleIntegratorPhi12Inv := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [doubleIntegratorSTM_def, doubleIntegratorPhi12Inv, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- **Positive witness for Chen--Georgiou--Pavon non-escape on `Fin 2`** with `Y₀ = -1`. -/
theorem isUnit_doubleIntegrator_state_Icc_neg_one :
    ∀ t ∈ Icc (0 : ℝ) 1,
      IsUnit ((doubleIntegratorSTM t).toBlocks₁₁ + (doubleIntegratorSTM t).toBlocks₁₂ * (-1)) := by
  have hneg : (-((doubleIntegratorSTM 1).toBlocks₁₂⁻¹ * (doubleIntegratorSTM 1).toBlocks₁₁ +
      (-1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
    rw [doubleIntegratorSTM_one_toBlocks₁₂_inv, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.conjTranspose, doubleIntegratorSTM_def, doubleIntegratorPhi12Inv,
          Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · simp only [star_trivial]
      rw [show v ⬝ᵥ ((-(doubleIntegratorPhi12Inv * (doubleIntegratorSTM 1).toBlocks₁₁ +
            (-1))) *ᵥ v) = (3 * v 0 + 2 * v 1) ^ 2 + 4 * (v 0) ^ 2 + (v 1) ^ 2 by
        simp [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two, doubleIntegratorSTM_def,
          doubleIntegratorPhi12Inv]; ring]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h; push Not at h; apply hv; ext i; fin_cases i; exacts [h.1, h.2]
      rcases hne with h0 | h1
      · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (3 * v 0 + 2 * v 1), sq_nonneg (v 1)]
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (3 * v 0 + 2 * v 1), sq_nonneg (v 0)]
  intro t ht
  have hmain := isUnit_hamiltonian_state_Icc_of_neg_posDef
    (A := fun _ ↦ doubleIntegratorA) (Q := fun _ ↦ 0)
    (B := fun _ ↦ doubleIntegratorB) (R := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
    continuous_const continuous_const continuous_const continuous_const
    (fun _ ↦ isUnit_one) (fun _ _ ↦ Matrix.PosSemidef.zero) (fun _ _ ↦ Matrix.PosDef.one)
    (by simpa only [← doubleIntegratorHamiltonian_def,
          dysonSeriesLeft_doubleIntegratorHamiltonian_eq 1] using
      isUnit_doubleIntegratorSTM_one_toBlocks₁₂)
    (Y₀ := -1)
    (by simpa only [← doubleIntegratorHamiltonian_def,
          dysonSeriesLeft_doubleIntegratorHamiltonian_eq 1] using hneg) t ht
  simpa only [← doubleIntegratorHamiltonian_def,
    dysonSeriesLeft_doubleIntegratorHamiltonian_eq t] using hmain

/-- **Sharpness counterexample (finite-time conjugate-point escape on `Fin 2`)** with
`Y₀ = diag(0, 2)`: `X(1)` is invertible, negative definiteness fails, and `X(1/2)` is singular. -/
theorem exists_doubleIntegrator_finite_time_escape :
    ∃ Y₀ : Matrix (Fin 2) (Fin 2) ℝ, Y₀.IsSymm ∧
      ¬ (-((doubleIntegratorSTM 1).toBlocks₁₂⁻¹ * (doubleIntegratorSTM 1).toBlocks₁₁ + Y₀)).PosDef ∧
      IsUnit ((doubleIntegratorSTM 1).toBlocks₁₁ + (doubleIntegratorSTM 1).toBlocks₁₂ * Y₀) ∧
      ∃ t ∈ Icc (0 : ℝ) 1, ¬ IsUnit
        ((doubleIntegratorSTM t).toBlocks₁₁ + (doubleIntegratorSTM t).toBlocks₁₂ * Y₀) := by
  let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (2 : ℝ) else 0
  refine ⟨Y₀, ?_, ?_, ?_, 1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Y₀]
  · intro hpd
    rw [doubleIntegratorSTM_one_toBlocks₁₂_inv, Matrix.posDef_iff_dotProduct_mulVec] at hpd
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 2
    have hpos := hpd.2 (x := w) (fun h ↦ by have h0 := congrFun h 0; simp [w] at h0)
    simp only [star_trivial] at hpos
    have hval : w ⬝ᵥ ((-(doubleIntegratorPhi12Inv * (doubleIntegratorSTM 1).toBlocks₁₁ +
          Y₀)) *ᵥ w) = -4 := by
      simp [w, Y₀, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two, doubleIntegratorSTM_def,
        doubleIntegratorPhi12Inv]; norm_num
    linarith
  · rw [Matrix.isUnit_iff_isUnit_det,
      show ((doubleIntegratorSTM 1).toBlocks₁₁ + (doubleIntegratorSTM 1).toBlocks₁₂ * Y₀).det =
        -1 by
        rw [Matrix.det_fin_two]; simp [Y₀, doubleIntegratorSTM_def, Matrix.mul_apply]; norm_num]
    exact isUnit_iff_ne_zero.2 (by norm_num)
  · rw [Matrix.isUnit_iff_isUnit_det,
      show ((doubleIntegratorSTM (1 / 2)).toBlocks₁₁ +
        (doubleIntegratorSTM (1 / 2)).toBlocks₁₂ * Y₀).det = 0 by
        rw [Matrix.det_fin_two]; simp [Y₀, doubleIntegratorSTM_def, Matrix.mul_apply]]
    exact not_isUnit_zero

end DoubleIntegratorWitnesses
end RealMatrixAnalysis
end Matrix
