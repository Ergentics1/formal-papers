module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

/-!
# Dual-Primal Tearing and Interconnecting, Harmonic Patch Equilibrium, and Box-Bound Relaxation

This module develops the finite-dimensional matrix-theoretic, variational, domain-decomposition,
and parameter-relaxation infrastructure underlying FETI-DP / IETI-DP solvers and patch-based
optimization:

1. **Dual-Primal Saddle-Point Systems & Schur Complement Reduction**:
   `Matrix.IsDualPrimalSaddlePoint`, the dual-primal Schur complement `Matrix.dualPrimalSchur`,
   its right-hand side `Matrix.dualPrimalSchurRhs`, primal recovery
   `Matrix.dualPrimalPrimalRecovery`, symmetry and positive (semi)definiteness under `K.PosDef`
   and injective `Bᵀ.mulVec`, exact saddle-point equivalence, unique solvability, and bridging
   to `Matrix.galerkinStiffness`.
2. **Constrained Quadratic Energy & Parallel Block-Diagonal Decomposition**:
   `Matrix.quadEnergy`, exact constrained quadratic excess identity `quadEnergy_sub_of_kernel`,
   strict global minimality on `ker B` (`quadEnergy_lt_of_dualPrimalSaddlePoint`), and additive
   patchwise decompositions for both `Matrix.blockDiagonal` (`W × P`) and dependent
   `Matrix.blockDiagonal'` (`Σ p, ι p`), together with blockwise positive definiteness,
   block-diagonal inversion, and parallel Schur assembly.
3. **Harmonic Spring Patch Interior Equilibrium**:
   `Matrix.springPatchEnergy` and `Matrix.springPatchEquilibriumLinearMap`, Euler–Lagrange
   equivalence, quadratic energy expansion around equilibrium, Schur-reduced equilibrium energy,
   and strict global minimization over interior states.
4. **Symmetric Box-Bound Relaxation**:
   `Set.relaxedLowerBound`, `Set.relaxedUpperBound`, `Set.relaxedBox`, exact `κ = 0`
   identification, strict bound widening, monotonicity, and guarded real infimum monotonicity
   `Set.csInf_image_relaxedBox_le`.
5. **Nontrivial Witnesses on `Fin 2`**:
   positive and negative witnesses for `IsDualPrimalSaddlePoint`, `dualPrimalSchur.PosDef`
   (including sharpness of `Injective Bᵀ.mulVec`), `springPatchEquilibriumLinearMap`, and
   `Set.relaxedBox` separation (`0` vs `κ > 0`).

## Main declarations

* **Saddle-point & Schur complement**: `Matrix.IsDualPrimalSaddlePoint`,
  `Matrix.dualPrimalSchur`, `Matrix.dualPrimalSchurRhs`, `Matrix.dualPrimalPrimalRecovery`,
  `Matrix.isSymm_dualPrimalSchur`, `Matrix.posSemidef_dualPrimalSchur`,
  `Matrix.posDef_dualPrimalSchur`, `Matrix.isUnit_dualPrimalSchur`,
  `Matrix.isUnit_det_dualPrimalSchur`, `Matrix.isDualPrimalSaddlePoint_iff_schurComplement`,
  `Matrix.eq_of_isDualPrimalSaddlePoint`, `Matrix.existsUnique_dualPrimalSaddlePoint`,
  `Matrix.posDef_dualPrimalSchur_galerkinStiffness`.
* **Quadratic energy & block-diagonal assembly**: `Matrix.quadEnergy`,
  `Matrix.quadEnergy_sub_of_kernel`, `Matrix.quadEnergy_le_of_dualPrimalSaddlePoint`,
  `Matrix.quadEnergy_lt_of_dualPrimalSaddlePoint`,
  `Matrix.quadEnergy_eq_iff_of_dualPrimalSaddlePoint`,
  `Matrix.blockDiagonal_mulVec`, `Matrix.dotProduct_blockDiagonal_mulVec`,
  `Matrix.quadEnergy_blockDiagonal`, `Matrix.posDef_blockDiagonal_iff`,
  `Matrix.blockDiagonal'_mulVec`, `Matrix.dotProduct_blockDiagonal'_mulVec`,
  `Matrix.quadEnergy_blockDiagonal'`, `Matrix.posDef_blockDiagonal'_iff`,
  `Matrix.blockDiagonal'_inv_of_posDef`, `Matrix.dualPrimalSchur_blockDiagonal'`,
  `Matrix.dualPrimalSchurRhs_blockDiagonal'`.
* **Harmonic spring patch & box relaxation**: `Matrix.springPatchEnergy`,
  `Matrix.springPatchEquilibriumLinearMap`,
  `Matrix.mulVec_add_eq_zero_iff_eq_springPatchEquilibrium`,
  `Matrix.springPatchEnergy_sub_equilibrium`, `Matrix.springPatchEnergy_equilibrium_eq`,
  `Matrix.springPatchEnergy_equilibrium_le`, `Matrix.springPatchEnergy_equilibrium_lt_of_ne`,
  `Set.relaxedLowerBound`, `Set.relaxedUpperBound`, `Set.relaxedBox`, `Set.relaxedBox_zero`,
  `Set.relaxedBox_mono`, `Set.csInf_image_relaxedBox_le`.
* **Non-vacuity witnesses (`Fin 2`)**: `Matrix.exists_dualPrimalSaddlePoint_witness`,
  `Matrix.exists_dualPrimalSchur_posDef_and_not_posDef_witness`,
  `Matrix.exists_springPatchEquilibrium_witness`, `Set.exists_relaxedBox_witness`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Dual-Primal Saddle-Point Systems and Schur Complement Reduction -/

section DualPrimalSaddlePoint

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **dual-primal saddle-point predicate**: `(w, lam)` satisfies the constrained equilibrium
equation `K *ᵥ w + Bᵀ *ᵥ lam = f` and the continuity/jump constraint `B *ᵥ w = 0`. -/
def IsDualPrimalSaddlePoint (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f w : n → ℝ)
    (lam : m → ℝ) : Prop :=
  K *ᵥ w + Bᵀ *ᵥ lam = f ∧ B *ᵥ w = 0

/-- Definitional unfolding of `Matrix.IsDualPrimalSaddlePoint`. -/
theorem isDualPrimalSaddlePoint_def (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f w : n → ℝ)
    (lam : m → ℝ) :
    IsDualPrimalSaddlePoint K B f w lam = (K *ᵥ w + Bᵀ *ᵥ lam = f ∧ B *ᵥ w = 0) :=
  rfl

/-- Characterization of `Matrix.IsDualPrimalSaddlePoint`. -/
@[simp, grind =]
theorem isDualPrimalSaddlePoint_iff (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f w : n → ℝ)
    (lam : m → ℝ) :
    IsDualPrimalSaddlePoint K B f w lam ↔ K *ᵥ w + Bᵀ *ᵥ lam = f ∧ B *ᵥ w = 0 :=
  Iff.rfl

/-- Zero vectors satisfy the homogeneous dual-primal saddle-point predicate. -/
theorem isDualPrimalSaddlePoint_zero (K : Matrix n n ℝ) (B : Matrix m n ℝ) :
    IsDualPrimalSaddlePoint K B 0 0 0 := by
  simp

/-- Superposition of dual-primal saddle-point solutions. -/
theorem IsDualPrimalSaddlePoint.add {K : Matrix n n ℝ} {B : Matrix m n ℝ}
    {f₁ f₂ w₁ w₂ : n → ℝ} {lam₁ lam₂ : m → ℝ}
    (h₁ : IsDualPrimalSaddlePoint K B f₁ w₁ lam₁)
    (h₂ : IsDualPrimalSaddlePoint K B f₂ w₂ lam₂) :
    IsDualPrimalSaddlePoint K B (f₁ + f₂) (w₁ + w₂) (lam₁ + lam₂) :=
  ⟨by rw [mulVec_add, mulVec_add, add_add_add_comm, h₁.1, h₂.1],
    by rw [mulVec_add, h₁.2, h₂.2, add_zero]⟩

/-- Negation of a dual-primal saddle-point solution. -/
theorem IsDualPrimalSaddlePoint.neg {K : Matrix n n ℝ} {B : Matrix m n ℝ}
    {f w : n → ℝ} {lam : m → ℝ} (h : IsDualPrimalSaddlePoint K B f w lam) :
    IsDualPrimalSaddlePoint K B (-f) (-w) (-lam) :=
  ⟨by rw [mulVec_neg, mulVec_neg, ← neg_add, h.1], by rw [mulVec_neg, h.2, neg_zero]⟩

/-- Difference of dual-primal saddle-point solutions. -/
theorem IsDualPrimalSaddlePoint.sub {K : Matrix n n ℝ} {B : Matrix m n ℝ}
    {f₁ f₂ w₁ w₂ : n → ℝ} {lam₁ lam₂ : m → ℝ}
    (h₁ : IsDualPrimalSaddlePoint K B f₁ w₁ lam₁)
    (h₂ : IsDualPrimalSaddlePoint K B f₂ w₂ lam₂) :
    IsDualPrimalSaddlePoint K B (f₁ - f₂) (w₁ - w₂) (lam₁ - lam₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar scaling of a dual-primal saddle-point solution. -/
theorem IsDualPrimalSaddlePoint.smul {K : Matrix n n ℝ} {B : Matrix m n ℝ}
    {f w : n → ℝ} {lam : m → ℝ} (c : ℝ) (h : IsDualPrimalSaddlePoint K B f w lam) :
    IsDualPrimalSaddlePoint K B (c • f) (c • w) (c • lam) :=
  ⟨by rw [mulVec_smul, mulVec_smul, ← smul_add, h.1], by rw [mulVec_smul, h.2, smul_zero]⟩

end DualPrimalSaddlePoint

section SchurComplement

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- The **dual-primal Schur complement matrix** `F = B * K⁻¹ * Bᵀ` associated with a stiffness
matrix `K` and jump-constraint matrix `B`. -/
noncomputable def dualPrimalSchur (K : Matrix n n ℝ) (B : Matrix m n ℝ) : Matrix m m ℝ :=
  B * K⁻¹ * Bᵀ

/-- Definitional unfolding of `Matrix.dualPrimalSchur`. -/
theorem dualPrimalSchur_def (K : Matrix n n ℝ) (B : Matrix m n ℝ) :
    dualPrimalSchur K B = B * K⁻¹ * Bᵀ :=
  rfl

/-- Action of `Matrix.dualPrimalSchur K B` on a multiplier vector `lam`. -/
theorem dualPrimalSchur_mulVec [Fintype m] (K : Matrix n n ℝ) (B : Matrix m n ℝ) (lam : m → ℝ) :
    dualPrimalSchur K B *ᵥ lam = B *ᵥ (K⁻¹ *ᵥ (Bᵀ *ᵥ lam)) := by
  rw [dualPrimalSchur_def, ← mulVec_mulVec, ← mulVec_mulVec]

/-- The **dual-primal Schur right-hand side** `(B * K⁻¹) *ᵥ f`. -/
noncomputable def dualPrimalSchurRhs (K : Matrix n n ℝ) (B : Matrix m n ℝ)
    (f : n → ℝ) : m → ℝ :=
  (B * K⁻¹) *ᵥ f

/-- Definitional unfolding of `Matrix.dualPrimalSchurRhs`. -/
theorem dualPrimalSchurRhs_def (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f : n → ℝ) :
    dualPrimalSchurRhs K B f = (B * K⁻¹) *ᵥ f :=
  rfl

/-- Factorized matrix-vector form of `Matrix.dualPrimalSchurRhs`. -/
theorem dualPrimalSchurRhs_eq_mulVec (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f : n → ℝ) :
    dualPrimalSchurRhs K B f = B *ᵥ (K⁻¹ *ᵥ f) := by
  rw [dualPrimalSchurRhs_def, ← mulVec_mulVec]

@[simp]
theorem dualPrimalSchurRhs_zero (K : Matrix n n ℝ) (B : Matrix m n ℝ) :
    dualPrimalSchurRhs K B 0 = 0 := by
  rw [dualPrimalSchurRhs_def, mulVec_zero]

@[simp]
theorem dualPrimalSchurRhs_add (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f₁ f₂ : n → ℝ) :
    dualPrimalSchurRhs K B (f₁ + f₂) =
      dualPrimalSchurRhs K B f₁ + dualPrimalSchurRhs K B f₂ := by
  rw [dualPrimalSchurRhs_def, mulVec_add, dualPrimalSchurRhs_def, dualPrimalSchurRhs_def]

@[simp]
theorem dualPrimalSchurRhs_neg (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f : n → ℝ) :
    dualPrimalSchurRhs K B (-f) = -dualPrimalSchurRhs K B f := by
  rw [dualPrimalSchurRhs_def, mulVec_neg, dualPrimalSchurRhs_def]

@[simp]
theorem dualPrimalSchurRhs_sub (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f₁ f₂ : n → ℝ) :
    dualPrimalSchurRhs K B (f₁ - f₂) =
      dualPrimalSchurRhs K B f₁ - dualPrimalSchurRhs K B f₂ := by
  rw [dualPrimalSchurRhs_def, mulVec_sub, dualPrimalSchurRhs_def, dualPrimalSchurRhs_def]

@[simp]
theorem dualPrimalSchurRhs_smul (K : Matrix n n ℝ) (B : Matrix m n ℝ) (c : ℝ) (f : n → ℝ) :
    dualPrimalSchurRhs K B (c • f) = c • dualPrimalSchurRhs K B f := by
  rw [dualPrimalSchurRhs_def, mulVec_smul, dualPrimalSchurRhs_def]

/-- When `K` is symmetric positive definite, `Matrix.dualPrimalSchur K B` is symmetric. -/
theorem isSymm_dualPrimalSchur {K : Matrix n n ℝ} (hK : K.PosDef) (B : Matrix m n ℝ) :
    (dualPrimalSchur K B).IsSymm := by
  rw [IsSymm, dualPrimalSchur_def, transpose_mul, transpose_mul, transpose_transpose,
    (hK.isHermitian.isSymm.inv).eq, Matrix.mul_assoc]

/-- When `K` is symmetric positive definite, `Matrix.dualPrimalSchur K B` is positive
semidefinite. -/
theorem posSemidef_dualPrimalSchur {K : Matrix n n ℝ} (hK : K.PosDef) (B : Matrix m n ℝ) :
    (dualPrimalSchur K B).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_dualPrimalSchur hK B), fun x ↦ ?_⟩
  let y : n → ℝ := fun j ↦ x.sum fun i xi ↦ B i j * xi
  have hnonneg : 0 ≤ dotProduct y (K⁻¹ *ᵥ y) := by
    simpa only [star_trivial] using hK.inv.posSemidef.dotProduct_mulVec_nonneg y
  have heq :
      dotProduct y (K⁻¹ *ᵥ y) =
        x.sum fun i₁ xi₁ ↦ x.sum fun i₂ xi₂ ↦ star xi₁ * dualPrimalSchur K B i₁ i₂ * xi₂ := by
    calc dotProduct y (K⁻¹ *ᵥ y)
        = ∑ j₁ : n, (∑ i₁ ∈ x.support, B i₁ j₁ * x i₁) *
            ∑ j₂ : n, K⁻¹ j₁ j₂ * ∑ i₂ ∈ x.support, B i₂ j₂ * x i₂ := by
          simp only [dotProduct, mulVec, y, Finsupp.sum]
      _ = ∑ j₁ : n, ∑ j₂ : n, ∑ i₂ ∈ x.support, ∑ i₁ ∈ x.support,
            B i₁ j₁ * x i₁ * (K⁻¹ j₁ j₂ * (B i₂ j₂ * x i₂)) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j₁ : n, ∑ i₂ ∈ x.support, ∑ j₂ : n, ∑ i₁ ∈ x.support,
            B i₁ j₁ * x i₁ * (K⁻¹ j₁ j₂ * (B i₂ j₂ * x i₂)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₂ ∈ x.support, ∑ j₁ : n, ∑ j₂ : n, ∑ i₁ ∈ x.support,
            B i₁ j₁ * x i₁ * (K⁻¹ j₁ j₂ * (B i₂ j₂ * x i₂)) := Finset.sum_comm
      _ = ∑ i₂ ∈ x.support, ∑ j₁ : n, ∑ i₁ ∈ x.support, ∑ j₂ : n,
            B i₁ j₁ * x i₁ * (K⁻¹ j₁ j₂ * (B i₂ j₂ * x i₂)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₂ ∈ x.support, ∑ i₁ ∈ x.support, ∑ j₁ : n, ∑ j₂ : n,
            B i₁ j₁ * x i₁ * (K⁻¹ j₁ j₂ * (B i₂ j₂ * x i₂)) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i₁ ∈ x.support, ∑ i₂ ∈ x.support, ∑ j₁ : n, ∑ j₂ : n,
            B i₁ j₁ * x i₁ * (K⁻¹ j₁ j₂ * (B i₂ j₂ * x i₂)) := Finset.sum_comm
      _ = ∑ i₁ ∈ x.support, ∑ i₂ ∈ x.support, ∑ j₂ : n, ∑ j₁ : n,
            x i₁ * (B i₁ j₁ * K⁻¹ j₁ j₂ * B i₂ j₂) * x i₂ := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = x.sum fun i₁ xi₁ ↦ x.sum fun i₂ xi₂ ↦ star xi₁ * dualPrimalSchur K B i₁ i₂ * xi₂ := by
          simp only [Finsupp.sum, star_trivial, dualPrimalSchur_def, Matrix.mul_apply,
            transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact heq.symm ▸ hnonneg

section WithFintypeM

variable [Fintype m]

/-- The **dual-primal primal recovery map** `K⁻¹ *ᵥ (f - Bᵀ *ᵥ lam)` recovering the primal
solution from a Lagrange multiplier `lam`. -/
noncomputable def dualPrimalPrimalRecovery (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f : n → ℝ)
    (lam : m → ℝ) : n → ℝ :=
  K⁻¹ *ᵥ (f - Bᵀ *ᵥ lam)

/-- Definitional unfolding of `Matrix.dualPrimalPrimalRecovery`. -/
theorem dualPrimalPrimalRecovery_def (K : Matrix n n ℝ) (B : Matrix m n ℝ) (f : n → ℝ)
    (lam : m → ℝ) :
    dualPrimalPrimalRecovery K B f lam = K⁻¹ *ᵥ (f - Bᵀ *ᵥ lam) :=
  rfl

@[simp]
theorem dualPrimalPrimalRecovery_zero (K : Matrix n n ℝ) (B : Matrix m n ℝ) :
    dualPrimalPrimalRecovery K B 0 0 = 0 := by
  simp [dualPrimalPrimalRecovery_def]

/-- Additivity of `Matrix.dualPrimalPrimalRecovery` in `(f, lam)`. -/
theorem dualPrimalPrimalRecovery_add (K : Matrix n n ℝ) (B : Matrix m n ℝ)
    (f₁ f₂ : n → ℝ) (lam₁ lam₂ : m → ℝ) :
    dualPrimalPrimalRecovery K B (f₁ + f₂) (lam₁ + lam₂) =
      dualPrimalPrimalRecovery K B f₁ lam₁ + dualPrimalPrimalRecovery K B f₂ lam₂ := by
  simp only [dualPrimalPrimalRecovery_def, mulVec_add, sub_eq_add_neg, neg_add, add_add_add_comm]

/-- Scalar equivariance of `Matrix.dualPrimalPrimalRecovery` in `(f, lam)`. -/
theorem dualPrimalPrimalRecovery_smul (K : Matrix n n ℝ) (B : Matrix m n ℝ) (c : ℝ)
    (f : n → ℝ) (lam : m → ℝ) :
    dualPrimalPrimalRecovery K B (c • f) (c • lam) =
      c • dualPrimalPrimalRecovery K B f lam := by
  simp only [dualPrimalPrimalRecovery_def, mulVec_smul, ← smul_sub]

/-- Applying `K` to the recovered primal vector plus `Bᵀ *ᵥ lam` reconstructs `f` whenever `K` is
symmetric positive definite (so `IsUnit K.det`). -/
theorem mulVec_dualPrimalPrimalRecovery_add {K : Matrix n n ℝ} (hK : K.PosDef)
    (B : Matrix m n ℝ) (f : n → ℝ) (lam : m → ℝ) :
    K *ᵥ dualPrimalPrimalRecovery K B f lam + Bᵀ *ᵥ lam = f := by
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  rw [dualPrimalPrimalRecovery_def, mulVec_mulVec, mul_nonsing_inv K hunit, one_mulVec,
    sub_add_cancel]

/-- Applying the constraint matrix `B` to the recovered primal vector gives the Schur residual
`dualPrimalSchurRhs K B f - dualPrimalSchur K B *ᵥ lam`. -/
theorem constraint_mulVec_dualPrimalPrimalRecovery (K : Matrix n n ℝ) (B : Matrix m n ℝ)
    (f : n → ℝ) (lam : m → ℝ) :
    B *ᵥ dualPrimalPrimalRecovery K B f lam =
      dualPrimalSchurRhs K B f - dualPrimalSchur K B *ᵥ lam := by
  rw [dualPrimalPrimalRecovery_def, mulVec_sub, mulVec_sub, dualPrimalSchurRhs_eq_mulVec,
    dualPrimalSchur_mulVec]

/-- When `K` is symmetric positive definite and `Bᵀ.mulVec` is injective, the dual-primal Schur
complement `Matrix.dualPrimalSchur K B` is symmetric positive definite. -/
theorem posDef_dualPrimalSchur {K : Matrix n n ℝ} (hK : K.PosDef) {B : Matrix m n ℝ}
    (hB : Function.Injective Bᵀ.mulVec) :
    (dualPrimalSchur K B).PosDef := by
  classical
  have hS : (dualPrimalSchur K B).IsSymm := isSymm_dualPrimalSchur hK B
  cases isEmpty_or_nonempty m with
  | inl _ =>
    exact PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦
      False.elim (hx (Subsingleton.elim x 0))
  | inr _ =>
    obtain ⟨v, hv1, heig⟩ := hS.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hBv_ne : Bᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv_ne (hB (by rwa [mulVec_zero]))
    have hpos_quad : 0 < dotProduct (Bᵀ *ᵥ v) (K⁻¹ *ᵥ (Bᵀ *ᵥ v)) := by
      simpa only [star_trivial] using hK.inv.dotProduct_mulVec_pos hBv_ne
    have hquad_eq : dotProduct (Bᵀ *ᵥ v) (K⁻¹ *ᵥ (Bᵀ *ᵥ v)) = hS.minEigenvalue := by
      rw [dotProduct_comm, dotProduct_transpose_mulVec, ← dualPrimalSchur_mulVec, heig,
        dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hmin_pos : 0 < hS.minEigenvalue := hquad_eq ▸ hpos_quad
    have hcomp :
        ((1 : Matrix m m ℝ)ᵀ * dualPrimalSchur K B * (1 : Matrix m m ℝ)).PosDef :=
      posDef_transpose_mul_mul hS hmin_pos fun y ↦ by
        simpa only [one_mulVec] using hS.minEigenvalue_mul_dotProduct_le y
    simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using hcomp

/-- When `K` is symmetric positive definite and `Bᵀ.mulVec` is injective,
`Matrix.dualPrimalSchur K B` is invertible (`IsUnit`). -/
theorem isUnit_dualPrimalSchur [DecidableEq m] {K : Matrix n n ℝ} (hK : K.PosDef)
    {B : Matrix m n ℝ} (hB : Function.Injective Bᵀ.mulVec) :
    IsUnit (dualPrimalSchur K B) :=
  (posDef_dualPrimalSchur hK hB).isUnit

/-- When `K` is symmetric positive definite and `Bᵀ.mulVec` is injective,
`(Matrix.dualPrimalSchur K B).det` is a unit. -/
theorem isUnit_det_dualPrimalSchur [DecidableEq m] {K : Matrix n n ℝ} (hK : K.PosDef)
    {B : Matrix m n ℝ} (hB : Function.Injective Bᵀ.mulVec) :
    IsUnit (dualPrimalSchur K B).det :=
  (isUnit_iff_isUnit_det _).mp (isUnit_dualPrimalSchur hK hB)

/-- Exact equivalence between the dual-primal saddle-point system and the reduced Schur
complement equation together with primal recovery, for symmetric positive definite `K`. -/
theorem isDualPrimalSaddlePoint_iff_schurComplement {K : Matrix n n ℝ} (hK : K.PosDef)
    (B : Matrix m n ℝ) (f w : n → ℝ) (lam : m → ℝ) :
    IsDualPrimalSaddlePoint K B f w lam ↔
      (dualPrimalSchur K B *ᵥ lam = dualPrimalSchurRhs K B f ∧
        w = dualPrimalPrimalRecovery K B f lam) := by
  have hunit : IsUnit K.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  constructor
  · rintro ⟨h1, h2⟩
    have hw : w = dualPrimalPrimalRecovery K B f lam := by
      have hKw : K *ᵥ w = f - Bᵀ *ᵥ lam := eq_sub_of_add_eq h1
      calc w = (K⁻¹ * K) *ᵥ w := by rw [nonsing_inv_mul K hunit, one_mulVec]
        _ = K⁻¹ *ᵥ (K *ᵥ w) := (mulVec_mulVec _ _ _).symm
        _ = dualPrimalPrimalRecovery K B f lam := by rw [hKw, dualPrimalPrimalRecovery_def]
    refine ⟨?_, hw⟩
    have hcon := congrArg (B *ᵥ ·) hw
    rw [h2, constraint_mulVec_dualPrimalPrimalRecovery] at hcon
    exact (sub_eq_zero.mp hcon.symm).symm
  · rintro ⟨hS, rfl⟩
    refine ⟨mulVec_dualPrimalPrimalRecovery_add hK B f lam, ?_⟩
    rw [constraint_mulVec_dualPrimalPrimalRecovery, hS, sub_self]

/-- Bridge to `Matrix.galerkinStiffness`: for any linearly independent family `Φ`, any symmetric
coercive bilinear form `a` on `span(Φ)`, and any constraint matrix `B` with injective `Bᵀ.mulVec`,
the dual-primal Schur complement of the Galerkin stiffness matrix `K_{a, Φ}` is symmetric
positive definite. -/
theorem posDef_dualPrimalSchur_galerkinStiffness {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : n → V} (hli : LinearIndependent ℝ Φ)
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ w ∈ Submodule.span ℝ (Set.range Φ), α * ‖w‖ ^ 2 ≤ a w w)
    {B : Matrix m n ℝ} (hB : Function.Injective Bᵀ.mulVec) :
    (dualPrimalSchur (galerkinStiffness a Φ) B).PosDef :=
  posDef_dualPrimalSchur (posDef_galerkinStiffness hli hsym hα hcoer) hB

end WithFintypeM

end SchurComplement

section SaddlePointUniqueness

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Uniqueness of dual-primal saddle-point solutions when `K` is symmetric positive definite and
`Bᵀ.mulVec` is injective. -/
theorem eq_of_isDualPrimalSaddlePoint {K : Matrix n n ℝ} (hK : K.PosDef) {B : Matrix m n ℝ}
    (hB : Function.Injective Bᵀ.mulVec) {f w₁ w₂ : n → ℝ} {lam₁ lam₂ : m → ℝ}
    (h₁ : IsDualPrimalSaddlePoint K B f w₁ lam₁)
    (h₂ : IsDualPrimalSaddlePoint K B f w₂ lam₂) :
    w₁ = w₂ ∧ lam₁ = lam₂ := by
  classical
  rw [isDualPrimalSaddlePoint_iff_schurComplement hK] at h₁ h₂
  have hlam : lam₁ = lam₂ :=
    (posDef_dualPrimalSchur hK hB).mulVec_injective (h₁.1.trans h₂.1.symm)
  exact ⟨by rw [h₁.2, h₂.2, hlam], hlam⟩

/-- Existence and uniqueness of the dual-primal saddle-point solution `(w, lam)` when `K` is
symmetric positive definite and `Bᵀ.mulVec` is injective. -/
theorem existsUnique_dualPrimalSaddlePoint {K : Matrix n n ℝ} (hK : K.PosDef)
    {B : Matrix m n ℝ} (hB : Function.Injective Bᵀ.mulVec) (f : n → ℝ) :
    ∃! p : (n → ℝ) × (m → ℝ), IsDualPrimalSaddlePoint K B f p.1 p.2 := by
  classical
  have hS_unit : IsUnit (dualPrimalSchur K B).det := isUnit_det_dualPrimalSchur hK hB
  let lam : m → ℝ := (dualPrimalSchur K B)⁻¹ *ᵥ dualPrimalSchurRhs K B f
  let w : n → ℝ := dualPrimalPrimalRecovery K B f lam
  have hsol : IsDualPrimalSaddlePoint K B f w lam := by
    rw [isDualPrimalSaddlePoint_iff_schurComplement hK]
    exact ⟨by dsimp [lam]; rw [mulVec_mulVec, mul_nonsing_inv _ hS_unit, one_mulVec], rfl⟩
  refine ⟨(w, lam), hsol, fun q hq ↦ ?_⟩
  obtain ⟨hw, hlam⟩ := eq_of_isDualPrimalSaddlePoint hK hB hq hsol
  exact Prod.ext hw hlam

end SaddlePointUniqueness

/-! ### 2. Constrained Quadratic Energy and Parallel Block-Diagonal Decomposition -/

section QuadEnergy

variable {n m : Type*} [Fintype n]

/-- The **matrix quadratic energy functional** `(1 / 2) * (v ⬝ᵥ K *ᵥ v) - f ⬝ᵥ v`. -/
noncomputable def quadEnergy (K : Matrix n n ℝ) (f v : n → ℝ) : ℝ :=
  (1 / 2) * dotProduct v (K *ᵥ v) - dotProduct f v

/-- Definitional unfolding of `Matrix.quadEnergy`. -/
theorem quadEnergy_def (K : Matrix n n ℝ) (f v : n → ℝ) :
    quadEnergy K f v = (1 / 2) * dotProduct v (K *ᵥ v) - dotProduct f v :=
  rfl

@[simp]
theorem quadEnergy_zero_right (K : Matrix n n ℝ) (f : n → ℝ) : quadEnergy K f 0 = 0 := by
  simp [quadEnergy_def]

@[simp]
theorem quadEnergy_zero_left (f v : n → ℝ) :
    quadEnergy (0 : Matrix n n ℝ) f v = -dotProduct f v := by
  simp [quadEnergy_def]

@[simp]
theorem quadEnergy_zero_rhs (K : Matrix n n ℝ) (v : n → ℝ) :
    quadEnergy K 0 v = (1 / 2) * dotProduct v (K *ᵥ v) := by
  simp [quadEnergy_def]

@[simp]
theorem quadEnergy_add (K₁ K₂ : Matrix n n ℝ) (f₁ f₂ v : n → ℝ) :
    quadEnergy (K₁ + K₂) (f₁ + f₂) v = quadEnergy K₁ f₁ v + quadEnergy K₂ f₂ v := by
  simp only [quadEnergy_def, add_mulVec, dotProduct_add, add_dotProduct]
  ring

@[simp]
theorem quadEnergy_smul (c : ℝ) (K : Matrix n n ℝ) (f v : n → ℝ) :
    quadEnergy (c • K) (c • f) v = c * quadEnergy K f v := by
  simp only [quadEnergy_def, smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Sign-reversal invariance of `Matrix.quadEnergy` under `(f, v) ↦ (-f, -v)`. -/
theorem quadEnergy_neg_neg (K : Matrix n n ℝ) (f v : n → ℝ) :
    quadEnergy K (-f) (-v) = quadEnergy K f v := by
  simp only [quadEnergy_def, mulVec_neg, neg_dotProduct_neg]

/-- Finite-sum additivity of `Matrix.quadEnergy` in `(K, f)`. -/
theorem quadEnergy_sum {ι : Type*} (s : Finset ι) (K : ι → Matrix n n ℝ)
    (f : ι → n → ℝ) (v : n → ℝ) :
    quadEnergy (∑ i ∈ s, K i) (∑ i ∈ s, f i) v = ∑ i ∈ s, quadEnergy (K i) (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, quadEnergy_add, ih]

/-- **Constrained quadratic excess identity**: for symmetric `K`, if `(w, lam)` is a dual-primal
saddle point and `v ∈ ker B`, then
`quadEnergy K f v - quadEnergy K f w = (1 / 2) * ((v - w) ⬝ᵥ K *ᵥ (v - w))`. -/
theorem quadEnergy_sub_of_kernel [Fintype m] {K : Matrix n n ℝ} (hK : K.IsSymm)
    {B : Matrix m n ℝ} {f v w : n → ℝ} {lam : m → ℝ}
    (hv : B *ᵥ v = 0) (hsaddle : IsDualPrimalSaddlePoint K B f w lam) :
    quadEnergy K f v - quadEnergy K f w = (1 / 2) * dotProduct (v - w) (K *ᵥ (v - w)) := by
  have hsym_vw : dotProduct w (K *ᵥ (v - w)) = dotProduct (v - w) (K *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK.eq, dotProduct_comm]
  have hv_split : v = w + (v - w) := (add_sub_cancel w v).symm
  have hker : B *ᵥ (v - w) = 0 := by rw [mulVec_sub, hv, hsaddle.2, sub_zero]
  have hlag : dotProduct (v - w) (K *ᵥ w) - dotProduct f (v - w) = 0 := by
    rw [dotProduct_comm f (v - w), ← dotProduct_sub]
    have hKw_sub : K *ᵥ w - f = -(Bᵀ *ᵥ lam) := by rw [← hsaddle.1]; ring
    rw [hKw_sub, dotProduct_neg, dotProduct_transpose_mulVec, hker, dotProduct_zero, neg_zero]
  conv_lhs => rw [hv_split]
  simp only [quadEnergy_def, mulVec_add, dotProduct_add, add_dotProduct]
  linarith [hsym_vw, hlag]

/-- Non-strict constrained global minimality of a dual-primal saddle point for positive semidefinite
`K`. -/
theorem quadEnergy_le_of_dualPrimalSaddlePoint [Fintype m] {K : Matrix n n ℝ} (hK : K.PosSemidef)
    {B : Matrix m n ℝ} {f v w : n → ℝ} {lam : m → ℝ}
    (hv : B *ᵥ v = 0) (hsaddle : IsDualPrimalSaddlePoint K B f w lam) :
    quadEnergy K f w ≤ quadEnergy K f v := by
  rw [← sub_nonneg, quadEnergy_sub_of_kernel hK.isHermitian.isSymm hv hsaddle]
  have hnn : 0 ≤ dotProduct (v - w) (K *ᵥ (v - w)) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (v - w)
  linarith

/-- Strict constrained global minimality of a dual-primal saddle point on `ker B` for symmetric
positive definite `K`. -/
theorem quadEnergy_lt_of_dualPrimalSaddlePoint [Fintype m] {K : Matrix n n ℝ} (hK : K.PosDef)
    {B : Matrix m n ℝ} {f v w : n → ℝ} {lam : m → ℝ}
    (hv : B *ᵥ v = 0) (hsaddle : IsDualPrimalSaddlePoint K B f w lam) (hne : v ≠ w) :
    quadEnergy K f w < quadEnergy K f v := by
  rw [← sub_pos, quadEnergy_sub_of_kernel hK.isHermitian.isSymm hv hsaddle]
  have hpos : 0 < dotProduct (v - w) (K *ᵥ (v - w)) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

/-- Uniqueness characterization of the constrained quadratic energy minimizer at a dual-primal
saddle point when `K` is symmetric positive definite. -/
theorem quadEnergy_eq_iff_of_dualPrimalSaddlePoint [Fintype m] {K : Matrix n n ℝ} (hK : K.PosDef)
    {B : Matrix m n ℝ} {f v w : n → ℝ} {lam : m → ℝ}
    (hv : B *ᵥ v = 0) (hsaddle : IsDualPrimalSaddlePoint K B f w lam) :
    quadEnergy K f v = quadEnergy K f w ↔ v = w :=
  ⟨fun heq ↦ by
    by_contra hne
    exact ne_of_gt (quadEnergy_lt_of_dualPrimalSaddlePoint hK hv hsaddle hne) heq,
    fun h ↦ h ▸ rfl⟩

end QuadEnergy

section BlockDiagonalDecomposition

section UniformBlocks

variable {W₁ W₂ W P R : Type*} [DecidableEq P]

/-- Entrywise action of `Matrix.blockDiagonal K` on a product-indexed vector `v : W₂ × P → R`. -/
private theorem blockDiagonal_mulVec_apply [Fintype P] [Fintype W₂] [NonUnitalNonAssocSemiring R]
    (K : P → Matrix W₁ W₂ R) (v : W₂ × P → R) (w : W₁) (p : P) :
    (blockDiagonal K *ᵥ v) (w, p) = (K p *ᵥ fun w' ↦ v (w', p)) w := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, blockDiagonal_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro p' _ hp'
    exact Finset.sum_eq_zero fun w' _ ↦ by simp [Ne.symm hp']
  · simp

/-- Blockwise decoupling of `Matrix.blockDiagonal K *ᵥ v`. -/
theorem blockDiagonal_mulVec [Fintype P] [Fintype W₂] [NonUnitalNonAssocSemiring R]
    (K : P → Matrix W₁ W₂ R) (v : W₂ × P → R) :
    blockDiagonal K *ᵥ v = fun wp ↦ (K wp.2 *ᵥ fun w' ↦ v (w', wp.2)) wp.1 :=
  funext fun ⟨w, p⟩ ↦ blockDiagonal_mulVec_apply K v w p

/-- Bilinear pairing decoupling `u ⬝ᵥ (blockDiagonal K *ᵥ v) = ∑ p, u_p ⬝ᵥ (K p *ᵥ v_p)`. -/
theorem dotProduct_blockDiagonal_mulVec [Fintype P] [Fintype W₁] [Fintype W₂]
    [NonUnitalNonAssocSemiring R]
    (u : W₁ × P → R) (K : P → Matrix W₁ W₂ R) (v : W₂ × P → R) :
    dotProduct u (blockDiagonal K *ᵥ v) =
      ∑ p : P, dotProduct (fun w ↦ u (w, p)) (K p *ᵥ fun w ↦ v (w, p)) := by
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]

/-- Exact patchwise additive decomposition of `Matrix.quadEnergy` for uniform block-diagonal
matrices `Matrix.blockDiagonal K` on `W × P`. -/
theorem quadEnergy_blockDiagonal [Fintype P] [Fintype W]
    (K : P → Matrix W W ℝ) (f v : W × P → ℝ) :
    quadEnergy (blockDiagonal K) f v =
      ∑ p : P, quadEnergy (K p) (fun w ↦ f (w, p)) (fun w ↦ v (w, p)) := by
  rw [quadEnergy_def, dotProduct_blockDiagonal_mulVec]
  have hf : dotProduct f v = ∑ p : P, dotProduct (fun w ↦ f (w, p)) (fun w ↦ v (w, p)) := by
    simp only [dotProduct, Fintype.sum_prod_type_right]
  rw [hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Uniform block-diagonal matrices `Matrix.blockDiagonal K` are symmetric positive definite if and
only if every diagonal block `K p` is symmetric positive definite. -/
theorem posDef_blockDiagonal_iff [Finite P] [Finite W] {K : P → Matrix W W ℝ} :
    (blockDiagonal K).PosDef ↔ ∀ p : P, (K p).PosDef := by
  cases nonempty_fintype P
  cases nonempty_fintype W
  constructor
  · intro hK p
    have he : Function.Injective (fun w : W ↦ (w, p)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    have hsub : (blockDiagonal K).submatrix (fun w ↦ (w, p)) (fun w ↦ (w, p)) = K p := by
      ext i j; exact blockDiagonal_apply_eq K i j p
    exact hsub ▸ hK.submatrix he
  · intro hK
    have hsym : (blockDiagonal K).IsSymm := by
      rw [IsSymm, blockDiagonal_transpose]
      congr 1; exact funext fun p ↦ (hK p).isHermitian.isSymm.eq
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
    rw [star_trivial, dotProduct_blockDiagonal_mulVec]
    obtain ⟨⟨w₀, p₀⟩, hwp⟩ := Function.ne_iff.mp hv
    have hv_p₀ : (fun w ↦ v (w, p₀)) ≠ 0 := fun h0 ↦ hwp (congrFun h0 w₀)
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    · simpa only [star_trivial] using (hK p).posSemidef.dotProduct_mulVec_nonneg _
    · simpa only [star_trivial] using (hK p₀).dotProduct_mulVec_pos hv_p₀

end UniformBlocks

section DependentBlocks

variable {P R : Type*} {m' n' : P → Type*} [DecidableEq P]

/-- Entrywise action of `Matrix.blockDiagonal' K` on a sigma-indexed vector
`v : (Σ p, n' p) → R`. -/
theorem blockDiagonal'_mulVec_apply [Fintype P] [∀ p, Fintype (n' p)]
    [NonUnitalNonAssocSemiring R]
    (K : ∀ p, Matrix (m' p) (n' p) R) (v : (Σ p, n' p) → R) (p : P) (i : m' p) :
    (blockDiagonal' K *ᵥ v) ⟨p, i⟩ = (K p *ᵥ fun j ↦ v ⟨p, j⟩) i := by
  simp only [mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single p]
  · simp [blockDiagonal'_apply_eq]
  · intro p' _ hp'
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [blockDiagonal'_apply_ne K i j hp'.symm, zero_mul]
  · simp

/-- Blockwise decoupling of `Matrix.blockDiagonal' K *ᵥ v` for dependent patch DOF types. -/
theorem blockDiagonal'_mulVec [Fintype P] [∀ p, Fintype (n' p)] [NonUnitalNonAssocSemiring R]
    (K : ∀ p, Matrix (m' p) (n' p) R) (v : (Σ p, n' p) → R) :
    blockDiagonal' K *ᵥ v = fun pi ↦ (K pi.1 *ᵥ fun j ↦ v ⟨pi.1, j⟩) pi.2 :=
  funext fun ⟨p, i⟩ ↦ blockDiagonal'_mulVec_apply K v p i

/-- Bilinear pairing decoupling `u ⬝ᵥ (blockDiagonal' K *ᵥ v) = ∑ p, u_p ⬝ᵥ (K p *ᵥ v_p)`
for dependent patch DOF types. -/
theorem dotProduct_blockDiagonal'_mulVec [Fintype P] [∀ p, Fintype (m' p)]
    [∀ p, Fintype (n' p)] [NonUnitalNonAssocSemiring R]
    (u : (Σ p, m' p) → R) (K : ∀ p, Matrix (m' p) (n' p) R) (v : (Σ p, n' p) → R) :
    dotProduct u (blockDiagonal' K *ᵥ v) =
      ∑ p : P, dotProduct (fun i ↦ u ⟨p, i⟩) (K p *ᵥ fun j ↦ v ⟨p, j⟩) := by
  simp only [dotProduct, Fintype.sum_sigma, blockDiagonal'_mulVec_apply]

/-- Exact patchwise additive decomposition of `Matrix.quadEnergy` for dependent block-diagonal
matrices `Matrix.blockDiagonal' K` on `Σ p, ι p`. -/
theorem quadEnergy_blockDiagonal' [Fintype P] {ι : P → Type*} [∀ p, Fintype (ι p)]
    (K : ∀ p, Matrix (ι p) (ι p) ℝ) (f v : (Σ p, ι p) → ℝ) :
    quadEnergy (blockDiagonal' K) f v =
      ∑ p : P, quadEnergy (K p) (fun i ↦ f ⟨p, i⟩) (fun i ↦ v ⟨p, i⟩) := by
  rw [quadEnergy_def, dotProduct_blockDiagonal'_mulVec]
  have hf : dotProduct f v = ∑ p : P, dotProduct (fun i ↦ f ⟨p, i⟩) (fun i ↦ v ⟨p, i⟩) := by
    simp only [dotProduct, Fintype.sum_sigma]
  rw [hf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Dependent block-diagonal matrices `Matrix.blockDiagonal' K` are symmetric positive definite if
and only if every patch block `K p` is symmetric positive definite. -/
theorem posDef_blockDiagonal'_iff [Finite P] {ι : P → Type*} [∀ p, Finite (ι p)]
    {K : ∀ p, Matrix (ι p) (ι p) ℝ} :
    (blockDiagonal' K).PosDef ↔ ∀ p : P, (K p).PosDef := by
  cases nonempty_fintype P
  let _ : ∀ p, Fintype (ι p) := fun p ↦ Fintype.ofFinite (ι p)
  constructor
  · intro hK p
    have he : Function.Injective (fun i : ι p ↦ (⟨p, i⟩ : Σ q, ι q)) := fun _ _ h ↦ by
      cases h; rfl
    have hsub : (blockDiagonal' K).submatrix (fun i ↦ ⟨p, i⟩) (fun i ↦ ⟨p, i⟩) = K p := by
      ext i j; exact blockDiagonal'_apply_eq K p i j
    exact hsub ▸ hK.submatrix he
  · intro hK
    have hsym : (blockDiagonal' K).IsSymm := by
      rw [IsSymm, blockDiagonal'_transpose]
      congr 1; exact funext fun p ↦ (hK p).isHermitian.isSymm.eq
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hsym) fun v hv ↦ ?_
    rw [star_trivial, dotProduct_blockDiagonal'_mulVec]
    obtain ⟨⟨p₀, i₀⟩, hpi⟩ := Function.ne_iff.mp hv
    have hv_p₀ : (fun i ↦ v ⟨p₀, i⟩) ≠ 0 := fun h0 ↦ hpi (congrFun h0 i₀)
    refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, Finset.mem_univ p₀, ?_⟩
    · simpa only [star_trivial] using (hK p).posSemidef.dotProduct_mulVec_nonneg _
    · simpa only [star_trivial] using (hK p₀).dotProduct_mulVec_pos hv_p₀

/-- Blockwise inversion of a dependent block-diagonal matrix whose diagonal blocks are all
symmetric positive definite (so every block has invertible determinant). -/
theorem blockDiagonal'_inv_of_posDef [Fintype P] {ι : P → Type*} [∀ p, Fintype (ι p)]
    [∀ p, DecidableEq (ι p)] {K : ∀ p, Matrix (ι p) (ι p) ℝ}
    (hK : ∀ p, (K p).PosDef) :
    (blockDiagonal' K)⁻¹ = blockDiagonal' fun p ↦ (K p)⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [← blockDiagonal'_mul]
  have h1 : (fun p ↦ K p * (K p)⁻¹) = 1 := funext fun p ↦
    mul_nonsing_inv (K p) (isUnit_iff_ne_zero.mpr (hK p).det_pos.ne')
  rw [h1, blockDiagonal'_one]

/-- Parallel patchwise assembly of the dual-primal Schur complement `F = ∑ p, B_p K_p⁻¹ B_pᵀ` for
a dependent block-diagonal SPD stiffness matrix `K = blockDiagonal' K_patch`. -/
theorem dualPrimalSchur_blockDiagonal' [Fintype P] {m : Type*} {ι : P → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {K : ∀ p, Matrix (ι p) (ι p) ℝ} (hK : ∀ p, (K p).PosDef)
    (B : Matrix m (Σ p, ι p) ℝ) :
    dualPrimalSchur (blockDiagonal' K) B =
      ∑ p : P, dualPrimalSchur (K p) (Matrix.of fun i j ↦ B i ⟨p, j⟩) := by
  ext i j
  rw [dualPrimalSchur_def, blockDiagonal'_inv_of_posDef hK]
  have hrow (p : P) (k : ι p) :
      (B * blockDiagonal' fun p' ↦ (K p')⁻¹) i ⟨p, k⟩ =
        ∑ l : ι p, B i ⟨p, l⟩ * (K p)⁻¹ l k := by
    simp only [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single p]
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [blockDiagonal'_apply_eq]
    · intro p' _ hp'
      exact Finset.sum_eq_zero fun l _ ↦ by
        rw [blockDiagonal'_apply_ne _ l k hp', mul_zero]
    · simp
  simp only [Matrix.mul_apply, Fintype.sum_sigma, hrow, Matrix.sum_apply, dualPrimalSchur_def,
    transpose_apply, of_apply]

/-- Parallel patchwise assembly of the dual-primal Schur right-hand side
`(B * K⁻¹) *ᵥ f = ∑ p, (B_p * K_p⁻¹) *ᵥ f_p` for dependent block-diagonal SPD stiffness matrices. -/
theorem dualPrimalSchurRhs_blockDiagonal' [Fintype P] {m : Type*} {ι : P → Type*}
    [∀ p, Fintype (ι p)] [∀ p, DecidableEq (ι p)]
    {K : ∀ p, Matrix (ι p) (ι p) ℝ} (hK : ∀ p, (K p).PosDef)
    (B : Matrix m (Σ p, ι p) ℝ) (f : (Σ p, ι p) → ℝ) :
    dualPrimalSchurRhs (blockDiagonal' K) B f =
      ∑ p : P, dualPrimalSchurRhs (K p) (Matrix.of fun i j ↦ B i ⟨p, j⟩) (fun k ↦ f ⟨p, k⟩) := by
  ext i
  rw [dualPrimalSchurRhs_eq_mulVec, blockDiagonal'_inv_of_posDef hK, blockDiagonal'_mulVec]
  simp only [mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply, dualPrimalSchurRhs_eq_mulVec,
    of_apply]

end DependentBlocks

end BlockDiagonalDecomposition

/-! ### 3. Harmonic Spring Patch Interior Equilibrium -/

section SpringPatch

variable {nI nΓ : Type*} [Fintype nI] [Fintype nΓ]

/-- The **harmonic spring patch quadratic energy**
`(1 / 2) * (x_I ⬝ᵥ K_II *ᵥ x_I) + x_I ⬝ᵥ (K_IΓ *ᵥ x_Γ)` for interior state `x_I` and interface
trace `x_Γ`. -/
noncomputable def springPatchEnergy (K_II : Matrix nI nI ℝ) (K_IΓ : Matrix nI nΓ ℝ)
    (x_Γ : nΓ → ℝ) (x_I : nI → ℝ) : ℝ :=
  (1 / 2) * dotProduct x_I (K_II *ᵥ x_I) + dotProduct x_I (K_IΓ *ᵥ x_Γ)

/-- Definitional unfolding of `Matrix.springPatchEnergy`. -/
theorem springPatchEnergy_def (K_II : Matrix nI nI ℝ) (K_IΓ : Matrix nI nΓ ℝ)
    (x_Γ : nΓ → ℝ) (x_I : nI → ℝ) :
    springPatchEnergy K_II K_IΓ x_Γ x_I =
      (1 / 2) * dotProduct x_I (K_II *ᵥ x_I) + dotProduct x_I (K_IΓ *ᵥ x_Γ) :=
  rfl

/-- Identification of `Matrix.springPatchEnergy` with `Matrix.quadEnergy` at force
`-(K_IΓ *ᵥ x_Γ)`. -/
theorem springPatchEnergy_eq_quadEnergy (K_II : Matrix nI nI ℝ) (K_IΓ : Matrix nI nΓ ℝ)
    (x_Γ : nΓ → ℝ) (x_I : nI → ℝ) :
    springPatchEnergy K_II K_IΓ x_Γ x_I = quadEnergy K_II (-(K_IΓ *ᵥ x_Γ)) x_I := by
  rw [springPatchEnergy_def, quadEnergy_def, neg_dotProduct, dotProduct_comm x_I (K_IΓ *ᵥ x_Γ),
    sub_neg_eq_add]

@[simp]
theorem springPatchEnergy_zero_interior (K_II : Matrix nI nI ℝ) (K_IΓ : Matrix nI nΓ ℝ)
    (x_Γ : nΓ → ℝ) :
    springPatchEnergy K_II K_IΓ x_Γ 0 = 0 := by
  simp [springPatchEnergy_def]

@[simp]
theorem springPatchEnergy_zero_interface (K_II : Matrix nI nI ℝ) (K_IΓ : Matrix nI nΓ ℝ)
    (x_I : nI → ℝ) :
    springPatchEnergy K_II K_IΓ 0 x_I = (1 / 2) * dotProduct x_I (K_II *ᵥ x_I) := by
  simp [springPatchEnergy_def]

variable [DecidableEq nI]

/-- The **harmonic spring patch interior equilibrium linear map** sending an interface trace
`x_Γ` to the static-condensation equilibrium `-K_II⁻¹ *ᵥ (K_IΓ *ᵥ x_Γ)`. -/
noncomputable def springPatchEquilibriumLinearMap (K_II : Matrix nI nI ℝ)
    (K_IΓ : Matrix nI nΓ ℝ) : (nΓ → ℝ) →ₗ[ℝ] (nI → ℝ) where
  toFun x_Γ := -K_II⁻¹ *ᵥ (K_IΓ *ᵥ x_Γ)
  map_add' _ _ := by rw [mulVec_add, mulVec_add]
  map_smul' _ _ := by rw [mulVec_smul, mulVec_smul, RingHom.id_apply]

@[simp, grind =]
theorem springPatchEquilibriumLinearMap_apply (K_II : Matrix nI nI ℝ) (K_IΓ : Matrix nI nΓ ℝ)
    (x_Γ : nΓ → ℝ) :
    springPatchEquilibriumLinearMap K_II K_IΓ x_Γ = -K_II⁻¹ *ᵥ (K_IΓ *ᵥ x_Γ) :=
  rfl

/-- **Euler–Lagrange characterization** of the harmonic spring patch interior equilibrium when
`K_II` is symmetric positive definite. -/
theorem mulVec_add_eq_zero_iff_eq_springPatchEquilibrium {K_II : Matrix nI nI ℝ} (hK : K_II.PosDef)
    (K_IΓ : Matrix nI nΓ ℝ) (x_Γ : nΓ → ℝ) (x_I : nI → ℝ) :
    K_II *ᵥ x_I + K_IΓ *ᵥ x_Γ = 0 ↔
      x_I = springPatchEquilibriumLinearMap K_II K_IΓ x_Γ := by
  have hunit : IsUnit K_II.det := isUnit_iff_ne_zero.mpr hK.det_pos.ne'
  rw [springPatchEquilibriumLinearMap_apply, neg_mulVec]
  constructor
  · intro h
    have hK_eq : K_II *ᵥ x_I = -(K_IΓ *ᵥ x_Γ) := eq_neg_of_add_eq_zero_left h
    calc x_I = (K_II⁻¹ * K_II) *ᵥ x_I := by rw [nonsing_inv_mul K_II hunit, one_mulVec]
      _ = K_II⁻¹ *ᵥ (K_II *ᵥ x_I) := (mulVec_mulVec _ _ _).symm
      _ = -(K_II⁻¹ *ᵥ (K_IΓ *ᵥ x_Γ)) := by rw [hK_eq, mulVec_neg]
  · rintro rfl
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv K_II hunit, one_mulVec, neg_add_cancel]

/-- **Quadratic energy expansion** of `Matrix.springPatchEnergy` around the harmonic interior
equilibrium `x_I* = springPatchEquilibriumLinearMap K_II K_IΓ x_Γ`. -/
theorem springPatchEnergy_sub_equilibrium {K_II : Matrix nI nI ℝ} (hK : K_II.PosDef)
    (K_IΓ : Matrix nI nΓ ℝ) (x_Γ : nΓ → ℝ) (x_I : nI → ℝ) :
    springPatchEnergy K_II K_IΓ x_Γ x_I -
        springPatchEnergy K_II K_IΓ x_Γ (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) =
      (1 / 2) * dotProduct (x_I - springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)
        (K_II *ᵥ (x_I - springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)) := by
  let B0 : Matrix Empty nI ℝ := 0
  have hsaddle : IsDualPrimalSaddlePoint K_II B0 (-(K_IΓ *ᵥ x_Γ))
      (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) 0 := by
    refine ⟨?_, by simp [B0]⟩
    have hel := (mulVec_add_eq_zero_iff_eq_springPatchEquilibrium hK K_IΓ x_Γ
      (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)).mpr rfl
    rw [mulVec_zero, add_zero]
    exact eq_neg_of_add_eq_zero_left hel
  simpa only [springPatchEnergy_eq_quadEnergy] using
    quadEnergy_sub_of_kernel (B := B0) hK.isHermitian.isSymm (by simp [B0]) hsaddle

/-- Exact Schur-complement interface energy value attained at the harmonic interior equilibrium. -/
theorem springPatchEnergy_equilibrium_eq {K_II : Matrix nI nI ℝ} (hK : K_II.PosDef)
    (K_IΓ : Matrix nI nΓ ℝ) (x_Γ : nΓ → ℝ) :
    springPatchEnergy K_II K_IΓ x_Γ (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) =
      -(1 / 2) * dotProduct x_Γ ((K_IΓᵀ * K_II⁻¹ * K_IΓ) *ᵥ x_Γ) := by
  have hel := (mulVec_add_eq_zero_iff_eq_springPatchEquilibrium hK K_IΓ x_Γ
    (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)).mpr rfl
  have hKeq : K_II *ᵥ springPatchEquilibriumLinearMap K_II K_IΓ x_Γ = -(K_IΓ *ᵥ x_Γ) :=
    eq_neg_of_add_eq_zero_left hel
  rw [springPatchEnergy_def, hKeq, dotProduct_neg]
  have hschur : dotProduct (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) (K_IΓ *ᵥ x_Γ) =
      -dotProduct x_Γ ((K_IΓᵀ * K_II⁻¹ * K_IΓ) *ᵥ x_Γ) := by
    rw [springPatchEquilibriumLinearMap_apply, neg_mulVec, neg_dotProduct,
      ← dotProduct_transpose_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  linarith

/-- Non-strict minimization of `Matrix.springPatchEnergy` at the harmonic interior equilibrium. -/
theorem springPatchEnergy_equilibrium_le {K_II : Matrix nI nI ℝ} (hK : K_II.PosDef)
    (K_IΓ : Matrix nI nΓ ℝ) (x_Γ : nΓ → ℝ) (x_I : nI → ℝ) :
    springPatchEnergy K_II K_IΓ x_Γ (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) ≤
      springPatchEnergy K_II K_IΓ x_Γ x_I := by
  rw [← sub_nonneg, springPatchEnergy_sub_equilibrium hK]
  have hnn : 0 ≤ dotProduct (x_I - springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)
      (K_II *ᵥ (x_I - springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)) := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- **Unique strict minimization** of `Matrix.springPatchEnergy` over interior displacements at the
harmonic equilibrium `springPatchEquilibriumLinearMap K_II K_IΓ x_Γ`. -/
theorem springPatchEnergy_equilibrium_lt_of_ne {K_II : Matrix nI nI ℝ} (hK : K_II.PosDef)
    (K_IΓ : Matrix nI nΓ ℝ) (x_Γ : nΓ → ℝ) {x_I : nI → ℝ}
    (hne : x_I ≠ springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) :
    springPatchEnergy K_II K_IΓ x_Γ (springPatchEquilibriumLinearMap K_II K_IΓ x_Γ) <
      springPatchEnergy K_II K_IΓ x_Γ x_I := by
  rw [← sub_pos, springPatchEnergy_sub_equilibrium hK]
  have hpos : 0 < dotProduct (x_I - springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)
      (K_II *ᵥ (x_I - springPatchEquilibriumLinearMap K_II K_IΓ x_Γ)) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  linarith

end SpringPatch

end Matrix

/-! ### 4. Symmetric Box-Bound Relaxation -/

namespace Set

section BoxRelaxation

variable {ι : Type*}

/-- The `κ`-relaxed lower bound `l i - κ * max 1 |l i|` for coordinate `i`. -/
def relaxedLowerBound (l : ι → ℝ) (κ : ℝ) (i : ι) : ℝ :=
  l i - κ * max 1 |l i|

/-- Definitional unfolding of `Set.relaxedLowerBound`. -/
theorem relaxedLowerBound_def (l : ι → ℝ) (κ : ℝ) (i : ι) :
    relaxedLowerBound l κ i = l i - κ * max 1 |l i| :=
  rfl

@[simp]
theorem relaxedLowerBound_zero (l : ι → ℝ) (i : ι) : relaxedLowerBound l 0 i = l i := by
  simp [relaxedLowerBound_def]

/-- Strict widening of `Set.relaxedLowerBound` as `κ` strictly increases. -/
theorem relaxedLowerBound_lt_of_lt (l : ι → ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ < κ₂) (i : ι) :
    relaxedLowerBound l κ₂ i < relaxedLowerBound l κ₁ i := by
  have hpos : (0 : ℝ) < max 1 |l i| := lt_of_lt_of_le one_pos (le_max_left 1 |l i|)
  have hmul : κ₁ * max 1 |l i| < κ₂ * max 1 |l i| := mul_lt_mul_of_pos_right hκ hpos
  linarith [relaxedLowerBound_def l κ₁ i, relaxedLowerBound_def l κ₂ i]

/-- Antitonicity of `Set.relaxedLowerBound` in `κ`. -/
theorem relaxedLowerBound_le_of_le (l : ι → ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (i : ι) :
    relaxedLowerBound l κ₂ i ≤ relaxedLowerBound l κ₁ i := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · rfl
  · exact (relaxedLowerBound_lt_of_lt l hlt i).le

/-- The `κ`-relaxed upper bound `u i + κ * max 1 |u i|` for coordinate `i`. -/
def relaxedUpperBound (u : ι → ℝ) (κ : ℝ) (i : ι) : ℝ :=
  u i + κ * max 1 |u i|

/-- Definitional unfolding of `Set.relaxedUpperBound`. -/
theorem relaxedUpperBound_def (u : ι → ℝ) (κ : ℝ) (i : ι) :
    relaxedUpperBound u κ i = u i + κ * max 1 |u i| :=
  rfl

@[simp]
theorem relaxedUpperBound_zero (u : ι → ℝ) (i : ι) : relaxedUpperBound u 0 i = u i := by
  simp [relaxedUpperBound_def]

/-- Strict widening of `Set.relaxedUpperBound` as `κ` strictly increases. -/
theorem relaxedUpperBound_lt_of_lt (u : ι → ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ < κ₂) (i : ι) :
    relaxedUpperBound u κ₁ i < relaxedUpperBound u κ₂ i := by
  have hpos : (0 : ℝ) < max 1 |u i| := lt_of_lt_of_le one_pos (le_max_left 1 |u i|)
  have hmul : κ₁ * max 1 |u i| < κ₂ * max 1 |u i| := mul_lt_mul_of_pos_right hκ hpos
  linarith [relaxedUpperBound_def u κ₁ i, relaxedUpperBound_def u κ₂ i]

/-- Monotonicity of `Set.relaxedUpperBound` in `κ`. -/
theorem relaxedUpperBound_le_of_le (u : ι → ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (i : ι) :
    relaxedUpperBound u κ₁ i ≤ relaxedUpperBound u κ₂ i := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · rfl
  · exact (relaxedUpperBound_lt_of_lt u hlt i).le

/-- The **symmetric `κ`-relaxed coordinate box**
`{x | ∀ i, relaxedLowerBound l κ i ≤ x i ∧ x i ≤ relaxedUpperBound u κ i}`. -/
def relaxedBox (l u : ι → ℝ) (κ : ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, relaxedLowerBound l κ i ≤ x i ∧ x i ≤ relaxedUpperBound u κ i}

/-- Definitional unfolding of `Set.relaxedBox`. -/
theorem relaxedBox_def (l u : ι → ℝ) (κ : ℝ) :
    relaxedBox l u κ = {x | ∀ i, relaxedLowerBound l κ i ≤ x i ∧ x i ≤ relaxedUpperBound u κ i} :=
  rfl

@[simp, grind =]
theorem mem_relaxedBox_iff {l u : ι → ℝ} {κ : ℝ} {x : ι → ℝ} :
    x ∈ relaxedBox l u κ ↔ ∀ i, relaxedLowerBound l κ i ≤ x i ∧ x i ≤ relaxedUpperBound u κ i :=
  Iff.rfl

/-- Representation of `Set.relaxedBox` as a `Set.pi` product of closed real intervals. -/
theorem relaxedBox_eq_univ_pi (l u : ι → ℝ) (κ : ℝ) :
    relaxedBox l u κ = Set.pi Set.univ fun i ↦ Set.Icc (relaxedLowerBound l κ i)
      (relaxedUpperBound u κ i) := by
  ext x
  simp only [mem_relaxedBox_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

@[simp]
theorem relaxedBox_zero (l u : ι → ℝ) :
    relaxedBox l u 0 = Set.pi Set.univ fun i ↦ Set.Icc (l i) (u i) := by
  ext x
  simp only [mem_relaxedBox_iff, relaxedLowerBound_zero, relaxedUpperBound_zero, Set.mem_pi,
    Set.mem_univ, forall_true_left, Set.mem_Icc]

/-- Monotonicity of `Set.relaxedBox` with respect to the relaxation parameter `κ`. -/
theorem relaxedBox_mono (l u : ι → ℝ) {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) :
    relaxedBox l u κ₁ ⊆ relaxedBox l u κ₂ := fun _ hx i ↦
  ⟨(relaxedLowerBound_le_of_le l hκ i).trans (hx i).1,
    (hx i).2.trans (relaxedUpperBound_le_of_le u hκ i)⟩

/-- Nonemptiness characterization for `Set.relaxedBox`. -/
theorem nonempty_relaxedBox_iff (l u : ι → ℝ) (κ : ℝ) :
    (relaxedBox l u κ).Nonempty ↔ ∀ i, relaxedLowerBound l κ i ≤ relaxedUpperBound u κ i := by
  rw [relaxedBox_eq_univ_pi, Set.univ_pi_nonempty_iff]
  simp [Set.nonempty_Icc]

/-- Whenever `l ≤ u` pointwise and `0 ≤ κ`, `Set.relaxedBox l u κ` is nonempty. -/
theorem nonempty_relaxedBox_of_nonneg {l u : ι → ℝ} (hle : ∀ i, l i ≤ u i)
    {κ : ℝ} (hκ : 0 ≤ κ) : (relaxedBox l u κ).Nonempty :=
  ⟨l, fun i ↦
    ⟨(relaxedLowerBound_le_of_le l hκ i).trans (by simp),
      (hle i).trans (by simpa using relaxedUpperBound_le_of_le u hκ i)⟩⟩

/-- **Guarded infimum monotonicity** over symmetrically relaxed boxes: if the tighter box
`relaxedBox l u κ₁` is nonempty and `J '' relaxedBox l u κ₂` is bounded below in `ℝ`, then
`sInf (J '' relaxedBox l u κ₂) ≤ sInf (J '' relaxedBox l u κ₁)`. -/
theorem csInf_image_relaxedBox_le (J : (ι → ℝ) → ℝ) {l u : ι → ℝ} {κ₁ κ₂ : ℝ}
    (hne : (relaxedBox l u κ₁).Nonempty) (hbdd : BddBelow (J '' relaxedBox l u κ₂))
    (hκ : κ₁ ≤ κ₂) :
    sInf (J '' relaxedBox l u κ₂) ≤ sInf (J '' relaxedBox l u κ₁) :=
  csInf_le_csInf hbdd (hne.image J) (Set.image_mono (relaxedBox_mono l u hκ))

end BoxRelaxation

end Set

/-! ### 5. Domain-Authentic Non-Vacuity and Separation Witnesses on `Fin 2` -/

section Witnesses

namespace Matrix

/-- Positive and negative witness for `Matrix.IsDualPrimalSaddlePoint`,
`Matrix.posDef_dualPrimalSchur`, and `Matrix.quadEnergy_lt_of_dualPrimalSaddlePoint` on `Fin 2`:
tearing two degrees of freedom with `K = diag(1, 2)`, `B = [1, -1]`, and `f = (3, 0)` yields the
unique saddle point `w = (1, 1)`, `lam = (2)` (`dualPrimalSchur K B = [3/2]` positive definite),
strictly minimizing `quadEnergy K f` over `ker B` relative to `v = (2, 2)`, while `(1, 0)` fails
the saddle-point predicate. -/
theorem exists_dualPrimalSaddlePoint_witness :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (f w v : Fin 2 → ℝ) (lam : Fin 1 → ℝ),
      K.PosDef ∧
      Function.Injective Bᵀ.mulVec ∧
      (dualPrimalSchur K B).PosDef ∧
      IsDualPrimalSaddlePoint K B f w lam ∧
      ¬ IsDualPrimalSaddlePoint K B f ![1, 0] lam ∧
      B *ᵥ v = 0 ∧
      v ≠ w ∧
      quadEnergy K f w < quadEnergy K f v := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  let f : Fin 2 → ℝ := ![3, 0]
  let w : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![2, 2]
  let lam : Fin 1 → ℝ := ![2]
  have hK : K.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : Function.Injective Bᵀ.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    simp only [mulVec, dotProduct, transpose_apply, B, of_apply, Fin.sum_univ_one] at h0
    ext i; fin_cases i; simpa using h0
  have hS : (dualPrimalSchur K B).PosDef := posDef_dualPrimalSchur hK hB
  have hsaddle : IsDualPrimalSaddlePoint K B f w lam := by
    rw [isDualPrimalSaddlePoint_iff]
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;>
        norm_num [K, B, f, w, lam, mulVec, dotProduct, Fin.sum_univ_two]
    · ext i; fin_cases i; simp [B, w, mulVec, dotProduct, Fin.sum_univ_two]
  have hnot : ¬ IsDualPrimalSaddlePoint K B f ![1, 0] lam := fun hbad ↦ by
    have h0 := congrFun hbad.2 0
    simp [B, mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hv_ker : B *ᵥ v = 0 := by
    ext i; fin_cases i; simp [B, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hne : v ≠ w := fun heq ↦ by
    have h0 := congrFun heq 0
    simp [v, w] at h0
  exact ⟨K, B, f, w, v, lam, hK, hB, hS, hsaddle, hnot, hv_ker, hne,
    quadEnergy_lt_of_dualPrimalSaddlePoint hK hv_ker hsaddle hne⟩

/-- Positive and negative witness for `Matrix.dualPrimalSchur` positive definiteness on `Fin 2 ×
Fin 2`, demonstrating sharpness of `Function.Injective Bᵀ.mulVec`: full-rank `B_pos` gives a
positive definite `dualPrimalSchur`, whereas rank-deficient `B_deg` (repeated constraint rows)
gives a singular Schur complement that is not positive definite. -/
theorem exists_dualPrimalSchur_posDef_and_not_posDef_witness :
    ∃ (K B_pos B_deg : Matrix (Fin 2) (Fin 2) ℝ),
      K.PosDef ∧
      Function.Injective B_posᵀ.mulVec ∧
      (dualPrimalSchur K B_pos).PosDef ∧
      ¬ Function.Injective B_degᵀ.mulVec ∧
      ¬ (dualPrimalSchur K B_deg).PosDef := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let B_pos : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  let B_deg : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else -1
  have hK : K.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB_pos : Function.Injective B_posᵀ.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    have h1 := congrFun hxy 1
    simp [B_pos, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i <;> dsimp <;> linarith
  have hS_pos : (dualPrimalSchur K B_pos).PosDef := posDef_dualPrimalSchur hK hB_pos
  have hker_deg : B_degᵀ *ᵥ ![1, -1] = 0 := by
    ext j; fin_cases j <;> simp [B_deg, mulVec, dotProduct, Fin.sum_univ_two]
  have hvec_ne : (![1, -1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; norm_num at this
  have hnot_inj : ¬ Function.Injective B_degᵀ.mulVec := fun hinj ↦
    hvec_ne (hinj (hker_deg.trans (mulVec_zero _).symm))
  have hnot_pd : ¬ (dualPrimalSchur K B_deg).PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos hvec_ne
    rw [star_trivial, dualPrimalSchur_mulVec, hker_deg, mulVec_zero, mulVec_zero, dotProduct_zero]
      at hpos
    exact lt_irrefl 0 hpos
  exact ⟨K, B_pos, B_deg, hK, hB_pos, hS_pos, hnot_inj, hnot_pd⟩

/-- Positive and negative witness for `Matrix.springPatchEquilibriumLinearMap` and
`Matrix.springPatchEnergy` on `Fin 2`: with `K_II = diag(2, 4)`, `K_IΓ = -2 I`, and interface
trace `x_Γ = (3, 2)`, the equilibrium interior displacement is `x_I* = (3, 1)`, whereas `x_I = 0`
violates the Euler–Lagrange equation and has strictly larger patch energy. -/
theorem exists_springPatchEquilibrium_witness :
    ∃ (K_II K_IΓ : Matrix (Fin 2) (Fin 2) ℝ) (x_Γ x_I_eq x_I_bad : Fin 2 → ℝ),
      K_II.PosDef ∧
      x_I_eq = springPatchEquilibriumLinearMap K_II K_IΓ x_Γ ∧
      K_II *ᵥ x_I_eq + K_IΓ *ᵥ x_Γ = 0 ∧
      K_II *ᵥ x_I_bad + K_IΓ *ᵥ x_Γ ≠ 0 ∧
      x_I_bad ≠ x_I_eq ∧
      springPatchEnergy K_II K_IΓ x_Γ x_I_eq < springPatchEnergy K_II K_IΓ x_Γ x_I_bad := by
  let K_II : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 4]
  let K_IΓ : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let x_Γ : Fin 2 → ℝ := ![3, 2]
  let x_I_eq : Fin 2 → ℝ := ![3, 1]
  let x_I_bad : Fin 2 → ℝ := 0
  have hK : K_II.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hel : K_II *ᵥ x_I_eq + K_IΓ *ᵥ x_Γ = 0 := by
    ext i
    fin_cases i <;>
      norm_num [K_II, K_IΓ, x_Γ, x_I_eq, mulVec, dotProduct, Fin.sum_univ_two]
  have heq : x_I_eq = springPatchEquilibriumLinearMap K_II K_IΓ x_Γ :=
    (mulVec_add_eq_zero_iff_eq_springPatchEquilibrium hK K_IΓ x_Γ x_I_eq).mp hel
  have hbad_ne : x_I_bad ≠ x_I_eq := fun h0 ↦ by
    have := congrFun h0 0; simp [x_I_bad, x_I_eq] at this
  have hbad_el : K_II *ᵥ x_I_bad + K_IΓ *ᵥ x_Γ ≠ 0 := by
    rw [ne_eq, mulVec_add_eq_zero_iff_eq_springPatchEquilibrium hK]
    exact heq ▸ hbad_ne
  have hlt : springPatchEnergy K_II K_IΓ x_Γ x_I_eq <
      springPatchEnergy K_II K_IΓ x_Γ x_I_bad := by
    rw [heq]; exact springPatchEnergy_equilibrium_lt_of_ne hK K_IΓ x_Γ (heq ▸ hbad_ne)
  exact ⟨K_II, K_IΓ, x_Γ, x_I_eq, x_I_bad, hK, heq, hel, hbad_el, hbad_ne, hlt⟩

end Matrix

namespace Set

/-- Non-vacuity and separation witness for `Set.relaxedBox` on `Fin 2` comparing `κ = 0` against
`κ = 1 / 2 > 0`: `![0, 2]` lies in `relaxedBox ![0, 2] ![1, 3] 0`, `![-1 / 2, 2]` lies outside
the unrelaxed box yet inside the `1 / 2`-relaxed box, and `![-2, 2]` lies outside both. -/
theorem exists_relaxedBox_witness :
    ∃ (l u x₀ x₁ x₂ : Fin 2 → ℝ) (κ : ℝ),
      0 < κ ∧
      x₀ ∈ relaxedBox l u 0 ∧
      x₁ ∉ relaxedBox l u 0 ∧
      x₁ ∈ relaxedBox l u κ ∧
      x₂ ∉ relaxedBox l u κ := by
  let l : Fin 2 → ℝ := ![0, 2]
  let u : Fin 2 → ℝ := ![1, 3]
  let x₀ : Fin 2 → ℝ := ![0, 2]
  let x₁ : Fin 2 → ℝ := ![-(1 / 2), 2]
  let x₂ : Fin 2 → ℝ := ![-2, 2]
  let κ : ℝ := 1 / 2
  refine ⟨l, u, x₀, x₁, x₂, κ, by norm_num [κ], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [l, u, x₀]
  · intro hx; have h0 := (hx 0).1; norm_num [l, x₁] at h0
  · intro i
    fin_cases i <;>
      norm_num [l, u, x₁, κ, relaxedLowerBound_def, relaxedUpperBound_def]
  · intro hx; have h0 := (hx 0).1; norm_num [l, x₂, κ, relaxedLowerBound_def] at h0

end Set

end Witnesses
