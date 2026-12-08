module

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.LinearAlgebra.Matrix.PosDef.Kronecker

/-!
# Discrete Sine Transform, Dirichlet Laplacians, and Kronecker-Sum Exponentials

This module develops the orthonormal Discrete Sine Transform Type I (DST-I) spectral
diagonalization of the 1D finite-difference Dirichlet Laplacian, the symmetric factored form
`R * D * Rᵀ` of 1D variable-coefficient finite-difference diffusion operators, matrix exponential
identities for Kronecker sums and 3-factor Kronecker sums, and Hackbusch exponential-sum
preconditioners with sign-sharpness analysis.

## Main declarations

* `Matrix.dstOneMatrix`, `Matrix.isSymm_dstOneMatrix`, `Matrix.dotProduct_discreteSineMode_self`,
  `Matrix.dotProduct_discreteSineMode_eq_zero`, `Matrix.dstOneMatrix_mul_self`,
  `Matrix.dstOneMatrix_mem_orthogonalGroup`, `Matrix.isUnit_dstOneMatrix`,
  `Matrix.dstOneMatrix_inv`: orthonormal DST-I matrix, exact mode norms and orthogonality, and
  involution/orthogonality laws.
* `Matrix.poissonTridiagEig`, `Matrix.poissonTridiagEig_eq_two_sub_two_cos`,
  `Matrix.poissonTridiagEig_pos`, `Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal`,
  `Matrix.dirichletLaplacian1D`, `Matrix.isSymm_dirichletLaplacian1D`,
  `Matrix.posDef_dirichletLaplacian1D`, `Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal`:
  exact eigenvalues and DST-I spectral diagonalization of `T_m` and the scaled 1D Dirichlet
  Laplacian `h⁻² T_m`.
* `Matrix.diffBidiagMatrix`, `Matrix.diffBidiagMatrix_mul_transpose`,
  `Matrix.diffBidiagMatrix_transpose_mulVec_injective`,
  `Matrix.isSymm_diffBidiag_mul_diagonal_mul_transpose`,
  `Matrix.posSemidef_diffBidiag_mul_diagonal_mul_transpose`,
  `Matrix.posDef_diffBidiag_mul_diagonal_mul_transpose`: bidiagonal finite-difference incidence
  factorization `R * Rᵀ = T_m` and variable-coefficient diffusion operators `R * D * Rᵀ`.
* `Matrix.exp_kronecker_one`, `Matrix.exp_one_kronecker`,
  `Matrix.exp_smul_kroneckerSum`, `Matrix.kroneckerSum3`, `Matrix.exp_kroneckerSum3`,
  `Matrix.exp_smul_kroneckerSum3`, `Matrix.exp_smul_dirichletLaplacian1D`: matrix exponentials
  of 2- and 3-factor Kronecker sums and the DST-I spectral exponential formula.
* `Matrix.expSumKronecker3`, `Matrix.expSumKronecker3_eq_sum_exp_kroneckerSum3`,
  `Matrix.isSymm_expSumKronecker3`, `Matrix.posDef_expSumKronecker3`,
  `Matrix.expSumKronecker3_dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal`,
  `Matrix.hackbuschQuadStep`, `Matrix.hackbuschQuadNode`, `Matrix.hackbuschQuadWeight`,
  `Matrix.one_div_lt_sum_hackbuschQuad_pos_exp`, `Matrix.hackbuschQuad_neg_exp_pos`,
  `Matrix.hackbuschQuad_neg_exp_lt_weight`: Hackbusch exponential-sum operators, DST-I spectral
  diagonalization, and sign-sharpness of positive vs. negative quadrature exponents.
-/

@[expose] public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Orthonormal DST-I Matrix and Spectral Diagonalization -/

section DSTOne

/-- The `m × m` orthonormal Discrete Sine Transform Type I (DST-I) matrix, with `(i, j)`-entry
`√(2 / (m + 1)) * sin(((i + 1)(j + 1) π) / (m + 1))`. -/
noncomputable def dstOneMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m j i

/-- Definitional unfolding of `Matrix.dstOneMatrix`. -/
theorem dstOneMatrix_def (m : ℕ) :
    dstOneMatrix m =
      Matrix.of fun i j ↦ Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m j i :=
  rfl

/-- Entry formula for `Matrix.dstOneMatrix`. -/
@[simp, grind =]
theorem dstOneMatrix_apply (m : ℕ) (i j : Fin m) :
    dstOneMatrix m i j = Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m j i :=
  rfl

/-- `Matrix.dstOneMatrix m` is symmetric. -/
theorem isSymm_dstOneMatrix (m : ℕ) : (dstOneMatrix m).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [dstOneMatrix_apply, discreteSineMode_apply, mul_comm (j.1 + 1)]

private lemma sum_cos_two_mul_eq_neg_one (m : ℕ) (k : Fin m) :
    (∑ r ∈ Finset.range m,
      Real.cos (2 * (((r + 1 : ℕ) : ℝ) * (((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1))))) = -1 := by
  let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)
  let f : ℕ → ℝ := fun r ↦ Real.sin ((2 * (r : ℝ) + 1) * θ)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hstep : ∀ r : ℕ,
      2 * Real.sin θ * Real.cos (2 * ((r + 1 : ℕ) : ℝ) * θ) = f (r + 1) - f r := fun r ↦ by
    dsimp [f]
    have h1 : (2 * ((r + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ + θ := by
      push_cast; ring
    have h2 : (2 * (r : ℝ) + 1) * θ = 2 * ((r + 1 : ℕ) : ℝ) * θ - θ := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have htelesc : (2 * Real.sin θ) * (∑ r ∈ Finset.range m,
      Real.cos (2 * (((r + 1 : ℕ) : ℝ) * θ))) = f m - f 0 := by
    rw [Finset.mul_sum]
    calc ∑ r ∈ Finset.range m, 2 * Real.sin θ * Real.cos (2 * (((r + 1 : ℕ) : ℝ) * θ))
        = ∑ r ∈ Finset.range m, (f (r + 1) - f r) :=
          Finset.sum_congr rfl fun r _ ↦ by
            simpa only [mul_assoc] using hstep r
      _ = f m - f 0 := Finset.sum_range_sub f m
  have hfm : f m = -Real.sin θ := by
    dsimp [f]
    have hmul : (2 * (m : ℝ) + 1) * θ = ((2 * (k.1 + 1) : ℕ) : ℝ) * Real.pi - θ := by
      dsimp [θ]
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring
    rw [hmul, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    have heven : (-1 : ℝ) ^ (2 * (k.1 + 1)) = 1 := by
      rw [pow_mul]; norm_num
    rw [heven]; ring
  have hf0 : f 0 = Real.sin θ := by dsimp [f]; simp
  have hmul_eq : (2 * Real.sin θ) * (∑ r ∈ Finset.range m,
      Real.cos (2 * (((r + 1 : ℕ) : ℝ) * θ))) = (2 * Real.sin θ) * (-1) := by
    rw [htelesc, hfm, hf0]; ring
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) * Real.sin θ ≠ 0) hmul_eq

/-- Exact squared Euclidean norm of every discrete sine mode:
`v^{(k)} ⬝ᵥ v^{(k)} = (m + 1) / 2`. -/
theorem dotProduct_discreteSineMode_self (m : ℕ) (k : Fin m) :
    dotProduct (discreteSineMode m k) (discreteSineMode m k) = ((m : ℝ) + 1) / 2 := by
  let θ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)
  have hterm : ∀ j : Fin m,
      discreteSineMode m k j * discreteSineMode m k j =
        (1 - Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * θ))) / 2 := fun j ↦ by
    have harg : ((((j.1 + 1) * (k.1 + 1) : ℕ) : ℝ) * Real.pi) / ((m : ℝ) + 1) =
        ((j.1 + 1 : ℕ) : ℝ) * θ := by
      dsimp [θ]; push_cast; ring
    simp only [discreteSineMode_apply, harg, ← sq]
    rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [dotProduct]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hcos : (∑ j : Fin m, Real.cos (2 * (((j.1 + 1 : ℕ) : ℝ) * θ))) = -1 := by
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ Real.cos (2 * (((r + 1 : ℕ) : ℝ) * θ)))]
    exact sum_cos_two_mul_eq_neg_one m k
  rw [hcos]; ring

/-- Distinct discrete sine modes are orthogonal: `v^{(k)} ⬝ᵥ v^{(l)} = 0` for `k ≠ l`. -/
theorem dotProduct_discreteSineMode_eq_zero {m : ℕ} {k l : Fin m} (hkl : k ≠ l) :
    dotProduct (discreteSineMode m k) (discreteSineMode m l) = 0 := by
  let μk : ℝ := 4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  let μl : ℝ := 4 * Real.sin (((l.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  have hsym := (isSymm_poissonTridiag m).dotProduct_mulVec_comm
    (x := discreteSineMode m k) (y := discreteSineMode m l)
  rw [mulVec_poissonTridiag_discreteSineMode, mulVec_poissonTridiag_discreteSineMode,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (discreteSineMode m l)] at hsym
  have hsub : (μl - μk) * dotProduct (discreteSineMode m k) (discreteSineMode m l) = 0 := by
    dsimp [μk, μl]; linarith
  rcases mul_eq_zero.mp hsub with hμ | hdot
  · exfalso; apply hkl
    have hang : ∀ j : Fin m, 0 < ((j.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ∧
        ((j.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) < Real.pi / 2 := fun j ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have : (j.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
      nlinarith [Real.pi_pos]
    have hsk_pos := Real.sin_pos_of_pos_of_lt_pi (hang k).1 (by linarith [(hang k).2, Real.pi_pos])
    have hsl_pos := Real.sin_pos_of_pos_of_lt_pi (hang l).1 (by linarith [(hang l).2, Real.pi_pos])
    have hang_eq := Real.injOn_sin ⟨by linarith [(hang k).1, Real.pi_pos], (hang k).2.le⟩
      ⟨by linarith [(hang l).1, Real.pi_pos], (hang l).2.le⟩ (by dsimp [μk, μl] at hμ; nlinarith)
    have hnum := (div_left_inj₀ (by positivity : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0)).mp hang_eq
    ext; exact_mod_cast add_right_cancel (mul_right_cancel₀ Real.pi_ne_zero hnum)
  · exact hdot

/-- The DST-I matrix is an involution: `Q_m * Q_m = 1`. -/
@[simp]
theorem dstOneMatrix_mul_self (m : ℕ) : dstOneMatrix m * dstOneMatrix m = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsym : ∀ r : Fin m,
      dstOneMatrix m i r * dstOneMatrix m r j =
        (2 / ((m : ℝ) + 1)) * (discreteSineMode m i r * discreteSineMode m j r) := fun r ↦ by
    have hcomm : discreteSineMode m r i = discreteSineMode m i r := by
      simp only [discreteSineMode_apply, mul_comm (i.1 + 1)]
    have hsq : Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1)) =
        2 / ((m : ℝ) + 1) :=
      Real.mul_self_sqrt (by positivity)
    simp only [dstOneMatrix_apply, hcomm]
    calc Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m i r *
            (Real.sqrt (2 / ((m : ℝ) + 1)) * discreteSineMode m j r)
        = (Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1))) *
            (discreteSineMode m i r * discreteSineMode m j r) := by ring
      _ = (2 / ((m : ℝ) + 1)) * (discreteSineMode m i r * discreteSineMode m j r) := by rw [hsq]
  simp_rw [hsym, ← Finset.mul_sum]
  change (2 / ((m : ℝ) + 1)) * dotProduct (discreteSineMode m i) (discreteSineMode m j) =
    if i = j then 1 else 0
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), dotProduct_discreteSineMode_self]
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hij h).elim),
      dotProduct_discreteSineMode_eq_zero hij, mul_zero]

/-- `Matrix.dstOneMatrix m` belongs to the real orthogonal group `O(m)`. -/
theorem dstOneMatrix_mem_orthogonalGroup (m : ℕ) :
    dstOneMatrix m ∈ orthogonalGroup (Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, (isSymm_dstOneMatrix m).eq, dstOneMatrix_mul_self]

/-- `Matrix.dstOneMatrix m` is invertible (`IsUnit`). -/
theorem isUnit_dstOneMatrix (m : ℕ) : IsUnit (dstOneMatrix m) :=
  ⟨⟨dstOneMatrix m, dstOneMatrix m, dstOneMatrix_mul_self m, dstOneMatrix_mul_self m⟩, rfl⟩

/-- `Matrix.dstOneMatrix m` equals its own matrix inverse. -/
@[simp]
theorem dstOneMatrix_inv (m : ℕ) : (dstOneMatrix m)⁻¹ = dstOneMatrix m :=
  inv_eq_right_inv (dstOneMatrix_mul_self m)

/-- The `k`-th eigenvalue of `Matrix.poissonTridiag m`:
`λ_k(T_m) = 4 sin²(((k + 1) π) / (2(m + 1)))`. -/
noncomputable def poissonTridiagEig (m : ℕ) (k : Fin m) : ℝ :=
  4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2

/-- Definitional unfolding of `Matrix.poissonTridiagEig`. -/
theorem poissonTridiagEig_def (m : ℕ) (k : Fin m) :
    poissonTridiagEig m k =
      4 * Real.sin (((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 :=
  rfl

/-- Cosine form of `Matrix.poissonTridiagEig`:
`λ_k(T_m) = 2 - 2 cos(((k + 1) π) / (m + 1))`. -/
theorem poissonTridiagEig_eq_two_sub_two_cos (m : ℕ) (k : Fin m) :
    poissonTridiagEig m k =
      2 - 2 * Real.cos (((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)) := by
  rw [poissonTridiagEig_def]
  let φ : ℝ := ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  have h2φ : ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) = 2 * φ := by
    dsimp [φ]
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h2φ, Real.cos_two_mul, Real.cos_sq']
  change 4 * Real.sin φ ^ 2 = 2 - 2 * (2 * (1 - Real.sin φ ^ 2) - 1)
  ring

/-- Every eigenvalue `poissonTridiagEig m k` is strictly positive. -/
theorem poissonTridiagEig_pos (m : ℕ) (k : Fin m) : 0 < poissonTridiagEig m k := by
  rw [poissonTridiagEig_def]
  have hpos : 0 < ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) := by positivity
  have hlt : ((k.1 + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  positivity

/-- **Exact DST-I spectral diagonalization of `Matrix.poissonTridiag`**:
`T_m = Q_m * diagonal (poissonTridiagEig m) * Q_m`. -/
theorem poissonTridiag_eq_dstOneMatrix_mul_diagonal (m : ℕ) :
    poissonTridiag m = dstOneMatrix m * diagonal (poissonTridiagEig m) * dstOneMatrix m := by
  have hmul : poissonTridiag m * dstOneMatrix m =
      dstOneMatrix m * diagonal (poissonTridiagEig m) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    have hlhs : (∑ j : Fin m, poissonTridiag m i j * dstOneMatrix m j k) =
        Real.sqrt (2 / ((m : ℝ) + 1)) * (poissonTridiag m *ᵥ discreteSineMode m k) i := by
      simp only [dstOneMatrix_apply, mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hlhs, mulVec_poissonTridiag_discreteSineMode, Pi.smul_apply, smul_eq_mul,
      ← poissonTridiagEig_def, dstOneMatrix_apply]
    ring
  calc poissonTridiag m
      = poissonTridiag m * (dstOneMatrix m * dstOneMatrix m) := by
          rw [dstOneMatrix_mul_self, Matrix.mul_one]
    _ = (poissonTridiag m * dstOneMatrix m) * dstOneMatrix m := by rw [Matrix.mul_assoc]
    _ = dstOneMatrix m * diagonal (poissonTridiagEig m) * dstOneMatrix m := by rw [hmul]

/-- Scaled 1D finite-difference Dirichlet Laplacian `L_{m,h} = (1 / h²) • T_m` on a uniform grid
with spacing `h`. -/
noncomputable def dirichletLaplacian1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / h ^ 2) • poissonTridiag m

/-- Definitional unfolding of `Matrix.dirichletLaplacian1D`. -/
theorem dirichletLaplacian1D_def (m : ℕ) (h : ℝ) :
    dirichletLaplacian1D m h = (1 / h ^ 2) • poissonTridiag m :=
  rfl

/-- Entry formula for `Matrix.dirichletLaplacian1D`. -/
@[simp, grind =]
theorem dirichletLaplacian1D_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    dirichletLaplacian1D m h i j = (1 / h ^ 2) * poissonTridiag m i j :=
  rfl

/-- `Matrix.dirichletLaplacian1D m h` is symmetric for every `m` and `h`. -/
theorem isSymm_dirichletLaplacian1D (m : ℕ) (h : ℝ) : (dirichletLaplacian1D m h).IsSymm :=
  (isSymm_poissonTridiag m).smul _

/-- `Matrix.dirichletLaplacian1D m h` is symmetric positive definite whenever `h ≠ 0`. -/
theorem posDef_dirichletLaplacian1D (m : ℕ) {h : ℝ} (hh : h ≠ 0) :
    (dirichletLaplacian1D m h).PosDef :=
  (posDef_poissonTridiag m).smul (by positivity : (0 : ℝ) < 1 / h ^ 2)

/-- **Exact DST-I spectral diagonalization of `Matrix.dirichletLaplacian1D`**:
`L_{m,h} = Q_m * diagonal (fun k ↦ (1 / h²) * poissonTridiagEig m k) * Q_m`. -/
theorem dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal (m : ℕ) (h : ℝ) :
    dirichletLaplacian1D m h =
      dstOneMatrix m * diagonal (fun k ↦ (1 / h ^ 2) * poissonTridiagEig m k) *
        dstOneMatrix m := by
  rw [dirichletLaplacian1D_def, poissonTridiag_eq_dstOneMatrix_mul_diagonal,
    ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  rfl

end DSTOne

/-! ### 2. Variable-Coefficient 1D Finite-Difference Diffusion Operator `R * D * Rᵀ` -/

section DiffBidiag

/-- The `m × (m + 1)` first-order bidiagonal finite-difference incidence matrix `R_m`, with
`1` on the main diagonal (`i = j`), `-1` on the first superdiagonal (`i + 1 = j`), and `0`
elsewhere. -/
def diffBidiagMatrix (m : ℕ) : Matrix (Fin m) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then 1
    else if i.1 + 1 = j.1 then -1
    else 0

/-- Definitional unfolding of `Matrix.diffBidiagMatrix`. -/
theorem diffBidiagMatrix_def (m : ℕ) :
    diffBidiagMatrix m =
      Matrix.of fun i j ↦
        if i.1 = j.1 then 1
        else if i.1 + 1 = j.1 then -1
        else 0 :=
  rfl

/-- Entry formula for `Matrix.diffBidiagMatrix`. -/
@[simp, grind =]
theorem diffBidiagMatrix_apply (m : ℕ) (i : Fin m) (j : Fin (m + 1)) :
    diffBidiagMatrix m i j =
      if i.1 = j.1 then 1
      else if i.1 + 1 = j.1 then -1
      else 0 :=
  rfl

private lemma sum_diffBidiagMatrix_mul (m : ℕ) (i : Fin m) (g : Fin (m + 1) → ℝ) :
    (∑ j : Fin (m + 1), diffBidiagMatrix m i j * g j) = g i.castSucc - g i.succ := by
  have hpt : ∀ j : Fin (m + 1),
      diffBidiagMatrix m i j * g j =
        (if j = i.castSucc then g j else 0) + (if j = i.succ then -g j else 0) := fun j ↦ by
    simp only [diffBidiagMatrix_apply]
    by_cases h1 : i.1 = j.1
    · have hj1 : j = i.castSucc := Fin.ext h1.symm
      have hj2 : j ≠ i.succ := fun h ↦ by
        have := congr_arg Fin.val h; simp only [Fin.val_succ] at this; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ (h h1).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hj1).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hj2 h).elim)]
      ring
    · by_cases h2 : i.1 + 1 = j.1
      · have hj1 : j ≠ i.castSucc := fun h ↦ h1 (congr_arg Fin.val h).symm
        have hj2 : j = i.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h h2).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hj1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hj2).elim)]
        ring
      · have hj1 : j ≠ i.castSucc := fun h ↦ h1 (congr_arg Fin.val h).symm
        have hj2 : j ≠ i.succ := fun h ↦ h2 (by
          have := congr_arg Fin.val h; simp only [Fin.val_succ] at this; omega)
        rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hj1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hj2 h).elim)]
        ring
  simp_rw [hpt, Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

/-- **Bidiagonal factorization of the 1D Dirichlet Laplacian stencil**:
`R_m * R_mᵀ = T_m`. -/
theorem diffBidiagMatrix_mul_transpose (m : ℕ) :
    diffBidiagMatrix m * (diffBidiagMatrix m)ᵀ = poissonTridiag m := by
  ext i k
  rw [Matrix.mul_apply]
  simp only [transpose_apply, poissonTridiag_apply]
  rw [sum_diffBidiagMatrix_mul m i (fun j ↦ diffBidiagMatrix m k j)]
  simp only [diffBidiagMatrix_apply, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> norm_num <;> omega

/-- `(diffBidiagMatrix m)ᵀ` has injective matrix-vector action `mulVec`. -/
theorem diffBidiagMatrix_transpose_mulVec_injective (m : ℕ) :
    Function.Injective (diffBidiagMatrix m)ᵀ.mulVec := by
  intro x y hxy
  apply (posDef_poissonTridiag m).mulVec_injective
  rw [← diffBidiagMatrix_mul_transpose, ← mulVec_mulVec, ← mulVec_mulVec, hxy]

/-- The variable-coefficient 1D diffusion operator `R_m * diagonal a * R_mᵀ` is symmetric for any
flux coefficients `a : Fin (m + 1) → ℝ`. -/
theorem isSymm_diffBidiag_mul_diagonal_mul_transpose (m : ℕ) (a : Fin (m + 1) → ℝ) :
    (diffBidiagMatrix m * diagonal a * (diffBidiagMatrix m)ᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- The variable-coefficient 1D diffusion operator `R_m * diagonal a * R_mᵀ` is positive
semidefinite whenever all flux coefficients `a j` are nonnegative. -/
theorem posSemidef_diffBidiag_mul_diagonal_mul_transpose (m : ℕ) {a : Fin (m + 1) → ℝ}
    (ha : ∀ j, 0 ≤ a j) :
    (diffBidiagMatrix m * diagonal a * (diffBidiagMatrix m)ᵀ).PosSemidef := by
  have h := (PosSemidef.diagonal ha).conjTranspose_mul_mul_same (diffBidiagMatrix m)ᵀ
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

/-- The variable-coefficient 1D diffusion operator `R_m * diagonal a * R_mᵀ` is symmetric positive
definite whenever all flux coefficients `a j` are strictly positive. -/
theorem posDef_diffBidiag_mul_diagonal_mul_transpose (m : ℕ) {a : Fin (m + 1) → ℝ}
    (ha : ∀ j, 0 < a j) :
    (diffBidiagMatrix m * diagonal a * (diffBidiagMatrix m)ᵀ).PosDef := by
  have h := (PosDef.diagonal ha).conjTranspose_mul_mul_same
    (diffBidiagMatrix_transpose_mulVec_injective m)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using h

end DiffBidiag

/-! ### 3. Matrix Exponentials, Kronecker Sums, and Hackbusch Preconditioners -/

section KroneckerExp

/-- Matrix exponential of a left Kronecker product with the identity:
`exp (A ⊗ₖ 1) = exp A ⊗ₖ 1`. -/
theorem exp_kronecker_one {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) :
    NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℝ)) = NormedSpace.exp A ⊗ₖ 1 := by
  have hpow : ∀ k : ℕ, (A ⊗ₖ (1 : Matrix n n ℝ)) ^ k = (A ^ k) ⊗ₖ (1 : Matrix n n ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases hij : i₂ = j₂
  · subst hij
    have hpow_entry : ∀ k : ℕ, ((A ⊗ₖ (1 : Matrix n n ℝ)) ^ k) (i₁, i₂) (j₁, i₂) =
        (A ^ k) i₁ j₁ := fun k ↦ by
      rw [hpow k, kronecker_apply, Matrix.one_apply_eq, mul_one]
    rw [kronecker_apply, Matrix.one_apply_eq, mul_one]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq (A ⊗ₖ (1 : Matrix n n ℝ)) A
      (i₁, i₂) (j₁, i₂) i₁ j₁ hpow_entry
  · have hzero : ∀ k : ℕ,
        (k.factorial⁻¹ : ℚ) • ((A ⊗ₖ (1 : Matrix n n ℝ)) ^ k) (i₁, i₂) (j₁, j₂) = 0 := fun k ↦ by
      rw [hpow k, kronecker_apply, Matrix.one_apply_ne hij, mul_zero, smul_zero]
    have hsum := Matrix.exp_series_hasSum_exp_apply (A ⊗ₖ (1 : Matrix n n ℝ)) (i₁, i₂) (j₁, j₂)
    have hsum0 : HasSum (fun _ : ℕ ↦ (0 : ℝ))
        (NormedSpace.exp (A ⊗ₖ (1 : Matrix n n ℝ)) (i₁, i₂) (j₁, j₂)) := by
      simpa only [hzero] using hsum
    rw [kronecker_apply, Matrix.one_apply_ne hij, mul_zero]
    exact hsum0.unique hasSum_zero

/-- Matrix exponential of a right Kronecker product with the identity:
`exp (1 ⊗ₖ B) = 1 ⊗ₖ exp B`. -/
theorem exp_one_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    NormedSpace.exp ((1 : Matrix m m ℝ) ⊗ₖ B) = 1 ⊗ₖ NormedSpace.exp B := by
  have hpow : ∀ k : ℕ, ((1 : Matrix m m ℝ) ⊗ₖ B) ^ k = (1 : Matrix m m ℝ) ⊗ₖ (B ^ k) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih, ← mul_kronecker_mul, Matrix.mul_one]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases hij : i₁ = j₁
  · subst hij
    have hpow_entry : ∀ k : ℕ, (((1 : Matrix m m ℝ) ⊗ₖ B) ^ k) (i₁, i₂) (i₁, j₂) =
        (B ^ k) i₂ j₂ := fun k ↦ by
      rw [hpow k, kronecker_apply, Matrix.one_apply_eq, one_mul]
    rw [kronecker_apply, Matrix.one_apply_eq, one_mul]
    exact Matrix.exp_apply_eq_of_forall_pow_apply_eq ((1 : Matrix m m ℝ) ⊗ₖ B) B
      (i₁, i₂) (i₁, j₂) i₂ j₂ hpow_entry
  · have hzero : ∀ k : ℕ,
        (k.factorial⁻¹ : ℚ) • (((1 : Matrix m m ℝ) ⊗ₖ B) ^ k) (i₁, i₂) (j₁, j₂) = 0 := fun k ↦ by
      rw [hpow k, kronecker_apply, Matrix.one_apply_ne hij, zero_mul, smul_zero]
    have hsum := Matrix.exp_series_hasSum_exp_apply ((1 : Matrix m m ℝ) ⊗ₖ B) (i₁, i₂) (j₁, j₂)
    have hsum0 : HasSum (fun _ : ℕ ↦ (0 : ℝ))
        (NormedSpace.exp ((1 : Matrix m m ℝ) ⊗ₖ B) (i₁, i₂) (j₁, j₂)) := by
      simpa only [hzero] using hsum
    rw [kronecker_apply, Matrix.one_apply_ne hij, zero_mul]
    exact hsum0.unique hasSum_zero

/-- Scaled Kronecker-sum exponential identity:
`exp (t • (A ⊕ B)) = exp (t • A) ⊗ₖ exp (t • B)`. -/
theorem exp_smul_kroneckerSum {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (t : ℝ) (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    NormedSpace.exp (t • kroneckerSum A B) =
      NormedSpace.exp (t • A) ⊗ₖ NormedSpace.exp (t • B) := by
  rw [smul_kroneckerSum, exp_kroneckerSum]

/-- Three-factor Kronecker sum `(A ⊕ B) ⊕ C` on `(m × n) × p`. -/
def kroneckerSum3 {m n p R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix p p R) :
    Matrix ((m × n) × p) ((m × n) × p) R :=
  kroneckerSum (kroneckerSum A B) C

/-- Definitional unfolding of `Matrix.kroneckerSum3`. -/
theorem kroneckerSum3_def {m n p R : Type*} [Semiring R]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix p p R) :
    kroneckerSum3 A B C = kroneckerSum (kroneckerSum A B) C :=
  rfl

/-- Entry formula for `Matrix.kroneckerSum3`. -/
@[simp, grind =]
theorem kroneckerSum3_apply {m n p R : Type*} [Semiring R]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (A : Matrix m m R) (B : Matrix n n R) (C : Matrix p p R)
    (i j : (m × n) × p) :
    kroneckerSum3 A B C i j =
      (if i.2 = j.2 then
        (if i.1.2 = j.1.2 then A i.1.1 j.1.1 else 0) +
          (if i.1.1 = j.1.1 then B i.1.2 j.1.2 else 0)
      else 0) +
      (if i.1 = j.1 then C i.2 j.2 else 0) := by
  simp [kroneckerSum3, kroneckerSum_apply]

/-- Scalar multiplication distributes into all three slots of `Matrix.kroneckerSum3`. -/
theorem smul_kroneckerSum3 {S R m n p : Type*} [Semiring R] [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] [SMulCommClass S R R]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (c : S) (A : Matrix m m R) (B : Matrix n n R) (C : Matrix p p R) :
    c • kroneckerSum3 A B C = kroneckerSum3 (c • A) (c • B) (c • C) := by
  rw [kroneckerSum3_def, kroneckerSum3_def, smul_kroneckerSum, smul_kroneckerSum]

/-- The 3-factor Kronecker sum of symmetric matrices is symmetric. -/
theorem IsSymm.kroneckerSum3 {R m n p : Type*} [Semiring R]
    [DecidableEq m] [DecidableEq n] [DecidableEq p]
    {A : Matrix m m R} {B : Matrix n n R} {C : Matrix p p R}
    (hA : A.IsSymm) (hB : B.IsSymm) (hC : C.IsSymm) :
    (kroneckerSum3 A B C).IsSymm :=
  (hA.kroneckerSum hB).kroneckerSum hC

/-- Three-factor Kronecker-sum exponential identity:
`exp ((A ⊕ B) ⊕ C) = exp A ⊗ₖ exp B ⊗ₖ exp C`. -/
theorem exp_kroneckerSum3 {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (A : Matrix m m ℝ) (B : Matrix n n ℝ) (C : Matrix p p ℝ) :
    NormedSpace.exp (kroneckerSum3 A B C) =
      NormedSpace.exp A ⊗ₖ NormedSpace.exp B ⊗ₖ NormedSpace.exp C := by
  rw [kroneckerSum3_def, exp_kroneckerSum, exp_kroneckerSum]

/-- Scaled 3-factor Kronecker-sum exponential identity:
`exp (t • ((A ⊕ B) ⊕ C)) = exp (t • A) ⊗ₖ exp (t • B) ⊗ₖ exp (t • C)`. -/
theorem exp_smul_kroneckerSum3 {m n p : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    (t : ℝ) (A : Matrix m m ℝ) (B : Matrix n n ℝ) (C : Matrix p p ℝ) :
    NormedSpace.exp (t • kroneckerSum3 A B C) =
      NormedSpace.exp (t • A) ⊗ₖ NormedSpace.exp (t • B) ⊗ₖ NormedSpace.exp (t • C) := by
  rw [smul_kroneckerSum3, exp_kroneckerSum3]

/-- **DST-I spectral exponential formula for the 1D Dirichlet Laplacian**:
`exp (t • L_{m,h}) = Q_m * diagonal (fun k ↦ exp (t * ((1 / h²) * λ_k(T_m)))) * Q_m`. -/
theorem exp_smul_dirichletLaplacian1D (m : ℕ) (h t : ℝ) :
    NormedSpace.exp (t • dirichletLaplacian1D m h) =
      dstOneMatrix m *
        diagonal (fun k ↦ Real.exp (t * ((1 / h ^ 2) * poissonTridiagEig m k))) *
        dstOneMatrix m := by
  have hdiag : t • dirichletLaplacian1D m h =
      dstOneMatrix m * diagonal (fun k ↦ t * ((1 / h ^ 2) * poissonTridiagEig m k)) *
        (dstOneMatrix m)⁻¹ := by
    rw [dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, dstOneMatrix_inv, ← smul_mul_assoc,
      ← mul_smul_comm, ← diagonal_smul]
    rfl
  rw [hdiag, Matrix.exp_conj _ _ (isUnit_dstOneMatrix m), dstOneMatrix_inv, Matrix.exp_diagonal]
  congr 2
  refine congrArg diagonal (funext fun k ↦ ?_)
  rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]

/-- Hackbusch three-dimensional exponential-sum operator
`∑ r, c r • (exp (t r • A) ⊗ₖ exp (t r • A) ⊗ₖ exp (t r • A))`. -/
noncomputable def expSumKronecker3 {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    (c t : κ → ℝ) (A : Matrix m m ℝ) : Matrix ((m × m) × m) ((m × m) × m) ℝ :=
  ∑ r : κ, c r •
    (NormedSpace.exp (t r • A) ⊗ₖ NormedSpace.exp (t r • A) ⊗ₖ NormedSpace.exp (t r • A))

/-- Definitional unfolding of `Matrix.expSumKronecker3`. -/
theorem expSumKronecker3_def {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    (c t : κ → ℝ) (A : Matrix m m ℝ) :
    expSumKronecker3 c t A =
      ∑ r : κ, c r •
        (NormedSpace.exp (t r • A) ⊗ₖ NormedSpace.exp (t r • A) ⊗ₖ NormedSpace.exp (t r • A)) :=
  rfl

/-- Entry formula for `Matrix.expSumKronecker3`. -/
@[simp, grind =]
theorem expSumKronecker3_apply {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    (c t : κ → ℝ) (A : Matrix m m ℝ) (i j : (m × m) × m) :
    expSumKronecker3 c t A i j =
      ∑ r : κ, c r *
        (NormedSpace.exp (t r • A) i.1.1 j.1.1 *
          NormedSpace.exp (t r • A) i.1.2 j.1.2 *
          NormedSpace.exp (t r • A) i.2 j.2) := by
  simp [expSumKronecker3_def, Matrix.sum_apply]

/-- `Matrix.expSumKronecker3` coincides with the exponential sum of the 3-factor Kronecker sum
`kroneckerSum3 A A A`. -/
theorem expSumKronecker3_eq_sum_exp_kroneckerSum3 {κ m : Type*} [Fintype κ] [Fintype m]
    [DecidableEq m] (c t : κ → ℝ) (A : Matrix m m ℝ) :
    expSumKronecker3 c t A = ∑ r : κ, c r • NormedSpace.exp (t r • kroneckerSum3 A A A) := by
  rw [expSumKronecker3_def]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [exp_smul_kroneckerSum3]

/-- `Matrix.expSumKronecker3 c t A` is symmetric whenever `A` is symmetric. -/
theorem isSymm_expSumKronecker3 {κ m : Type*} [Fintype κ] [Fintype m] [DecidableEq m]
    (c t : κ → ℝ) {A : Matrix m m ℝ} (hA : A.IsSymm) :
    (expSumKronecker3 c t A).IsSymm := by
  rw [expSumKronecker3_def, IsSymm, transpose_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hE : (NormedSpace.exp (t r • A)).IsSymm := (hA.smul (t r)).exp
  exact (((hE.kronecker hE).kronecker hE).smul (c r)).eq

/-- `Matrix.expSumKronecker3 c t A` is symmetric positive definite whenever `κ` is nonempty,
`A` is symmetric, and every weight `c r` is strictly positive. -/
theorem posDef_expSumKronecker3 {κ m : Type*} [Fintype κ] [Nonempty κ] [Fintype m] [DecidableEq m]
    {c : κ → ℝ} (t : κ → ℝ) {A : Matrix m m ℝ} (hA : A.IsSymm) (hc : ∀ r, 0 < c r) :
    (expSumKronecker3 c t A).PosDef := by
  rw [expSumKronecker3_eq_sum_exp_kroneckerSum3]
  refine Matrix.posDef_sum Finset.univ_nonempty fun r _ ↦ ?_
  exact (Matrix.isHermitian_iff_isSymm.mpr
    ((hA.kroneckerSum3 hA hA).smul (t r))).posDef_exp.smul (hc r)

/-- **Exact 3D DST-I spectral diagonalization of the Hackbusch exponential-sum operator** for
`A = dirichletLaplacian1D m h`. -/
theorem expSumKronecker3_dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal {κ : Type*} [Fintype κ]
    (c t : κ → ℝ) (m : ℕ) (h : ℝ) :
    expSumKronecker3 c t (dirichletLaplacian1D m h) =
      (dstOneMatrix m ⊗ₖ dstOneMatrix m ⊗ₖ dstOneMatrix m) *
        diagonal (fun ijk : (Fin m × Fin m) × Fin m ↦
          ∑ r : κ, c r * Real.exp (t r * ((1 / h ^ 2) *
            (poissonTridiagEig m ijk.1.1 + poissonTridiagEig m ijk.1.2 +
              poissonTridiagEig m ijk.2)))) *
        (dstOneMatrix m ⊗ₖ dstOneMatrix m ⊗ₖ dstOneMatrix m) := by
  let Q3 := dstOneMatrix m ⊗ₖ dstOneMatrix m ⊗ₖ dstOneMatrix m
  have hterm : ∀ r : κ,
      c r • (NormedSpace.exp (t r • dirichletLaplacian1D m h) ⊗ₖ
        NormedSpace.exp (t r • dirichletLaplacian1D m h) ⊗ₖ
        NormedSpace.exp (t r • dirichletLaplacian1D m h)) =
      Q3 * diagonal (fun ijk : (Fin m × Fin m) × Fin m ↦
        c r * Real.exp (t r * ((1 / h ^ 2) *
          (poissonTridiagEig m ijk.1.1 + poissonTridiagEig m ijk.1.2 +
            poissonTridiagEig m ijk.2)))) * Q3 := fun r ↦ by
    let d : Fin m → ℝ := fun k ↦ Real.exp (t r * ((1 / h ^ 2) * poissonTridiagEig m k))
    have hE : NormedSpace.exp (t r • dirichletLaplacian1D m h) =
        dstOneMatrix m * diagonal d * dstOneMatrix m :=
      exp_smul_dirichletLaplacian1D m h (t r)
    have hkron :
        (dstOneMatrix m * diagonal d * dstOneMatrix m) ⊗ₖ
          (dstOneMatrix m * diagonal d * dstOneMatrix m) ⊗ₖ
          (dstOneMatrix m * diagonal d * dstOneMatrix m) =
        Q3 * (diagonal d ⊗ₖ diagonal d ⊗ₖ diagonal d) * Q3 := by
      dsimp only [Q3]
      simp only [mul_kronecker_mul]
    rw [hE, hkron, diagonal_kronecker_diagonal, diagonal_kronecker_diagonal, ← smul_mul_assoc,
      ← mul_smul_comm, ← diagonal_smul]
    congr 2
    refine congrArg diagonal (funext fun ijk ↦ ?_)
    dsimp only [d, Pi.smul_apply, smul_eq_mul]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [expSumKronecker3_def]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  ext ijk1 ijk2
  rw [Matrix.sum_apply]
  by_cases heq : ijk1 = ijk2
  · subst heq
    simp only [diagonal_apply_eq]
  · simp only [diagonal_apply_ne _ heq, Finset.sum_const_zero]

/-- Hackbusch sinc-quadrature step size `η = π / √q`. -/
noncomputable def hackbuschQuadStep (q : ℕ) : ℝ :=
  Real.pi / Real.sqrt q

/-- Definitional unfolding of `Matrix.hackbuschQuadStep`. -/
theorem hackbuschQuadStep_def (q : ℕ) : hackbuschQuadStep q = Real.pi / Real.sqrt q :=
  rfl

/-- Hackbusch exponential-sum quadrature node `t_h = exp (h * η)` with `η = π / √q`. -/
noncomputable def hackbuschQuadNode (q : ℕ) (h : ℤ) : ℝ :=
  Real.exp ((h : ℝ) * hackbuschQuadStep q)

/-- Definitional unfolding of `Matrix.hackbuschQuadNode`. -/
theorem hackbuschQuadNode_def (q : ℕ) (h : ℤ) :
    hackbuschQuadNode q h = Real.exp ((h : ℝ) * hackbuschQuadStep q) :=
  rfl

/-- Hackbusch exponential-sum quadrature weight `c_h = η * t_h` with `η = π / √q`. -/
noncomputable def hackbuschQuadWeight (q : ℕ) (h : ℤ) : ℝ :=
  hackbuschQuadStep q * hackbuschQuadNode q h

/-- Definitional unfolding of `Matrix.hackbuschQuadWeight`. -/
theorem hackbuschQuadWeight_def (q : ℕ) (h : ℤ) :
    hackbuschQuadWeight q h = hackbuschQuadStep q * hackbuschQuadNode q h :=
  rfl

/-- Positivity of `Matrix.hackbuschQuadStep q` for `q ≥ 1`. -/
theorem hackbuschQuadStep_pos {q : ℕ} (hq : 1 ≤ q) : 0 < hackbuschQuadStep q := by
  rw [hackbuschQuadStep_def]
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  exact div_pos Real.pi_pos (Real.sqrt_pos.mpr hq_pos)

/-- Every Hackbusch quadrature node `t_h = exp (h * η)` is strictly positive. -/
theorem hackbuschQuadNode_pos (q : ℕ) (h : ℤ) : 0 < hackbuschQuadNode q h :=
  Real.exp_pos _

/-- Every Hackbusch quadrature weight `c_h = η * t_h` is strictly positive for `q ≥ 1`. -/
theorem hackbuschQuadWeight_pos {q : ℕ} (hq : 1 ≤ q) (h : ℤ) : 0 < hackbuschQuadWeight q h :=
  mul_pos (hackbuschQuadStep_pos hq) (hackbuschQuadNode_pos q h)

/-- **Sign-sharpness lower bound for positive-exponent Hackbusch quadrature**:
with positive exponents `+t_h`, for every `q ≥ 1` and every `λ ≥ 1`, the sum strictly exceeds
`1 / λ` (in fact it exceeds `π² > 1 ≥ 1 / λ`), so positive exponents cannot approximate `1 / λ`. -/
theorem one_div_lt_sum_hackbuschQuad_pos_exp {q : ℕ} (hq : 1 ≤ q) {lam : ℝ} (hlam : 1 ≤ lam) :
    1 / lam <
      ∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        hackbuschQuadWeight q h * Real.exp (hackbuschQuadNode q h * lam) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hmem : (q : ℤ) ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hterm_le :
      hackbuschQuadWeight q q * Real.exp (hackbuschQuadNode q q * lam) ≤
        ∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          hackbuschQuadWeight q h * Real.exp (hackbuschQuadNode q h * lam) :=
    Finset.single_le_sum
      (f := fun h ↦ hackbuschQuadWeight q h * Real.exp (hackbuschQuadNode q h * lam))
      (fun h _ ↦ mul_nonneg (hackbuschQuadWeight_pos hq h).le (Real.exp_pos _).le) hmem
  have harg_q : ((q : ℤ) : ℝ) * hackbuschQuadStep q = Real.pi * Real.sqrt q := by
    rw [hackbuschQuadStep_def, Int.cast_natCast]
    have hsq : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hq_pos.le
    have hsqrt_ne : Real.sqrt q ≠ 0 := hsqrt_pos.ne'
    field_simp
    linarith
  have htq_gt : Real.pi * Real.sqrt q < hackbuschQuadNode q q := by
    rw [hackbuschQuadNode_def, harg_q]
    linarith [Real.add_one_le_exp (Real.pi * Real.sqrt q)]
  have hcq_gt : Real.pi ^ 2 < hackbuschQuadWeight q q := by
    rw [hackbuschQuadWeight_def]
    have hprod : hackbuschQuadStep q * (Real.pi * Real.sqrt q) = Real.pi ^ 2 := by
      rw [hackbuschQuadStep_def]
      have hsqrt_ne : Real.sqrt q ≠ 0 := hsqrt_pos.ne'
      field_simp
    nlinarith [hackbuschQuadStep_pos hq]
  have hexp_gt_one : 1 < Real.exp (hackbuschQuadNode q q * lam) :=
    Real.one_lt_exp_iff.mpr (mul_pos (hackbuschQuadNode_pos q q) (by linarith))
  have hdiv_le : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam (by linarith)
  have hpi_sq_gt : 1 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hcq_pos : 0 < hackbuschQuadWeight q q := hackbuschQuadWeight_pos hq q
  have hterm_gt :
      Real.pi ^ 2 < hackbuschQuadWeight q q * Real.exp (hackbuschQuadNode q q * lam) := by
    nlinarith
  linarith

/-- With negative exponents `-t_h`, every Hackbusch quadrature term `c_h * exp (-t_h * λ)` is
strictly positive for `q ≥ 1`. -/
theorem hackbuschQuad_neg_exp_pos {q : ℕ} (hq : 1 ≤ q) (h : ℤ) (lam : ℝ) :
    0 < hackbuschQuadWeight q h * Real.exp (-(hackbuschQuadNode q h * lam)) :=
  mul_pos (hackbuschQuadWeight_pos hq h) (Real.exp_pos _)

/-- With negative exponents `-t_h`, every Hackbusch quadrature term `c_h * exp (-t_h * λ)` is
strictly bounded above by its weight `c_h` whenever `q ≥ 1` and `λ > 0`. -/
theorem hackbuschQuad_neg_exp_lt_weight {q : ℕ} (hq : 1 ≤ q) (h : ℤ) {lam : ℝ} (hlam : 0 < lam) :
    hackbuschQuadWeight q h * Real.exp (-(hackbuschQuadNode q h * lam)) <
      hackbuschQuadWeight q h := by
  have hexp_lt : Real.exp (-(hackbuschQuadNode q h * lam)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (hackbuschQuadNode_pos q h) hlam))
  have hc_pos : 0 < hackbuschQuadWeight q h := hackbuschQuadWeight_pos hq h
  nlinarith

end KroneckerExp

/-! ### 4. Nontrivial `Fin 2` Witnesses -/

section Witnesses

/-- Explicit `Fin 2` witness for `Matrix.dstOneMatrix 2`: all entries equal `1 / √2` except the
`(1, 1)` entry, which equals `-1 / √2`. -/
theorem dstOneMatrix_two :
    dstOneMatrix 2 =
      Matrix.of fun i j : Fin 2 ↦
        if i = 1 ∧ j = 1 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 := by
  have hscale : Real.sqrt (2 / (((2 : ℕ) : ℝ) + 1)) * (Real.sqrt 3 / 2) = 1 / Real.sqrt 2 := by
    have h23 : (2 : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
    rw [h23, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    nlinarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [dstOneMatrix_apply, discreteSineMode_apply, of_apply]
  · have harg : ((((0 + 1) * (0 + 1) : ℕ) : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) =
        Real.pi / 3 := by norm_num
    rw [harg, Real.sin_pi_div_three, hscale]
    simp
  · have harg : ((((0 + 1) * (1 + 1) : ℕ) : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) =
        Real.pi - Real.pi / 3 := by norm_num; ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three, hscale]
    simp
  · have harg : ((((1 + 1) * (0 + 1) : ℕ) : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) =
        Real.pi - Real.pi / 3 := by norm_num; ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three, hscale]
    simp
  · have harg : ((((1 + 1) * (1 + 1) : ℕ) : ℝ) * Real.pi) / (((2 : ℕ) : ℝ) + 1) =
        Real.pi / 3 + Real.pi := by norm_num; ring
    rw [harg, Real.sin_add_pi, Real.sin_pi_div_three, mul_neg, hscale]
    simp

/-- Explicit `Fin 2` witness for the bidiagonal factorization `R_2 * R_2ᵀ = T_2`. -/
theorem diffBidiagMatrix_two_mul_transpose :
    diffBidiagMatrix 2 * (diffBidiagMatrix 2)ᵀ = poissonTridiag 2 :=
  diffBidiagMatrix_mul_transpose 2

/-- Positive `Fin 2` witness: the variable-coefficient diffusion operator with coefficients
`![1, 2, 3]` is symmetric positive definite. -/
theorem posDef_diffBidiag_two_witness :
    (diffBidiagMatrix 2 * diagonal (![1, 2, 3] : Fin 3 → ℝ) * (diffBidiagMatrix 2)ᵀ).PosDef := by
  refine posDef_diffBidiag_mul_diagonal_mul_transpose 2 fun j ↦ ?_
  fin_cases j <;> norm_num

/-- Negative `Fin 2` witness: degenerating two flux coefficients to zero destroys positive
definiteness (`diffBidiagMatrix 2 * diagonal ![1, 0, 0] * (diffBidiagMatrix 2)ᵀ` is not
`PosDef`). -/
theorem not_posDef_diffBidiag_two_degenerate :
    ¬ (diffBidiagMatrix 2 * diagonal (![1, 0, 0] : Fin 3 → ℝ) * (diffBidiagMatrix 2)ᵀ).PosDef := by
  intro hpd
  have hdiag : 0 <
      (diffBidiagMatrix 2 * diagonal (![1, 0, 0] : Fin 3 → ℝ) * (diffBidiagMatrix 2)ᵀ) 1 1 :=
    hpd.diag_pos
  have hval :
      (diffBidiagMatrix 2 * diagonal (![1, 0, 0] : Fin 3 → ℝ) * (diffBidiagMatrix 2)ᵀ) 1 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, diffBidiagMatrix_apply]
  linarith

/-- Sharpness `Fin 2` witness: at `h = 0`, `dirichletLaplacian1D 2 0` vanishes and is not
positive definite. -/
theorem not_posDef_dirichletLaplacian1D_zero : ¬ (dirichletLaplacian1D 2 0).PosDef := by
  intro hpd
  have hdiag : 0 < dirichletLaplacian1D 2 0 0 0 := hpd.diag_pos
  simp [dirichletLaplacian1D_apply] at hdiag

end Witnesses

end Matrix
