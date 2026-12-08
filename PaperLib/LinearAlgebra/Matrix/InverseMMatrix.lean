module

public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Substochastic

import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Inverse Nonnegativity and Comparison Theorems for Nonsingular M-Matrices

Entrywise nonnegativity, diagonal positivity, inverse monotonicity, and the Berman–Plemmons /
Johnson–Smith comparison theorem for nonsingular M-matrices over `ℝ`, together with consequences
for subcritical nonnegative resolvents `(1 - A)⁻¹`, discounted row-substochastic resolvents
`(1 - α • P)⁻¹`, positive row-vector propagation, Perron–Frobenius irreducibility inheritance for
majorizing row-stochastic matrices, and concrete `2 × 2` comparison and sharpness witnesses.

## Main declarations

* `Matrix.IsNonsingularMMatrix.inv_nonneg`,
  `Matrix.IsNonsingularMMatrix.diag_pos`,
  `Matrix.IsNonsingularMMatrix.diag_inv_pos`,
  `Matrix.IsNonsingularMMatrix.inv_pos_of_isBlockIrreducible`,
  `Matrix.IsNonsingularMMatrix.nonneg_of_mulVec_nonneg`,
  `Matrix.IsNonsingularMMatrix.le_of_mulVec_le`.
* `Matrix.IsNonsingularMMatrix.of_le_of_isZMatrix`,
  `Matrix.IsNonsingularMMatrix.inv_anti`,
  `Matrix.IsMMatrix.of_le_of_isZMatrix`.
* `Matrix.one_le_inv_one_sub_of_perronRoot_lt_one`,
  `Matrix.inv_one_sub_mono_of_perronRoot_lt_one`,
  `Matrix.isNonsingularMMatrix_one_sub_smul_of_isRowSubstochastic`,
  `Matrix.inv_one_sub_smul_mono_of_isRowSubstochastic`,
  `Matrix.vecMul_inv_one_sub_smul_pos_of_inv_pos`,
  `Matrix.isIrreducible_of_le_of_inv_one_sub_smul_pos`,
  `Matrix.isIrreducible_of_le_of_inv_one_sub_smul_pos_of_lt_one`.
* `Matrix.exists_isNonsingularMMatrix_inv_strict_anti_twoByTwo`,
  `Matrix.exists_isNonsingularMMatrix_le_isPMatrix_not_inv_anti_twoByTwo`.
-/

@[expose] public section

open scoped Matrix

namespace Matrix

/-! ### 1. Private spectral-radius and power-monotonicity helpers -/

section Helpers

private lemma perronRoot_mono_aux {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) (hB : B.IsEntrywiseNonneg) (hle : ∀ i j, A i j ≤ B i j) :
    perronRoot A ≤ perronRoot B := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [perronRoot_eq_zero_of_isEmpty]
  · obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hA.apply i j)
    have hr_eq : perronRoot A = r := by rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
    have hBv : r • v ≤ B *ᵥ v := fun i ↦ by
      rw [← hAv]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hv0 j)
    have hspec_le :=
      ofReal_le_spectralRadius_of_smul_le_mulVec (fun i j ↦ hB.apply i j) hv0 hvne hBv
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot B] at hspec_le
    rw [hr_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg B)).mp hspec_le

private lemma perronRoot_add_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N : Matrix ι ι ℝ} (hN : N.IsEntrywiseNonneg) {δ : ℝ} (hδ : 0 ≤ δ) :
    perronRoot (N + δ • (1 : Matrix ι ι ℝ)) ≤ perronRoot N + δ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty, perronRoot_eq_zero_of_isEmpty, zero_add]
    exact hδ
  · have hN' : (N + δ • (1 : Matrix ι ι ℝ)).IsEntrywiseNonneg :=
      hN.add (isEntrywiseNonneg_one.smul hδ)
    obtain ⟨r', hr'0, hspec', w, hw0, hwne, hN'w⟩ :=
      exists_mulVec_eq_smul_of_nonneg (fun i j ↦ hN'.apply i j)
    have hr'_eq : perronRoot (N + δ • (1 : Matrix ι ι ℝ)) = r' := by
      rw [perronRoot_def, hspec', ENNReal.toReal_ofReal hr'0]
    have hNw : (r' - δ) • w ≤ N *ᵥ w := fun i ↦ by
      have hi := congrFun hN'w i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hi ⊢
      linarith
    have hspec_le :=
      ofReal_le_spectralRadius_of_smul_le_mulVec (fun i j ↦ hN.apply i j) hw0 hwne hNw
    rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot N] at hspec_le
    have hsub_le : r' - δ ≤ perronRoot N :=
      (ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg N)).mp hspec_le
    linarith

private lemma perronRoot_smul_lt_one_of_isRowSubstochastic {ι : Type*} [Fintype ι]
    {P : Matrix ι ι ℝ} {α : ℝ} (hP : P.IsRowSubstochastic) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    perronRoot (α • P) < 1 := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [perronRoot_eq_zero_of_isEmpty]
    exact zero_lt_one
  · have hnn : ∀ i j, 0 ≤ (α • P) i j := fun i j ↦ mul_nonneg hα₀ (hP.nonneg i j)
    have hrow : ∀ i, ∑ j, ((α • P) ^ 1) i j < 1 := fun i ↦ by
      simp only [pow_one, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hP.rowSum_le_one i) hα₀).trans_lt (by linarith)
    simpa using perronRoot_lt_of_pow_rowSum_lt hnn Nat.one_pos hrow

private lemma pow_apply_mono_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) (hle : ∀ i j, A i j ≤ B i j) :
    ∀ k : ℕ, ∀ i j : ι, (A ^ k) i j ≤ (B ^ k) i j
  | 0, i, j => by simp
  | k + 1, i, j => by
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (pow_apply_mono_of_nonneg hA hle k i l) (hle l j) (hA l j)
        ((pow_apply_nonneg hA k i l).trans (pow_apply_mono_of_nonneg hA hle k i l))

end Helpers

/-! ### 2. Inverse nonnegativity and diagonal positivity -/

section InverseNonnegativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonsingular M-matrix has entrywise nonnegative inverse. -/
theorem IsNonsingularMMatrix.inv_nonneg {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (i j : ι) : 0 ≤ A⁻¹ i j := by
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hA
  exact inv_smul_one_sub_nonneg_of_perronRoot_lt (fun a b ↦ hN.apply a b) hρ i j

private lemma inv_isEntrywiseNonneg_aux {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) : A⁻¹.IsEntrywiseNonneg :=
  fun i j ↦ hA.inv_nonneg i j

/-- Every diagonal entry of a nonsingular M-matrix is strictly positive. -/
theorem IsNonsingularMMatrix.diag_pos {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (i : ι) : 0 < A i i :=
  hA.isPMatrix.diag_pos i

/-- Every diagonal entry of the inverse of a nonsingular M-matrix is strictly positive. -/
theorem IsNonsingularMMatrix.diag_inv_pos {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix)
    (i : ι) : 0 < A⁻¹ i i := by
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA.det_ne_zero.isUnit
  have hii : (A * A⁻¹) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hii
  have hoff_nonpos : ∑ k ∈ Finset.univ.erase i, A i k * A⁻¹ k i ≤ 0 :=
    Finset.sum_nonpos fun k hk ↦
      mul_nonpos_of_nonpos_of_nonneg
        (hA.isZMatrix.offDiag_nonpos (Finset.ne_of_mem_erase hk).symm)
        (hA.inv_nonneg k i)
  have hprod_pos : 0 < A i i * A⁻¹ i i := by linarith
  exact pos_of_mul_pos_right hprod_pos (hA.diag_pos i).le

/-- Every block-irreducible nonsingular M-matrix has strictly positive inverse in all entries. -/
theorem IsNonsingularMMatrix.inv_pos_of_isBlockIrreducible {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) (hirr : A.IsBlockIrreducible) (i j : ι) :
    0 < A⁻¹ i j := by
  have hZ : A.IsZMatrix := hA.isZMatrix
  obtain ⟨α, N, _, hN, hρ, rfl⟩ := hA
  let γ : ℝ := α + 1
  have hdiag_lt : ∀ k : ι, (α • (1 : Matrix ι ι ℝ) - N) k k < γ := fun k ↦ by
    change α * (1 : Matrix ι ι ℝ) k k - N k k < α + 1
    rw [Matrix.one_apply_eq, mul_one]
    linarith [hN.apply k k]
  let N' : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - N)
  have hN'_irr : N'.IsIrreducible := hirr.isIrreducible_smul_one_sub hZ hdiag_lt
  have hN'_eq : N' = N + (1 : ℝ) • (1 : Matrix ι ι ℝ) := by
    ext a b
    simp only [N', γ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hρ' : perronRoot N' < γ := by
    have hle := perronRoot_add_smul_one_le hN zero_le_one
    rw [← hN'_eq] at hle
    linarith
  have hsplit : α • (1 : Matrix ι ι ℝ) - N = γ • (1 : Matrix ι ι ℝ) - N' := by simp [N']
  rw [hsplit]
  exact inv_smul_one_sub_pos_of_isIrreducible hN'_irr hρ' i j

/-- A nonsingular M-matrix is inverse-nonnegative on vectors: `0 ≤ A *ᵥ x` implies `0 ≤ x`. -/
theorem IsNonsingularMMatrix.nonneg_of_mulVec_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {x : ι → ℝ} (hx : ∀ i, 0 ≤ (A *ᵥ x) i) (i : ι) :
    0 ≤ x i := by
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA.det_ne_zero.isUnit
  have hx_eq : x = A⁻¹ *ᵥ (A *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hinvA, Matrix.one_mulVec]
  rw [hx_eq]
  exact (inv_isEntrywiseNonneg_aux hA).mulVec_nonneg hx i

/-- A nonsingular M-matrix is inverse-monotone: `A *ᵥ x ≤ A *ᵥ y` implies `x ≤ y`. -/
theorem IsNonsingularMMatrix.le_of_mulVec_le {A : Matrix ι ι ℝ}
    (hA : A.IsNonsingularMMatrix) {x y : ι → ℝ} (hxy : A *ᵥ x ≤ A *ᵥ y) : x ≤ y := fun i ↦ by
  have hsub : ∀ k, 0 ≤ (A *ᵥ (y - x)) k := fun k ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    exact sub_nonneg.mpr (hxy k)
  exact sub_nonneg.mp (hA.nonneg_of_mulVec_nonneg hsub i)

end InverseNonnegativity

/-! ### 3. Berman–Plemmons / Johnson–Smith comparison theorem and inverse antitonicity -/

section ComparisonTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Comparison theorem for nonsingular M-matrices**: if `M₁` is a nonsingular M-matrix, `M₂` is
a Z-matrix, and `M₁ ≤ M₂` entrywise, then `M₂` is also a nonsingular M-matrix. -/
theorem IsNonsingularMMatrix.of_le_of_isZMatrix {M₁ M₂ : Matrix ι ι ℝ}
    (hM₁ : M₁.IsNonsingularMMatrix) (hM₂ : M₂.IsZMatrix) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    M₂.IsNonsingularMMatrix := by
  obtain ⟨α, N₁, hα, hN₁, hρ₁, rfl⟩ := hM₁
  let δ : ℝ := 1 + ∑ i : ι, max (M₂ i i) 0
  have hδ_pos : 0 < δ := by
    have hsum : 0 ≤ ∑ i : ι, max (M₂ i i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  let γ : ℝ := α + δ
  have hγ_nonneg : 0 ≤ γ := by linarith
  let N₂' : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - M₂
  let N₁' : Matrix ι ι ℝ := γ • (1 : Matrix ι ι ℝ) - (α • (1 : Matrix ι ι ℝ) - N₁)
  have hN₂' : N₂'.IsEntrywiseNonneg := fun i j ↦ by
    change 0 ≤ γ * (1 : Matrix ι ι ℝ) i j - M₂ i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, mul_one]
      have hmax : M₂ i i ≤ ∑ k : ι, max (M₂ k k) 0 :=
        (le_max_left (M₂ i i) 0).trans <|
          Finset.single_le_sum (fun k _ ↦ le_max_right (M₂ k k) 0) (Finset.mem_univ i)
      linarith
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, neg_nonneg]
      exact hM₂.offDiag_nonpos hij
  have hN₁'_eq : N₁' = N₁ + δ • (1 : Matrix ι ι ℝ) := by
    ext i j
    simp only [N₁', γ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hN₁' : N₁'.IsEntrywiseNonneg := by
    rw [hN₁'_eq]
    exact hN₁.add (isEntrywiseNonneg_one.smul hδ_pos.le)
  have hN₂₁ : ∀ i j, N₂' i j ≤ N₁' i j := fun i j ↦
    sub_le_sub_left (hle i j) ((γ • (1 : Matrix ι ι ℝ)) i j)
  have hρ₂ : perronRoot N₂' < γ := by
    have hle₁ : perronRoot N₂' ≤ perronRoot N₁' := perronRoot_mono_aux hN₂' hN₁' hN₂₁
    have hle₂ : perronRoot N₁' ≤ perronRoot N₁ + δ := by
      rw [hN₁'_eq]
      exact perronRoot_add_smul_one_le hN₁ hδ_pos.le
    linarith
  exact ⟨γ, N₂', hγ_nonneg, hN₂', hρ₂, by simp [N₂']⟩

/-- **Inverse antitonicity for nonsingular M-matrices**: if `M₁` is a nonsingular M-matrix, `M₂`
is a Z-matrix, and `M₁ ≤ M₂` entrywise, then `M₂⁻¹ ≤ M₁⁻¹` entrywise. -/
theorem IsNonsingularMMatrix.inv_anti {M₁ M₂ : Matrix ι ι ℝ}
    (hM₁ : M₁.IsNonsingularMMatrix) (hM₂ : M₂.IsZMatrix) (hle : ∀ i j, M₁ i j ≤ M₂ i j)
    (i j : ι) : M₂⁻¹ i j ≤ M₁⁻¹ i j := by
  have hM₂_ns : M₂.IsNonsingularMMatrix := hM₁.of_le_of_isZMatrix hM₂ hle
  have hdiff_eq : M₁⁻¹ - M₂⁻¹ = M₂⁻¹ * (M₂ - M₁) * M₁⁻¹ := by
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul M₂ hM₂_ns.det_ne_zero.isUnit, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv M₁ hM₁.det_ne_zero.isUnit,
      Matrix.mul_one]
  have hsub_nn : (M₂ - M₁).IsEntrywiseNonneg := fun a b ↦ sub_nonneg.mpr (hle a b)
  have hprod_nn : (M₂⁻¹ * (M₂ - M₁) * M₁⁻¹).IsEntrywiseNonneg :=
    ((inv_isEntrywiseNonneg_aux hM₂_ns).mul hsub_nn).mul (inv_isEntrywiseNonneg_aux hM₁)
  have hnn : 0 ≤ (M₁⁻¹ - M₂⁻¹) i j := by
    rw [hdiff_eq]
    exact hprod_nn.apply i j
  exact sub_nonneg.mp hnn

/-- **Comparison theorem for general M-matrices**: if `M₁` is an M-matrix, `M₂` is a Z-matrix, and
`M₁ ≤ M₂` entrywise, then `M₂` is an M-matrix. -/
theorem IsMMatrix.of_le_of_isZMatrix {M₁ M₂ : Matrix ι ι ℝ}
    (hM₁ : M₁.IsMMatrix) (hM₂ : M₂.IsZMatrix) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    M₂.IsMMatrix := by
  rw [isMMatrix_iff_isZMatrix_and_forall_add_smul_one]
  refine ⟨hM₂, fun ε hε ↦ ?_⟩
  have hM₁ε : (M₁ + ε • (1 : Matrix ι ι ℝ)).IsNonsingularMMatrix :=
    (isMMatrix_iff_isZMatrix_and_forall_add_smul_one.mp hM₁).2 ε hε
  have hM₂ε : (M₂ + ε • (1 : Matrix ι ι ℝ)).IsZMatrix := by
    rw [← diagonal_one]
    exact hM₂.add ((isZMatrix_diagonal _).smul_of_nonneg hε.le)
  exact hM₁ε.of_le_of_isZMatrix hM₂ε fun i j ↦ by
    simp only [Matrix.add_apply]
    linarith [hle i j]

end ComparisonTheorem

/-! ### 4. Subcritical and row-substochastic resolvent monotonicity, positivity, irreducibility -/

section SubstochasticResolvent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Resolvent identity dominance**: for any entrywise nonnegative matrix `A` with
`perronRoot A < 1`, `(1 : Matrix ι ι ℝ) i j ≤ (1 - A)⁻¹ i j` for all `i, j`. -/
theorem one_le_inv_one_sub_of_perronRoot_lt_one {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hρ : perronRoot A < 1) (i j : ι) :
    (1 : Matrix ι ι ℝ) i j ≤ (1 - A)⁻¹ i j := by
  have hM₁ : ((1 : Matrix ι ι ℝ) - A).IsNonsingularMMatrix :=
    ⟨1, A, zero_le_one, hA, hρ, by simp⟩
  have hZ₁ : (1 : Matrix ι ι ℝ).IsZMatrix := by
    rw [← diagonal_one]
    exact isZMatrix_diagonal _
  have hle : ∀ a b, ((1 : Matrix ι ι ℝ) - A) a b ≤ (1 : Matrix ι ι ℝ) a b := fun a b ↦
    sub_le_self _ (hA a b)
  have hinv1 : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.one_mul 1)
  simpa only [hinv1] using hM₁.inv_anti hZ₁ hle i j

/-- **Subcritical nonnegative resolvent monotonicity**: if `0 ≤ A₁ ≤ A₂` entrywise and
`perronRoot A₂ < 1`, then `(1 - A₁)⁻¹ ≤ (1 - A₂)⁻¹` entrywise. -/
theorem inv_one_sub_mono_of_perronRoot_lt_one {A₁ A₂ : Matrix ι ι ℝ}
    (hA₁ : ∀ i j, 0 ≤ A₁ i j) (hle : ∀ i j, A₁ i j ≤ A₂ i j) (hρ₂ : perronRoot A₂ < 1)
    (i j : ι) : (1 - A₁)⁻¹ i j ≤ (1 - A₂)⁻¹ i j := by
  have hA₂ : A₂.IsEntrywiseNonneg := fun a b ↦ (hA₁ a b).trans (hle a b)
  have hM₂ : ((1 : Matrix ι ι ℝ) - A₂).IsNonsingularMMatrix :=
    ⟨1, A₂, zero_le_one, hA₂, hρ₂, by simp⟩
  have hZ₁ : ((1 : Matrix ι ι ℝ) - A₁).IsZMatrix := by
    rw [isZMatrix_iff]
    intro a b hab
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hab, zero_sub, neg_nonpos]
    exact hA₁ a b
  exact hM₂.inv_anti hZ₁ (fun a b ↦ sub_le_sub_left (hle a b) _) i j

/-- For any row-substochastic matrix `P` and discount factor `α ∈ [0, 1)`, `1 - α • P` is a
nonsingular M-matrix. -/
theorem isNonsingularMMatrix_one_sub_smul_of_isRowSubstochastic {P : Matrix ι ι ℝ} {α : ℝ}
    (hP : P.IsRowSubstochastic) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (1 - α • P).IsNonsingularMMatrix :=
  ⟨1, α • P, zero_le_one, fun i j ↦ mul_nonneg hα₀ (hP.nonneg i j),
    perronRoot_smul_lt_one_of_isRowSubstochastic hP hα₀ hα₁, by simp⟩

/-- **Substochastic resolvent monotonicity**: if `0 ≤ P₁ ≤ P₂` entrywise, `P₂` is
row-substochastic, and `α ∈ [0, 1)`, then `1 ≤ (1 - α • P₁)⁻¹ ≤ (1 - α • P₂)⁻¹` entrywise. -/
theorem inv_one_sub_smul_mono_of_isRowSubstochastic {P₁ P₂ : Matrix ι ι ℝ} {α : ℝ}
    (hP₁ : ∀ i j, 0 ≤ P₁ i j) (hle : ∀ i j, P₁ i j ≤ P₂ i j) (hP₂ : P₂.IsRowSubstochastic)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i j : ι) :
    (1 : Matrix ι ι ℝ) i j ≤ (1 - α • P₁)⁻¹ i j ∧
      (1 - α • P₁)⁻¹ i j ≤ (1 - α • P₂)⁻¹ i j := by
  have hP₁_sub : P₁.IsRowSubstochastic :=
    ⟨hP₁, fun k ↦ (Finset.sum_le_sum fun l _ ↦ hle k l).trans (hP₂.rowSum_le_one k)⟩
  have hρ₁ : perronRoot (α • P₁) < 1 :=
    perronRoot_smul_lt_one_of_isRowSubstochastic hP₁_sub hα₀ hα₁
  have hρ₂ : perronRoot (α • P₂) < 1 :=
    perronRoot_smul_lt_one_of_isRowSubstochastic hP₂ hα₀ hα₁
  have hαP₁ : ∀ a b, 0 ≤ (α • P₁) a b := fun a b ↦ mul_nonneg hα₀ (hP₁ a b)
  have hαle : ∀ a b, (α • P₁) a b ≤ (α • P₂) a b := fun a b ↦
    mul_le_mul_of_nonneg_left (hle a b) hα₀
  exact ⟨one_le_inv_one_sub_of_perronRoot_lt_one hαP₁ hρ₁ i j,
    inv_one_sub_mono_of_perronRoot_lt_one hαP₁ hαle hρ₂ i j⟩

/-- **Strict positivity of row-vector resolvent action**: if `γ ≥ 0` has at least one strictly
positive coordinate and `(1 - α • P)⁻¹` is entrywise strictly positive, then every coordinate of
`γ ᵥ* (1 - α • P)⁻¹` is strictly positive. -/
theorem vecMul_inv_one_sub_smul_pos_of_inv_pos {P : Matrix ι ι ℝ} {α : ℝ} {γ : ι → ℝ}
    (hγ₀ : ∀ i, 0 ≤ γ i) (hγ_ne : ∃ i₀, 0 < γ i₀)
    (hpos : ∀ i j, 0 < (1 - α • P)⁻¹ i j) (j : ι) :
    0 < (γ ᵥ* (1 - α • P)⁻¹) j := by
  obtain ⟨i₀, hi₀⟩ := hγ_ne
  rw [vecMul, dotProduct]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hγ₀ i) (hpos i j).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (hpos i₀ j)⟩

/-- **Irreducibility of majorizing row-stochastic matrices**: if `0 ≤ P₁ ≤ P₂` entrywise,
`0 < α`, `perronRoot (α • P₁) < 1`, `P₂` is row-stochastic, and `(1 - α • P₁)⁻¹` is entrywise
strictly positive, then `P₂` is irreducible (`Matrix.IsIrreducible`). -/
theorem isIrreducible_of_le_of_inv_one_sub_smul_pos {P₁ P₂ : Matrix ι ι ℝ} {α : ℝ}
    (hP₁ : ∀ i j, 0 ≤ P₁ i j) (hρ : perronRoot (α • P₁) < 1) (hα₀ : 0 < α)
    (hle : ∀ i j, P₁ i j ≤ P₂ i j) (hP₂ : P₂ ∈ rowStochastic ℝ ι)
    (hpos : ∀ i j, 0 < (1 - α • P₁)⁻¹ i j) : P₂.IsIrreducible := by
  have hP₂_nn : ∀ i j, 0 ≤ P₂ i j := fun i j ↦ nonneg_of_mem_rowStochastic hP₂
  rw [isIrreducible_iff_isStronglyConnected_and_exists_pos hP₂_nn]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact .refl
    · have hsum : HasSum (fun k : ℕ ↦ ((α • P₁) ^ k) i j) ((1 - α • P₁)⁻¹ i j) :=
        Pi.hasSum.mp (Pi.hasSum.mp (hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ) i) j
      have hex_pos : ∃ k : ℕ, 0 < ((α • P₁) ^ k) i j := by
        by_contra hall
        push Not at hall
        have hle_zero : (1 - α • P₁)⁻¹ i j ≤ 0 := by
          rw [← hsum.tsum_eq]
          exact tsum_nonpos hall
        exact (hpos i j).not_ge hle_zero
      obtain ⟨k, hk_pos⟩ := hex_pos
      have hk_ne_zero : k ≠ 0 := by
        rintro rfl
        simp [hij] at hk_pos
      rw [smul_pow, Matrix.smul_apply, smul_eq_mul] at hk_pos
      have hP₁k_pos : 0 < (P₁ ^ k) i j :=
        pos_of_mul_pos_right hk_pos (pow_pos hα₀ k).le
      have hP₂k_pos : 0 < (P₂ ^ k) i j :=
        hP₁k_pos.trans_le (pow_apply_mono_of_nonneg hP₁ hle k i j)
      exact ((transGen_supportDigraph_iff_exists_pow_pos hP₂_nn i j).mpr
        ⟨k, Nat.pos_of_ne_zero hk_ne_zero, hP₂k_pos⟩).to_reflTransGen
  · by_contra hall
    push Not at hall
    have hsum_le : ∑ j, P₂ i j ≤ 0 := Finset.sum_nonpos fun j _ ↦ hall j
    linarith [sum_row_of_mem_rowStochastic hP₂ i]

/-- Specialization of `Matrix.isIrreducible_of_le_of_inv_one_sub_smul_pos` to `α ∈ (0, 1)`, where
`perronRoot (α • P₁) < 1` follows automatically from `0 ≤ P₁ ≤ P₂` and row-stochasticity of
`P₂`. -/
theorem isIrreducible_of_le_of_inv_one_sub_smul_pos_of_lt_one {P₁ P₂ : Matrix ι ι ℝ} {α : ℝ}
    (hP₁ : ∀ i j, 0 ≤ P₁ i j) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hle : ∀ i j, P₁ i j ≤ P₂ i j) (hP₂ : P₂ ∈ rowStochastic ℝ ι)
    (hpos : ∀ i j, 0 < (1 - α • P₁)⁻¹ i j) : P₂.IsIrreducible := by
  have hP₂_sub : P₂.IsRowSubstochastic := IsRowSubstochastic.of_mem_rowStochastic hP₂
  have hP₁_sub : P₁.IsRowSubstochastic :=
    ⟨hP₁, fun k ↦ (Finset.sum_le_sum fun l _ ↦ hle k l).trans (hP₂_sub.rowSum_le_one k)⟩
  exact isIrreducible_of_le_of_inv_one_sub_smul_pos hP₁
    (perronRoot_smul_lt_one_of_isRowSubstochastic hP₁_sub hα₀.le hα₁) hα₀ hle hP₂ hpos

end SubstochasticResolvent

/-! ### 5. Concrete `Fin 2` comparison and sharpness witnesses -/

section Witnesses

private lemma fin_two_proper_nonempty_eq_aux {s : Finset (Fin 2)} (hs : s.Nonempty)
    (hs_ne : s ≠ Finset.univ) : s = {0} ∨ s = {1} := by
  have hcard : s.card < 2 := by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs_ne)
  have hpos : 0 < s.card := Finset.card_pos.mpr hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : s.card = 1)
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Benchmark `2 × 2` comparison witness: `M₁ = ![![2, -1], ![-1, 2]]` and
`M₂ = ![![3, 0], ![-1, 2]]` are distinct nonsingular M-matrices with `M₁ ≤ M₂` entrywise whose
inverses satisfy `0 ≤ M₂⁻¹ i j < M₁⁻¹ i j` in every coordinate. -/
theorem exists_isNonsingularMMatrix_inv_strict_anti_twoByTwo :
    ∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ,
      M₁.IsNonsingularMMatrix ∧ M₂.IsNonsingularMMatrix ∧
        (∀ i j, M₁ i j ≤ M₂ i j) ∧ M₁ ≠ M₂ ∧
        (∀ i j, 0 ≤ M₂⁻¹ i j ∧ M₂⁻¹ i j < M₁⁻¹ i j) := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -1], ![-1, 2]]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ), 0], ![-1, 2]]
  have hZ₁ : M₁.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [M₁]
  have hZ₂ : M₂.IsZMatrix := by
    rw [isZMatrix_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [M₂]
  have hP₁ : M₁.IsPMatrix := by
    rw [isPMatrix_iff]; intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu; rw [principalMinor_univ, det_fin_two]; norm_num [M₁]
    · rcases fin_two_proper_nonempty_eq_aux hs hsu with rfl | rfl <;>
        simp [principalMinor_singleton, M₁]
  have hns₁ : M₁.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ₁, hP₁⟩
  have hle : ∀ i j : Fin 2, M₁ i j ≤ M₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M₁, M₂]
  have hns₂ : M₂.IsNonsingularMMatrix := hns₁.of_le_of_isZMatrix hZ₂ hle
  have hne : M₁ ≠ M₂ := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    norm_num [M₁, M₂] at h00
  have hinv₁ : M₁⁻¹ = Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 3, 2 / 3]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M₁, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv₂ : M₂⁻¹ = Matrix.of ![![(1 / 3 : ℝ), 0], ![1 / 6, 1 / 2]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M₂, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨M₁, M₂, hns₁, hns₂, hle, hne, fun i j ↦ ?_⟩
  rw [hinv₁, hinv₂]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Sharpness counterexample on `Matrix (Fin 2) (Fin 2) ℝ`: dropping `M₂.IsZMatrix` in
`IsNonsingularMMatrix.inv_anti` fails even when `M₂` is an invertible P-matrix, as witnessed by
`M₁ = 1 ≤ M₂ = ![![1, 1], ![1, 2]]`, where `M₂⁻¹ = ![![2, -1], ![-1, 1]]` satisfies
`M₁⁻¹ 0 0 = 1 < 2 = M₂⁻¹ 0 0` (violating `M₂⁻¹ ≤ M₁⁻¹`) and `M₂⁻¹ 0 1 = -1 < 0` (violating
`0 ≤ M₂⁻¹`). -/
theorem exists_isNonsingularMMatrix_le_isPMatrix_not_inv_anti_twoByTwo :
    ∃ M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ,
      M₁ = 1 ∧ M₂ = Matrix.of ![![(1 : ℝ), 1], ![1, 2]] ∧
        M₁.IsNonsingularMMatrix ∧ M₂.IsPMatrix ∧ ¬ M₂.IsZMatrix ∧
        (∀ i j, M₁ i j ≤ M₂ i j) ∧
        M₁⁻¹ 0 0 = 1 ∧ M₂⁻¹ 0 0 = 2 ∧ M₁⁻¹ 0 0 < M₂⁻¹ 0 0 ∧
        ¬ (∀ i j, M₂⁻¹ i j ≤ M₁⁻¹ i j) ∧
        M₂⁻¹ 0 1 = -1 ∧ ¬ (∀ i j, 0 ≤ M₂⁻¹ i j) := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 2]]
  have hZ₁ : M₁.IsZMatrix := by
    change (1 : Matrix (Fin 2) (Fin 2) ℝ).IsZMatrix
    rw [← diagonal_one]
    exact isZMatrix_diagonal _
  have hns₁ : M₁.IsNonsingularMMatrix :=
    isNonsingularMMatrix_iff_isZMatrix_and_isPMatrix.mpr ⟨hZ₁, isPMatrix_one⟩
  have hP₂ : M₂.IsPMatrix := by
    rw [isPMatrix_iff]; intro s hs
    by_cases hsu : s = Finset.univ
    · subst hsu; rw [principalMinor_univ, det_fin_two]; norm_num [M₂]
    · rcases fin_two_proper_nonempty_eq_aux hs hsu with rfl | rfl <;>
        simp [principalMinor_singleton, M₂]
  have hnotZ₂ : ¬ M₂.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1)
    norm_num [M₂] at h01
  have hle : ∀ i j : Fin 2, M₁ i j ≤ M₂ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [M₁, M₂]
  have hinv₂ : M₂⁻¹ = Matrix.of ![![(2 : ℝ), -1], ![-1, 1]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M₂, Matrix.mul_apply, Fin.sum_univ_two]
  have hM₁_00 : M₁⁻¹ 0 0 = 1 := by simp [M₁]
  have hM₂_00 : M₂⁻¹ 0 0 = 2 := by rw [hinv₂]; norm_num
  have hlt_00 : M₁⁻¹ 0 0 < M₂⁻¹ 0 0 := by linarith
  have hnot_anti : ¬ (∀ i j, M₂⁻¹ i j ≤ M₁⁻¹ i j) := fun h ↦
    hlt_00.not_ge (h 0 0)
  have hM₂_01 : M₂⁻¹ 0 1 = -1 := by rw [hinv₂]; norm_num
  have hnot_nonneg : ¬ (∀ i j, 0 ≤ M₂⁻¹ i j) := fun h ↦ by
    have h01 := h 0 1
    linarith
  exact ⟨M₁, M₂, rfl, rfl, hns₁, hP₂, hnotZ₂, hle,
    hM₁_00, hM₂_00, hlt_00, hnot_anti, hM₂_01, hnot_nonneg⟩

end Witnesses

end Matrix
