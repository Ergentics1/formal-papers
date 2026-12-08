module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.LinearAlgebra.Matrix.Monomial

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Butson Hadamard Matrices, Bent Vectors, and Unbiased Character Tables

Theory of Butson-type complex Hadamard matrices `BH(n, k)` over `*`-semirings and `ℂ`:
primitive roots of unity and logarithmic phases (`Complex.zetaRoot`, `Complex.rootLog`,
`Complex.vecRootLog`), `Matrix.IsButsonHadamard` closure properties and divisibility obstructions
for `k ∈ {2, 3, 4}`, `k`-Butson monomial equivalence and dephasing, bent/self-dual/conjugate
self-dual bent vectors with row-major vectorization, abelian character tables `F(G)` and
generalized Sylvester matrices, Bush-type and unbiased Butson Hadamard matrices, and concrete
non-vacuous witnesses.

## Main declarations

- `Complex.zetaRoot`, `Complex.rootLog`, `Complex.vecRootLog`
- `Matrix.IsButsonHadamard`, `Matrix.butsonLog`, `Matrix.IsButsonHadamard.three_dvd_card`,
  `Matrix.IsButsonHadamard.two_dvd_card_of_four`, `Matrix.IsButsonHadamard.four_dvd_card_of_two`
- `Matrix.IsButsonMonomial`, `Matrix.IsButsonEquiv`, `Matrix.IsDephasedAt`,
  `Matrix.exists_isButsonEquiv_isDephasedAt`
- `Matrix.IsBentVector`, `Matrix.IsSelfDualBentVector`, `Matrix.IsConjSelfDualBentVector`,
  `Matrix.rowMajorVec`, `Matrix.rowMajorVecLinearEquiv`,
  `Matrix.conjTranspose_kronecker_mulVec_rowMajorVec`
- `Matrix.abelianCharMatrix`, `Matrix.abelianCharMatrixOn`, `Matrix.fourierButsonMatrix`,
  `Matrix.sylvesterGenMatrix`, `Matrix.IsBushType`, `Matrix.IsUnbiasedButson`
-/

public section

/-! ### 1. Complex Roots of Unity and Logarithmic Phase -/

namespace Complex

/-- The canonical primitive `k`-th complex root of unity `exp (2 * π * I / k)`. -/
noncomputable def zetaRoot (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)

/-- Definitional unfolding of `Complex.zetaRoot`. -/
theorem zetaRoot_def (k : ℕ) : zetaRoot k = Complex.exp (2 * Real.pi * Complex.I / k) := by rfl

/-- For `k ≠ 0`, `Complex.zetaRoot k` is a primitive `k`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zetaRoot {k : ℕ} (hk : k ≠ 0) : IsPrimitiveRoot (zetaRoot k) k := by
  rw [zetaRoot_def]; exact Complex.isPrimitiveRoot_exp k hk

/-- For `k ≠ 0`, `(Complex.zetaRoot k) ^ k = 1`. -/
theorem zetaRoot_pow_eq_one {k : ℕ} (hk : k ≠ 0) : zetaRoot k ^ k = 1 :=
  (isPrimitiveRoot_zetaRoot hk).pow_eq_one

/-- For `k ≠ 0`, `Complex.zetaRoot k` has norm `1`. -/
theorem norm_zetaRoot {k : ℕ} (hk : k ≠ 0) : ‖zetaRoot k‖ = 1 :=
  (isPrimitiveRoot_zetaRoot hk).norm'_eq_one hk

/-- Integer powers of `Complex.zetaRoot k` agree with `ZMod.stdAddChar`. -/
theorem zetaRoot_zpow_eq_stdAddChar (k : ℕ) [NeZero k] (a : ℤ) :
    zetaRoot k ^ a = ZMod.stdAddChar (a : ZMod k) := by
  rw [zetaRoot_def, ← Complex.exp_int_mul, ZMod.stdAddChar_coe]; congr 1; ring

/-- Natural-number powers of `Complex.zetaRoot k` agree with `ZMod.stdAddChar`. -/
theorem zetaRoot_pow_nat_eq_stdAddChar (k : ℕ) [NeZero k] (a : ℕ) :
    zetaRoot k ^ a = ZMod.stdAddChar (a : ZMod k) := by
  simpa using zetaRoot_zpow_eq_stdAddChar k (a : ℤ)

/-- A complex number `z` satisfies `z ^ k = 1` (for `k ≠ 0`) iff `z = ZMod.stdAddChar a`. -/
theorem pow_eq_one_iff_exists_zmod (k : ℕ) [NeZero k] {z : ℂ} :
    z ^ k = 1 ↔ ∃ a : ZMod k, ZMod.stdAddChar a = z := by
  constructor
  · intro hz
    have hnz : z ≠ 0 := by rintro rfl; simp [NeZero.ne k] at hz
    let u : ℂˣ := Units.mk0 z hnz
    have hu : u ∈ rootsOfUnity k ℂ := by
      rw [_root_.mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]; exact hz
    obtain ⟨a, ha⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar k ⟨u, hu⟩
    refine ⟨a, ?_⟩
    have hval := congrArg (fun t : rootsOfUnity k ℂ ↦ ((t.val : ℂˣ) : ℂ)) ha
    rw [Function.comp_apply] at hval; rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    simpa [u, rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar_val k a] using hval
  · rintro ⟨a, rfl⟩
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one]

/-- Every `k`-th root of unity in `ℂ` (`k ≠ 0`) satisfies `star z = z⁻¹`. -/
theorem star_eq_inv_of_pow_eq_one {k : ℕ} (hk : k ≠ 0) {z : ℂ} (hz : z ^ k = 1) : star z = z⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [RCLike.star_def, RCLike.conj_mul, Complex.norm_eq_one_of_pow_eq_one hz hk,
    RCLike.ofReal_one, one_pow]

/-- Logarithmic phase map sending `ZMod.stdAddChar a` to `a : ZMod k`, and `0` otherwise. -/
noncomputable def rootLog (k : ℕ) (z : ℂ) : ZMod k :=
  if hk : k = 0 then 0 else
    have : NeZero k := ⟨hk⟩
    @dite (ZMod k) (∃ a : ZMod k, ZMod.stdAddChar a = z) (Classical.propDecidable _)
      (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `Complex.rootLog` for nonzero `k`. -/
theorem rootLog_def (k : ℕ) [NeZero k] (z : ℂ) :
    rootLog k z = @dite (ZMod k) (∃ a : ZMod k, ZMod.stdAddChar a = z)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rw [rootLog, dite_eq_right (fun hk ↦ (NeZero.ne k hk).elim)]

/-- Exponentiating `Complex.rootLog k z` via `ZMod.stdAddChar` recovers `z` when `z ^ k = 1`. -/
theorem stdAddChar_rootLog {k : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1) :
    ZMod.stdAddChar (rootLog k z) = z := by
  classical
  have hex : ∃ a : ZMod k, ZMod.stdAddChar a = z := (pow_eq_one_iff_exists_zmod k).mp hz
  simp only [rootLog_def, hex, ↓reduceDIte]; exact hex.choose_spec

/-- Exponentiating `Complex.zetaRoot k` to `(Complex.rootLog k z).val` recovers `z`. -/
theorem zetaRoot_pow_val_rootLog {k : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1) :
    zetaRoot k ^ (rootLog k z).val = z := by
  rw [zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val, stdAddChar_rootLog hz]

@[simp, grind =]
theorem rootLog_stdAddChar {k : ℕ} [NeZero k] (a : ZMod k) : rootLog k (ZMod.stdAddChar a) = a :=
  ZMod.injective_stdAddChar (stdAddChar_rootLog ((pow_eq_one_iff_exists_zmod k).mpr ⟨a, rfl⟩))

@[simp, grind =]
theorem rootLog_zetaRoot_pow {k : ℕ} [NeZero k] (a : ℕ) :
    rootLog k (zetaRoot k ^ a) = (a : ZMod k) := by
  rw [zetaRoot_pow_nat_eq_stdAddChar, rootLog_stdAddChar]

@[simp, grind =]
theorem rootLog_one {k : ℕ} [NeZero k] : rootLog k 1 = 0 := by
  simpa using rootLog_stdAddChar (k := k) 0

/-- `Complex.rootLog` turns multiplication of `k`-th roots of unity into addition in `ZMod k`. -/
theorem rootLog_mul {k : ℕ} [NeZero k] {z₁ z₂ : ℂ} (hz₁ : z₁ ^ k = 1) (hz₂ : z₂ ^ k = 1) :
    rootLog k (z₁ * z₂) = rootLog k z₁ + rootLog k z₂ := by
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_add_eq_mul, stdAddChar_rootLog (by rw [mul_pow, hz₁, hz₂, one_mul]),
    stdAddChar_rootLog hz₁, stdAddChar_rootLog hz₂]

/-- `Complex.rootLog` turns conjugation of a `k`-th root of unity into negation in `ZMod k`. -/
theorem rootLog_star {k : ℕ} [NeZero k] {z : ℂ} (hz : z ^ k = 1) :
    rootLog k (star z) = -rootLog k z := by
  apply ZMod.injective_stdAddChar
  rw [AddChar.map_neg_eq_inv, stdAddChar_rootLog hz,
    stdAddChar_rootLog (by rw [← star_pow, hz, star_one]),
    star_eq_inv_of_pow_eq_one (NeZero.ne k) hz]

/-- `Complex.rootLog` is injective on `k`-th roots of unity. -/
theorem rootLog_eq_iff {k : ℕ} [NeZero k] {z₁ z₂ : ℂ} (hz₁ : z₁ ^ k = 1) (hz₂ : z₂ ^ k = 1) :
    rootLog k z₁ = rootLog k z₂ ↔ z₁ = z₂ :=
  ⟨fun h ↦ by rw [← stdAddChar_rootLog hz₁, ← stdAddChar_rootLog hz₂, h], fun h ↦ by rw [h]⟩

/-- Entrywise logarithmic phase vector `i ↦ Complex.rootLog k (x i)` in `n → ZMod k`. -/
noncomputable def vecRootLog {n : Type*} (k : ℕ) (x : n → ℂ) : n → ZMod k := fun i ↦ rootLog k (x i)

/-- Definitional unfolding of `Complex.vecRootLog`. -/
theorem vecRootLog_def {n : Type*} (k : ℕ) (x : n → ℂ) :
    vecRootLog k x = fun i ↦ rootLog k (x i) := by rfl

@[simp, grind =]
theorem vecRootLog_apply {n : Type*} (k : ℕ) (x : n → ℂ) (i : n) :
    vecRootLog k x i = rootLog k (x i) := by rfl

/-- Exponentiating `Complex.vecRootLog k x` recovers `x` entrywise. -/
theorem stdAddChar_vecRootLog {n : Type*} {k : ℕ} [NeZero k] {x : n → ℂ}
    (hx : ∀ i, x i ^ k = 1) (i : n) : ZMod.stdAddChar (vecRootLog k x i) = x i :=
  stdAddChar_rootLog (hx i)

/-- `Complex.vecRootLog` is injective on vectors whose entries are `k`-th roots of unity. -/
theorem vecRootLog_inj {n : Type*} {k : ℕ} [NeZero k] {x y : n → ℂ}
    (hx : ∀ i, x i ^ k = 1) (hy : ∀ i, y i ^ k = 1) : vecRootLog k x = vecRootLog k y ↔ x = y :=
  ⟨fun h ↦ funext fun i ↦ (rootLog_eq_iff (hx i) (hy i)).mp (congrFun h i), fun h ↦ by rw [h]⟩

/-- Scalar multiplication by `ZMod.stdAddChar a` shifts `Complex.vecRootLog` by `a`. -/
theorem vecRootLog_smul_stdAddChar {n : Type*} {k : ℕ} [NeZero k] (a : ZMod k)
    {x : n → ℂ} (hx : ∀ i, x i ^ k = 1) :
    vecRootLog k (ZMod.stdAddChar a • x) = fun i ↦ a + vecRootLog k x i := by
  ext i; rw [vecRootLog_apply, Pi.smul_apply, smul_eq_mul,
    rootLog_mul ((pow_eq_one_iff_exists_zmod k).mpr ⟨a, rfl⟩) (hx i), rootLog_stdAddChar]; rfl

end Complex

namespace Matrix

open scoped Kronecker

private lemma unitary_mem_of_pow_eq_one_complex {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : z ^ k = 1) :
    z ∈ unitary ℂ := by
  have hnorm : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hk.ne'
  rw [Unitary.mem_iff]; refine ⟨?_, ?_⟩ <;>
    [rw [RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow];
     rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hnorm, RCLike.ofReal_one, one_pow]]

private lemma permMatrix_apply_eq {n R : Type*} [Semiring R] [DecidableEq n]
    (σ : Equiv.Perm n) (i j : n) : σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp only [Option.mem_def, Option.some.injEq]

private lemma diagonal_mul_permMatrix_apply {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (w : n → R) (σ : Equiv.Perm n) (i j : n) :
    (Matrix.diagonal w * σ.permMatrix R) i j = if σ i = j then w i else 0 := by
  rw [Matrix.diagonal_mul, permMatrix_apply_eq, mul_ite, mul_one, mul_zero]

private lemma permMatrix_mul_diagonal_apply {n R : Type*} [Fintype n] [DecidableEq n]
    [Semiring R] (σ : Equiv.Perm n) (w : n → R) (i j : n) :
    (σ.permMatrix R * Matrix.diagonal w) i j = if σ i = j then w (σ i) else 0 := by
  rw [Matrix.mul_diagonal, permMatrix_apply_eq, ite_mul, one_mul, zero_mul]
  by_cases h : σ i = j <;> simp [h]

private lemma sum_ite_eq_card_mul {n : Type*} [Fintype n] (p : n → Prop) [DecidablePred p]
    (a : ℂ) : ∑ j : n, (if p j then a else 0) = ((Finset.univ.filter p).card : ℂ) * a := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma sum_ite_eq_card_nat {n : Type*} [Fintype n] (p : n → Prop) [DecidablePred p] :
    ∑ j : n, (if p j then 1 else 0) = (Finset.univ.filter p).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-! ### 2. Butson Hadamard Matrices -/

section IsButsonHadamard

section Semiring
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable [Semiring R] [StarRing R]

/-- A square matrix `H : Matrix n n R` is a *Butson Hadamard matrix* of phase order `k` (written
`BH(n, k)`) when `0 < k`, `H` is Hadamard, and `H i j ^ k = 1` for all `i, j`. -/
@[mk_iff]
structure IsButsonHadamard (k : ℕ) (H : Matrix n n R) : Prop where
  /-- The phase order `k` is strictly positive. -/
  k_pos : 0 < k
  /-- `H` is a Hadamard matrix with unitary entries and orthogonal rows and columns. -/
  isHadamard : H.IsHadamard
  /-- Every entry of `H` is a `k`-th root of unity. -/
  pow_eq_one (i j : n) : H i j ^ k = 1

variable {k : ℕ} {H : Matrix n n R}

/-- The phase order of a Butson Hadamard matrix is nonzero. -/
theorem IsButsonHadamard.neZero_phase (hH : H.IsButsonHadamard k) : NeZero k := ⟨hH.k_pos.ne'⟩

/-- Construct a complex Butson Hadamard matrix from `0 < k`, entrywise `H i j ^ k = 1`, and
row orthogonality `H * Hᴴ = (Fintype.card n : ℂ) • 1`. -/
theorem IsButsonHadamard.of_mul_conjTranspose {H : Matrix n n ℂ} (hk : 0 < k)
    (hpow : ∀ i j, H i j ^ k = 1) (hmul : H * Hᴴ = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ)) :
    H.IsButsonHadamard k := by
  have hentry : ∀ i j, H i j ∈ unitary ℂ :=
    fun i j ↦ unitary_mem_of_pow_eq_one_complex hk (hpow i j)
  refine ⟨hk, ?_, hpow⟩
  by_cases hn : Nonempty n
  · exact IsHadamard.of_mul_conjTranspose hentry hmul
      (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · have hempty : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨hentry, hmul, by ext i _; exact isEmptyElim i⟩

/-- The conjugate transpose of a `BH(n, k)` matrix is `BH(n, k)`. -/
theorem IsButsonHadamard.conjTranspose (hH : H.IsButsonHadamard k) : Hᴴ.IsButsonHadamard k :=
  ⟨hH.k_pos, hH.isHadamard.conjTranspose, fun i j ↦ by
    rw [conjTranspose_apply, ← star_pow, hH.pow_eq_one j i, star_one]⟩

@[simp] theorem isButsonHadamard_conjTranspose_iff :
    Hᴴ.IsButsonHadamard k ↔ H.IsButsonHadamard k :=
  ⟨fun h ↦ by simpa using h.conjTranspose, (·.conjTranspose)⟩

/-- Reindexing rows and columns of a `BH(n, k)` matrix yields a `BH(m, k)` matrix. -/
theorem IsButsonHadamard.reindex (e₁ e₂ : n ≃ m) (hH : H.IsButsonHadamard k) :
    (reindex e₁ e₂ H).IsButsonHadamard k :=
  ⟨hH.k_pos, hH.isHadamard.reindex e₁ e₂, fun _ _ ↦ hH.pow_eq_one _ _⟩

@[simp] theorem isButsonHadamard_submatrix_equiv_iff (e₁ e₂ : m ≃ n) {H : Matrix n n R} :
    (H.submatrix e₁ e₂).IsButsonHadamard k ↔ H.IsButsonHadamard k :=
  ⟨fun h ↦ by simpa using h.reindex e₁ e₂,
    fun h ↦ by simpa [reindex_apply] using h.reindex e₁.symm e₂.symm⟩

/-- Any multiple `k'` (`0 < k'`, `k ∣ k'`) of the phase order preserves `IsButsonHadamard`. -/
theorem IsButsonHadamard.dvd_phase {k' : ℕ} (hH : H.IsButsonHadamard k)
    (hk' : 0 < k') (hdvd : k ∣ k') : H.IsButsonHadamard k' := by
  obtain ⟨t, rfl⟩ := hdvd
  exact ⟨hk', hH.isHadamard, fun i j ↦ by rw [pow_mul, hH.pow_eq_one i j, one_pow]⟩
end Semiring

section CommSemiring
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable [CommSemiring R] [StarRing R] {k : ℕ} {H : Matrix n n R}

/-- The transpose of a `BH(n, k)` matrix over a commutative `*`-semiring is `BH(n, k)`. -/
theorem IsButsonHadamard.transpose (hH : H.IsButsonHadamard k) : Hᵀ.IsButsonHadamard k :=
  ⟨hH.k_pos, hH.isHadamard.transpose, fun i j ↦ hH.pow_eq_one j i⟩

@[simp] theorem isButsonHadamard_transpose_iff : Hᵀ.IsButsonHadamard k ↔ H.IsButsonHadamard k :=
  ⟨fun h ↦ by simpa using h.transpose, (·.transpose)⟩

/-- Entrywise star-conjugation preserves `IsButsonHadamard` over a commutative `*`-semiring. -/
theorem IsButsonHadamard.map_star (hH : H.IsButsonHadamard k) :
    (H.map star).IsButsonHadamard k := by
  rw [show H.map star = (Hᴴ)ᵀ from rfl]; exact hH.conjTranspose.transpose

@[simp] theorem isButsonHadamard_map_star_iff :
    (H.map star).IsButsonHadamard k ↔ H.IsButsonHadamard k :=
  ⟨fun h ↦ by
    have hmap : (H.map star).map star = H := by ext i j; exact star_star (H i j)
    simpa [hmap] using h.map_star, (·.map_star)⟩

/-- Scaling a `BH(n, k)` matrix by a unitary `k`-th root of unity yields a `BH(n, k)` matrix. -/
theorem IsButsonHadamard.smul {c : R} (hc_u : c ∈ unitary R) (hc_pow : c ^ k = 1)
    (hH : H.IsButsonHadamard k) : (c • H).IsButsonHadamard k := by
  refine ⟨hH.k_pos, ⟨fun i j ↦ mul_mem hc_u (hH.isHadamard.apply_mem i j), ?_, ?_⟩, fun i j ↦ ?_⟩
  · rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Unitary.mul_star_self_of_mem hc_u, one_smul, hH.isHadamard.mul_conjTranspose]
  · rw [conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
      Unitary.star_mul_self_of_mem hc_u, one_smul, hH.isHadamard.conjTranspose_mul]
  · simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, hc_pow, hH.pow_eq_one i j, mul_one]

/-- The Kronecker product of two `BH(-, k)` matrices is `BH(-, k)`. -/
theorem IsButsonHadamard.kronecker {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsButsonHadamard k) (hB : B.IsButsonHadamard k) : (A ⊗ₖ B).IsButsonHadamard k :=
  ⟨hA.k_pos, hA.isHadamard.kronecker hB.isHadamard, fun i j ↦ by
    rw [kroneckerMap_apply, mul_pow, hA.pow_eq_one i.1 j.1, hB.pow_eq_one i.2 j.2, mul_one]⟩

/-- The Kronecker product of `BH(m, k₁)` and `BH(n, k₂)` matrices has phase order `lcm k₁ k₂`. -/
theorem IsButsonHadamard.kronecker_lcm {k₁ k₂ : ℕ} {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsButsonHadamard k₁) (hB : B.IsButsonHadamard k₂) :
    (A ⊗ₖ B).IsButsonHadamard (Nat.lcm k₁ k₂) := by
  have hlcm : 0 < Nat.lcm k₁ k₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hA.k_pos.ne' hB.k_pos.ne')
  exact (hA.dvd_phase hlcm (Nat.dvd_lcm_left k₁ k₂)).kronecker
    (hB.dvd_phase hlcm (Nat.dvd_lcm_right k₁ k₂))
end CommSemiring

section Ring
variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R] {k : ℕ} {H : Matrix n n R}

/-- Negating a `BH(n, k)` matrix preserves `IsButsonHadamard` when `k` is even. -/
theorem IsButsonHadamard.neg (hH : H.IsButsonHadamard k) (hk : Even k) : (-H).IsButsonHadamard k :=
  ⟨hH.k_pos, hH.isHadamard.neg, fun i j ↦ by
    simp only [Matrix.neg_apply, hk.neg_pow, hH.pow_eq_one]⟩

/-- Negating a `BH(n, k)` matrix preserves `IsButsonHadamard` when `2 ∣ k`. -/
theorem IsButsonHadamard.neg_of_dvd (hH : H.IsButsonHadamard k) (hk : 2 ∣ k) :
    (-H).IsButsonHadamard k := hH.neg (even_iff_two_dvd.mpr hk)

theorem isButsonHadamard_neg_iff (hk : Even k) : (-H).IsButsonHadamard k ↔ H.IsButsonHadamard k :=
  ⟨fun h ↦ by simpa using h.neg hk, fun h ↦ h.neg hk⟩
end Ring

section CommRing
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]
variable {k : ℕ} {H : Matrix n n R}

/-- Determinant identity `det H * star (det H) = (card n) ^ (card n)` for `BH(n, k)`. -/
theorem IsButsonHadamard.det_mul_star_det (hH : H.IsButsonHadamard k) :
    H.det * star H.det = (Fintype.card n : R) ^ Fintype.card n := hH.isHadamard.det_mul_star_det
end CommRing

section Obstructions
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex `BH(n, 3)` matrix of order `n ≥ 2` has order divisible by `3`. -/
theorem IsButsonHadamard.three_dvd_card {H : Matrix n n ℂ}
    (hH : H.IsButsonHadamard 3) (hn : 2 ≤ Fintype.card n) : 3 ∣ Fintype.card n := by
  classical
  obtain ⟨r, s, hrs⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by decide) hn)
  have horth : ∑ j : n, H r j * star (H s j) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hrs] using
      congrFun (congrFun hH.isHadamard.mul_conjTranspose r) s
  let ω : ℂ := Complex.zetaRoot 3
  have hω_prim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_zetaRoot (by decide)
  have hω3 : ω ^ 3 = 1 := hω_prim.pow_eq_one
  have hω_ne1 : ω ≠ 1 := hω_prim.ne_one (by decide)
  have hω2_ne1 : ω ^ 2 ≠ 1 := hω_prim.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := fun h ↦ hω_ne1
    (mul_left_cancel₀ (hω_prim.ne_zero (by decide)) (by simpa [pow_two] using h.symm))
  have hcyc : 1 + ω + ω ^ 2 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    linear_combination (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
  have hω_im_pos : 0 < ω.im := by
    have hω_eq : ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [ω]; rw [Complex.zetaRoot_def]; congr 1; push_cast; ring
    rw [hω_eq, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let u : n → ℂ := fun j ↦ H r j * star (H s j)
  have hu_mem : ∀ j, u j = 1 ∨ u j = ω ∨ u j = ω ^ 2 := fun j ↦ by
    have hu3 : u j ^ 3 = 1 := by
      dsimp only [u]; rw [mul_pow, ← star_pow, hH.pow_eq_one, hH.pow_eq_one, star_one, mul_one]
    have hfac : (u j - 1) * ((u j - ω) * (u j - ω ^ 2)) = 0 := by
      calc (u j - 1) * ((u j - ω) * (u j - ω ^ 2))
          = u j ^ 3 - 1 + (1 + ω + ω ^ 2) * (-u j ^ 2 + u j) + (ω ^ 3 - 1) * (u j - 1) := by ring
        _ = 0 := by rw [hu3, hcyc, hω3]; ring
    rcases mul_eq_zero.mp hfac with h1 | h23
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr ((mul_eq_zero.mp h23).imp sub_eq_zero.mp sub_eq_zero.mp)
  let c₀ := (Finset.univ.filter fun j : n ↦ u j = 1).card
  let c₁ := (Finset.univ.filter fun j : n ↦ u j = ω).card
  let c₂ := (Finset.univ.filter fun j : n ↦ u j = ω ^ 2).card
  have hsum : (c₀ : ℂ) + (c₁ : ℂ) * ω + (c₂ : ℂ) * ω ^ 2 = 0 := by
    calc (c₀ : ℂ) + (c₁ : ℂ) * ω + (c₂ : ℂ) * ω ^ 2
        = ∑ j : n, ((if u j = 1 then (1 : ℂ) else 0) + (if u j = ω then ω else 0) +
            (if u j = ω ^ 2 then ω ^ 2 else 0)) := by
          simp only [Finset.sum_add_distrib, sum_ite_eq_card_mul, mul_one, c₀, c₁, c₂]
      _ = ∑ j : n, u j := Finset.sum_congr rfl fun j _ ↦ by
          rcases hu_mem j with h | h | h <;> rw [h] <;>
            simp [hω_ne1, hω_ne1.symm, hω2_ne1, hω2_ne1.symm, hω_ne_ω2, hω_ne_ω2.symm]
      _ = 0 := horth
  have hcard : Fintype.card n = c₀ + c₁ + c₂ := by
    calc Fintype.card n = ∑ _j : n, (1 : ℕ) := by simp
      _ = ∑ j : n, ((if u j = 1 then 1 else 0) + (if u j = ω then 1 else 0) +
            (if u j = ω ^ 2 then 1 else 0)) := Finset.sum_congr rfl fun j _ ↦ by
          rcases hu_mem j with h | h | h <;> rw [h] <;>
            simp [hω_ne1, hω_ne1.symm, hω2_ne1, hω2_ne1.symm, hω_ne_ω2, hω_ne_ω2.symm]
      _ = c₀ + c₁ + c₂ := by simp only [Finset.sum_add_distrib, sum_ite_eq_card_nat, c₀, c₁, c₂]
  have hlin : ((c₀ : ℂ) - c₂) + ((c₁ : ℂ) - c₂) * ω = 0 := by
    have hω2 : ω ^ 2 = -1 - ω := by linear_combination hcyc
    linear_combination hsum - (c₂ : ℂ) * hω2
  have him := congrArg Complex.im hlin
  simp only [Complex.add_im, Complex.sub_im, Complex.natCast_im, sub_self, zero_add,
    Complex.mul_im, zero_mul, add_zero, Complex.zero_im] at him
  have hc12 : c₁ = c₂ :=
    Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_right hω_im_pos.ne'))
  have hc02 : c₀ = c₂ := Nat.cast_injective (sub_eq_zero.mp (by
    rw [hc12, sub_self, zero_mul, add_zero] at hlin; exact hlin))
  rw [hcard, hc02, hc12]; exact ⟨c₂, by ring⟩

/-- Every complex `BH(n, 4)` matrix of order `n ≥ 2` has even order (`2 ∣ n`). -/
theorem IsButsonHadamard.two_dvd_card_of_four {H : Matrix n n ℂ}
    (hH : H.IsButsonHadamard 4) (hn : 2 ≤ Fintype.card n) : 2 ∣ Fintype.card n := by
  classical
  obtain ⟨r, s, hrs⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le (by decide) hn)
  have horth : ∑ j : n, H r j * star (H s j) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hrs] using
      congrFun (congrFun hH.isHadamard.mul_conjTranspose r) s
  let u : n → ℂ := fun j ↦ H r j * star (H s j)
  have hu_mem : ∀ j, u j = 1 ∨ u j = -1 ∨ u j = Complex.I ∨ u j = -Complex.I := fun j ↦ by
    have hu4 : u j ^ 4 = 1 := by
      dsimp only [u]; rw [mul_pow, ← star_pow, hH.pow_eq_one, hH.pow_eq_one, star_one, mul_one]
    have hfac : (u j - 1) * (u j + 1) * ((u j - Complex.I) * (u j + Complex.I)) = 0 := by
      calc (u j - 1) * (u j + 1) * ((u j - Complex.I) * (u j + Complex.I))
          = u j ^ 4 - 1 - (u j ^ 2 - 1) * (Complex.I ^ 2 + 1) := by ring
        _ = 0 := by rw [hu4, Complex.I_sq]; ring
    rcases mul_eq_zero.mp hfac with h12 | h34
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h2))
    · exact Or.inr (Or.inr ((mul_eq_zero.mp h34).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left))
  let ε : n → ℤ := fun j ↦ if u j = 1 ∨ u j = Complex.I then 1 else -1
  have h1I : (1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
  have hm1I : (-1 : ℂ) ≠ Complex.I := fun h ↦ by simpa using congrArg Complex.im h
  have hmI1 : -Complex.I ≠ (1 : ℂ) := fun h ↦ by simpa using congrArg Complex.im h
  have hmII : -Complex.I ≠ Complex.I := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  have hε_real : ∀ j, (ε j : ℝ) = (u j).re + (u j).im := fun j ↦ by
    rcases hu_mem j with h | h | h | h <;> simp [ε, h, h1I, hm1I, hmI1, hmII]; norm_num
  have hsum_int : ∑ j : n, ε j = 0 := by
    apply Int.cast_injective (α := ℝ); simp_rw [Int.cast_sum, hε_real]
    rw [Finset.sum_add_distrib, ← Complex.re_sum Finset.univ u,
      ← Complex.im_sum Finset.univ u, horth]; simp
  rw [← ZMod.natCast_eq_zero_iff]
  have hmod : ∀ j : n, (ε j : ZMod 2) = 1 := fun j ↦ by dsimp [ε]; split_ifs <;> decide
  calc (Fintype.card n : ZMod 2) = ∑ _j : n, (1 : ZMod 2) := by simp
    _ = ∑ j : n, (ε j : ZMod 2) := Finset.sum_congr rfl fun j _ ↦ (hmod j).symm
    _ = ((∑ j : n, ε j : ℤ) : ZMod 2) := by push_cast; rfl
    _ = 0 := by rw [hsum_int, Int.cast_zero]

/-- Every complex `BH(n, 2)` matrix of order `n > 2` has order divisible by `4`. -/
theorem IsButsonHadamard.four_dvd_card_of_two {H : Matrix n n ℂ}
    (hH : H.IsButsonHadamard 2) (hn : 2 < Fintype.card n) : 4 ∣ Fintype.card n := by
  classical
  let H₀ : Matrix n n ℤ := Matrix.of fun i j ↦ if H i j = 1 then 1 else -1
  have hcast : ∀ i j, (H₀ i j : ℂ) = H i j := fun i j ↦ by
    rcases sq_eq_one_iff.mp (hH.pow_eq_one i j) with h | h
    · simp [H₀, h]
    · simp [H₀, h]; norm_num
  have hstar : ∀ i j, (H₀ i j : ℂ) = star (H i j) := fun i j ↦ by
    rcases sq_eq_one_iff.mp (hH.pow_eq_one i j) with h | h <;> rw [hcast, h] <;> simp
  have hmul_cast : ∀ (A B : Matrix n n ℤ) (f g : Matrix n n ℂ),
      (∀ i j, (A i j : ℂ) = f i j) → (∀ i j, (B i j : ℂ) = g i j) →
      f * g = (Fintype.card n : ℂ) • (1 : Matrix n n ℂ) →
      A * B = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ) := by
    intro A B f g hf hg hfg; ext i j; apply Int.cast_injective (α := ℂ)
    have h := congrFun (congrFun hfg i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_ite, Int.cast_natCast, Int.cast_zero]
    rw [Finset.sum_congr rfl fun x _ ↦ by rw [hf i x, hg x j]]
    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
  have hH₀ : H₀.IsHadamard := by
    refine ⟨fun i j ↦ ?_, hmul_cast H₀ H₀ᴴ H Hᴴ hcast (fun i j ↦ by simpa using hstar j i)
      hH.isHadamard.mul_conjTranspose,
      hmul_cast H₀ᴴ H₀ Hᴴ H (fun i j ↦ by simpa using hstar j i) hcast
      hH.isHadamard.conjTranspose_mul⟩
    rw [Unitary.mem_iff_eq_one_or_eq_neg_one]; by_cases h : H i j = 1 <;> simp [H₀, h]
  exact hH₀.four_dvd_card hn
end Obstructions

/-- Entrywise logarithmic phase matrix `(i, j) ↦ Complex.rootLog k (H i j)`. -/
noncomputable def butsonLog {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) : Matrix m n (ZMod k) :=
  Matrix.of fun i j ↦ Complex.rootLog k (H i j)

/-- Definitional unfolding of `Matrix.butsonLog`. -/
theorem butsonLog_def {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) :
    butsonLog k H = Matrix.of fun i j ↦ Complex.rootLog k (H i j) := by rfl

@[simp, grind =] theorem butsonLog_apply {m n : Type*} (k : ℕ) (H : Matrix m n ℂ) (i : m) (j : n) :
    butsonLog k H i j = Complex.rootLog k (H i j) := by rfl

end IsButsonHadamard

/-! ### 3. Butson Monomial Equivalence and Dephasing -/

section MonomialEquiv

section WithFintype
variable {n R : Type*} [Fintype n] [DecidableEq n]

section Semiring
variable [Semiring R] [StarRing R]

/-- A square matrix `P : Matrix n n R` is a *`k`-th root monomial matrix* if `0 < k` and
`P = diagonal w * permMatrix R σ` for unitary `k`-th roots `w : n → R`. -/
def IsButsonMonomial (k : ℕ) (P : Matrix n n R) : Prop :=
  0 < k ∧ ∃ (σ : Equiv.Perm n) (w : n → R),
    (∀ i, w i ^ k = 1 ∧ w i ∈ unitary R) ∧ P = Matrix.diagonal w * Equiv.Perm.permMatrix R σ

/-- Definitional unfolding of `Matrix.IsButsonMonomial`. -/
theorem isButsonMonomial_def (k : ℕ) (P : Matrix n n R) :
    IsButsonMonomial k P = (0 < k ∧ ∃ (σ : Equiv.Perm n) (w : n → R),
      (∀ i, w i ^ k = 1 ∧ w i ∈ unitary R) ∧
      P = Matrix.diagonal w * Equiv.Perm.permMatrix R σ) := by rfl

@[simp, grind =] theorem isButsonMonomial_iff {k : ℕ} {P : Matrix n n R} :
    IsButsonMonomial k P ↔ 0 < k ∧ ∃ (σ : Equiv.Perm n) (w : n → R),
      (∀ i, w i ^ k = 1 ∧ w i ∈ unitary R) ∧
      P = Matrix.diagonal w * Equiv.Perm.permMatrix R σ := by rfl

/-- Over `ℂ` (`0 < k`), `IsButsonMonomial k P` holds iff `P` is a generalized permutation matrix
whose nonzero entries are `k`-th roots of unity. -/
theorem isButsonMonomial_iff_isGeneralizedPermutation {k : ℕ} (hk : 0 < k) {P : Matrix n n ℂ} :
    IsButsonMonomial k P ↔ P.IsGeneralizedPermutation ∧ ∀ i j, P i j ≠ 0 → P i j ^ k = 1 := by
  rw [isButsonMonomial_iff, isGeneralizedPermutation_iff_diagonal_mul_permMatrix]
  constructor
  · rintro ⟨_, σ, w, hw, rfl⟩
    refine ⟨⟨σ, w, fun i ↦ Complex.norm_eq_one_of_pow_eq_one (hw i).1 hk.ne', rfl⟩,
      fun i j hij ↦ ?_⟩
    rw [diagonal_mul_permMatrix_apply] at hij ⊢
    split_ifs at hij ⊢; exacts [(hw i).1, absurd rfl hij]
  · rintro ⟨⟨σ, w, hw, rfl⟩, hpow⟩
    refine ⟨hk, σ, w, fun i ↦ ⟨?_, ?_⟩, rfl⟩
    · have hnz : w i ≠ 0 := norm_ne_zero_iff.mp (by rw [hw i]; exact one_ne_zero)
      have hpi : (Matrix.diagonal w * σ.permMatrix ℂ) i (σ i) = w i := by
        rw [diagonal_mul_permMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
      simpa [hpi] using hpow i (σ i) (by rw [hpi]; exact hnz)
    · rw [Unitary.mem_iff]; refine ⟨?_, ?_⟩ <;>
        [rw [RCLike.star_def, RCLike.conj_mul, hw i, RCLike.ofReal_one, one_pow];
         rw [mul_comm, RCLike.star_def, RCLike.conj_mul, hw i, RCLike.ofReal_one, one_pow]]

/-- The identity matrix is `k`-th root monomial for any `k > 0`. -/
theorem isButsonMonomial_one {k : ℕ} (hk : 0 < k) : IsButsonMonomial k (1 : Matrix n n R) :=
  ⟨hk, 1, fun _ ↦ 1, fun _ ↦ ⟨one_pow k, one_mem _⟩, by simp⟩

/-- The conjugate transpose of a `k`-th root monomial matrix is `k`-th root monomial. -/
theorem IsButsonMonomial.conjTranspose {k : ℕ} {P : Matrix n n R}
    (hP : IsButsonMonomial k P) : IsButsonMonomial k Pᴴ := by
  rcases hP with ⟨hk, σ, w, hw, rfl⟩
  refine ⟨hk, σ⁻¹, fun i ↦ star (w (σ⁻¹ i)), fun i ↦
    ⟨by rw [← star_pow, (hw _).1, star_one], Unitary.star_mem (hw _).2⟩, ?_⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, conjTranspose_permMatrix]
  ext i j; rw [permMatrix_mul_diagonal_apply, diagonal_mul_permMatrix_apply]; rfl

/-- A `k`-th root monomial matrix satisfies `P * Pᴴ = 1`. -/
theorem IsButsonMonomial.mul_conjTranspose {k : ℕ} {P : Matrix n n R}
    (hP : IsButsonMonomial k P) : P * Pᴴ = 1 := by
  rcases hP with ⟨_, σ, w, hw, rfl⟩
  rw [conjTranspose_mul, diagonal_conjTranspose, conjTranspose_permMatrix, mul_assoc,
    ← mul_assoc (σ.permMatrix R), ← permMatrix_mul, inv_mul_cancel, permMatrix_one, one_mul,
    diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [(hw i).2, Unitary.mul_star_self_of_mem]
  · simp [h]

/-- A `k`-th root monomial matrix satisfies `Pᴴ * P = 1`. -/
theorem IsButsonMonomial.conjTranspose_mul {k : ℕ} {P : Matrix n n R}
    (hP : IsButsonMonomial k P) : Pᴴ * P = 1 := by simpa using hP.conjTranspose.mul_conjTranspose
end Semiring

section CommRingMonomial
variable [CommRing R] [StarRing R]

/-- Every `k`-th root monomial matrix over a commutative `*`-ring belongs to
`Matrix.unitaryGroup n R`. -/
theorem IsButsonMonomial.mem_unitaryGroup {k : ℕ} {P : Matrix n n R}
    (hP : IsButsonMonomial k P) : P ∈ Matrix.unitaryGroup n R := by
  rw [Matrix.mem_unitaryGroup_iff]; exact hP.mul_conjTranspose
end CommRingMonomial

section CommSemiring
variable [CommSemiring R] [StarRing R]

/-- The product of two `k`-th root monomial matrices over a commutative `*`-semiring is `k`-th root
monomial. -/
theorem IsButsonMonomial.mul {k : ℕ} {P Q : Matrix n n R}
    (hP : IsButsonMonomial k P) (hQ : IsButsonMonomial k Q) : IsButsonMonomial k (P * Q) := by
  rcases hP with ⟨hk, σ, u, hu, rfl⟩; rcases hQ with ⟨_, τ, v, hv, rfl⟩
  refine ⟨hk, τ * σ, fun i ↦ u i * v (σ i), fun i ↦
    ⟨by rw [mul_pow, (hu i).1, (hv (σ i)).1, mul_one], mul_mem (hu i).2 (hv (σ i)).2⟩, ?_⟩
  have hswap : σ.permMatrix R * Matrix.diagonal v = Matrix.diagonal (v ∘ σ) * σ.permMatrix R := by
    ext i j; rw [permMatrix_mul_diagonal_apply, diagonal_mul_permMatrix_apply]; rfl
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (σ.permMatrix R), hswap, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc, ← permMatrix_mul]; rfl
end CommSemiring

section EquivSemiring
variable [Semiring R] [StarRing R]

/-- Two matrices `H₁` and `H₂` are *`k`-Butson equivalent* if `H₂ = P * H₁ * Qᴴ` for `k`-th root
monomial matrices `P` and `Q`. -/
def IsButsonEquiv (k : ℕ) (H₁ H₂ : Matrix n n R) : Prop :=
  ∃ P Q : Matrix n n R, IsButsonMonomial k P ∧ IsButsonMonomial k Q ∧ H₂ = P * H₁ * Qᴴ

/-- Definitional unfolding of `Matrix.IsButsonEquiv`. -/
theorem isButsonEquiv_def (k : ℕ) (H₁ H₂ : Matrix n n R) :
    IsButsonEquiv k H₁ H₂ = (∃ P Q : Matrix n n R,
      IsButsonMonomial k P ∧ IsButsonMonomial k Q ∧ H₂ = P * H₁ * Qᴴ) := by rfl

@[simp, grind =] theorem isButsonEquiv_iff {k : ℕ} {H₁ H₂ : Matrix n n R} :
    IsButsonEquiv k H₁ H₂ ↔ ∃ P Q : Matrix n n R,
      IsButsonMonomial k P ∧ IsButsonMonomial k Q ∧ H₂ = P * H₁ * Qᴴ := by rfl

/-- Reflexivity of `k`-Butson equivalence (for `0 < k`). -/
theorem isButsonEquiv_refl {k : ℕ} (hk : 0 < k) (H : Matrix n n R) : IsButsonEquiv k H H :=
  ⟨1, 1, isButsonMonomial_one hk, isButsonMonomial_one hk, by simp⟩

/-- Symmetry of `k`-Butson equivalence. -/
theorem IsButsonEquiv.symm {k : ℕ} {H₁ H₂ : Matrix n n R} (h : IsButsonEquiv k H₁ H₂) :
    IsButsonEquiv k H₂ H₁ := by
  rcases h with ⟨P, Q, hP, hQ, rfl⟩
  refine ⟨Pᴴ, Qᴴ, hP.conjTranspose, hQ.conjTranspose, ?_⟩
  calc H₁ = (Pᴴ * P) * H₁ * (Qᴴ * Q) := by rw [hP.conjTranspose_mul, hQ.conjTranspose_mul]; simp
    _ = Pᴴ * (P * H₁ * Qᴴ) * Qᴴᴴ := by simp [Matrix.mul_assoc]
end EquivSemiring

section EquivCommSemiring
variable [CommSemiring R] [StarRing R]

private lemma butsonMonomial_conj_mul_entry (u v : n → R) (σ τ : Equiv.Perm n)
    (H₁ : Matrix n n R) (i j : n) :
    ((Matrix.diagonal u * σ.permMatrix R) * H₁ *
      (Matrix.diagonal v * τ.permMatrix R)ᴴ) i j = u i * H₁ (σ i) (τ j) * star (v j) := by
  have hL : ∀ x, (Matrix.diagonal u * σ.permMatrix R * H₁) i x = u i * H₁ (σ i) x := fun x ↦ by
    rw [Matrix.mul_apply]; simp_rw [diagonal_mul_permMatrix_apply]
    rw [Fintype.sum_eq_single (σ i) (fun t ht ↦ by simp [ht.symm])]; simp
  have hR : ∀ x, ((Matrix.diagonal v * τ.permMatrix R)ᴴ) x j =
      if x = τ j then star (v j) else 0 := fun x ↦ by
    rw [conjTranspose_mul, diagonal_conjTranspose, conjTranspose_permMatrix,
      permMatrix_mul_diagonal_apply, Equiv.Perm.inv_def]
    by_cases h : x = τ j
    · subst h; simp [τ.symm_apply_apply]
    · have hτ : τ.symm x ≠ j := fun h1 ↦ h (by rw [← h1, τ.apply_symm_apply])
      simp [h, hτ]
  rw [Matrix.mul_apply]; simp_rw [hR]
  rw [Fintype.sum_eq_single (τ j) (fun t ht ↦ by simp [ht]), hL (τ j)]; simp

/-- Transitivity of `k`-Butson equivalence over a commutative `*`-semiring. -/
theorem IsButsonEquiv.trans {k : ℕ} {H₁ H₂ H₃ : Matrix n n R}
    (h₁₂ : IsButsonEquiv k H₁ H₂) (h₂₃ : IsButsonEquiv k H₂ H₃) : IsButsonEquiv k H₁ H₃ := by
  rcases h₁₂ with ⟨P₁, Q₁, hP₁, hQ₁, rfl⟩; rcases h₂₃ with ⟨P₂, Q₂, hP₂, hQ₂, rfl⟩
  refine ⟨P₂ * P₁, Q₂ * Q₁, hP₂.mul hP₁, hQ₂.mul hQ₁, ?_⟩
  rw [conjTranspose_mul]; simp [Matrix.mul_assoc]

/-- Butson equivalence preserves `IsButsonHadamard` over a commutative `*`-semiring. -/
theorem IsButsonEquiv.isButsonHadamard {k : ℕ} {H₁ H₂ : Matrix n n R}
    (hH : H₁.IsButsonHadamard k) (heq : IsButsonEquiv k H₁ H₂) : H₂.IsButsonHadamard k := by
  rcases heq with ⟨P, Q, hP, hQ, rfl⟩
  have hmul₁ : (P * H₁ * Qᴴ) * (P * H₁ * Qᴴ)ᴴ = (Fintype.card n : R) • 1 := by
    calc (P * H₁ * Qᴴ) * (P * H₁ * Qᴴ)ᴴ
        = P * (H₁ * (Qᴴ * Q) * H₁ᴴ) * Pᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Fintype.card n : R) • (P * Pᴴ) := by
          rw [hQ.conjTranspose_mul, Matrix.mul_one, hH.isHadamard.mul_conjTranspose,
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (Fintype.card n : R) • 1 := by rw [hP.mul_conjTranspose]
  have hmul₂ : (P * H₁ * Qᴴ)ᴴ * (P * H₁ * Qᴴ) = (Fintype.card n : R) • 1 := by
    calc (P * H₁ * Qᴴ)ᴴ * (P * H₁ * Qᴴ)
        = Q * (H₁ᴴ * (Pᴴ * P) * H₁) * Qᴴ := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = (Fintype.card n : R) • (Q * Qᴴ) := by
          rw [hP.conjTranspose_mul, Matrix.mul_one, hH.isHadamard.conjTranspose_mul,
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = (Fintype.card n : R) • 1 := by rw [hQ.mul_conjTranspose]
  rcases hP with ⟨_, σ, u, hu, rfl⟩; rcases hQ with ⟨_, τ, v, hv, rfl⟩
  refine ⟨hH.k_pos, ⟨fun i j ↦ ?_, hmul₁, hmul₂⟩, fun i j ↦ ?_⟩
  · rw [butsonMonomial_conj_mul_entry]
    exact mul_mem (mul_mem (hu i).2 (hH.isHadamard.apply_mem (σ i) (τ j)))
      (Unitary.star_mem (hv j).2)
  · rw [butsonMonomial_conj_mul_entry, mul_pow, mul_pow, (hu i).1, hH.pow_eq_one (σ i) (τ j),
      ← star_pow, (hv j).1, star_one, mul_one, mul_one]
end EquivCommSemiring
end WithFintype

/-- A matrix `H : Matrix n n R` is *dephased at `i₀`* if row `i₀` and column `i₀` consist of `1`s.
-/
def IsDephasedAt {n R : Type*} [One R] (i₀ : n) (H : Matrix n n R) : Prop :=
  (∀ j, H i₀ j = 1) ∧ (∀ i, H i i₀ = 1)

/-- Definitional unfolding of `Matrix.IsDephasedAt`. -/
theorem isDephasedAt_def {n R : Type*} [One R] (i₀ : n) (H : Matrix n n R) :
    IsDephasedAt i₀ H = ((∀ j, H i₀ j = 1) ∧ (∀ i, H i i₀ = 1)) := by rfl

@[simp, grind =] theorem isDephasedAt_iff {n R : Type*} [One R] {i₀ : n} {H : Matrix n n R} :
    IsDephasedAt i₀ H ↔ (∀ j, H i₀ j = 1) ∧ (∀ i, H i i₀ = 1) := by rfl

/-- Every `BH(n, k)` matrix over a commutative `*`-semiring is `k`-Butson equivalent to a matrix
dephased at any prescribed index `i₀`. -/
theorem exists_isButsonEquiv_isDephasedAt {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] [StarRing R] {k : ℕ} {H : Matrix n n R}
    (hH : H.IsButsonHadamard k) (i₀ : n) :
    ∃ H' : Matrix n n R, IsButsonEquiv k H H' ∧ IsDephasedAt i₀ H' := by
  let u : n → R := fun i ↦ star (H i i₀)
  let v : n → R := fun j ↦ star (H i₀ i₀) * H i₀ j
  let P : Matrix n n R := Matrix.diagonal u * (1 : Equiv.Perm n).permMatrix R
  let Q : Matrix n n R := Matrix.diagonal v * (1 : Equiv.Perm n).permMatrix R
  have hP : IsButsonMonomial k P := ⟨hH.k_pos, 1, u, fun i ↦ ⟨by
    dsimp only [u]; rw [← star_pow, hH.pow_eq_one i i₀, star_one],
    Unitary.star_mem (hH.isHadamard.apply_mem i i₀)⟩, rfl⟩
  have hQ : IsButsonMonomial k Q := ⟨hH.k_pos, 1, v, fun j ↦ ⟨by
    dsimp only [v]
    rw [mul_pow, ← star_pow, hH.pow_eq_one i₀ i₀, hH.pow_eq_one i₀ j, star_one, one_mul],
    mul_mem (Unitary.star_mem (hH.isHadamard.apply_mem i₀ i₀))
      (hH.isHadamard.apply_mem i₀ j)⟩, rfl⟩
  refine ⟨P * H * Qᴴ, ⟨P, Q, hP, hQ, rfl⟩, ?_⟩
  have hentry : ∀ i j, (P * H * Qᴴ) i j = u i * H i j * star (v j) := fun i j ↦ by
    simp [P, Q, permMatrix_one, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal]
  constructor
  · intro j; rw [hentry i₀ j]; dsimp only [u, v]
    rw [star_mul, star_star, mul_assoc (star (H i₀ i₀)),
      ← mul_assoc (H i₀ j) (star (H i₀ j)) (H i₀ i₀),
      Unitary.mul_star_self_of_mem (hH.isHadamard.apply_mem i₀ j), one_mul,
      Unitary.star_mul_self_of_mem (hH.isHadamard.apply_mem i₀ i₀)]
  · intro i; rw [hentry i i₀]; dsimp only [u, v]
    rw [Unitary.star_mul_self_of_mem (hH.isHadamard.apply_mem i₀ i₀), star_one, mul_one,
      Unitary.star_mul_self_of_mem (hH.isHadamard.apply_mem i i₀)]

end MonomialEquiv

/-! ### 4. Bent Vectors and Row-Major Vectorization -/

section BentAndRowMajor

section Bent
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A vector `x : n → ℂ` is *`H`-bent* (of phase order `k`) if `H` is `BH(n, k)`, `x i ^ k = 1`,
and `‖(H *ᵥ x) i‖ = √(card n)` for every `i : n`. -/
@[mk_iff]
structure IsBentVector (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop where
  /-- `H` is a `BH(n, k)` matrix. -/
  isButson : H.IsButsonHadamard k
  /-- Every coordinate of `x` is a `k`-th root of unity. -/
  pow_eq_one (i : n) : x i ^ k = 1
  /-- Every coordinate of `H *ᵥ x` has modulus `√(card n)`. -/
  norm_mulVec (i : n) : ‖(H *ᵥ x) i‖ = Real.sqrt (Fintype.card n)

/-- Construct an `IsBentVector` from `H *ᵥ x = (√(card n) : ℂ) • y` with unit-norm `y`. -/
theorem IsBentVector.of_mulVec_eq_smul {k : ℕ} {H : Matrix n n ℂ} {x y : n → ℂ}
    (hH : H.IsButsonHadamard k) (hx : ∀ i, x i ^ k = 1) (hy : ∀ i, ‖y i‖ = 1)
    (hxy : H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • y) : IsBentVector k H x := by
  refine ⟨hH, hx, fun i ↦ ?_⟩
  rw [hxy, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hy i, mul_one]

/-- A vector `x` is `H`-bent iff `H` is `BH(n, k)`, `x` has `k`-th-root entries, and `H *ᵥ x`
equals `(√(card n) : ℂ) • y` for some vector `y` of unit-modulus coordinates. -/
theorem isBentVector_iff_exists {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsBentVector k H x ↔ H.IsButsonHadamard k ∧ (∀ i, x i ^ k = 1) ∧
      ∃ y : n → ℂ, (∀ i, ‖y i‖ = 1) ∧ H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • y := by
  constructor
  · intro h; refine ⟨h.isButson, h.pow_eq_one, ?_⟩
    by_cases hcard : Fintype.card n = 0
    · refine ⟨fun _ ↦ 1, fun _ ↦ norm_one, ?_⟩
      ext i; exact isEmptyElim (Fintype.card_eq_zero_iff.mp hcard |>.false i)
    · have hsqrt_pos : 0 < Real.sqrt (Fintype.card n) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
      let y : n → ℂ := fun i ↦ (H *ᵥ x) i / (Real.sqrt (Fintype.card n) : ℂ)
      refine ⟨y, fun i ↦ ?_, funext fun i ↦ ?_⟩
      · simp only [y, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          h.norm_mulVec i, div_self hsqrt_pos.ne']
      · simp only [y, Pi.smul_apply, smul_eq_mul]
        exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hsqrt_pos.ne')).symm
  · rintro ⟨hH, hx, y, hy, hxy⟩; exact IsBentVector.of_mulVec_eq_smul hH hx hy hxy

/-- A vector `x : n → ℂ` is *self-dual `H`-bent* if it is `H`-bent and
`H *ᵥ x = (√(card n) : ℂ) • (μ • x)` for some unimodular `μ : ℂ`. -/
@[mk_iff]
structure IsSelfDualBentVector (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop where
  /-- Underlying `H`-bentness. -/
  isBent : IsBentVector k H x
  /-- `H *ᵥ x` is a unimodular scalar multiple of `√(card n) • x`. -/
  exists_unitary_smul :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • (μ • x)

/-- Construct an `IsSelfDualBentVector` from `H *ᵥ x = (√(card n) : ℂ) • (μ • x)`. -/
theorem IsSelfDualBentVector.of_mulVec_eq_smul {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ}
    (hH : H.IsButsonHadamard k) (hx : ∀ i, x i ^ k = 1) {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hxy : H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • (μ • x)) :
    IsSelfDualBentVector k H x := by
  have hy : ∀ i, ‖(μ • x) i‖ = 1 := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hμ, one_mul]
    exact Complex.norm_eq_one_of_pow_eq_one (hx i) hH.k_pos.ne'
  exact ⟨IsBentVector.of_mulVec_eq_smul hH hx hy hxy, ⟨μ, hμ, hxy⟩⟩

/-- A vector `x : n → ℂ` is *conjugate self-dual `H`-bent* if it is `H`-bent and
`H *ᵥ x = (√(card n) : ℂ) • (μ • star x)` for some unimodular `μ : ℂ`. -/
@[mk_iff]
structure IsConjSelfDualBentVector (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop where
  /-- Underlying `H`-bentness. -/
  isBent : IsBentVector k H x
  /-- `H *ᵥ x` is a unimodular scalar multiple of `√(card n) • star x`. -/
  exists_unitary_smul :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • (μ • star x)

/-- Construct an `IsConjSelfDualBentVector` from `H *ᵥ x = (√(card n) : ℂ) • (μ • star x)`. -/
theorem IsConjSelfDualBentVector.of_mulVec_eq_smul {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ}
    (hH : H.IsButsonHadamard k) (hx : ∀ i, x i ^ k = 1) {μ : ℂ} (hμ : ‖μ‖ = 1)
    (hxy : H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • (μ • star x)) :
    IsConjSelfDualBentVector k H x := by
  have hy : ∀ i, ‖(μ • star x) i‖ = 1 := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, hμ, one_mul, Pi.star_apply, norm_star]
    exact Complex.norm_eq_one_of_pow_eq_one (hx i) hH.k_pos.ne'
  exact ⟨IsBentVector.of_mulVec_eq_smul hH hx hy hxy, ⟨μ, hμ, hxy⟩⟩

/-- The Kronecker product `fun ij ↦ x ij.1 * y ij.2` of conjugate self-dual bent vectors is
conjugate self-dual bent for `H ⊗ₖ K`. -/
theorem IsConjSelfDualBentVector.kronecker {k : ℕ} {H : Matrix n n ℂ} {K : Matrix m m ℂ}
    {x : n → ℂ} {y : m → ℂ}
    (hx : IsConjSelfDualBentVector k H x) (hy : IsConjSelfDualBentVector k K y) :
    IsConjSelfDualBentVector k (H ⊗ₖ K) (fun ij ↦ x ij.1 * y ij.2) := by
  obtain ⟨μ₁, hμ₁, hHx⟩ := hx.exists_unitary_smul
  obtain ⟨μ₂, hμ₂, hKy⟩ := hy.exists_unitary_smul
  refine IsConjSelfDualBentVector.of_mulVec_eq_smul
    (hx.isBent.isButson.kronecker hy.isBent.isButson)
    (fun ij ↦ by rw [mul_pow, hx.isBent.pow_eq_one ij.1, hy.isBent.pow_eq_one ij.2, mul_one])
    (μ := μ₁ * μ₂) (by rw [norm_mul, hμ₁, hμ₂, mul_one]) ?_
  ext ⟨i, j⟩; rw [PaperLib.LinearAlgebra.Matrix.kronecker_mulVec_mul, hHx, hKy]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul, Fintype.card_prod, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]; ring
end Bent

section RowMajorVec
variable {m n p q R : Type*}

/-- Row-major vectorization `M.rowMajorVec : m × n → R` sending `(i, j)` to `M i j`. -/
def rowMajorVec (M : Matrix m n R) : m × n → R := fun ij ↦ M ij.1 ij.2

/-- Definitional unfolding of `Matrix.rowMajorVec`. -/
theorem rowMajorVec_def (M : Matrix m n R) : rowMajorVec M = fun ij ↦ M ij.1 ij.2 := by rfl

@[simp, grind =] theorem rowMajorVec_apply (M : Matrix m n R) (ij : m × n) :
    M.rowMajorVec ij = M ij.1 ij.2 := by rfl

@[simp] theorem rowMajorVec_add [Add R] (A B : Matrix m n R) :
    (A + B).rowMajorVec = A.rowMajorVec + B.rowMajorVec := by rfl

@[simp] theorem rowMajorVec_smul {S : Type*} [SMul S R] (c : S) (A : Matrix m n R) :
    (c • A).rowMajorVec = c • A.rowMajorVec := by rfl

/-- Row-major vectorization bundled as an `R`-linear equivalence
`Matrix m n R ≃ₗ[R] (m × n → R)`. -/
def rowMajorVecLinearEquiv (R m n : Type*) [Semiring R] :
    Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun M := M.rowMajorVec
  invFun v := Matrix.of fun i j ↦ v (i, j)
  map_add' := rowMajorVec_add
  map_smul' := rowMajorVec_smul
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Definitional unfolding of `Matrix.rowMajorVecLinearEquiv`. -/
theorem rowMajorVecLinearEquiv_def (R m n : Type*) [Semiring R] :
    rowMajorVecLinearEquiv R m n =
      { toFun := fun M ↦ M.rowMajorVec, invFun := fun v ↦ Matrix.of fun i j ↦ v (i, j),
        map_add' := rowMajorVec_add, map_smul' := rowMajorVec_smul,
        left_inv := fun _ ↦ by ext; rfl, right_inv := fun _ ↦ by ext; rfl } := by rfl

@[simp, grind =] theorem rowMajorVecLinearEquiv_apply [Semiring R] (M : Matrix m n R)
    (ij : m × n) : rowMajorVecLinearEquiv R m n M ij = M ij.1 ij.2 := by rfl

@[simp, grind =] theorem rowMajorVecLinearEquiv_symm_apply [Semiring R] (v : m × n → R)
    (i : m) (j : n) : (rowMajorVecLinearEquiv R m n).symm v i j = v (i, j) := by rfl

/-- Conjugate-transpose Kronecker action on row-major vectorization:
`(A ⊗ₖ B)ᴴ *ᵥ M.rowMajorVec = (Aᴴ * M * B.map star).rowMajorVec`. -/
theorem conjTranspose_kronecker_mulVec_rowMajorVec [Fintype m] [Fintype n]
    [CommSemiring R] [StarRing R] (A : Matrix m p R) (B : Matrix n q R) (M : Matrix m n R) :
    (A ⊗ₖ B)ᴴ *ᵥ M.rowMajorVec = (Aᴴ * M * B.map star).rowMajorVec := by
  ext ⟨a, b⟩; rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [rowMajorVec_apply, Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply,
    Matrix.map_apply, star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
end RowMajorVec

end BentAndRowMajor

/-! ### 5. Abelian Character Tables, Fourier Matrices, and Generalized Sylvester Matrices -/

section AbelianCharTables

/-- The character table `F(G)` of an abelian group `G`, indexed by `AddChar G ℂ × G`. -/
noncomputable def abelianCharMatrix (G : Type*) [AddCommGroup G] :
    Matrix (AddChar G ℂ) G ℂ := Matrix.of fun χ g ↦ χ g

/-- Definitional unfolding of `Matrix.abelianCharMatrix`. -/
theorem abelianCharMatrix_def (G : Type*) [AddCommGroup G] :
    abelianCharMatrix G = Matrix.of fun χ g ↦ χ g := by rfl

@[simp, grind =] theorem abelianCharMatrix_apply (G : Type*) [AddCommGroup G]
    (χ : AddChar G ℂ) (g : G) : abelianCharMatrix G χ g = χ g := by rfl

private lemma addChar_star_eq_neg {G : Type*} [AddCommGroup G] [Finite G]
    (χ : AddChar G ℂ) (g : G) : star (χ g) = χ (-g) := by
  apply mul_right_cancel₀ (χ.val_isUnit g).ne_zero
  calc star (χ g) * χ g = 1 := by
        rw [RCLike.star_def, RCLike.conj_mul, χ.norm_apply g, RCLike.ofReal_one, one_pow]
    _ = χ (-g) * χ g := by rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]

/-- Row orthogonality of the character table: `F(G) * F(G)ᴴ = |G| • 1`. -/
theorem abelianCharMatrix_mul_conjTranspose (G : Type*) [AddCommGroup G] [Fintype G] :
    abelianCharMatrix G * (abelianCharMatrix G)ᴴ =
      (Fintype.card G : ℂ) • (1 : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ) := by
  ext χ₁ χ₂
  simp only [Matrix.mul_apply, conjTranspose_apply, abelianCharMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hsum : ∑ g : G, χ₁ g * star (χ₂ g) = ∑ g : G, (χ₁ - χ₂) g :=
    Finset.sum_congr rfl fun g _ ↦ by rw [addChar_star_eq_neg, AddChar.sub_apply]
  rw [hsum, AddChar.sum_eq_ite]; simp only [sub_eq_zero]; split_ifs <;> simp

/-- Column orthogonality of the character table: `F(G)ᴴ * F(G) = |G| • 1`. -/
theorem conjTranspose_mul_abelianCharMatrix (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    (abelianCharMatrix G)ᴴ * abelianCharMatrix G = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
  ext g₁ g₂
  simp only [Matrix.mul_apply, conjTranspose_apply, abelianCharMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hsum : ∑ χ : AddChar G ℂ, star (χ g₁) * χ g₂ = ∑ χ : AddChar G ℂ, χ (-g₁ + g₂) :=
    Finset.sum_congr rfl fun χ _ ↦ by rw [addChar_star_eq_neg, AddChar.map_add_eq_mul]
  rw [hsum, AddChar.sum_apply_eq_ite]; simp only [neg_add_eq_zero]; split_ifs <;> simp

/-- Square `G × G` character table obtained by indexing rows via `e : G ≃ AddChar G ℂ`. -/
noncomputable def abelianCharMatrixOn {G : Type*} [AddCommGroup G]
    (e : G ≃ AddChar G ℂ) : Matrix G G ℂ := (abelianCharMatrix G).submatrix e id

/-- Definitional unfolding of `Matrix.abelianCharMatrixOn`. -/
theorem abelianCharMatrixOn_def {G : Type*} [AddCommGroup G] (e : G ≃ AddChar G ℂ) :
    abelianCharMatrixOn e = (abelianCharMatrix G).submatrix e id := by rfl

@[simp, grind =] theorem abelianCharMatrixOn_apply {G : Type*} [AddCommGroup G]
    (e : G ≃ AddChar G ℂ) (g₁ g₂ : G) : abelianCharMatrixOn e g₁ g₂ = e g₁ g₂ := by rfl

/-- Any square character table `abelianCharMatrixOn e` is `BH(|G|, k)` whenever `0 < k` and
`k • g = 0` for all `g : G`. -/
theorem isButsonHadamard_abelianCharMatrixOn {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (e : G ≃ AddChar G ℂ) {k : ℕ} (hk : 0 < k) (hpow : ∀ g : G, k • g = 0) :
    (abelianCharMatrixOn e).IsButsonHadamard k := by
  refine IsButsonHadamard.of_mul_conjTranspose hk (fun i j ↦ ?_) ?_
  · rw [abelianCharMatrixOn_apply, ← AddChar.map_nsmul_eq_pow, hpow j, AddChar.map_zero_eq_one]
  · ext i j
    have hmul := congrFun (congrFun (abelianCharMatrix_mul_conjTranspose G) (e i)) (e j)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
      e.injective.eq_iff] using hmul

/-- Variant of `isButsonHadamard_abelianCharMatrixOn` assuming `AddMonoid.exponent G ∣ k` and
`0 < k`. -/
theorem isButsonHadamard_abelianCharMatrixOn_of_exponent_dvd {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (e : G ≃ AddChar G ℂ) {k : ℕ} (hk : 0 < k)
    (hdvd : AddMonoid.exponent G ∣ k) : (abelianCharMatrixOn e).IsButsonHadamard k := by
  refine isButsonHadamard_abelianCharMatrixOn e hk fun g ↦ ?_
  obtain ⟨m, rfl⟩ := hdvd; simp [mul_comm, mul_nsmul, AddMonoid.exponent_nsmul_eq_zero]

/-- Variant of `isButsonHadamard_abelianCharMatrixOn` using `AddMonoid.exponent G = k`. -/
theorem isButsonHadamard_abelianCharMatrixOn_of_exponent {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (e : G ≃ AddChar G ℂ) {k : ℕ} (hexp : AddMonoid.exponent G = k) :
    (abelianCharMatrixOn e).IsButsonHadamard k := by
  have hex : 0 < AddMonoid.exponent G :=
    AddMonoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos fun _ ↦ card_nsmul_eq_zero
  exact isButsonHadamard_abelianCharMatrixOn_of_exponent_dvd e (hexp ▸ hex) (hexp ▸ dvd_rfl)

/-- The `n × n` discrete Fourier Butson matrix `(i, j) ↦ ZMod.stdAddChar (i * j)` (`0` at `n = 0`).
-/
noncomputable def fourierButsonMatrix (n : ℕ) : Matrix (ZMod n) (ZMod n) ℂ :=
  if hn : n = 0 then 0 else
    have : NeZero n := ⟨hn⟩
    Matrix.of fun i j ↦ ZMod.stdAddChar (i * j)

/-- Definitional unfolding of `Matrix.fourierButsonMatrix` for nonzero `n`. -/
theorem fourierButsonMatrix_def (n : ℕ) [NeZero n] :
    fourierButsonMatrix n = Matrix.of fun i j ↦ ZMod.stdAddChar (i * j) := by
  rw [fourierButsonMatrix, dite_eq_right (fun hn ↦ (NeZero.ne n hn).elim)]

@[simp, grind =] theorem fourierButsonMatrix_apply (n : ℕ) [NeZero n] (i j : ZMod n) :
    fourierButsonMatrix n i j = ZMod.stdAddChar (i * j) := by
  rw [fourierButsonMatrix_def, Matrix.of_apply]

/-- The Fourier Butson matrix `fourierButsonMatrix n` is symmetric. -/
theorem isSymm_fourierButsonMatrix (n : ℕ) : (fourierButsonMatrix n).IsSymm := by
  by_cases hn : n = 0
  · subst hn; simp [fourierButsonMatrix, IsSymm]
  · have : NeZero n := ⟨hn⟩; ext i j; simp [fourierButsonMatrix_apply, mul_comm]

/-- For `[NeZero n]`, `fourierButsonMatrix n` is a `BH(n, n)` matrix. -/
theorem isButsonHadamard_fourierButsonMatrix (n : ℕ) [NeZero n] :
    (fourierButsonMatrix n).IsButsonHadamard n := by
  refine IsButsonHadamard.of_mul_conjTranspose (NeZero.pos n) (fun i j ↦ ?_) ?_
  · rw [fourierButsonMatrix_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]
  · ext i₁ i₂
    simp only [Matrix.mul_apply, conjTranspose_apply, fourierButsonMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hsum : ∑ j : ZMod n, ZMod.stdAddChar (i₁ * j) * star (ZMod.stdAddChar (i₂ * j)) =
        ∑ j : ZMod n, (ZMod.stdAddChar (N := n)).mulShift (i₁ - i₂) j :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [addChar_star_eq_neg, ← AddChar.map_add_eq_mul, AddChar.mulShift_apply]; congr 1; ring
    have hms : (ZMod.stdAddChar (N := n)).mulShift (i₁ - i₂) = 0 ↔ i₁ = i₂ := by
      rw [AddChar.eq_zero_iff]
      exact ⟨fun h ↦ sub_eq_zero.mp (ZMod.injective_stdAddChar (by simpa using h 1)),
        fun h j ↦ by simp [h]⟩
    rw [hsum, AddChar.sum_eq_ite]; simp only [hms]; split_ifs <;> simp [ZMod.card]

/-- The generalized Sylvester matrix `(x, y) ↦ ZMod.stdAddChar (∑ i, x i * y i)` on
`Fin m → ZMod k` (zero when `k = 0`). -/
noncomputable def sylvesterGenMatrix (k m : ℕ) : Matrix (Fin m → ZMod k) (Fin m → ZMod k) ℂ :=
  if hk : k = 0 then 0 else
    have : NeZero k := ⟨hk⟩
    Matrix.of fun x y ↦ ZMod.stdAddChar (∑ i, x i * y i)

/-- Definitional unfolding of `Matrix.sylvesterGenMatrix` for nonzero `k`. -/
theorem sylvesterGenMatrix_def (k m : ℕ) [NeZero k] :
    sylvesterGenMatrix k m = Matrix.of fun x y ↦ ZMod.stdAddChar (∑ i, x i * y i) := by
  rw [sylvesterGenMatrix, dite_eq_right (fun hk ↦ (NeZero.ne k hk).elim)]

@[simp, grind =] theorem sylvesterGenMatrix_apply (k m : ℕ) [NeZero k] (x y : Fin m → ZMod k) :
    sylvesterGenMatrix k m x y = ZMod.stdAddChar (∑ i, x i * y i) := by
  rw [sylvesterGenMatrix_def, Matrix.of_apply]

/-- The generalized Sylvester matrix `sylvesterGenMatrix k m` is symmetric. -/
theorem isSymm_sylvesterGenMatrix (k m : ℕ) : (sylvesterGenMatrix k m).IsSymm := by
  by_cases hk : k = 0
  · subst hk; simp [sylvesterGenMatrix, IsSymm]
  · have : NeZero k := ⟨hk⟩; ext x y; simp [sylvesterGenMatrix_apply, mul_comm]

/-- Kronecker recurrence for `Matrix.sylvesterGenMatrix`: reindexing
`fourierButsonMatrix k ⊗ₖ sylvesterGenMatrix k m` along `Fin.consEquiv` yields
`sylvesterGenMatrix k (m + 1)`. -/
theorem sylvesterGenMatrix_succ (k m : ℕ) [NeZero k] :
    (fourierButsonMatrix k ⊗ₖ sylvesterGenMatrix k m).reindex
        (Fin.consEquiv fun _ ↦ ZMod k) (Fin.consEquiv fun _ ↦ ZMod k) =
      sylvesterGenMatrix k (m + 1) := by
  ext x y
  rw [reindex_apply, submatrix_apply, kroneckerMap_apply, Fin.consEquiv_symm_apply,
    Fin.consEquiv_symm_apply, fourierButsonMatrix_apply, sylvesterGenMatrix_apply,
    sylvesterGenMatrix_apply, ← AddChar.map_add_eq_mul, Fin.sum_univ_succ]; rfl

/-- For `[NeZero k]`, `sylvesterGenMatrix k m` is a `BH(k^m, k)` matrix. -/
theorem isButsonHadamard_sylvesterGenMatrix (k m : ℕ) [NeZero k] :
    (sylvesterGenMatrix k m).IsButsonHadamard k := by
  induction m with
  | zero =>
    refine IsButsonHadamard.of_mul_conjTranspose (NeZero.pos k) (fun x y ↦ ?_) ?_
    · simp [sylvesterGenMatrix_apply]
    · ext x y; have hxy : x = y := Subsingleton.elim x y; subst hxy
      simp [Matrix.mul_apply, sylvesterGenMatrix_apply]
  | succ m ih =>
    rw [← sylvesterGenMatrix_succ k m]
    exact ((isButsonHadamard_fourierButsonMatrix k).kronecker ih).reindex _ _

end AbelianCharTables

/-! ### 6. Bush-Type and Unbiased Butson Hadamard Matrices -/

section BushAndUnbiased

/-- A block matrix `H : Matrix (ι × ι) (ι × ι) R` is a *Bush-type Butson Hadamard matrix* of
phase order `k` if it is `BH((card ι)^2, k)`, diagonal blocks have constant row/column sums
`card ι`, and off-diagonal blocks have zero row/column sums. -/
@[mk_iff]
structure IsBushType {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R] [StarRing R]
    (k : ℕ) (H : Matrix (ι × ι) (ι × ι) R) : Prop where
  /-- `H` is a `BH((card ι)^2, k)` matrix. -/
  isButson : H.IsButsonHadamard k
  /-- Right multiplication of block `(i, j)` by the all-ones matrix `J`. -/
  block_mul_allOnes (i j : ι) :
    (Matrix.of fun a b ↦ H (i, a) (j, b)) * (Matrix.of fun _ _ ↦ (1 : R)) =
      if i = j then (Fintype.card ι : R) • Matrix.of fun _ _ ↦ (1 : R) else 0
  /-- Left multiplication of block `(i, j)` by the all-ones matrix `J`. -/
  allOnes_mul_block (i j : ι) :
    (Matrix.of fun _ _ ↦ (1 : R)) * (Matrix.of fun a b ↦ H (i, a) (j, b)) =
      if i = j then (Fintype.card ι : R) • Matrix.of fun _ _ ↦ (1 : R) else 0

/-- Block-sum characterization of `Matrix.IsBushType`. -/
theorem isBushType_iff_block_sums {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] [StarRing R] {k : ℕ} {H : Matrix (ι × ι) (ι × ι) R} :
    IsBushType k H ↔ H.IsButsonHadamard k ∧
      (∀ i j a, ∑ b : ι, H (i, a) (j, b) = if i = j then (Fintype.card ι : R) else 0) ∧
      (∀ i j b, ∑ a : ι, H (i, a) (j, b) = if i = j then (Fintype.card ι : R) else 0) := by
  rw [isBushType_iff]
  constructor
  · rintro ⟨hH, hR, hL⟩; refine ⟨hH, fun i j a ↦ ?_, fun i j b ↦ ?_⟩
    · have ha := congrFun (congrFun (hR i j) a) a
      simp only [Matrix.mul_apply, Matrix.of_apply, mul_one] at ha
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, Matrix.zero_apply] at ha ⊢ <;> exact ha
    · have hb := congrFun (congrFun (hL i j) b) b
      simp only [Matrix.mul_apply, Matrix.of_apply, one_mul] at hb
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, mul_one, Matrix.zero_apply] at hb ⊢ <;> exact hb
  · rintro ⟨hH, hrow, hcol⟩; refine ⟨hH, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · ext a c; simp only [Matrix.mul_apply, Matrix.of_apply, mul_one, hrow i j a]
      by_cases hij : i = j <;> simp [hij]
    · ext c b; simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, hcol i j b]
      by_cases hij : i = j <;> simp [hij]

/-- Two complex `BH(n, k)` matrices `H` and `K` are *unbiased* if `H * Kᴴ = z • L` for some
scalar `z : ℂ` with `z * star z = card n` and some `BH(n, k)` matrix `L`. -/
@[mk_iff]
structure IsUnbiasedButson {n : Type*} [Fintype n] [DecidableEq n]
    (k : ℕ) (H K : Matrix n n ℂ) : Prop where
  /-- `H` is `BH(n, k)`. -/
  isButson_left : H.IsButsonHadamard k
  /-- `K` is `BH(n, k)`. -/
  isButson_right : K.IsButsonHadamard k
  /-- `H * Kᴴ = z • L` for a scalar `z` of squared modulus `card n` and `L ∈ BH(n, k)`. -/
  exists_factor : ∃ (z : ℂ) (L : Matrix n n ℂ),
    z * star z = (Fintype.card n : ℂ) ∧ L.IsButsonHadamard k ∧ H * Kᴴ = z • L

/-- Symmetry of unbiasedness for Butson Hadamard matrices. -/
theorem IsUnbiasedButson.symm {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {H K : Matrix n n ℂ} (hHK : IsUnbiasedButson k H K) : IsUnbiasedButson k K H := by
  obtain ⟨z, L, hz, hL, hmul⟩ := hHK.exists_factor
  refine ⟨hHK.isButson_right, hHK.isButson_left, star z, Lᴴ, ?_, hL.conjTranspose, ?_⟩
  · simpa [mul_comm] using hz
  · calc K * Hᴴ = (H * Kᴴ)ᴴ := by simp
      _ = (z • L)ᴴ := by rw [hmul]
      _ = star z • Lᴴ := by rw [conjTranspose_smul]

/-- If `H` and `K` are unbiased `BH(n, k)` matrices, then every column of `Kᴴ` is `H`-bent. -/
theorem IsUnbiasedButson.isBentVector_col_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {H K : Matrix n n ℂ} (hHK : IsUnbiasedButson k H K) (j : n) :
    IsBentVector k H (fun r ↦ Kᴴ r j) := by
  obtain ⟨z, L, hz, hL, hmul⟩ := hHK.exists_factor
  have hnorm_z : ‖z‖ = Real.sqrt (Fintype.card n) := by
    have hre : ‖z‖ ^ 2 = (Fintype.card n : ℝ) := by
      have hre' := congrArg Complex.re hz
      rwa [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.natCast_re] at hre'
    rw [← hre, Real.sqrt_sq (norm_nonneg z)]
  refine ⟨hHK.isButson_left, fun r ↦ ?_, fun i ↦ ?_⟩
  · rw [conjTranspose_apply, ← star_pow, hHK.isButson_right.pow_eq_one j r, star_one]
  · have hcol : (H *ᵥ fun r ↦ Kᴴ r j) i = z * L i j := by
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul i) j
    have hLnorm : ‖L i j‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (hL.pow_eq_one i j) hL.k_pos.ne'
    rw [hcol, norm_mul, hLnorm, mul_one, hnorm_z]

/-- If `H` and `K` are unbiased `BH(n, k)` matrices and `K` is Hermitian, then every column of
`K` is `H`-bent. -/
theorem IsUnbiasedButson.isBentVector_col_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {H K : Matrix n n ℂ} (hHK : IsUnbiasedButson k H K) (hK : K.IsHermitian) (j : n) :
    IsBentVector k H (fun r ↦ K r j) := by
  have hbent := hHK.isBentVector_col_conjTranspose j; rwa [hK.eq] at hbent

end BushAndUnbiased

/-! ### 7. Non-Vacuous Concrete Witnesses -/

section Witnesses

/-- Concrete witness: the `3 × 3` Fourier matrix `fourierButsonMatrix 3` is `BH(3, 3)`. -/
theorem fourierButsonMatrix_three_isButson : (fourierButsonMatrix 3).IsButsonHadamard 3 :=
  isButsonHadamard_fourierButsonMatrix 3

/-- Concrete witness: the `4 × 4` Sylvester Hadamard matrix `sylvesterGenMatrix 2 2` is
`BH(4, 2)`. -/
theorem sylvesterGenMatrix_two_two_isButson : (sylvesterGenMatrix 2 2).IsButsonHadamard 2 :=
  isButsonHadamard_sylvesterGenMatrix 2 2

/-- Concrete witness: `sylvesterGenMatrix 2 2` admits a self-dual bent vector. -/
theorem exists_isSelfDualBentVector_sylvesterGenMatrix_two_two :
    ∃ x : (Fin 2 → ZMod 2) → ℂ, IsSelfDualBentVector 2 (sylvesterGenMatrix 2 2) x := by
  let x : (Fin 2 → ZMod 2) → ℂ := fun y ↦ if y 0 = 1 ∧ y 1 = 1 then -1 else 1
  refine ⟨x, IsSelfDualBentVector.of_mulVec_eq_smul sylvesterGenMatrix_two_two_isButson
    (fun y ↦ by dsimp [x]; split_ifs <;> norm_num) (μ := 1) norm_one ?_⟩
  have hcard : Real.sqrt (Fintype.card (Fin 2 → ZMod 2)) = 2 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, show (2 ^ 2 : ℕ) = 4 by norm_num,
      show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hcard, one_smul]
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := fun c ↦ by
    fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hexp0 : ZMod.stdAddChar (0 : ZMod 2) = 1 := AddChar.map_zero_eq_one _
  have hexp1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.stdAddChar_coe,
      show (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) / ↑(2 : ℕ) : ℂ) = ↑Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
  have hcons1 : ∀ (a : ZMod 2) (f : Fin 1 → ZMod 2),
      (Fin.cons a f : Fin 2 → ZMod 2) 1 = f 0 := fun _ _ ↦ rfl
  have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum2 : ∀ g : ZMod 2 → ℂ, ∑ c : ZMod 2, g c = g 0 + g 1 := fun g ↦ by
    rw [huniv2, Finset.sum_pair (by decide)]
  ext u
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    ← (Fin.consEquiv fun _ ↦ ZMod 2).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, sylvesterGenMatrix_apply, Fin.sum_univ_two, Fin.cons_zero, hcons1]
  have hsumf : ∀ y₀ : ZMod 2, (∑ f : ∀ _ : Fin 1, ZMod 2,
      ZMod.stdAddChar (u 0 * y₀ + u 1 * f 0) * x (Fin.cons y₀ f)) =
      ZMod.stdAddChar (u 0 * y₀) * x (Fin.cons y₀ fun _ ↦ 0) +
      ZMod.stdAddChar (u 0 * y₀ + u 1) * x (Fin.cons y₀ fun _ ↦ 1) := fun y₀ ↦ by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 2)) _
      (fun y₁ ↦ ZMod.stdAddChar (u 0 * y₀ + u 1 * y₁) * x (Fin.cons y₀ fun _ ↦ y₁)) fun f ↦ by
        have hf : (fun _ : Fin 1 ↦ f 0) = f := funext fun i ↦ congrArg f (Subsingleton.elim _ _)
        simp [Equiv.funUnique_apply, Fin.default_eq_zero, hf]]
    rw [hsum2]; simp only [mul_zero, add_zero, mul_one]
  simp_rw [hsumf, hsum2]
  have hexp2 : ZMod.stdAddChar (2 : ZMod 2) = 1 := by rw [show (2 : ZMod 2) = 0 from rfl, hexp0]
  rcases hz2 (u 0) with hu0 | hu0 <;> rcases hz2 (u 1) with hu1 | hu1
  all_goals simp [hu0, hu1, x, hcons1, hexp0, hexp1]
  all_goals norm_num [hexp2]

/-- Concrete witness: `sylvesterGenMatrix 2 2` admits a bent vector in `(Fin 2 → ZMod 2) → ℂ`. -/
theorem exists_isBentVector_sylvesterGenMatrix_two_two :
    ∃ x : (Fin 2 → ZMod 2) → ℂ, IsBentVector 2 (sylvesterGenMatrix 2 2) x :=
  let ⟨x, hx⟩ := exists_isSelfDualBentVector_sylvesterGenMatrix_two_two
  ⟨x, hx.isBent⟩

/-- Concrete witness: the quadratic form `f(y₀, y₁) = y₀ * y₁` on `Fin 2 → ZMod 3` yields a
conjugate self-dual bent vector for `sylvesterGenMatrix 3 2`. -/
theorem exists_isConjSelfDualBentVector_sylvesterGenMatrix_three_two :
    ∃ x : (Fin 2 → ZMod 3) → ℂ, IsConjSelfDualBentVector 3 (sylvesterGenMatrix 3 2) x := by
  let x : (Fin 2 → ZMod 3) → ℂ := fun y ↦ ZMod.stdAddChar (y 0 * y 1)
  refine ⟨x, IsConjSelfDualBentVector.of_mulVec_eq_smul (isButsonHadamard_sylvesterGenMatrix 3 2)
    (fun y ↦ (Complex.pow_eq_one_iff_exists_zmod 3).mpr ⟨y 0 * y 1, rfl⟩)
    (μ := 1) norm_one ?_⟩
  have hcard : Real.sqrt (Fintype.card (Fin 2 → ZMod 3)) = 3 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, show (3 ^ 2 : ℕ) = 9 by norm_num,
      show ((9 : ℕ) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcons1 : ∀ (a : ZMod 3) (f : Fin 1 → ZMod 3),
      (Fin.cons a f : Fin 2 → ZMod 3) 1 = f 0 := fun _ _ ↦ rfl
  rw [hcard, one_smul]; ext u
  rw [Pi.smul_apply, smul_eq_mul, Pi.star_apply, Matrix.mulVec, dotProduct,
    ← (Fin.consEquiv fun _ ↦ ZMod 3).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply]
  have hsum : ∀ y₀ : ZMod 3,
      (∑ f : ∀ _ : Fin 1, ZMod 3,
        sylvesterGenMatrix 3 2 u (Fin.cons y₀ f) * x (Fin.cons y₀ f)) =
      if u 1 + y₀ = 0 then (3 : ℂ) * ZMod.stdAddChar (u 0 * y₀) else 0 := fun y₀ ↦ by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 3)) _
      (fun y₁ ↦ ZMod.stdAddChar (u 0 * y₀) * (ZMod.stdAddChar (N := 3)).mulShift (u 1 + y₀) y₁)
      fun f ↦ by
        simp only [sylvesterGenMatrix_apply, x, Fin.sum_univ_two, Fin.cons_zero, hcons1,
          Equiv.funUnique_apply, Fin.default_eq_zero, AddChar.mulShift_apply,
          ← AddChar.map_add_eq_mul]
        congr 1; ring]
    rw [← Finset.mul_sum, AddChar.sum_eq_ite]
    have hms : (ZMod.stdAddChar (N := 3)).mulShift (u 1 + y₀) = 0 ↔ u 1 + y₀ = 0 := by
      rw [AddChar.eq_zero_iff]
      exact ⟨fun h ↦ ZMod.injective_stdAddChar (by simpa using h 1), fun h y₁ ↦ by simp [h]⟩
    simp only [hms]; split_ifs <;> simp [ZMod.card, mul_comm]
  simp_rw [hsum]
  rw [Finset.sum_eq_single (-u 1) (fun y₀ _ hy₀ ↦ by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (eq_neg_of_add_eq_zero_right h) hy₀)]) (by simp)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (add_neg_cancel _) h)]
  have hstar : star (x u) = ZMod.stdAddChar (u 0 * (-u 1)) := by
    dsimp only [x]; rw [addChar_star_eq_neg (ZMod.stdAddChar (N := 3)) (u 0 * u 1)]; congr 1; ring
  norm_num [hstar]

/-- Concrete witness: the `4 × 4` block matrix `(i, a) (j, b) ↦ if i = j then 1 else if a = b
then 1 else -1` is Bush-type `BH(4, 2)`. -/
theorem exists_isBushType_fin_two :
    ∃ H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsBushType 2 H := by
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then 1 else if p.2 = q.2 then 1 else -1
  refine ⟨H, isBushType_iff_block_sums.mpr ⟨?_, ?_, ?_⟩⟩
  · refine IsButsonHadamard.of_mul_conjTranspose (by decide) (fun p q ↦ by
      dsimp [H]; split_ifs <;> norm_num) ?_
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [H, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num
  · intro i j a; fin_cases i <;> fin_cases j <;> fin_cases a <;> simp [H, Fin.sum_univ_two]
  · intro i j b; fin_cases i <;> fin_cases j <;> fin_cases b <;> simp [H, Fin.sum_univ_two]

/-- Concrete witness: a pair of unbiased `BH(4, 2)` matrices on `Fin 2 × Fin 2`. -/
theorem exists_isUnbiasedButson_fin_two :
    ∃ H K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsUnbiasedButson 2 H K := by
  let H : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ (-1 : ℂ) ^ (p.1.val * q.1.val + p.2.val * q.2.val)
  let K : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦ if p.1 = q.1 then 1 else if p.2 = q.2 then 1 else -1
  let L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q ↦
      if p.1 = 1 ∧ p.2 = 1 then -(-1 : ℂ) ^ (p.2.val * q.2.val + p.1.val * q.1.val)
      else (-1 : ℂ) ^ (p.2.val * q.2.val + p.1.val * q.1.val)
  have hBH2 : ∀ M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      (∀ p q, M p q ^ 2 = 1) →
      (M * Mᴴ = (Fintype.card (Fin 2 × Fin 2) : ℂ) • 1) → M.IsButsonHadamard 2 :=
    fun M ↦ IsButsonHadamard.of_mul_conjTranspose (by decide)
  have hH : H.IsButsonHadamard 2 := hBH2 H
    (fun p q ↦ by dsimp [H]; rw [← pow_mul, mul_comm, pow_mul]; norm_num)
    (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [H, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
  have hK : K.IsButsonHadamard 2 := hBH2 K (fun p q ↦ by dsimp [K]; split_ifs <;> norm_num)
    (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [K, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
  have hL : L.IsButsonHadamard 2 := hBH2 L (fun p q ↦ by dsimp [L]; split_ifs <;> simp [← pow_mul])
    (by ext p q; fin_cases p <;> fin_cases q <;>
      simp [L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num)
  refine ⟨H, K, hH, hK, 2, L, by norm_num [Fintype.card_prod], hL, ?_⟩
  ext p q; fin_cases p <;> fin_cases q <;>
    simp [H, K, L, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num

end Witnesses

end Matrix
