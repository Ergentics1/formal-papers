module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Walsh-Hadamard Matrices and Qubit Kronecker Products

This module develops finite-dimensional Kronecker products indexed by `Fin`, iterated qubit
tensor products `Matrix.qubitTensor` over `Fin (2 ^ n)`, binary bit-tuple indexing
`Matrix.bitsEquiv` / `Matrix.bitIndex`, and the real Sylvester-Hadamard matrices
`PaperLib.LinearAlgebra.sylvesterHadamard`. All results are proved using standard Lean axioms.
-/

public section

namespace Matrix

open scoped Kronecker

section QubitIndexing

/-- Equivalence splitting a `2 ^ (m + 1)`-state index into a `2 ^ m`-state prefix and a single
qubit bit. -/
def qubitSplitEquiv (m : ℕ) : Fin (2 ^ m) × Fin 2 ≃ Fin (2 ^ (m + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 m).symm)

theorem qubitSplitEquiv_def (m : ℕ) :
    qubitSplitEquiv m = finProdFinEquiv.trans (finCongr (Nat.pow_succ 2 m).symm) := by
  unfold qubitSplitEquiv
  rfl

@[simp]
theorem qubitSplitEquiv_val (m : ℕ) (x : Fin (2 ^ m) × Fin 2) :
    (qubitSplitEquiv m x : ℕ) = 2 * x.1.val + x.2.val := by
  rw [qubitSplitEquiv_def]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
  change (finProdFinEquiv x : ℕ) = 2 * x.1.val + x.2.val
  dsimp [finProdFinEquiv]
  omega

/-- Big-endian integer value of an `n`-bit tuple `ρ : Fin n → Fin 2`. -/
def bitIndex (n : ℕ) (ρ : Fin n → Fin 2) : ℕ :=
  ∑ i : Fin n, (ρ i : ℕ) * 2 ^ (n - 1 - i.val)

theorem bitIndex_def (n : ℕ) (ρ : Fin n → Fin 2) :
    bitIndex n ρ = ∑ i : Fin n, (ρ i : ℕ) * 2 ^ (n - 1 - i.val) := by
  unfold bitIndex
  rfl

@[simp]
theorem bitIndex_zero (ρ : Fin 0 → Fin 2) : bitIndex 0 ρ = 0 := by
  simp [bitIndex_def]

theorem bitIndex_succ (n : ℕ) (ρ : Fin (n + 1) → Fin 2) :
    bitIndex (n + 1) ρ = 2 * bitIndex n (Fin.init ρ) + (ρ (Fin.last n) : ℕ) := by
  rw [bitIndex_def, Fin.sum_univ_castSucc, bitIndex_def]
  simp only [Nat.add_sub_cancel, Fin.val_last, Nat.sub_self, pow_zero, mul_one,
    Fin.val_castSucc, Fin.init]
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : n - i.val = (n - 1 - i.val) + 1 := by omega
  rw [hi, pow_succ]
  ring

/-- Canonical equivalence between `n`-bit tuples `Fin n → Fin 2` and `Fin (2 ^ n)` ordered by
`bitIndex`. -/
def bitsEquiv : (n : ℕ) → (Fin n → Fin 2) ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ Fin.elim0
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun _ ↦ (Fin.eq_zero _).symm }
  | n + 1 =>
    (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Fin 2)).symm.trans <|
      (Equiv.prodComm _ _).trans <|
        ((bitsEquiv n).prodCongr (Equiv.refl (Fin 2))).trans (qubitSplitEquiv n)

theorem bitsEquiv_zero (ρ : Fin 0 → Fin 2) : bitsEquiv 0 ρ = 0 :=
  Fin.eq_zero _

theorem bitsEquiv_succ (n : ℕ) (ρ : Fin (n + 1) → Fin 2) :
    bitsEquiv (n + 1) ρ = qubitSplitEquiv n (bitsEquiv n (Fin.init ρ), ρ (Fin.last n)) := by
  conv_lhs => unfold bitsEquiv
  rfl

@[simp]
theorem bitsEquiv_symm_qubitSplitEquiv (n : ℕ) (i : Fin (2 ^ n)) (b : Fin 2) :
    (bitsEquiv (n + 1)).symm (qubitSplitEquiv n (i, b)) =
      Fin.snoc ((bitsEquiv n).symm i) b := by
  apply (bitsEquiv (n + 1)).injective
  rw [Equiv.apply_symm_apply, bitsEquiv_succ, Fin.init_snoc, Fin.snoc_last,
    Equiv.apply_symm_apply]

theorem bitsEquiv_val_eq_bitIndex (n : ℕ) (ρ : Fin n → Fin 2) :
    (bitsEquiv n ρ : ℕ) = bitIndex n ρ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bitsEquiv_succ, qubitSplitEquiv_val, ih (Fin.init ρ), bitIndex_succ]

theorem bitIndex_lt (n : ℕ) (ρ : Fin n → Fin 2) : bitIndex n ρ < 2 ^ n := by
  rw [← bitsEquiv_val_eq_bitIndex]
  exact (bitsEquiv n ρ).isLt

end QubitIndexing

section FinKronecker

/-- Kronecker product of square `Fin`-indexed matrices reindexed to `Fin (a * b)`. -/
def finKronecker {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a * b)) (Fin (a * b)) R :=
  (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv

theorem finKronecker_def {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    finKronecker A B = (A ⊗ₖ B).reindex finProdFinEquiv finProdFinEquiv := by
  unfold finKronecker
  rfl

@[simp]
theorem finKronecker_apply_finProdFinEquiv {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (i j : Fin a × Fin b) :
    finKronecker A B (finProdFinEquiv i) (finProdFinEquiv j) = A i.1 j.1 * B i.2 j.2 := by
  simp [finKronecker_def]

theorem finKronecker_apply {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) (i j : Fin (a * b)) :
    finKronecker A B i j = A i.divNat j.divNat * B i.modNat j.modNat := by
  simp [finKronecker_def, reindex_apply, finProdFinEquiv_symm_apply]

@[simp]
theorem finKronecker_one {R : Type*} [MulZeroOneClass R] {a b : ℕ} :
    finKronecker (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  rw [finKronecker_def, one_kronecker_one, reindex_apply, submatrix_one_equiv]

theorem finKronecker_mul {R : Type*} [CommSemiring R] {a b : ℕ}
    (A₁ A₂ : Matrix (Fin a) (Fin a) R) (B₁ B₂ : Matrix (Fin b) (Fin b) R) :
    finKronecker (A₁ * A₂) (B₁ * B₂) = finKronecker A₁ B₁ * finKronecker A₂ B₂ := by
  simp only [finKronecker_def, mul_kronecker_mul, reindex_apply]
  exact (submatrix_mul_equiv _ _ _ _ _).symm

@[simp]
theorem finKronecker_transpose {R : Type*} [Mul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    (finKronecker A B)ᵀ = finKronecker Aᵀ Bᵀ := by
  ext i j
  simp [finKronecker_apply]

@[simp]
theorem finKronecker_conjTranspose {R : Type*} [CommMagma R] [StarMul R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    (finKronecker A B)ᴴ = finKronecker Aᴴ Bᴴ := by
  ext i j
  simp [finKronecker_apply, star_mul, mul_comm]

theorem finKronecker_det {R : Type*} [CommRing R] {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R) :
    (finKronecker A B).det = A.det ^ b * B.det ^ a := by
  rw [finKronecker_def, det_reindex_self, det_kronecker, Fintype.card_fin, Fintype.card_fin]

end FinKronecker

section QubitKronecker

/-- Kronecker product of a `2 ^ m × 2 ^ m` matrix with a `2 × 2` single-qubit matrix,
reindexed to `Fin (2 ^ (m + 1))`. -/
def qubitKronecker {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) R :=
  (A ⊗ₖ B).reindex (qubitSplitEquiv m) (qubitSplitEquiv m)

theorem qubitKronecker_def {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A B = (A ⊗ₖ B).reindex (qubitSplitEquiv m) (qubitSplitEquiv m) := by
  unfold qubitKronecker
  rfl

@[simp]
theorem qubitKronecker_apply_split {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin (2 ^ m) × Fin 2) :
    qubitKronecker A B (qubitSplitEquiv m i) (qubitSplitEquiv m j) = A i.1 j.1 * B i.2 j.2 := by
  simp [qubitKronecker_def]

theorem qubitKronecker_apply {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin (2 ^ (m + 1))) :
    qubitKronecker A B i j =
      A ((qubitSplitEquiv m).symm i).1 ((qubitSplitEquiv m).symm j).1 *
        B ((qubitSplitEquiv m).symm i).2 ((qubitSplitEquiv m).symm j).2 := by
  simp [qubitKronecker_def, reindex_apply]

@[simp]
theorem qubitKronecker_one {R : Type*} [MulZeroOneClass R] {m : ℕ} :
    qubitKronecker (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (1 : Matrix (Fin 2) (Fin 2) R) =
      1 := by
  rw [qubitKronecker_def, one_kronecker_one, reindex_apply, submatrix_one_equiv]

theorem qubitKronecker_mul {R : Type*} [CommSemiring R] {m : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker (A₁ * A₂) (B₁ * B₂) = qubitKronecker A₁ B₁ * qubitKronecker A₂ B₂ := by
  simp only [qubitKronecker_def, mul_kronecker_mul, reindex_apply]
  exact (submatrix_mul_equiv _ _ _ _ _).symm

@[simp]
theorem qubitKronecker_transpose {R : Type*} [Mul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (qubitKronecker A B)ᵀ = qubitKronecker Aᵀ Bᵀ := by
  ext i j
  simp [qubitKronecker_apply]

@[simp]
theorem qubitKronecker_conjTranspose {R : Type*} [CommMagma R] [StarMul R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (qubitKronecker A B)ᴴ = qubitKronecker Aᴴ Bᴴ := by
  ext i j
  simp [qubitKronecker_apply, star_mul, mul_comm]

theorem qubitKronecker_smul_left {S R : Type*} [Mul R] [SMul S R] [IsScalarTower S R R] {m : ℕ}
    (c : S) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker (c • A) B = c • qubitKronecker A B := by
  ext i j
  simp [qubitKronecker_apply, smul_mul_assoc]

theorem qubitKronecker_smul_right {S R : Type*} [Mul R] [SMul S R] [SMulCommClass S R R]
    {m : ℕ} (c : S) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A (c • B) = c • qubitKronecker A B := by
  ext i j
  simp [qubitKronecker_apply, mul_smul_comm]

theorem qubitKronecker_add_left {R : Type*} [Distrib R] {m : ℕ}
    (A₁ A₂ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker (A₁ + A₂) B = qubitKronecker A₁ B + qubitKronecker A₂ B := by
  ext i j
  simp [qubitKronecker_apply, add_mul]

theorem qubitKronecker_add_right {R : Type*} [Distrib R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qubitKronecker A (B₁ + B₂) = qubitKronecker A B₁ + qubitKronecker A B₂ := by
  ext i j
  simp [qubitKronecker_apply, mul_add]

theorem qubitKronecker_diagonal {R : Type*} [MulZeroClass R] {m : ℕ}
    (a : Fin (2 ^ m) → R) (b : Fin 2 → R) :
    qubitKronecker (diagonal a) (diagonal b) =
      diagonal fun i ↦ a ((qubitSplitEquiv m).symm i).1 * b ((qubitSplitEquiv m).symm i).2 := by
  rw [qubitKronecker_def, diagonal_kronecker_diagonal, reindex_apply, submatrix_diagonal_equiv]
  rfl

theorem qubitKronecker_det {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) R) (B : Matrix (Fin 2) (Fin 2) R) :
    (qubitKronecker A B).det = A.det ^ 2 * B.det ^ (2 ^ m) := by
  rw [qubitKronecker_def, det_reindex_self, det_kronecker, Fintype.card_fin, Fintype.card_fin]

end QubitKronecker

section QubitTensor

/-- Iterated Kronecker tensor product of `n` single-qubit `2 × 2` matrices, producing a
`2 ^ n × 2 ^ n` matrix. -/
def qubitTensor {R : Type*} [MulZeroOneClass R] :
    (n : ℕ) → (Fin n → Matrix (Fin 2) (Fin 2) R) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) R
  | 0, _ => 1
  | n + 1, M => qubitKronecker (qubitTensor n (Fin.init M)) (M (Fin.last n))

@[simp]
theorem qubitTensor_zero {R : Type*} [MulZeroOneClass R]
    (M : Fin 0 → Matrix (Fin 2) (Fin 2) R) :
    qubitTensor 0 M = 1 := by
  conv_lhs => unfold qubitTensor

@[simp]
theorem qubitTensor_succ {R : Type*} [MulZeroOneClass R] (n : ℕ)
    (M : Fin (n + 1) → Matrix (Fin 2) (Fin 2) R) :
    qubitTensor (n + 1) M = qubitKronecker (qubitTensor n (Fin.init M)) (M (Fin.last n)) := by
  conv_lhs => unfold qubitTensor

@[simp]
theorem qubitTensor_one {R : Type*} [MulZeroOneClass R] (n : ℕ) :
    qubitTensor n (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) R)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qubitTensor_succ]
    change qubitKronecker (qubitTensor n (fun _ ↦ 1)) 1 = 1
    rw [ih, qubitKronecker_one]

@[simp]
theorem qubitTensor_bitsEquiv_apply {R : Type*} [CommMonoidWithZero R] (n : ℕ)
    (M : Fin n → Matrix (Fin 2) (Fin 2) R) (ρ σ : Fin n → Fin 2) :
    qubitTensor n M (bitsEquiv n ρ) (bitsEquiv n σ) = ∏ i : Fin n, M i (ρ i) (σ i) := by
  induction n with
  | zero =>
    rw [qubitTensor_zero, bitsEquiv_zero, bitsEquiv_zero, Matrix.one_apply_eq]
    simp
  | succ n ih =>
    rw [qubitTensor_succ, bitsEquiv_succ, bitsEquiv_succ, qubitKronecker_apply_split,
      ih (Fin.init M) (Fin.init ρ) (Fin.init σ)]
    simpa [Fin.init] using (Fin.prod_univ_castSucc (fun i : Fin (n + 1) ↦ M i (ρ i) (σ i))).symm

theorem qubitTensor_mul {R : Type*} [CommSemiring R] (n : ℕ)
    (M N : Fin n → Matrix (Fin 2) (Fin 2) R) :
    qubitTensor n (fun i ↦ M i * N i) = qubitTensor n M * qubitTensor n N := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qubitTensor_succ, qubitTensor_succ, qubitTensor_succ, ← qubitKronecker_mul]
    congr 1
    exact ih (Fin.init M) (Fin.init N)

@[simp]
theorem qubitTensor_transpose {R : Type*} [MulZeroOneClass R] (n : ℕ)
    (M : Fin n → Matrix (Fin 2) (Fin 2) R) :
    (qubitTensor n M)ᵀ = qubitTensor n (fun i ↦ (M i)ᵀ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qubitTensor_succ, qubitTensor_succ, qubitKronecker_transpose, ih (Fin.init M)]
    rfl

@[simp]
theorem qubitTensor_conjTranspose {R : Type*} [CommSemiring R] [StarRing R] (n : ℕ)
    (M : Fin n → Matrix (Fin 2) (Fin 2) R) :
    (qubitTensor n M)ᴴ = qubitTensor n (fun i ↦ (M i)ᴴ) := by
  induction n with
  | zero => simp [conjTranspose_one]
  | succ n ih =>
    rw [qubitTensor_succ, qubitTensor_succ, qubitKronecker_conjTranspose, ih (Fin.init M)]
    rfl

theorem det_qubitTensor {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (M : Fin n → Matrix (Fin 2) (Fin 2) R) :
    (qubitTensor n M).det = ∏ i : Fin n, (M i).det ^ (2 ^ (n - 1)) := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ m =>
    clear hn
    induction m with
    | zero =>
      rw [qubitTensor_succ, qubitTensor_zero, qubitKronecker_det, det_one]
      simp
    | succ m ih =>
      rw [qubitTensor_succ, qubitKronecker_det, ih (Fin.init M)]
      simp only [Nat.add_sub_cancel, ← Finset.prod_pow]
      rw [Fin.prod_univ_castSucc (fun x : Fin (m + 2) ↦ (M x).det ^ (2 ^ (m + 1)))]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Fin.init, ← pow_mul, ← pow_succ]

end QubitTensor

section HadamardCore

/-- The unnormalized `2 × 2` Sylvester-Hadamard core matrix `[[1, 1], [1, -1]]`. -/
def hadamardCore2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1

theorem hadamardCore2_def :
    hadamardCore2 = Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -1 else 1 := by
  unfold hadamardCore2
  rfl

@[simp]
theorem hadamardCore2_apply (a b : Fin 2) :
    hadamardCore2 a b = if a = 1 ∧ b = 1 then -1 else 1 := by
  unfold hadamardCore2
  rfl

@[simp]
theorem hadamardCore2_transpose : hadamardCore2ᵀ = hadamardCore2 := by
  ext a b
  simp [and_comm]

theorem hadamardCore2_mul_self : hadamardCore2 * hadamardCore2 = (2 : ℝ) • 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

theorem det_hadamardCore2 : hadamardCore2.det = -2 := by
  rw [det_fin_two]
  norm_num

end HadamardCore

end Matrix

namespace PaperLib.LinearAlgebra

/-- The unnormalized `2 ^ m × 2 ^ m` real Sylvester-Hadamard matrix `H_m = H_1^{\otimes m}`. -/
def sylvesterHadamard (m : ℕ) : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ :=
  Matrix.qubitTensor m (fun _ ↦ Matrix.hadamardCore2)

theorem sylvesterHadamard_zero : sylvesterHadamard 0 = 1 := by
  unfold sylvesterHadamard
  rw [Matrix.qubitTensor_zero]

end PaperLib.LinearAlgebra

namespace Matrix

open PaperLib.LinearAlgebra (sylvesterHadamard sylvesterHadamard_zero)

section SylvesterHadamard

theorem sylvesterHadamard_def (m : ℕ) :
    sylvesterHadamard m = qubitTensor m (fun _ ↦ hadamardCore2) := by
  unfold sylvesterHadamard
  rfl

theorem sylvesterHadamard_succ (m : ℕ) :
    sylvesterHadamard (m + 1) = qubitKronecker (sylvesterHadamard m) hadamardCore2 := by
  rw [sylvesterHadamard_def, qubitTensor_succ]
  rfl

private theorem hadamardCore2_eq_neg_one_pow (a b : Fin 2) :
    hadamardCore2 a b = (-1 : ℝ) ^ (a.val * b.val) := by
  fin_cases a <;> fin_cases b <;> simp

@[simp]
theorem sylvesterHadamard_bitsEquiv_apply (m : ℕ) (ρ σ : Fin m → Fin 2) :
    sylvesterHadamard m (bitsEquiv m ρ) (bitsEquiv m σ) =
      (-1 : ℝ) ^ (∑ i : Fin m, (ρ i : ℕ) * (σ i : ℕ)) := by
  rw [sylvesterHadamard_def, qubitTensor_bitsEquiv_apply]
  simp only [hadamardCore2_eq_neg_one_pow]
  rw [Finset.prod_pow_eq_pow_sum]

@[simp]
theorem sylvesterHadamard_transpose (m : ℕ) :
    (sylvesterHadamard m)ᵀ = sylvesterHadamard m := by
  simp [sylvesterHadamard_def]

theorem sylvesterHadamard_mul_self (m : ℕ) :
    sylvesterHadamard m * sylvesterHadamard m = (2 ^ m : ℝ) • 1 := by
  induction m with
  | zero => simp [sylvesterHadamard_zero]
  | succ m ih =>
    rw [sylvesterHadamard_succ, ← qubitKronecker_mul, ih, hadamardCore2_mul_self,
      qubitKronecker_smul_left, qubitKronecker_smul_right, qubitKronecker_one, smul_smul,
      ← pow_succ]

theorem det_sylvesterHadamard {k : ℕ} (hk : 1 ≤ k) :
    (sylvesterHadamard k).det = hadamardCore2.det ^ (k * 2 ^ (k - 1)) := by
  rw [sylvesterHadamard_def, det_qubitTensor hk]
  simp [Finset.prod_const, ← pow_mul, mul_comm]

theorem abs_det_sylvesterHadamard {k : ℕ} (hk : 1 ≤ k) :
    |(sylvesterHadamard k).det| = |hadamardCore2.det| ^ (k * 2 ^ (k - 1)) := by
  rw [det_sylvesterHadamard hk, abs_pow]

/-- Explicit power-of-two formula for `|(sylvesterHadamard k).det|` when `1 ≤ k`. -/
theorem abs_det_sylvesterHadamard_eq_two_pow {k : ℕ} (hk : 1 ≤ k) :
    |(sylvesterHadamard k).det| = (2 : ℝ) ^ (k * 2 ^ (k - 1)) := by
  rw [abs_det_sylvesterHadamard hk, det_hadamardCore2]
  norm_num

theorem det_sylvesterHadamard_ne_zero (m : ℕ) : (sylvesterHadamard m).det ≠ 0 := by
  cases m with
  | zero => simp [sylvesterHadamard_zero]
  | succ m =>
    rw [det_sylvesterHadamard (Nat.succ_pos m), det_hadamardCore2]
    exact pow_ne_zero _ (by norm_num)

theorem sylvesterHadamard_col_injective (m : ℕ) :
    Function.Injective (sylvesterHadamard m).col := by
  intro j₁ j₂ hcol
  have hmul : (sylvesterHadamard m * sylvesterHadamard m) j₁ j₂ =
      (sylvesterHadamard m * sylvesterHadamard m) j₁ j₁ := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : sylvesterHadamard m i j₁ = sylvesterHadamard m i j₂ := congr_fun hcol i
    have hsym₁ : sylvesterHadamard m j₁ i = sylvesterHadamard m i j₁ := by
      simpa using congr_fun (congr_fun (sylvesterHadamard_transpose m) i) j₁
    rw [hsym₁, hi]
  rw [sylvesterHadamard_mul_self, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, smul_eq_mul, mul_one] at hmul
  by_contra hne
  rw [Matrix.one_apply_ne hne, mul_zero] at hmul
  exact (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0)) hmul.symm

theorem sylvesterHadamard_submatrix_mul_transpose {n : ℕ} {ι κ : Type*}
    [Fintype κ] [DecidableEq ι] (τ : ι ≃ Fin (2 ^ n)) (σ : κ ≃ Fin (2 ^ n)) :
    (sylvesterHadamard n).submatrix τ σ * ((sylvesterHadamard n).submatrix τ σ)ᵀ =
      (2 ^ n : ℝ) • 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply]
  rw [Equiv.sum_comp σ fun j ↦ sylvesterHadamard n (τ i₁) j * sylvesterHadamard n (τ i₂) j]
  have hentry :
      (∑ j : Fin (2 ^ n), sylvesterHadamard n (τ i₁) j * sylvesterHadamard n (τ i₂) j) =
        (sylvesterHadamard n * sylvesterHadamard n) (τ i₁) (τ i₂) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : sylvesterHadamard n (τ i₂) j = sylvesterHadamard n j (τ i₂) := by
      simpa using congr_fun (congr_fun (sylvesterHadamard_transpose n) j) (τ i₂)
    rw [hsym]
  rw [hentry, sylvesterHadamard_mul_self, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp [τ.apply_eq_iff_eq]

theorem sylvesterHadamard_submatrix_transpose_mul {n : ℕ} {ι κ : Type*}
    [Fintype ι] [DecidableEq κ] (τ : ι ≃ Fin (2 ^ n)) (σ : κ ≃ Fin (2 ^ n)) :
    ((sylvesterHadamard n).submatrix τ σ)ᵀ * (sylvesterHadamard n).submatrix τ σ =
      (2 ^ n : ℝ) • 1 := by
  have h := sylvesterHadamard_submatrix_mul_transpose σ τ
  have htr : ((sylvesterHadamard n).submatrix τ σ)ᵀ = (sylvesterHadamard n).submatrix σ τ := by
    ext j i
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    simpa using congr_fun (congr_fun (sylvesterHadamard_transpose n) (σ j)) (τ i)
  rw [htr]
  simpa [htr] using h

theorem sylvesterHadamard_submatrix_inv {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (τ σ : ι ≃ Fin (2 ^ n)) :
    ((sylvesterHadamard n).submatrix τ σ)⁻¹ =
      (1 / 2 ^ n : ℝ) • ((sylvesterHadamard n).submatrix τ σ)ᵀ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [smul_mul_assoc, sylvesterHadamard_submatrix_transpose_mul, smul_smul]
  have hpow : (1 / 2 ^ n : ℝ) * (2 ^ n : ℝ) = 1 :=
    one_div_mul_cancel (pow_ne_zero n (by norm_num))
  rw [hpow, one_smul]

theorem isUnit_det_sylvesterHadamard_colSubmatrix_iff {m : ℕ}
    (f : Fin (2 ^ m) → Fin (2 ^ m)) :
    IsUnit ((sylvesterHadamard m).submatrix id f).det ↔ Function.Bijective f := by
  constructor
  · intro h
    by_contra hnot
    have hinj : ¬ Function.Injective f := fun hf ↦ hnot (Finite.injective_iff_bijective.mp hf)
    rw [Function.Injective] at hinj
    push Not at hinj
    rcases hinj with ⟨j₁, j₂, hfeq, hjne⟩
    have hdet0 : ((sylvesterHadamard m).submatrix id f).det = 0 :=
      det_zero_of_column_eq hjne fun i ↦ by simp [hfeq]
    rw [hdet0] at h
    exact not_isUnit_zero h
  · intro hbij
    let e : Equiv.Perm (Fin (2 ^ m)) := Equiv.ofBijective f hbij
    have hsub : (sylvesterHadamard m).submatrix id f =
        (sylvesterHadamard m).submatrix id (e : Fin (2 ^ m) → Fin (2 ^ m)) := rfl
    rw [hsub, det_permute']
    exact (Units.isUnit (Equiv.Perm.sign e : ℤˣ)).map (Int.castRingHom ℝ) |>.mul
      (Ne.isUnit (det_sylvesterHadamard_ne_zero m))

/-- Non-vacuity witness instantiating the `4 × 4` Sylvester-Hadamard matrix `H_2`. -/
theorem sylvesterHadamard_two_witness :
    sylvesterHadamard 2 * sylvesterHadamard 2 = (4 : ℝ) • 1 ∧
      |(sylvesterHadamard 2).det| = 16 ∧
      ((sylvesterHadamard 2).submatrix id (Equiv.swap (0 : Fin 4) 1))⁻¹ =
        (1 / 4 : ℝ) • ((sylvesterHadamard 2).submatrix id (Equiv.swap (0 : Fin 4) 1))ᵀ ∧
      IsUnit ((sylvesterHadamard 2).submatrix id (Equiv.swap (0 : Fin 4) 1)).det := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [show (2 ^ 2 : ℝ) = 4 by norm_num] using sylvesterHadamard_mul_self 2
  · rw [abs_det_sylvesterHadamard (by omega : 1 ≤ 2), det_hadamardCore2]
    norm_num
  · simpa [show (2 ^ 2 : ℝ) = 4 by norm_num] using
      sylvesterHadamard_submatrix_inv (n := 2) (Equiv.refl (Fin 4)) (Equiv.swap (0 : Fin 4) 1)
  · exact (isUnit_det_sylvesterHadamard_colSubmatrix_iff (m := 2)
      (Equiv.swap (0 : Fin 4) 1 : Fin 4 → Fin 4)).mpr
      (Equiv.swap (0 : Fin 4) 1).bijective

end SylvesterHadamard

end Matrix
