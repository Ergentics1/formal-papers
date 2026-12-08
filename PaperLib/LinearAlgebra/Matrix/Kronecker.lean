module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Vec

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Vectorization, Kronecker Commutation, Kronecker Sums, and the Sylvester–Rosenblum Theorem

This module develops the linear-algebraic calculus of matrix vectorization, Kronecker commutation
matrices, Kronecker sums, Kronecker rank multiplicativity, and the polynomial Sylvester–Rosenblum
theory over commutative rings on top of `Mathlib.LinearAlgebra.Matrix.Kronecker`,
`Mathlib.LinearAlgebra.Matrix.Vec`, and `TauCeti.LinearAlgebra.Matrix.Rank`.

## Main declarations

* `Matrix.vecLinearEquiv`, `Matrix.kroneckerComm`, `Matrix.kroneckerSum`: bundled vectorization
  isomorphism, Kronecker commutation permutation matrix, and Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B`.
* `Matrix.submatrix_prodComm_kronecker`, `Matrix.kroneckerComm_mul_kronecker_mul`,
  `Matrix.mulVec_kronecker_injective`, `Matrix.mulVec_kronecker_surjective`,
  `PaperLib.LinearAlgebra.Matrix.rank_kronecker`: rectangular Kronecker commutation and rank
  multiplicativity over fields.
* `Matrix.commute_kronecker_one_one_kronecker`, `Matrix.trace_kroneckerSum`,
  `Matrix.transpose_kroneckerSum`, `Matrix.conjTranspose_kroneckerSum`,
  `Matrix.IsSymm.kroneckerSum`, `Matrix.IsHermitian.kroneckerSum`,
  `Matrix.kronecker_mulVec_mul_of_mulVec_eq_smul`,
  `Matrix.kroneckerSum_mulVec_mul_of_mulVec_eq_smul`: calculus and eigenvectors of Kronecker sums.
* `Matrix.mulLeftLinearMap`, `Matrix.mulRightLinearMap`, `Matrix.sylvesterMap`,
  `Matrix.vec_add_mul_transpose_eq_kroneckerSum_mulVec`, `Matrix.vec_sylvesterMap`: Sylvester
  linear operator `X ↦ A * X - X * B` and Kronecker-sum vectorization formulas.
* `Matrix.sylvesterDivDiff`, `Matrix.sylvesterMap_sylvesterDivDiff_apply`,
  `Matrix.sylvesterDivDiff_sylvesterMap_apply`, `Matrix.sylvesterLinearEquiv`,
  `Matrix.isUnit_aeval_of_isCoprime_of_aeval_eq_zero`, `Matrix.sylvesterEquivOfIsCoprimeAeval`,
  `Matrix.sylvesterEquivOfIsCoprimeCharpoly`, `Matrix.existsUnique_sylvester_of_isCoprime_charpoly`:
  polynomial Sylvester divided-difference calculus and the Sylvester–Rosenblum theorem.
* `Matrix.isCoprime_charpoly_one_zero_fin_two`, `Matrix.bijective_sylvesterMap_one_zero_fin_two`,
  `Matrix.not_isCoprime_charpoly_one_one_fin_two`,
  `Matrix.not_injective_sylvesterMap_one_one_fin_two`,
  `Matrix.exists_sylvesterMap_fin_two_witnesses`: nontrivial `Fin 2` witnesses.
-/

public section

open scoped Kronecker

namespace Matrix

/-! ### 1. Vectorization equivalence, Kronecker commutation matrix, and Kronecker sum -/

/-- Column-stacking vectorization `Matrix.vec` bundled as an `R`-linear equivalence
`Matrix m n R ≃ₗ[R] (n × m → R)` over any semiring `R`. -/
def vecLinearEquiv (R m n : Type*) [Semiring R] : Matrix m n R ≃ₗ[R] (n × m → R) where
  toFun A := A.vec
  invFun v := Matrix.of fun i j ↦ v (j, i)
  map_add' := vec_add
  map_smul' := vec_smul
  left_inv _ := rfl
  right_inv _ := rfl

section VecLinearEquiv
variable {R m n : Type*} [Semiring R]

/-- Definitional expansion of `Matrix.vecLinearEquiv`. -/
theorem vecLinearEquiv_def :
    vecLinearEquiv R m n =
      { toFun := fun A ↦ A.vec, invFun := fun v ↦ Matrix.of fun i j ↦ v (j, i),
        map_add' := vec_add, map_smul' := vec_smul,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } := by rfl

/-- The underlying function of `Matrix.vecLinearEquiv R m n` is `Matrix.vec`. -/
theorem coe_vecLinearEquiv : ⇑(vecLinearEquiv R m n) = vec := by rfl

/-- Evaluation of `Matrix.vecLinearEquiv R m n A` at `(j, i) : n × m` returns `A i j`. -/
@[simp, grind =]
theorem vecLinearEquiv_apply (A : Matrix m n R) (ij : n × m) :
    vecLinearEquiv R m n A ij = A ij.2 ij.1 := by rfl

/-- The inverse of `Matrix.vecLinearEquiv R m n` unstacks `v : n × m → R` into
`(i, j) ↦ v (j, i)`. -/
@[simp, grind =]
theorem vecLinearEquiv_symm_apply (v : n × m → R) (i : m) (j : n) :
    (vecLinearEquiv R m n).symm v i j = v (j, i) := by rfl

/-- Applying `(Matrix.vecLinearEquiv R m n).symm` to `A.vec` recovers `A`. -/
@[simp]
theorem vecLinearEquiv_symm_vec (A : Matrix m n R) : (vecLinearEquiv R m n).symm A.vec = A := by
  rfl

end VecLinearEquiv

/-- The canonical Kronecker commutation (box-swap) permutation matrix of size `(m × n) × (n × m)`
over a semiring `R`, permuting rows of `(1 : Matrix (n × m) (n × m) R)` along `Equiv.prodComm m n`.
-/
def kroneckerComm (R m n : Type*) [Semiring R] [DecidableEq m] [DecidableEq n] :
    Matrix (m × n) (n × m) R :=
  (1 : Matrix (n × m) (n × m) R).submatrix (Equiv.prodComm m n) id

section KroneckerCommBasic
variable {R m n : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]

/-- Definitional expansion of `Matrix.kroneckerComm`. -/
theorem kroneckerComm_def :
    kroneckerComm R m n = (1 : Matrix (n × m) (n × m) R).submatrix (Equiv.prodComm m n) id := by
  rfl

/-- Entrywise formula for the Kronecker commutation matrix `Matrix.kroneckerComm R m n`. -/
@[simp, grind =]
theorem kroneckerComm_apply (ij : m × n) (kl : n × m) :
    kroneckerComm R m n ij kl = if ij.swap = kl then 1 else 0 := by
  simp [kroneckerComm, Matrix.one_apply]

/-- Transposing the Kronecker commutation matrix swaps `m` and `n`. -/
@[simp, grind =]
theorem transpose_kroneckerComm : (kroneckerComm R m n)ᵀ = kroneckerComm R n m := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [and_comm, eq_comm]

/-- Conjugate-transposing `kroneckerComm` over a star semiring swaps `m` and `n`. -/
@[simp, grind =]
theorem conjTranspose_kroneckerComm [StarRing R] :
    (kroneckerComm R m n)ᴴ = kroneckerComm R n m := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [and_comm, eq_comm, apply_ite star]

end KroneckerCommBasic

section KroneckerCommFintype
variable {R m n p : Type*} [Semiring R] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Left multiplication by `kroneckerComm R m n` permutes row pairs by `Equiv.prodComm m n`. -/
theorem kroneckerComm_mul (M : Matrix (n × m) p R) :
    kroneckerComm R m n * M = M.submatrix (Equiv.prodComm m n) id := by
  ext ij k; simp [Matrix.mul_apply]

/-- Right multiplication by `kroneckerComm R m n` permutes column pairs by `Equiv.prodComm n m`. -/
theorem mul_kroneckerComm (M : Matrix p (m × n) R) :
    M * kroneckerComm R m n = M.submatrix id (Equiv.prodComm n m) := by
  ext k kl; simp [Matrix.mul_apply, Prod.swap_eq_iff_eq_swap]

/-- `kroneckerComm R m n` and `kroneckerComm R n m` are two-sided inverses. -/
@[simp, grind =]
theorem kroneckerComm_mul_self_swap : kroneckerComm R m n * kroneckerComm R n m = 1 := by
  ext ij kl; rw [kroneckerComm_mul]; simp [Matrix.one_apply]

/-- Matrix-vector multiplication by `kroneckerComm R m n` swaps coordinates of `n × m → R`. -/
theorem mulVec_kroneckerComm (v : n × m → R) : kroneckerComm R m n *ᵥ v = v ∘ Prod.swap := by
  ext ij; simp [mulVec, dotProduct]

/-- Acting by `kroneckerComm R m n` on `A.vec` produces `Aᵀ.vec`. -/
theorem kroneckerComm_mulVec_vec (A : Matrix m n R) : kroneckerComm R m n *ᵥ A.vec = Aᵀ.vec :=
  mulVec_kroneckerComm A.vec

end KroneckerCommFintype

/-- The Kronecker sum `A ⊗ₖ 1 + 1 ⊗ₖ B` of square matrices `A : Matrix m m R` and
`B : Matrix n n R` over a semiring `R`. -/
def kroneckerSum {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix (m × n) (m × n) R :=
  A ⊗ₖ 1 + 1 ⊗ₖ B

section KroneckerSum
variable {m n R : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]

/-- Definitional expansion of `Matrix.kroneckerSum`. -/
theorem kroneckerSum_def (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum A B = A ⊗ₖ 1 + 1 ⊗ₖ B := by rfl

/-- Entrywise formula for the Kronecker sum `Matrix.kroneckerSum A B`. -/
@[simp, grind =]
theorem kroneckerSum_apply (A : Matrix m m R) (B : Matrix n n R) (i j : m × n) :
    kroneckerSum A B i j =
      (if i.2 = j.2 then A i.1 j.1 else 0) + (if i.1 = j.1 then B i.2 j.2 else 0) := by
  simp [kroneckerSum, Matrix.one_apply]

/-- The Kronecker sum `0 ⊕ B` equals `1 ⊗ₖ B`. -/
@[simp, grind =]
theorem kroneckerSum_zero_left (B : Matrix n n R) : kroneckerSum (0 : Matrix m m R) B = 1 ⊗ₖ B := by
  rw [kroneckerSum_def, zero_kronecker, zero_add]

/-- The Kronecker sum `A ⊕ 0` equals `A ⊗ₖ 1`. -/
@[simp, grind =]
theorem kroneckerSum_zero_right (A : Matrix m m R) :
    kroneckerSum A (0 : Matrix n n R) = A ⊗ₖ 1 := by
  rw [kroneckerSum_def, kronecker_zero, add_zero]

/-- Adding in the left slot of `Matrix.kroneckerSum` splits off `A₁ ⊗ₖ 1`. -/
theorem kroneckerSum_add_left (A₁ A₂ : Matrix m m R) (B : Matrix n n R) :
    kroneckerSum (A₁ + A₂) B = A₁ ⊗ₖ 1 + kroneckerSum A₂ B := by
  rw [kroneckerSum_def, kroneckerSum_def, add_kronecker, add_assoc]

/-- Adding in the right slot of `Matrix.kroneckerSum` splits off `1 ⊗ₖ B₂`. -/
theorem kroneckerSum_add_right (A : Matrix m m R) (B₁ B₂ : Matrix n n R) :
    kroneckerSum A (B₁ + B₂) = kroneckerSum A B₁ + 1 ⊗ₖ B₂ := by
  rw [kroneckerSum_def, kroneckerSum_def, kronecker_add, add_assoc]

/-- Componentwise addition of Kronecker sums adds both matrix arguments simultaneously. -/
theorem kroneckerSum_add_kroneckerSum (A₁ A₂ : Matrix m m R) (B₁ B₂ : Matrix n n R) :
    kroneckerSum A₁ B₁ + kroneckerSum A₂ B₂ = kroneckerSum (A₁ + A₂) (B₁ + B₂) := by
  simp only [kroneckerSum_def, add_kronecker, kronecker_add]; abel

/-- Scalar multiplication distributes into both slots of `Matrix.kroneckerSum`. -/
theorem smul_kroneckerSum {S : Type*} [Monoid S] [DistribMulAction S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (c : S) (A : Matrix m m R) (B : Matrix n n R) :
    c • kroneckerSum A B = kroneckerSum (c • A) (c • B) := by
  rw [kroneckerSum_def, kroneckerSum_def, smul_add, smul_kronecker, kronecker_smul]

end KroneckerSum

/-! ### 2. Rectangular Kronecker commutation and rank multiplicativity -/

section KroneckerCommutation

/-- Swapping row and column product factors in `A ⊗ₖ B` yields `B ⊗ₖ A` whenever every entry of `A`
commutes with every entry of `B`. -/
theorem submatrix_prodComm_kronecker_of_commute {R m n p q : Type*} [Mul R]
    (A : Matrix m n R) (B : Matrix p q R) (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A := by
  ext ⟨ip, im⟩ ⟨jq, jn⟩; exact (hcomm im jn ip jq).eq

/-- Over a commutative magma, swapping row and column product factors via `Prod.swap` in `A ⊗ₖ B`
yields `B ⊗ₖ A`. -/
@[simp, grind =]
theorem submatrix_swap_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix Prod.swap Prod.swap = B ⊗ₖ A :=
  submatrix_prodComm_kronecker_of_commute A B fun _ _ _ _ ↦ Commute.all _ _

/-- Over a commutative magma, swapping row and column product factors in `A ⊗ₖ B` yields `B ⊗ₖ A`.
-/
theorem submatrix_prodComm_kronecker {R m n p q : Type*} [CommMagma R]
    (A : Matrix m n R) (B : Matrix p q R) :
    (A ⊗ₖ B).submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) = B ⊗ₖ A :=
  submatrix_swap_kronecker A B

section Semiring
variable {R m n p q : Type*} [Semiring R] [Fintype m] [Fintype p] [Fintype n] [Fintype q]
  [DecidableEq m] [DecidableEq p] [DecidableEq n] [DecidableEq q]

/-- Two-sided multiplication by rectangular Kronecker commutation matrices reindexes both row and
column product factors by `Equiv.prodComm`. -/
theorem kroneckerComm_mul_mul_kroneckerComm (M : Matrix (m × p) (n × q) R) :
    kroneckerComm R p m * M * kroneckerComm R n q =
      M.submatrix (Equiv.prodComm p m) (Equiv.prodComm q n) := by
  rw [kroneckerComm_mul, mul_kroneckerComm, submatrix_submatrix, Function.id_comp, Function.comp_id]

/-- Rectangular Kronecker commutation identity for matrices with pairwise commuting entries. -/
theorem kroneckerComm_mul_kronecker_mul_of_commute (A : Matrix m n R) (B : Matrix p q R)
    (hcomm : ∀ i j k l, Commute (A i j) (B k l)) :
    kroneckerComm R p m * (A ⊗ₖ B) * kroneckerComm R n q = B ⊗ₖ A := by
  rw [kroneckerComm_mul_mul_kroneckerComm, submatrix_prodComm_kronecker_of_commute A B hcomm]

end Semiring

/-- Rectangular Kronecker commutation identity: `kroneckerComm R p m * (A ⊗ₖ B) *
kroneckerComm R n q = B ⊗ₖ A` over any commutative semiring. -/
theorem kroneckerComm_mul_kronecker_mul {R m n p q : Type*} [CommSemiring R]
    [Fintype m] [Fintype p] [Fintype n] [Fintype q]
    [DecidableEq m] [DecidableEq p] [DecidableEq n] [DecidableEq q]
    (A : Matrix m n R) (B : Matrix p q R) :
    kroneckerComm R p m * (A ⊗ₖ B) * kroneckerComm R n q = B ⊗ₖ A :=
  kroneckerComm_mul_kronecker_mul_of_commute A B fun _ _ _ _ ↦ Commute.all _ _

/-- Conjugating `kroneckerSum A B` by `kroneckerComm` swaps `A` and `B` over any semiring. -/
theorem kroneckerComm_mul_kroneckerSum_mul {R m n : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    kroneckerComm R n m * kroneckerSum A B * kroneckerComm R m n = kroneckerSum B A := by
  have h1 : ∀ i j (k l : n), Commute (A i j) ((1 : Matrix n n R) k l) := fun i j k l ↦ by
    obtain rfl | hkl := eq_or_ne k l; · simp
    · simp [hkl]
  have h2 : ∀ (i j : m) k l, Commute ((1 : Matrix m m R) i j) (B k l) := fun i j k l ↦ by
    obtain rfl | hij := eq_or_ne i j; · simp
    · simp [hij]
  rw [kroneckerSum_def, Matrix.mul_add, Matrix.add_mul,
    kroneckerComm_mul_kronecker_mul_of_commute A 1 h1,
    kroneckerComm_mul_kronecker_mul_of_commute 1 B h2, add_comm, kroneckerSum_def]

end KroneckerCommutation

section KroneckerRank
variable {R m n p q : Type*} [CommSemiring R] [Fintype n] [Fintype q]

private lemma mul_transpose_row_eq_mulVec {r : Type*} (M : Matrix r n R) (A : Matrix m n R)
    (i : r) : (M * Aᵀ) i = A *ᵥ M i := by
  ext k; simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

private lemma mul_col_eq_mulVec {r : Type*} (B : Matrix p q R) (M : Matrix q r R) (j : r) :
    (fun i ↦ (B * M) i j) = B *ᵥ fun l ↦ M l j := by
  ext i; simp [Matrix.mul_apply, mulVec, dotProduct]

/-- If `A.mulVec` and `B.mulVec` are injective over a commutative semiring, so is
`(A ⊗ₖ B).mulVec`. -/
theorem mulVec_kronecker_injective {A : Matrix m n R} {B : Matrix p q R}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective (A ⊗ₖ B).mulVec := by
  intro w₁ w₂ hw
  let X₁ : Matrix q n R := Matrix.of fun l k ↦ w₁ (k, l)
  let X₂ : Matrix q n R := Matrix.of fun l k ↦ w₂ (k, l)
  have hw₁ : X₁.vec = w₁ := rfl
  have hw₂ : X₂.vec = w₂ := rfl
  rw [← hw₁, ← hw₂, kronecker_mulVec_vec, kronecker_mulVec_vec, vec_inj] at hw
  have hBX : B * X₁ = B * X₂ := Matrix.ext fun i j ↦
    congr_fun (hA (by rw [← mul_transpose_row_eq_mulVec, ← mul_transpose_row_eq_mulVec, hw])) j
  have hX : X₁ = X₂ := Matrix.ext fun l j ↦ by
    have hcol : (fun k ↦ X₁ k j) = fun k ↦ X₂ k j :=
      hB (by rw [← mul_col_eq_mulVec, ← mul_col_eq_mulVec, hBX])
    exact congr_fun hcol l
  exact hw₁.symm.trans (congr_arg vec hX |>.trans hw₂)

/-- If `A.mulVec` and `B.mulVec` are surjective over a commutative semiring, so is
`(A ⊗ₖ B).mulVec`. -/
theorem mulVec_kronecker_surjective {A : Matrix m n R} {B : Matrix p q R}
    (hA : Function.Surjective A.mulVec) (hB : Function.Surjective B.mulVec) :
    Function.Surjective (A ⊗ₖ B).mulVec := by
  intro z
  let Y : Matrix p m R := Matrix.of fun b a ↦ z (a, b)
  choose u hu using fun j : m ↦ hB (fun i ↦ Y i j)
  let U : Matrix q m R := Matrix.of fun l j ↦ u j l
  have hBU : B * U = Y := Matrix.ext fun i j ↦ congr_fun ((mul_col_eq_mulVec B U j).trans (hu j)) i
  choose x hx using fun l : q ↦ hA (U l)
  let X : Matrix q n R := Matrix.of fun l k ↦ x l k
  have hXA : X * Aᵀ = U :=
    Matrix.ext fun l j ↦ congr_fun ((mul_transpose_row_eq_mulVec X A l).trans (hx l)) j
  exact ⟨X.vec, by rw [kronecker_mulVec_vec, Matrix.mul_assoc, hXA, hBU]; rfl⟩

/-- If `A.mulVec` and `B.mulVec` are bijective over a commutative semiring, so is
`(A ⊗ₖ B).mulVec`. -/
theorem mulVec_kronecker_bijective {A : Matrix m n R} {B : Matrix p q R}
    (hA : Function.Bijective A.mulVec) (hB : Function.Bijective B.mulVec) :
    Function.Bijective (A ⊗ₖ B).mulVec :=
  ⟨mulVec_kronecker_injective hA.1 hB.1, mulVec_kronecker_surjective hA.2 hB.2⟩

end KroneckerRank

end Matrix

namespace PaperLib.LinearAlgebra.Matrix

open _root_.Matrix

/-- **Rank multiplicativity of Kronecker products.** Over any field `K`, for arbitrary row index
types `m`, `p` and finite column index types `n`, `q`, `(A ⊗ₖ B).rank = A.rank * B.rank`. -/
@[simp, grind =]
theorem rank_kronecker {K m n p q : Type*} [Field K] [Fintype n] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  obtain ⟨LA, RA, hA⟩ := A.exists_eq_mul_fin_rank
  obtain ⟨LB, RB, hB⟩ := B.exists_eq_mul_fin_rank
  have hLA_rank : LA.rank = Fintype.card (Fin A.rank) := rank_left_factor_eq (by simp) hA
  have hLB_rank : LB.rank = Fintype.card (Fin B.rank) := rank_left_factor_eq (by simp) hB
  have hLA_inj : Function.Injective LA.mulVec :=
    (rank_eq_card_iff_mulVec_injective LA).mp hLA_rank
  have hLB_inj : Function.Injective LB.mulVec :=
    (rank_eq_card_iff_mulVec_injective LB).mp hLB_rank
  have hRA_surj : Function.Surjective RA.mulVec := by
    rw [← coe_mulVecLin, ← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun, ← Matrix.rank, ← rank_mul_eq_right_of_rank_eq_card LA RA hLA_rank,
      ← hA]
  have hRB_surj : Function.Surjective RB.mulVec := by
    rw [← coe_mulVecLin, ← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun, ← Matrix.rank, ← rank_mul_eq_right_of_rank_eq_card LB RB hLB_rank,
      ← hB]
  have hL_inj : Function.Injective (LA ⊗ₖ LB).mulVecLin :=
    mulVec_kronecker_injective hLA_inj hLB_inj
  have hR_surj : LinearMap.range (RA ⊗ₖ RB).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (mulVec_kronecker_surjective hRA_surj hRB_surj)
  have hAB : A ⊗ₖ B = (LA ⊗ₖ LB) * (RA ⊗ₖ RB) := by rw [← mul_kronecker_mul, ← hA, ← hB]
  rw [hAB, Matrix.rank, mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hR_surj,
    ← (LinearEquiv.ofInjective (LA ⊗ₖ LB).mulVecLin hL_inj).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end PaperLib.LinearAlgebra.Matrix

namespace Matrix

/-! ### 3. Kronecker sum calculus, tensor eigenvectors, and Sylvester vectorization -/

section KroneckerSumCalculus

/-- The summands `A ⊗ₖ 1` and `1 ⊗ₖ B` of `kroneckerSum A B` commute over any commutative semiring.
-/
theorem commute_kronecker_one_one_kronecker {R m n : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    Commute (A ⊗ₖ (1 : Matrix n n R)) ((1 : Matrix m m R) ⊗ₖ B) := by
  rw [Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]

/-- Trace of a Kronecker sum: `(kroneckerSum A B).trace = |n| • A.trace + |m| • B.trace`. -/
@[simp, grind =]
theorem trace_kroneckerSum {R m n : Type*} [Semiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B).trace = Fintype.card n • A.trace + Fintype.card m • B.trace := by
  rw [kroneckerSum_def, trace_add, trace_kronecker, trace_kronecker, trace_one, trace_one,
    ← (Nat.cast_commute (Fintype.card n) A.trace).eq, ← nsmul_eq_mul, ← nsmul_eq_mul]

/-- Transposing a Kronecker product transposes both factors. -/
@[simp, grind =]
theorem transpose_kronecker {α l m n p : Type*} [Mul α] (A : Matrix l m α) (B : Matrix n p α) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := (kroneckerMap_transpose _ A B).symm

/-- Transposing a Kronecker sum transposes both summand matrices. -/
@[simp, grind =]
theorem transpose_kroneckerSum {R m n : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) : (kroneckerSum A B)ᵀ = kroneckerSum Aᵀ Bᵀ := by
  rw [kroneckerSum_def, kroneckerSum_def, transpose_add, transpose_kronecker, transpose_kronecker,
    transpose_one, transpose_one]

/-- Conjugate-transposing a Kronecker sum over any star semiring conjugate-transposes both summands.
-/
@[simp, grind =]
theorem conjTranspose_kroneckerSum {R m n : Type*} [Semiring R] [StarRing R]
    [DecidableEq m] [DecidableEq n] (A : Matrix m m R) (B : Matrix n n R) :
    (kroneckerSum A B)ᴴ = kroneckerSum Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [kroneckerSum_apply, eq_comm, apply_ite star]

/-- The Kronecker sum of symmetric matrices is symmetric. -/
theorem IsSymm.kroneckerSum {R m n : Type*} [Semiring R] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsSymm) (hB : B.IsSymm) :
    (kroneckerSum A B).IsSymm := by rw [IsSymm, transpose_kroneckerSum, hA.eq, hB.eq]

/-- The Kronecker product of Hermitian matrices over a commutative star-mul magma is Hermitian. -/
theorem IsHermitian.kronecker {R m n : Type*} [CommMagma R] [StarMul R]
    {A : Matrix m m R} {B : Matrix n n R} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

/-- The Kronecker sum of Hermitian matrices over any star semiring is Hermitian. -/
theorem IsHermitian.kroneckerSum {R m n : Type*} [Semiring R] [StarRing R]
    [DecidableEq m] [DecidableEq n] {A : Matrix m m R} {B : Matrix n n R}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (kroneckerSum A B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kroneckerSum, hA.eq, hB.eq]

end KroneckerSumCalculus

end Matrix

namespace PaperLib.LinearAlgebra.Matrix

open _root_.Matrix

/-- Action of `A ⊗ₖ B` on a decomposable vector `ij ↦ u ij.1 * v ij.2`. -/
theorem kronecker_mulVec_mul {R l m p q : Type*} [CommSemiring R] [Fintype m] [Fintype q]
    (A : Matrix l m R) (B : Matrix p q R) (u : m → R) (v : q → R) :
    (A ⊗ₖ B) *ᵥ (fun ij ↦ u ij.1 * v ij.2) = fun ij ↦ (A *ᵥ u) ij.1 * (B *ᵥ v) ij.2 := by
  ext ⟨i, k⟩
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
    mul_mul_mul_comm (A i j) (B k r) (u j) (v r)

end PaperLib.LinearAlgebra.Matrix

namespace Matrix

section TensorEigenvectors
variable {R m n : Type*} [CommSemiring R]

/-- Action of `kroneckerSum A B` on a decomposable vector `ij ↦ u ij.1 * v ij.2`. -/
theorem kroneckerSum_mulVec_mul [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (u : m → R) (v : n → R) :
    kroneckerSum A B *ᵥ (fun ij ↦ u ij.1 * v ij.2) =
      fun ij ↦ (A *ᵥ u) ij.1 * v ij.2 + u ij.1 * (B *ᵥ v) ij.2 := by
  rw [kroneckerSum_def, add_mulVec, PaperLib.LinearAlgebra.Matrix.kronecker_mulVec_mul,
    PaperLib.LinearAlgebra.Matrix.kronecker_mulVec_mul, one_mulVec, one_mulVec]
  rfl

/-- Tensor eigenvector identity for `A ⊗ₖ B` with eigenvalue `a * b`. -/
theorem kronecker_mulVec_mul_of_mulVec_eq_smul [Fintype m] [Fintype n]
    {A : Matrix m m R} {B : Matrix n n R} {u : m → R} {v : n → R} {a b : R}
    (hA : A *ᵥ u = a • u) (hB : B *ᵥ v = b • v) :
    (A ⊗ₖ B) *ᵥ (fun ij ↦ u ij.1 * v ij.2) = (a * b) • fun ij ↦ u ij.1 * v ij.2 := by
  rw [PaperLib.LinearAlgebra.Matrix.kronecker_mulVec_mul, hA, hB]
  ext ij; simp [smul_eq_mul, mul_mul_mul_comm]

/-- Tensor eigenvector identity for `kroneckerSum A B` with eigenvalue `a + b`. -/
theorem kroneckerSum_mulVec_mul_of_mulVec_eq_smul
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix m m R} {B : Matrix n n R} {u : m → R} {v : n → R} {a b : R}
    (hA : A *ᵥ u = a • u) (hB : B *ᵥ v = b • v) :
    kroneckerSum A B *ᵥ (fun ij ↦ u ij.1 * v ij.2) = (a + b) • fun ij ↦ u ij.1 * v ij.2 := by
  rw [kroneckerSum_mulVec_mul, hA, hB]; ext ij; simp only [Pi.smul_apply, smul_eq_mul]; ring

end TensorEigenvectors

section SylvesterOperator

/-- Left multiplication by `A : Matrix l m R` as an `R`-linear map into `Matrix l n R`. -/
def mulLeftLinearMap (R n : Type*) {l m : Type*} [CommSemiring R] [Fintype m]
    (A : Matrix l m R) : Matrix m n R →ₗ[R] Matrix l n R where
  toFun X := A * X
  map_add' := Matrix.mul_add A
  map_smul' _ _ := by simp [Matrix.mul_smul]

/-- Right multiplication by `B : Matrix m n R` as an `R`-linear map into `Matrix l n R`. -/
def mulRightLinearMap (R l : Type*) {m n : Type*} [CommSemiring R] [Fintype m]
    (B : Matrix m n R) : Matrix l m R →ₗ[R] Matrix l n R where
  toFun X := X * B
  map_add' X Y := Matrix.add_mul X Y B
  map_smul' _ _ := by simp [Matrix.smul_mul]

/-- Applying `Matrix.mulLeftLinearMap R n A` to `X` yields `A * X`. -/
@[simp, grind =]
theorem mulLeftLinearMap_apply {R l m n : Type*} [CommSemiring R] [Fintype m]
    (A : Matrix l m R) (X : Matrix m n R) : mulLeftLinearMap R n A X = A * X := by rfl

/-- Applying `Matrix.mulRightLinearMap R l B` to `X` yields `X * B`. -/
@[simp, grind =]
theorem mulRightLinearMap_apply {R l m n : Type*} [CommSemiring R] [Fintype m]
    (B : Matrix m n R) (X : Matrix l m R) : mulRightLinearMap R l B X = X * B := by rfl

/-- The Sylvester linear operator `X ↦ A * X - X * B` on `Matrix m n R` over a commutative ring `R`.
-/
def sylvesterMap {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (B : Matrix n n R) : Matrix m n R →ₗ[R] Matrix m n R :=
  mulLeftLinearMap R n A - mulRightLinearMap R m B

/-- Definitional expansion of `Matrix.sylvesterMap`. -/
theorem sylvesterMap_def {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterMap A B = mulLeftLinearMap R n A - mulRightLinearMap R m B := by rfl

/-- Applying `Matrix.sylvesterMap A B` to `X` yields `A * X - X * B`. -/
@[simp, grind =]
theorem sylvesterMap_apply {m n R : Type*} [CommRing R] [Fintype m] [Fintype n]
    (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterMap A B X = A * X - X * B := by rfl

/-- The Sylvester operator `Matrix.sylvesterMap 0 0` is the zero linear map. -/
@[simp, grind =]
theorem sylvesterMap_zero_zero {m n R : Type*} [CommRing R] [Fintype m] [Fintype n] :
    sylvesterMap (0 : Matrix m m R) (0 : Matrix n n R) = 0 := by ext X i j; simp

/-- Column-stacking vectorization of `A * X + X * Bᵀ` equals multiplication by `kroneckerSum B A`.
-/
theorem vec_add_mul_transpose_eq_kroneckerSum_mulVec {m n R : Type*} [CommSemiring R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    (A * X + X * Bᵀ).vec = kroneckerSum B A *ᵥ X.vec := by
  have h1 : ((1 : Matrix n n R) ⊗ₖ A) *ᵥ X.vec = (A * X).vec := by
    rw [kronecker_mulVec_vec, transpose_one, Matrix.mul_one]
  have h2 : (B ⊗ₖ (1 : Matrix m m R)) *ᵥ X.vec = (X * Bᵀ).vec := by
    rw [kronecker_mulVec_vec, Matrix.one_mul]
  rw [kroneckerSum_def, add_mulVec, h2, h1, ← vec_add, add_comm]

/-- Vectorizing `sylvesterMap A B X = A * X - X * B` turns it into matrix-vector multiplication by
`1 ⊗ₖ A - Bᵀ ⊗ₖ 1`. -/
theorem vec_sylvesterMap {m n R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    (sylvesterMap A B X).vec = ((1 : Matrix n n R) ⊗ₖ A - Bᵀ ⊗ₖ (1 : Matrix m m R)) *ᵥ X.vec := by
  have h1 : ((1 : Matrix n n R) ⊗ₖ A) *ᵥ X.vec = (A * X).vec := by
    rw [kronecker_mulVec_vec, transpose_one, Matrix.mul_one]
  have h2 : (Bᵀ ⊗ₖ (1 : Matrix m m R)) *ᵥ X.vec = (X * B).vec := by
    rw [kronecker_mulVec_vec, Matrix.one_mul, transpose_transpose]
  rw [sub_mulVec, h1, h2, ← vec_sub, sylvesterMap_apply]

/-- Conjugating `Matrix.sylvesterMap A B` by `Matrix.vecLinearEquiv R m n` yields
`mulVecLin (1 ⊗ₖ A - Bᵀ ⊗ₖ 1)`. -/
theorem conj_vecLinearEquiv_sylvesterMap {m n R : Type*} [CommRing R]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix n n R) :
    (vecLinearEquiv R m n).conj (sylvesterMap A B) =
      ((1 : Matrix n n R) ⊗ₖ A - Bᵀ ⊗ₖ (1 : Matrix m m R)).mulVecLin := by
  apply LinearMap.ext; intro v
  rw [LinearEquiv.conj_apply_apply, coe_vecLinearEquiv, vec_sylvesterMap, mulVecLin_apply]; rfl

end SylvesterOperator

/-! ### 4. Polynomial Sylvester divided-difference operator and Sylvester–Rosenblum theorem -/

section SylvesterRosenblum

/-- Left multiplication by `A` and right multiplication by `B` commute on `Matrix m n R`. -/
theorem commute_mulLeftLinearMap_mulRightLinearMap {m n R : Type*} [CommSemiring R]
    [Fintype m] [Fintype n] (A : Matrix m m R) (B : Matrix n n R) :
    Commute (mulLeftLinearMap R n A) (mulRightLinearMap R m B) := by
  apply LinearMap.ext; intro X
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mulLeftLinearMap_apply, mulRightLinearMap_apply,
    mulRightLinearMap_apply, mulLeftLinearMap_apply, Matrix.mul_assoc]

/-- The `k`-th endomorphism power of left multiplication by `A` is left multiplication by `A ^ k`.
-/
theorem mulLeftLinearMap_pow {m n R : Type*} [CommSemiring R] [Fintype m] [DecidableEq m]
    (A : Matrix m m R) (k : ℕ) : mulLeftLinearMap R n A ^ k = mulLeftLinearMap R n (A ^ k) := by
  induction k with
  | zero => apply LinearMap.ext; intro X; simp
  | succ k ih =>
    apply LinearMap.ext; intro X
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih, mulLeftLinearMap_apply,
      mulLeftLinearMap_apply, mulLeftLinearMap_apply, Matrix.mul_assoc]

/-- The `k`-th endomorphism power of right multiplication by `B` is right multiplication by `B ^ k`.
-/
theorem mulRightLinearMap_pow {m n R : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (B : Matrix n n R) (k : ℕ) : mulRightLinearMap R m B ^ k = mulRightLinearMap R m (B ^ k) := by
  induction k with
  | zero => apply LinearMap.ext; intro X; simp
  | succ k ih =>
    apply LinearMap.ext; intro X
    rw [pow_succ', pow_succ, mul_apply_eq_comp, ih, mulRightLinearMap_apply,
      mulRightLinearMap_apply, mulRightLinearMap_apply, Matrix.mul_assoc]

section DivDiffSemiring
variable {m n R : Type*} [CommSemiring R] [Fintype m] [Fintype n]

/-- The polynomial Sylvester divided-difference operator associated to `p : Polynomial R`,
`A : Matrix m m R`, and `B : Matrix n n R`, summing
`p.coeff k • ∑ j ∈ Finset.range k, (mulLeftLinearMap R n A ^ j) ∘ₗ
(mulRightLinearMap R m B ^ (k - 1 - j))` over `k ∈ p.support`. -/
noncomputable def sylvesterDivDiff (p : Polynomial R) (A : Matrix m m R) (B : Matrix n n R) :
    Matrix m n R →ₗ[R] Matrix m n R :=
  ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k,
    (mulLeftLinearMap R n A ^ j) ∘ₗ (mulRightLinearMap R m B ^ (k - 1 - j))

/-- Definitional expansion of `Matrix.sylvesterDivDiff`. -/
theorem sylvesterDivDiff_def (p : Polynomial R) (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterDivDiff p A B =
      ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k,
        (mulLeftLinearMap R n A ^ j) ∘ₗ (mulRightLinearMap R m B ^ (k - 1 - j)) := by rfl

/-- Explicit matrix formula for `Matrix.sylvesterDivDiff p A B X`. -/
theorem sylvesterDivDiff_apply [DecidableEq m] [DecidableEq n]
    (p : Polynomial R) (A : Matrix m m R) (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterDivDiff p A B X =
      ∑ k ∈ p.support, p.coeff k • ∑ j ∈ Finset.range k, A ^ j * X * B ^ (k - 1 - j) := by
  simp only [sylvesterDivDiff_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    mulLeftLinearMap_pow, mulRightLinearMap_pow, mulLeftLinearMap_apply, mulRightLinearMap_apply,
    Matrix.mul_assoc]

/-- The Sylvester divided-difference operator of the zero polynomial is `0`. -/
@[simp, grind =]
theorem sylvesterDivDiff_zero (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterDivDiff (0 : Polynomial R) A B = 0 := by simp [sylvesterDivDiff_def]

/-- Divided-difference operator of a monomial `Polynomial.monomial k r`. -/
theorem sylvesterDivDiff_monomial (k : ℕ) (r : R) (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterDivDiff (Polynomial.monomial k r) A B =
      r • ∑ j ∈ Finset.range k,
        (mulLeftLinearMap R n A ^ j) ∘ₗ (mulRightLinearMap R m B ^ (k - 1 - j)) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [sylvesterDivDiff_def, Polynomial.support_monomial k hr, Finset.sum_singleton,
      Polynomial.coeff_monomial_same]

/-- The Sylvester divided-difference operator of a constant polynomial `Polynomial.C r` is `0`. -/
@[simp, grind =]
theorem sylvesterDivDiff_C (r : R) (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterDivDiff (Polynomial.C r) A B = 0 := by
  rw [← Polynomial.monomial_zero_left, sylvesterDivDiff_monomial, Finset.range_zero,
    Finset.sum_empty, smul_zero]

/-- The Sylvester divided-difference operator of `Polynomial.X` is `LinearMap.id`. -/
@[simp, grind =]
theorem sylvesterDivDiff_X (A : Matrix m m R) (B : Matrix n n R) :
    sylvesterDivDiff Polynomial.X A B = LinearMap.id := by
  rw [← Polynomial.monomial_one_one_eq_X, sylvesterDivDiff_monomial, one_smul, Finset.sum_range_one]
  simp only [pow_zero, Nat.sub_self]; rfl

end DivDiffSemiring

section TelescopingAndEquiv
variable {m n R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma sum_support_coeff_smul_pow_eq_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Polynomial R) (M : Matrix ι ι R) :
    ∑ k ∈ p.support, p.coeff k • M ^ k = Polynomial.aeval M p := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

private lemma sum_support_end_sub_eq (p : Polynomial R) (A : Matrix m m R) (B : Matrix n n R) :
    (∑ k ∈ p.support, p.coeff k • (mulLeftLinearMap R n A ^ k - mulRightLinearMap R m B ^ k)) =
      mulLeftLinearMap R n (Polynomial.aeval A p) -
        mulRightLinearMap R m (Polynomial.aeval B p) := by
  apply LinearMap.ext; intro X
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    mulLeftLinearMap_pow, mulRightLinearMap_pow, mulLeftLinearMap_apply, mulRightLinearMap_apply,
    smul_sub, Finset.sum_sub_distrib]
  have hL : ∑ k ∈ p.support, p.coeff k • (A ^ k * X) = Polynomial.aeval A p * X := by
    simp_rw [← Matrix.smul_mul, ← Matrix.sum_mul, sum_support_coeff_smul_pow_eq_aeval]
  have hR : ∑ k ∈ p.support, p.coeff k • (X * B ^ k) = X * Polynomial.aeval B p := by
    simp_rw [← Matrix.mul_smul, ← Matrix.mul_sum, sum_support_coeff_smul_pow_eq_aeval]
  rw [hL, hR]

/-- Operator-level left telescoping identity:
`sylvesterMap A B ∘ₗ sylvesterDivDiff p A B = L_{p(A)} - R_{p(B)}`. -/
theorem sylvesterMap_comp_sylvesterDivDiff (p : Polynomial R) (A : Matrix m m R)
    (B : Matrix n n R) :
    sylvesterMap A B ∘ₗ sylvesterDivDiff p A B =
      mulLeftLinearMap R n (Polynomial.aeval A p) -
        mulRightLinearMap R m (Polynomial.aeval B p) := by
  have hcomm := commute_mulLeftLinearMap_mulRightLinearMap A B
  change (mulLeftLinearMap R n A - mulRightLinearMap R m B) * sylvesterDivDiff p A B = _
  rw [sylvesterDivDiff_def, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_support_end_sub_eq p A B)
  rw [mul_smul_comm]; exact congr_arg (p.coeff k • ·) (hcomm.mul_geom_sum₂ k)

/-- Operator-level right telescoping identity:
`sylvesterDivDiff p A B ∘ₗ sylvesterMap A B = L_{p(A)} - R_{p(B)}`. -/
theorem sylvesterDivDiff_comp_sylvesterMap (p : Polynomial R) (A : Matrix m m R)
    (B : Matrix n n R) :
    sylvesterDivDiff p A B ∘ₗ sylvesterMap A B =
      mulLeftLinearMap R n (Polynomial.aeval A p) -
        mulRightLinearMap R m (Polynomial.aeval B p) := by
  have hcomm := commute_mulLeftLinearMap_mulRightLinearMap A B
  change sylvesterDivDiff p A B * (mulLeftLinearMap R n A - mulRightLinearMap R m B) = _
  rw [sylvesterDivDiff_def, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (sum_support_end_sub_eq p A B)
  rw [smul_mul_assoc]; exact congr_arg (p.coeff k • ·) (hcomm.geom_sum₂_mul k)

/-- **Left polynomial Sylvester divided-difference identity**: applying `sylvesterMap A B` after
`sylvesterDivDiff p A B` yields `p(A) * X - X * p(B)`. -/
theorem sylvesterMap_sylvesterDivDiff_apply (p : Polynomial R) (A : Matrix m m R)
    (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterMap A B (sylvesterDivDiff p A B X) =
      Polynomial.aeval A p * X - X * Polynomial.aeval B p := by
  simpa using LinearMap.congr_fun (sylvesterMap_comp_sylvesterDivDiff p A B) X

/-- **Right polynomial Sylvester divided-difference identity**: applying `sylvesterDivDiff p A B`
after `sylvesterMap A B` yields `p(A) * X - X * p(B)`. -/
theorem sylvesterDivDiff_sylvesterMap_apply (p : Polynomial R) (A : Matrix m m R)
    (B : Matrix n n R) (X : Matrix m n R) :
    sylvesterDivDiff p A B (sylvesterMap A B X) =
      Polynomial.aeval A p * X - X * Polynomial.aeval B p := by
  simpa using LinearMap.congr_fun (sylvesterDivDiff_comp_sylvesterMap p A B) X

private lemma commute_self_aeval (p : Polynomial R) (A : Matrix m m R) :
    Commute A (Polynomial.aeval A p) := by
  rw [Commute, SemiconjBy, ← sum_support_coeff_smul_pow_eq_aeval, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, ((Commute.refl A).pow_right k).eq]

private lemma commute_self_aeval_inv {p : Polynomial R} {A : Matrix m m R}
    (hu : IsUnit (Polynomial.aeval A p)) : Commute A (Polynomial.aeval A p)⁻¹ := by
  have hdet : IsUnit (Polynomial.aeval A p).det := (isUnit_iff_isUnit_det _).mp hu
  have hcomm : A * Polynomial.aeval A p = Polynomial.aeval A p * A := (commute_self_aeval p A).eq
  rw [Commute, SemiconjBy]
  calc
    A * (Polynomial.aeval A p)⁻¹
      = (Polynomial.aeval A p)⁻¹ * Polynomial.aeval A p * (A * (Polynomial.aeval A p)⁻¹) := by
          rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
    _ = (Polynomial.aeval A p)⁻¹ * (Polynomial.aeval A p * A) * (Polynomial.aeval A p)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (Polynomial.aeval A p)⁻¹ * A * (Polynomial.aeval A p * (Polynomial.aeval A p)⁻¹) := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
    _ = (Polynomial.aeval A p)⁻¹ * A := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- **Explicit Sylvester linear equivalence** from a polynomial `p` annihilating `B` such that
`p(A)` is invertible in `Matrix m m R`, with inverse
`Y ↦ (Polynomial.aeval A p)⁻¹ * sylvesterDivDiff p A B Y`. -/
noncomputable def sylvesterLinearEquiv (A : Matrix m m R) (B : Matrix n n R) {p : Polynomial R}
    (hp : Polynomial.aeval B p = 0) (hu : IsUnit (Polynomial.aeval A p)) :
    Matrix m n R ≃ₗ[R] Matrix m n R :=
  LinearEquiv.ofLinearMap (sylvesterMap A B)
    (mulLeftLinearMap R n (Polynomial.aeval A p)⁻¹ ∘ₗ sylvesterDivDiff p A B)
    (by
      apply LinearMap.ext; intro Y
      have hdet : IsUnit (Polynomial.aeval A p).det := (isUnit_iff_isUnit_det _).mp hu
      have hcomm : A * (Polynomial.aeval A p)⁻¹ = (Polynomial.aeval A p)⁻¹ * A :=
        (commute_self_aeval_inv hu).eq
      simp only [LinearMap.comp_apply, mulLeftLinearMap_apply, LinearMap.id_apply]
      rw [sylvesterMap_apply, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_sub, ← sylvesterMap_apply, sylvesterMap_sylvesterDivDiff_apply, hp,
        Matrix.mul_zero, sub_zero, ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul])
    (by
      apply LinearMap.ext; intro X
      have hdet : IsUnit (Polynomial.aeval A p).det := (isUnit_iff_isUnit_det _).mp hu
      simp only [LinearMap.comp_apply, mulLeftLinearMap_apply, LinearMap.id_apply]
      rw [sylvesterDivDiff_sylvesterMap_apply, hp, Matrix.mul_zero, sub_zero, ← Matrix.mul_assoc,
        nonsing_inv_mul _ hdet, Matrix.one_mul])

/-- Underlying linear map of `Matrix.sylvesterLinearEquiv`. -/
theorem sylvesterLinearEquiv_def (A : Matrix m m R) (B : Matrix n n R) {p : Polynomial R}
    (hp : Polynomial.aeval B p = 0) (hu : IsUnit (Polynomial.aeval A p)) :
    (sylvesterLinearEquiv A B hp hu).toLinearMap = sylvesterMap A B := by rfl

/-- Forward evaluation of `Matrix.sylvesterLinearEquiv` sends `X` to `A * X - X * B`. -/
@[simp, grind =]
theorem sylvesterLinearEquiv_apply (A : Matrix m m R) (B : Matrix n n R) {p : Polynomial R}
    (hp : Polynomial.aeval B p = 0) (hu : IsUnit (Polynomial.aeval A p)) (X : Matrix m n R) :
    sylvesterLinearEquiv A B hp hu X = A * X - X * B := by rfl

/-- Inverse evaluation of `Matrix.sylvesterLinearEquiv` sends `Y` to
`(Polynomial.aeval A p)⁻¹ * sylvesterDivDiff p A B Y`. -/
@[simp, grind =]
theorem sylvesterLinearEquiv_symm_apply (A : Matrix m m R) (B : Matrix n n R) {p : Polynomial R}
    (hp : Polynomial.aeval B p = 0) (hu : IsUnit (Polynomial.aeval A p)) (Y : Matrix m n R) :
    (sylvesterLinearEquiv A B hp hu).symm Y =
      (Polynomial.aeval A p)⁻¹ * sylvesterDivDiff p A B Y := by rfl

/-- If `p, q : Polynomial R` are coprime and `q(A) = 0`, then `p(A)` is a unit in `Matrix m m R`. -/
theorem isUnit_aeval_of_isCoprime_of_aeval_eq_zero {p q : Polynomial R} (hcop : IsCoprime p q)
    {A : Matrix m m R} (hq : Polynomial.aeval A q = 0) : IsUnit (Polynomial.aeval A p) := by
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : p * u + v * q = 1 := by rw [mul_comm p u]; exact huv
  refine ⟨⟨Polynomial.aeval A p, Polynomial.aeval A u, ?_, ?_⟩, rfl⟩
  · simpa [map_add, map_mul, hq] using congr_arg (Polynomial.aeval A) huv'
  · simpa [map_add, map_mul, hq] using congr_arg (Polynomial.aeval A) huv

/-- **Coprime-annihilator Sylvester equivalence**: if `IsCoprime p q` in `Polynomial R` with
`p(B) = 0` and `q(A) = 0`, then `Matrix.sylvesterMap A B` is an `R`-linear automorphism of
`Matrix m n R`. -/
noncomputable def sylvesterEquivOfIsCoprimeAeval (A : Matrix m m R) (B : Matrix n n R)
    {p q : Polynomial R} (hcop : IsCoprime p q) (hp : Polynomial.aeval B p = 0)
    (hq : Polynomial.aeval A q = 0) : Matrix m n R ≃ₗ[R] Matrix m n R :=
  sylvesterLinearEquiv A B hp (isUnit_aeval_of_isCoprime_of_aeval_eq_zero hcop hq)

/-- Definitional expansion of `Matrix.sylvesterEquivOfIsCoprimeAeval`. -/
theorem sylvesterEquivOfIsCoprimeAeval_def (A : Matrix m m R) (B : Matrix n n R)
    {p q : Polynomial R} (hcop : IsCoprime p q) (hp : Polynomial.aeval B p = 0)
    (hq : Polynomial.aeval A q = 0) :
    sylvesterEquivOfIsCoprimeAeval A B hcop hp hq =
      sylvesterLinearEquiv A B hp (isUnit_aeval_of_isCoprime_of_aeval_eq_zero hcop hq) := by rfl

/-- Forward evaluation of `Matrix.sylvesterEquivOfIsCoprimeAeval` sends `X` to `A * X - X * B`. -/
@[simp, grind =]
theorem sylvesterEquivOfIsCoprimeAeval_apply (A : Matrix m m R) (B : Matrix n n R)
    {p q : Polynomial R} (hcop : IsCoprime p q) (hp : Polynomial.aeval B p = 0)
    (hq : Polynomial.aeval A q = 0) (X : Matrix m n R) :
    sylvesterEquivOfIsCoprimeAeval A B hcop hp hq X = A * X - X * B := by rfl

/-- Inverse evaluation of `Matrix.sylvesterEquivOfIsCoprimeAeval` sends `Y` to
`(Polynomial.aeval A p)⁻¹ * sylvesterDivDiff p A B Y`. -/
@[simp, grind =]
theorem sylvesterEquivOfIsCoprimeAeval_symm_apply (A : Matrix m m R) (B : Matrix n n R)
    {p q : Polynomial R} (hcop : IsCoprime p q) (hp : Polynomial.aeval B p = 0)
    (hq : Polynomial.aeval A q = 0) (Y : Matrix m n R) :
    (sylvesterEquivOfIsCoprimeAeval A B hcop hp hq).symm Y =
      (Polynomial.aeval A p)⁻¹ * sylvesterDivDiff p A B Y := by rfl

/-- **Sylvester–Rosenblum characteristic-polynomial equivalence** over any commutative ring `R`: if
`A.charpoly` and `B.charpoly` are coprime in `Polynomial R`, then `Matrix.sylvesterMap A B` is an
`R`-linear isomorphism `Matrix m n R ≃ₗ[R] Matrix m n R`. -/
noncomputable def sylvesterEquivOfIsCoprimeCharpoly (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly B.charpoly) : Matrix m n R ≃ₗ[R] Matrix m n R :=
  sylvesterEquivOfIsCoprimeAeval A B hcop.symm B.aeval_self_charpoly A.aeval_self_charpoly

/-- Definitional expansion of `Matrix.sylvesterEquivOfIsCoprimeCharpoly`. -/
theorem sylvesterEquivOfIsCoprimeCharpoly_def (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly B.charpoly) :
    sylvesterEquivOfIsCoprimeCharpoly A B hcop =
      sylvesterEquivOfIsCoprimeAeval A B hcop.symm B.aeval_self_charpoly A.aeval_self_charpoly := by
  rfl

/-- Forward evaluation of `Matrix.sylvesterEquivOfIsCoprimeCharpoly` sends `X` to
`A * X - X * B`. -/
@[simp, grind =]
theorem sylvesterEquivOfIsCoprimeCharpoly_apply (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly B.charpoly) (X : Matrix m n R) :
    sylvesterEquivOfIsCoprimeCharpoly A B hcop X = A * X - X * B := by rfl

/-- Inverse evaluation of `Matrix.sylvesterEquivOfIsCoprimeCharpoly` sends `Y` to
`(Polynomial.aeval A B.charpoly)⁻¹ * sylvesterDivDiff B.charpoly A B Y`. -/
@[simp, grind =]
theorem sylvesterEquivOfIsCoprimeCharpoly_symm_apply (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly B.charpoly) (Y : Matrix m n R) :
    (sylvesterEquivOfIsCoprimeCharpoly A B hcop).symm Y =
      (Polynomial.aeval A B.charpoly)⁻¹ * sylvesterDivDiff B.charpoly A B Y := by rfl

/-- Over any commutative ring `R`, `IsCoprime A.charpoly B.charpoly` implies that
`Matrix.sylvesterMap A B` is bijective. -/
theorem bijective_sylvesterMap_of_isCoprime_charpoly (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly B.charpoly) : Function.Bijective (sylvesterMap A B) :=
  (sylvesterEquivOfIsCoprimeCharpoly A B hcop).bijective

/-- **Sylvester–Rosenblum unique solvability theorem**: over any commutative ring `R`, if
`IsCoprime A.charpoly B.charpoly`, then for every `C : Matrix m n R` there exists a unique matrix
`X : Matrix m n R` solving `A * X - X * B = C`. -/
theorem existsUnique_sylvester_of_isCoprime_charpoly (A : Matrix m m R) (B : Matrix n n R)
    (hcop : IsCoprime A.charpoly B.charpoly) (C : Matrix m n R) :
    ∃! X : Matrix m n R, A * X - X * B = C := by
  simpa only [← sylvesterMap_apply] using
    (bijective_sylvesterMap_of_isCoprime_charpoly A B hcop).existsUnique C

end TelescopingAndEquiv
end SylvesterRosenblum

/-! ### 5. Nontrivial concrete witnesses on `Fin 2` -/

section Witnesses

section CommRing
variable (R : Type*) [CommRing R]

/-- On `Fin 2` over any commutative ring `R`, the characteristic polynomials `(X - 1) ^ 2` of `1`
and `X ^ 2` of `0` are coprime in `Polynomial R`. -/
theorem isCoprime_charpoly_one_zero_fin_two :
    IsCoprime (1 : Matrix (Fin 2) (Fin 2) R).charpoly
      (0 : Matrix (Fin 2) (Fin 2) R).charpoly := by
  rw [charpoly_one, charpoly_zero, Fintype.card_fin]
  exact ⟨2 * Polynomial.X + 1, 3 - 2 * Polynomial.X, by ring⟩

/-- Positive Sylvester witness on `Fin 2`: `sylvesterMap 1 0` is bijective on
`Matrix (Fin 2) (Fin 2) R`. -/
theorem bijective_sylvesterMap_one_zero_fin_two :
    Function.Bijective
      (sylvesterMap (1 : Matrix (Fin 2) (Fin 2) R) (0 : Matrix (Fin 2) (Fin 2) R)) :=
  bijective_sylvesterMap_of_isCoprime_charpoly 1 0 (isCoprime_charpoly_one_zero_fin_two R)

/-- For any finite decidable index type `m`, `sylvesterMap 1 1` vanishes identically. -/
@[simp, grind =]
theorem sylvesterMap_one_one {m : Type*} [Fintype m] [DecidableEq m] :
    sylvesterMap (1 : Matrix m m R) (1 : Matrix m m R) = 0 := by ext X i j; simp

end CommRing

section NontrivialCommRing
variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Negative coprimality witness on `Fin 2`: over any nontrivial commutative ring `R`, the
characteristic polynomial of `(1 : Matrix (Fin 2) (Fin 2) R)` is not coprime to itself. -/
theorem not_isCoprime_charpoly_one_one_fin_two :
    ¬ IsCoprime (1 : Matrix (Fin 2) (Fin 2) R).charpoly
      (1 : Matrix (Fin 2) (Fin 2) R).charpoly := by
  rw [charpoly_one, Fintype.card_fin]
  rintro ⟨u, v, huv⟩
  have heval := congr_arg (Polynomial.eval (1 : R)) huv
  simp at heval

/-- Negative injectivity witness on `Fin 2`: over any nontrivial commutative ring `R`,
`sylvesterMap 1 1` on `Matrix (Fin 2) (Fin 2) R` is not injective. -/
theorem not_injective_sylvesterMap_one_one_fin_two :
    ¬ Function.Injective
      (sylvesterMap (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 2) (Fin 2) R)) := by
  intro hinj
  have h01 : (0 : Matrix (Fin 2) (Fin 2) R) = 1 := hinj (by simp)
  have hval : (0 : R) = 1 := by simpa using congr_fun₂ h01 (0 : Fin 2) (0 : Fin 2)
  exact zero_ne_one hval

/-- Negative surjectivity witness on `Fin 2`: over any nontrivial commutative ring `R`,
`sylvesterMap 1 1` on `Matrix (Fin 2) (Fin 2) R` is not surjective. -/
theorem not_surjective_sylvesterMap_one_one_fin_two :
    ¬ Function.Surjective
      (sylvesterMap (1 : Matrix (Fin 2) (Fin 2) R) (1 : Matrix (Fin 2) (Fin 2) R)) := by
  rintro hsurj
  obtain ⟨X, hX⟩ := hsurj (1 : Matrix (Fin 2) (Fin 2) R)
  have hval : (0 : R) = 1 := by simpa using congr_fun₂ hX (0 : Fin 2) (0 : Fin 2)
  exact zero_ne_one hval

/-- Combined positive and negative non-vacuity and sharpness witnesses for the Sylvester–Rosenblum
criterion on `Matrix (Fin 2) (Fin 2) R` over any nontrivial commutative ring `R`. -/
theorem exists_sylvesterMap_fin_two_witnesses :
    (∃ A B : Matrix (Fin 2) (Fin 2) R,
      Nontrivial (Matrix (Fin 2) (Fin 2) R) ∧
        IsCoprime A.charpoly B.charpoly ∧ Function.Bijective (sylvesterMap A B)) ∧
    (∃ A B : Matrix (Fin 2) (Fin 2) R,
      ¬ IsCoprime A.charpoly B.charpoly ∧
        ¬ Function.Injective (sylvesterMap A B) ∧
        ¬ Function.Surjective (sylvesterMap A B)) := by
  have hnt : Nontrivial (Matrix (Fin 2) (Fin 2) R) := ⟨⟨0, 1, fun h ↦ by
    have hval : (0 : R) = 1 := by simpa using congr_fun₂ h (0 : Fin 2) (0 : Fin 2)
    exact zero_ne_one hval⟩⟩
  exact ⟨⟨1, 0, hnt, isCoprime_charpoly_one_zero_fin_two R,
      bijective_sylvesterMap_one_zero_fin_two R⟩,
    ⟨1, 1, not_isCoprime_charpoly_one_one_fin_two R,
      not_injective_sylvesterMap_one_one_fin_two R,
      not_surjective_sylvesterMap_one_one_fin_two R⟩⟩

end NontrivialCommRing

/-- Concrete rank-multiplicativity witness on `Fin 2` over any field `K`: the Kronecker product of
the rank-`1` matrix unit `single 0 0 1` with the rank-`2` identity matrix `1` has rank `2`. -/
theorem rank_kronecker_single_fin_two (K : Type*) [Field K] :
    (single (0 : Fin 2) (0 : Fin 2) (1 : K) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) K)).rank = 2 := by
  have hsingle : (single (0 : Fin 2) (0 : Fin 2) (1 : K)).rank = 1 := by
    apply le_antisymm
    · rw [rank_le_iff_exists_eq_mul]
      refine ⟨Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then 1 else 0,
        Matrix.of fun (_ : Fin 1) j ↦ if j = 0 then 1 else 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
    · rw [Nat.one_le_iff_ne_zero, ne_eq, Matrix.rank, Submodule.finrank_eq_zero,
        LinearMap.range_eq_bot]
      intro h0
      have hv := congr_fun (LinearMap.congr_fun h0 (Pi.single 0 1)) 0
      simp [mulVec, dotProduct] at hv
  rw [PaperLib.LinearAlgebra.Matrix.rank_kronecker, hsingle, rank_one, Fintype.card_fin, one_mul]

end Witnesses

end Matrix
