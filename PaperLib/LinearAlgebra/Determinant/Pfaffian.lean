module

public import PaperLib.LinearAlgebra.Alternating.DividedPower
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.Matrix.Alternating

import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Alternating matrices, the universal divided-power Pfaffian, and Cayley's identity

Over commutative rings in which `2` may be a zero divisor (such as `ZMod 2`), skew-symmetry
`Mᵀ = -M` is strictly weaker than the alternating condition `Matrix.IsAlternating M`
(`Mᵀ = -M ∧ ∀ i, M i i = 0`), which characterizes `(Matrix.toBilin' M).IsAlt` universally.
Evaluating the `m`-th characteristic-free divided exterior power `AlternatingMap.dividedPow` of the
associated `2`-form `hM.toAlternatingMap` on the standard basis defines the Pfaffian
`hM.pfaffian : R` of any `2m × 2m` alternating matrix without dividing by `m!` or `2^m`, yielding
Laplace-like row expansion, congruence equivariance `Pf(Pᵀ M P) = det(P) · Pf(M)`, block-diagonal
multiplicativity, Cayley's identity `Pf(M)² = det M`, and odd-dimensional vanishing.

## Main declarations

* `Matrix.IsAlternating`, `Matrix.isAlternating_def`, `Matrix.isAlternating_iff`: alternating
  square matrix predicate `Mᵀ = -M ∧ ∀ i, M i i = 0`, closed under `0`, `-`, `+`, `-`, `•`,
  principal `submatrix`, `reindex`, `fromBlocks`, additive maps, `RingHom.mapMatrix`, and matrix
  congruence `Pᵀ * M * P` (`Matrix.IsAlternating.congr`, `Matrix.IsAlternating.conjTranspose_mul`).
* `Matrix.IsAlternating.isAlt_toBilin'`, `Matrix.isAlternating_iff_isAlt_toBilin'`,
  `Matrix.isAlternating_ofStrictUpper`, `Matrix.isAlternating_iff_transpose_eq_neg`: equivalence
  with `(Matrix.toBilin' M).IsAlt`, strict-upper parameterization, and `2`-torsion-free comparison
  with skew-symmetry, accompanied by `[Nontrivial]` and `ZMod 2` separation witnesses.
* `Matrix.IsAlternating.toAlternatingMap`, `Matrix.IsAlternating.toAlternatingMap_def`,
  `Matrix.IsAlternating.toAlternatingMap_apply`: canonical alternating `2`-form
  `u, v ↦ u ⬝ᵥ M *ᵥ v` associated to an alternating matrix on `I → R`.
* `Matrix.IsAlternating.pfaffian`, `Matrix.IsAlternating.pfaffian_def`,
  `Matrix.IsAlternating.pfaffian_zero`, `Matrix.IsAlternating.pfaffian_one`,
  `Matrix.IsAlternating.pfaffian_two`, `Matrix.IsAlternating.pfaffian_smul`,
  `Matrix.IsAlternating.map_pfaffian`, `Matrix.IsAlternating.pfaffian_ringHom_mapMatrix`:
  characteristic-free divided-power Pfaffian, low-degree evaluations, homogeneity, and base change.
* `Matrix.IsAlternating.pfaffian_succ`: Laplace-like first-row recursive expansion of the Pfaffian
  of a `2(m + 1) × 2(m + 1)` alternating matrix along deleted rows and columns `0` and `k + 1`.
* `Matrix.IsAlternating.pfaffian_congr`, `Matrix.IsAlternating.pfaffian_conjTranspose_mul`,
  `Matrix.IsAlternating.pfaffian_neg`, `Matrix.IsAlternating.pfaffian_transpose`: congruence
  equivariance `Pf(Pᵀ M P) = det P · Pf(M)` and transpose/negation sign `(-1)^m`.
* `Matrix.symplecticBlockDiag`, `Matrix.symplecticBlockDiag_def`,
  `Matrix.symplecticBlockDiag_apply`, `Matrix.isAlternating_symplecticBlockDiag`,
  `Matrix.det_symplecticBlockDiag`, `Matrix.pfaffian_symplecticBlockDiag`: standard `2m × 2m`
  block-diagonal symplectic matrix with `2 × 2` diagonal blocks `[0, 1; -1, 0]`, Pfaffian `1`, and
  determinant `1`.
* `Matrix.blockDiagEven`, `Matrix.blockDiagEven_def`, `Matrix.blockDiagEven_apply`,
  `Matrix.IsAlternating.blockDiagEven`, `Matrix.IsAlternating.pfaffian_blockDiagEven`:
  multiplicativity `Pf(M₁ ⊕ M₂) = Pf(M₁) · Pf(M₂)` across block-diagonal direct sums.
* `Matrix.IsAlternating.pfaffian_sq_eq_det`, `Matrix.IsAlternating.isSquare_det_of_even`,
  `Matrix.IsAlternating.det_eq_zero_of_odd`,
  `PaperLib.Matrix.det_eq_zero_of_transpose_eq_neg_of_odd`,
  `Matrix.exists_pfaffian_ne_zero`, `Matrix.exists_ne_zero_isAlternating_pfaffian_eq_zero`:
  Cayley's theorem `Pf(M)² = det M`, even-dimensional squareness of `det M`, odd-dimensional
  vanishing `det M = 0` over every commutative ring, and universal `[Nontrivial]` positive and
  degenerate-vanishing Pfaffian witnesses.
-/

public section

open AlternatingMap

section WedgeOneLeft

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [CommRing A] [Algebra R A]

private theorem wedge_one_left_apply :
    ∀ (l : ℕ) (α : M [⋀^Fin 1]→ₗ[R] A) (ψ : M [⋀^Fin l]→ₗ[R] A) (v : Fin (1 + l) → M),
      wedge α ψ v =
        ∑ k : Fin (l + 1), (-1 : A) ^ (k : ℕ) * α ![v (Fin.cast (Nat.add_comm l 1) k)] *
          ψ (fun j : Fin l ↦ v (Fin.cast (Nat.add_comm l 1) (k.succAbove j)))
  | 0, α, ψ, v => by
    rw [wedge_zero_deg_right_apply, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
    · exact congrArg ψ (Subsingleton.elim _ _)
  | l + 1, α, ψ, v => by
    have hv : v = Matrix.vecCons (v 0) (fun i : Fin (1 + l) ↦ v i.succ) := by
      ext i; cases i using Fin.cases <;> rfl
    have h := congr($(curryLeft_wedge (k := 0) (l := l) α ψ (v 0)) (fun i : Fin (1 + l) ↦ v i.succ))
    simp only [curryLeft_apply_apply, ← hv, add_apply, domDomCongr_apply,
      wedge_zero_deg_left_apply, zero_add, pow_one, neg_one_smul, neg_apply] at h
    rw [h, wedge_one_left_apply l α (ψ.curryLeft (v 0)), Fin.sum_univ_succ (n := l + 1)]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
    congr 1
    · congr 1
      · exact congrArg α (funext fun i ↦ by fin_cases i; rfl)
      · exact congrArg ψ (funext fun j ↦ congrArg v (Fin.ext (by simp)))
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hα : α ![v (Fin.cast (Nat.add_comm l 1) k).succ] =
          α ![v (Fin.cast (Nat.add_comm (l + 1) 1) k.succ)] :=
        congrArg α (funext fun i ↦ by fin_cases i; exact congrArg v (Fin.ext (by simp)))
      have hψ :
          (ψ.curryLeft (v 0)) (fun j ↦ v (Fin.cast (Nat.add_comm l 1) (k.succAbove j)).succ) =
            ψ (fun j ↦ v (Fin.cast (Nat.add_comm (l + 1) 1) (k.succ.succAbove j))) := by
        rw [curryLeft_apply_apply]
        refine congrArg ψ (funext fun j ↦ ?_)
        cases j using Fin.cases with
        | zero => exact rfl
        | succ j => exact congrArg v (Fin.ext (by simp [Fin.succ_succAbove_succ]))
      rw [hα, hψ, pow_succ]
      ring

end WedgeOneLeft

namespace Matrix

/-! ### Alternating square matrices and closure properties -/

section AddGroup

variable {I J R S : Type*} [AddGroup R] [AddGroup S]

/-- A square matrix `M : Matrix I I R` is *alternating* if it is skew-symmetric (`Mᵀ = -M`) and
all of its diagonal entries vanish (`∀ i, M i i = 0`). -/
def IsAlternating (M : Matrix I I R) : Prop :=
  Mᵀ = -M ∧ ∀ i, M i i = 0

/-- Definitional unfolding of `Matrix.IsAlternating`. -/
theorem isAlternating_def (M : Matrix I I R) : M.IsAlternating = (Mᵀ = -M ∧ ∀ i, M i i = 0) := by
  rfl

/-- Pointwise and transpose characterization of `Matrix.IsAlternating`: `M.IsAlternating` iff
`Mᵀ = -M` and `∀ i, M i i = 0`. -/
@[grind =]
theorem isAlternating_iff {M : Matrix I I R} :
    M.IsAlternating ↔ Mᵀ = -M ∧ ∀ i, M i i = 0 := Iff.rfl

/-- An alternating matrix equals the negative of its transpose. -/
theorem IsAlternating.transpose_eq_neg {M : Matrix I I R} (hM : M.IsAlternating) :
    Mᵀ = -M := hM.1

/-- Every diagonal entry of an alternating matrix vanishes. -/
theorem IsAlternating.diag_eq_zero {M : Matrix I I R} (hM : M.IsAlternating) (i : I) :
    M i i = 0 := hM.2 i

/-- Off-diagonal antisymmetry `M j i = -M i j` for an alternating matrix `M`. -/
theorem IsAlternating.apply_symm {M : Matrix I I R} (hM : M.IsAlternating) (i j : I) :
    M j i = -M i j := by
  simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hM.1 i) j

/-- The zero matrix is alternating. -/
theorem isAlternating_zero : (0 : Matrix I I R).IsAlternating := ⟨by simp, fun _ ↦ rfl⟩

/-- Negating an alternating matrix preserves `Matrix.IsAlternating`. -/
theorem IsAlternating.neg {M : Matrix I I R} (hM : M.IsAlternating) : (-M).IsAlternating :=
  ⟨by rw [transpose_neg, hM.1, neg_neg], fun i ↦ by simp [hM.2 i]⟩

/-- Negation equivalence for `Matrix.IsAlternating`. -/
theorem isAlternating_neg {M : Matrix I I R} : (-M).IsAlternating ↔ M.IsAlternating :=
  ⟨fun h ↦ neg_neg M ▸ h.neg, IsAlternating.neg⟩

/-- Transposing an alternating matrix preserves `Matrix.IsAlternating`. -/
theorem IsAlternating.transpose {M : Matrix I I R} (hM : M.IsAlternating) : Mᵀ.IsAlternating := by
  rw [hM.1]; exact hM.neg

/-- Transpose equivalence for `Matrix.IsAlternating`. -/
theorem isAlternating_transpose {M : Matrix I I R} : Mᵀ.IsAlternating ↔ M.IsAlternating :=
  ⟨fun h ↦ transpose_transpose M ▸ h.transpose, IsAlternating.transpose⟩

/-- Principal submatrices of an alternating matrix along `f : J → I` are alternating. -/
theorem IsAlternating.submatrix {M : Matrix I I R} (hM : M.IsAlternating) (f : J → I) :
    (M.submatrix f f).IsAlternating :=
  ⟨by ext i j; rw [transpose_apply, submatrix_apply, Matrix.neg_apply, submatrix_apply,
      hM.apply_symm],
    fun i ↦ hM.2 (f i)⟩

/-- Reindexing both rows and columns along `e : I ≃ J` preserves `Matrix.IsAlternating`. -/
theorem IsAlternating.reindex {M : Matrix I I R} (hM : M.IsAlternating) (e : I ≃ J) :
    (Matrix.reindex e e M).IsAlternating :=
  hM.submatrix e.symm

/-- Reindexing equivalence for `Matrix.IsAlternating`. -/
theorem isAlternating_reindex {M : Matrix I I R} (e : I ≃ J) :
    (Matrix.reindex e e M).IsAlternating ↔ M.IsAlternating :=
  ⟨fun h ↦ by simpa using h.reindex e.symm, fun h ↦ h.reindex e⟩

/-- A `2 × 2` block-diagonal sum `fromBlocks M₁ 0 0 M₂` of alternating matrices is alternating. -/
theorem IsAlternating.fromBlocks_zero {M₁ : Matrix I I R} {M₂ : Matrix J J R}
    (hM₁ : M₁.IsAlternating) (hM₂ : M₂.IsAlternating) :
    (fromBlocks M₁ 0 0 M₂).IsAlternating :=
  ⟨by simp [fromBlocks_transpose, fromBlocks_neg, hM₁.1, hM₂.1],
    by rintro (i | j) <;> simp [hM₁.2, hM₂.2]⟩

/-- Entrywise application of an additive group homomorphism preserves `Matrix.IsAlternating`. -/
theorem IsAlternating.map {F : Type*} [FunLike F R S] [AddMonoidHomClass F R S]
    {M : Matrix I I R} (hM : M.IsAlternating) (f : F) : (M.map f).IsAlternating :=
  ⟨transpose_map_of_transpose_eq_neg f hM.1, fun i ↦ by simp [hM.2 i]⟩

/-- Every strict-upper completion `Matrix.ofStrictUpper b` on a linearly ordered index type is
alternating. -/
theorem isAlternating_ofStrictUpper [LinearOrder I] (b : {p : I × I // p.1 < p.2} → R) :
    (ofStrictUpper b).IsAlternating :=
  ⟨transpose_ofStrictUpper b, ofStrictUpper_apply_diag b⟩

/-- Every alternating matrix on a linearly ordered index type is uniquely recovered as the
strict-upper completion of its entries strictly above the diagonal. -/
theorem IsAlternating.ofStrictUpper_eq [LinearOrder I] {M : Matrix I I R} (hM : M.IsAlternating) :
    ofStrictUpper (fun p ↦ M p.1.1 p.1.2) = M :=
  ext_of_lt_of_transpose_eq_neg (transpose_ofStrictUpper _) hM.1 (ofStrictUpper_apply_diag _) hM.2
    fun a b hab ↦ ofStrictUpper_apply_of_lt _ ⟨(a, b), hab⟩

/-- When doubling has trivial kernel in `R` (`∀ x : R, x + x = 0 → x = 0`), a matrix is alternating
if and only if it equals the negative of its transpose. -/
theorem isAlternating_iff_transpose_eq_neg (h2 : ∀ x : R, x + x = 0 → x = 0)
    (M : Matrix I I R) : M.IsAlternating ↔ Mᵀ = -M :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, diag_eq_zero_of_transpose_eq_neg h h2⟩⟩

end AddGroup

section AddCommGroup

variable {I R : Type*} [AddCommGroup R]

/-- Alternating matrices are closed under addition. -/
theorem IsAlternating.add {M N : Matrix I I R} (hM : M.IsAlternating) (hN : N.IsAlternating) :
    (M + N).IsAlternating :=
  ⟨by rw [transpose_add, hM.1, hN.1, neg_add], fun i ↦ by simp [hM.2 i, hN.2 i]⟩

/-- Alternating matrices are closed under subtraction. -/
theorem IsAlternating.sub {M N : Matrix I I R} (hM : M.IsAlternating) (hN : N.IsAlternating) :
    (M - N).IsAlternating := by
  rw [sub_eq_add_neg]; exact hM.add hN.neg

end AddCommGroup

section ModuleAndRingHom

variable {I : Type*}

/-- Scalar multiplication by `c` preserves `Matrix.IsAlternating` for any distributive action. -/
theorem IsAlternating.smul {γ G : Type*} [Monoid γ] [AddGroup G] [DistribMulAction γ G]
    {M : Matrix I I G} (hM : M.IsAlternating) (c : γ) : (c • M).IsAlternating :=
  ⟨by rw [transpose_smul, hM.1, smul_neg], fun i ↦ by simp [hM.2 i]⟩

/-- Mapping a matrix along a ring homomorphism via `RingHom.mapMatrix` preserves
`Matrix.IsAlternating`. -/
theorem IsAlternating.ringHom_mapMatrix [Fintype I] [DecidableEq I] {R₁ R₂ : Type*}
    [Ring R₁] [Ring R₂] (φ : R₁ →+* R₂) {M : Matrix I I R₁} (hM : M.IsAlternating) :
    (φ.mapMatrix M).IsAlternating := hM.map φ

end ModuleAndRingHom

/-! ### Bilinear equivalence, congruence closure, and non-vacuity witnesses -/

section BilinearAndCongr

variable {I J R : Type*} [CommRing R]

/-- Congruence `Pᵀ * M * P` of an alternating matrix `M : Matrix I I R` by any rectangular matrix
`P : Matrix I J R` is alternating over every commutative ring `R`. -/
theorem IsAlternating.congr [Fintype I] {M : Matrix I I R} (hM : M.IsAlternating)
    (P : Matrix I J R) : (Pᵀ * M * P).IsAlternating := by
  refine ⟨by simp [transpose_mul, hM.1, Matrix.mul_assoc], fun j ↦ ?_⟩
  simp only [Matrix.mul_apply, transpose_apply]
  have hsum : (∑ a : I, (∑ b : I, P b j * M b a) * P a j) =
      ∑ p : I × I, P p.2 j * P p.1 j * M p.2 p.1 := by
    simp_rw [Finset.sum_mul, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsum]
  refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
    Prod.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap, hM.apply_symm p.1 p.2]; ring
  · obtain ⟨a, b⟩ := p
    obtain rfl : a = b := congrArg Prod.fst hswap.symm
    simp [hM.2] at hp

/-- Under a trivial star operation on `R`, conjugate-transpose congruence `Pᴴ * M * P` preserves
`Matrix.IsAlternating`. -/
theorem IsAlternating.conjTranspose_mul [Fintype I] [StarRing R] [TrivialStar R]
    {M : Matrix I I R} (hM : M.IsAlternating) (P : Matrix I J R) :
    (Pᴴ * M * P).IsAlternating := by
  rw [conjTranspose_eq_transpose_of_trivial]; exact hM.congr P

/-- If `M : Matrix I I R` is alternating on a finite index set `I`, its bilinear form
`Matrix.toBilin' M` is alternating (`x ⬝ᵥ M *ᵥ x = 0` for all `x : I → R`). -/
theorem IsAlternating.isAlt_toBilin' [Fintype I] [DecidableEq I] {M : Matrix I I R}
    (hM : M.IsAlternating) : (toBilin' M).IsAlt := by
  intro x
  rw [toBilin'_apply, ← Finset.sum_product']
  refine Finset.sum_ninvolution Prod.swap (fun p ↦ ?_) (fun p hp hswap ↦ ?_) (by simp)
    Prod.swap_swap
  · simp only [Prod.fst_swap, Prod.snd_swap, hM.apply_symm p.1 p.2]; ring
  · obtain ⟨i, j⟩ := p
    obtain rfl : i = j := congrArg Prod.fst hswap.symm
    simp [hM.2] at hp

/-- **Bilinear characterization of alternating matrices.** Over any commutative ring `R` and finite
index set `I`, `M : Matrix I I R` is alternating if and only if `(Matrix.toBilin' M).IsAlt`. -/
theorem isAlternating_iff_isAlt_toBilin' [Fintype I] [DecidableEq I] (M : Matrix I I R) :
    M.IsAlternating ↔ (toBilin' M).IsAlt := by
  refine ⟨IsAlternating.isAlt_toBilin', fun h ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · ext i j
    have hij := h (Pi.single i 1 + Pi.single j 1)
    simp only [map_add, LinearMap.add_apply, h (Pi.single i 1), h (Pi.single j 1), zero_add,
      add_zero] at hij
    simpa [toBilin'_apply', transpose_apply, Matrix.neg_apply, eq_neg_iff_add_eq_zero,
      add_comm] using hij
  · simpa [toBilin'_apply'] using h (Pi.single i 1)

/-- Characteristic-`2` separation witness: the `2 × 2` identity matrix over `ZMod 2` satisfies
`1ᵀ = -1` and `det 1 = 1`, while failing `Matrix.IsAlternating`. -/
theorem zmod_two_one_transpose_eq_neg_not_isAlternating :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    Mᵀ = -M ∧ M.det = 1 ∧ ¬ M.IsAlternating := by
  dsimp only
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> decide, det_one,
    fun h ↦ one_ne_zero (h.diag_eq_zero 0)⟩

/-- Positive non-vacuity witness: over any nontrivial ring `R₀`, there exists a nonzero alternating
`2 × 2` matrix. -/
theorem exists_isAlternating_ne_zero {R₀ : Type*} [Ring R₀] [Nontrivial R₀] :
    ∃ M : Matrix (Fin 2) (Fin 2) R₀, M.IsAlternating ∧ M ≠ 0 := by
  let M : Matrix (Fin 2) (Fin 2) R₀ := ofStrictUpper (fun _ ↦ (1 : R₀))
  refine ⟨M, isAlternating_ofStrictUpper _, fun h0 ↦ ?_⟩
  have h01 : M 0 1 = 0 := by rw [h0]; rfl
  exact one_ne_zero ((ofStrictUpper_apply_of_lt (fun _ ↦ (1 : R₀)) ⟨(0, 1), by decide⟩).symm.trans
    h01)

/-- Negative non-tautology witness: over any nontrivial ring `R₀`, the `2 × 2` identity matrix is
not alternating. -/
theorem exists_not_isAlternating {R₀ : Type*} [Ring R₀] [Nontrivial R₀] :
    ∃ M : Matrix (Fin 2) (Fin 2) R₀, ¬ M.IsAlternating :=
  ⟨1, fun h ↦ one_ne_zero (h.diag_eq_zero 0)⟩

end BilinearAndCongr

/-! ### Associated alternating 2-form and universal divided-power Pfaffian -/

section Pfaffian

variable {I R : Type*} [CommRing R]

/-- Canonical `2`-variable alternating `R`-multilinear form `ω_M : (I → R) [⋀^Fin 2]→ₗ[R] R`
associated to an alternating matrix `M : Matrix I I R` on a finite index set `I`, sending `(u, v)`
to `u ⬝ᵥ M *ᵥ v`. -/
def IsAlternating.toAlternatingMap [Fintype I] [DecidableEq I] {M : Matrix I I R}
    (hM : M.IsAlternating) : (I → R) [⋀^Fin 2]→ₗ[R] R :=
  LinearMap.IsAlt.toAlternatingMap (hM.isAlt_toBilin' : LinearMap.IsAlt (toBilin' M))

/-- Definitional unfolding of `Matrix.IsAlternating.toAlternatingMap` via
`LinearMap.IsAlt.toAlternatingMap`. -/
theorem IsAlternating.toAlternatingMap_def [Fintype I] [DecidableEq I] {M : Matrix I I R}
    (hM : M.IsAlternating) :
    hM.toAlternatingMap =
      LinearMap.IsAlt.toAlternatingMap (hM.isAlt_toBilin' : LinearMap.IsAlt (toBilin' M)) := by rfl

/-- Evaluation of `Matrix.IsAlternating.toAlternatingMap` on a pair of vectors `v` is
`v 0 ⬝ᵥ M *ᵥ v 1`. -/
@[simp, grind =]
theorem IsAlternating.toAlternatingMap_apply [Fintype I] [DecidableEq I] {M : Matrix I I R}
    (hM : M.IsAlternating) (v : Fin 2 → I → R) :
    hM.toAlternatingMap v = v 0 ⬝ᵥ M *ᵥ v 1 := by
  rw [toAlternatingMap_def,
    LinearMap.IsAlt.toAlternatingMap_apply (ω := toBilin' M) hM.isAlt_toBilin' v,
    toBilin'_apply']

/-- **Universal divided-power Pfaffian** `Pf(M) ∈ R` of a `2m × 2m` alternating matrix `M` over an
arbitrary commutative ring `R`, defined by evaluating the `m`-th characteristic-free divided
exterior power `AlternatingMap.dividedPow hM.toAlternatingMap m` on the standard basis
`(e₀, …, e_{2m - 1})`. -/
def IsAlternating.pfaffian {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) : R :=
  AlternatingMap.dividedPow hM.toAlternatingMap m (fun i ↦ Pi.single i 1)

/-- Definitional unfolding of `Matrix.IsAlternating.pfaffian` via `AlternatingMap.dividedPow`. -/
theorem IsAlternating.pfaffian_def {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) :
    hM.pfaffian = AlternatingMap.dividedPow hM.toAlternatingMap m (fun i ↦ Pi.single i 1) := by rfl

/-- Equality transport for `Matrix.IsAlternating.pfaffian` across `m₁ = m₂` and entrywise matrix
equality. -/
theorem IsAlternating.pfaffian_eq_of_eq {m₁ m₂ : ℕ}
    {M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R}
    {M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R}
    (hM₁ : M₁.IsAlternating) (hM₂ : M₂.IsAlternating) (hm : m₁ = m₂)
    (hM : ∀ i j : Fin (2 * m₁),
      M₁ i j = M₂ (Fin.cast (by omega) i) (Fin.cast (by omega) j)) :
    hM₁.pfaffian = hM₂.pfaffian := by
  subst hm; obtain rfl : M₁ = M₂ := Matrix.ext hM; rfl

/-- In degree `m = 0`, the Pfaffian of the empty `0 × 0` alternating matrix is `1`. -/
@[simp]
theorem IsAlternating.pfaffian_zero {M : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R}
    (hM : M.IsAlternating) : hM.pfaffian = 1 := by
  simp [pfaffian_def]

/-- In degree `m = 1`, the Pfaffian of a `2 × 2` alternating matrix `M` is `M 0 1`. -/
@[simp]
theorem IsAlternating.pfaffian_one {M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R}
    (hM : M.IsAlternating) : hM.pfaffian = M 0 1 := by
  rw [pfaffian_def, dividedPow_one, toAlternatingMap_apply]; simp

/-- In degree `m = 2`, the Pfaffian of a `4 × 4` alternating matrix `M` is
`M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2`. -/
theorem IsAlternating.pfaffian_two {M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R}
    (hM : M.IsAlternating) :
    hM.pfaffian = M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2 := by
  have hv : (fun i : Fin (2 * 2) ↦ Pi.single i (1 : R)) =
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1, Pi.single 3 1] := by
    ext i j; fin_cases i <;> rfl
  rw [pfaffian_def, hv, dividedPow_two_apply]; simp [toAlternatingMap_apply]

/-- **Scalar homogeneity of the Pfaffian**: `Pf(c • M) = c ^ m * Pf(M)` for every `c : R` and
`2m × 2m` alternating matrix `M`. -/
theorem IsAlternating.pfaffian_smul {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) (c : R) :
    (hM.smul c).pfaffian = c ^ m * hM.pfaffian := by
  have hω : (hM.smul c).toAlternatingMap = c • hM.toAlternatingMap := by
    ext v
    simp only [toAlternatingMap_apply, smul_apply, smul_eq_mul]
    simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [pfaffian_def, hω, dividedPow_smul, smul_apply, smul_eq_mul, ← pfaffian_def]

/-- **First-row recursive expansion of the Pfaffian.** For any alternating `(2m + 2) × (2m + 2)`
matrix `M`, `Pf(M)` expands along row `0` as the signed sum of `(-1)^k * M 0 (k + 1)` times the
Pfaffian of the principal `2m × 2m` submatrix obtained by deleting rows and columns `0` and
`k + 1`. -/
theorem IsAlternating.pfaffian_succ {m : ℕ}
    {M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R} (hM : M.IsAlternating) :
    hM.pfaffian =
      ∑ k : Fin (2 * m + 1), (-1 : R) ^ (k : ℕ) * M 0 (Fin.cast (by omega) k.succ) *
        (hM.submatrix (fun j : Fin (2 * m) ↦
          Fin.cast (by omega) (k.succAbove j).succ)).pfaffian := by
  let e : Fin (2 * (m + 1)) → Fin (2 * (m + 1)) → R := fun i ↦ Pi.single i 1
  let v : Fin (1 + 2 * m) → Fin (2 * (m + 1)) → R :=
    (fun i : Fin (2 * m + 1) ↦ e (Fin.cast (by omega) i.succ)) ∘
      finCongr (Nat.add_comm 1 (2 * m))
  have he :
      e = Matrix.vecCons (e 0) (fun i : Fin (2 * m + 1) ↦ e (Fin.cast (by omega) i.succ)) := by
    ext i j; cases i using Fin.cases <;> rfl
  have h1 := congr($(curryLeft_dividedPow_succ hM.toAlternatingMap m (e 0))
    (fun i : Fin (2 * m + 1) ↦ e (Fin.cast (by omega) i.succ)))
  simp only [curryLeft_apply_apply, ← he, domDomCongr_apply] at h1
  rw [pfaffian_def, show (fun i ↦ Pi.single i (1 : R)) = e from rfl, h1,
    wedge_one_left_apply (2 * m) (hM.toAlternatingMap.curryLeft (e 0))
      (dividedPow hM.toAlternatingMap m) v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  · congr 1
    have harg : Matrix.vecCons (e 0) ![v (Fin.cast (Nat.add_comm (2 * m) 1) k)] =
        ![Pi.single 0 1, Pi.single (Fin.cast (by omega) k.succ) 1] := by
      refine funext fun i ↦ ?_
      fin_cases i
      · rfl
      · exact congrArg e (Fin.ext rfl)
    rw [curryLeft_apply_apply, harg, toAlternatingMap_apply]; simp
  · let f : Fin (2 * m) → Fin (2 * (m + 1)) :=
      fun j ↦ Fin.cast (by omega) (k.succAbove j).succ
    let η : (Fin (2 * m) → R) →ₗ[R] (Fin (2 * (m + 1)) → R) :=
      Finsupp.linearCombination R (fun j : Fin (2 * m) ↦ e (f j)) ∘ₗ
        (Finsupp.linearEquivFunOnFinite R R (Fin (2 * m))).symm.toLinearMap
    have hη_single (j : Fin (2 * m)) : η (Pi.single j 1) = e (f j) := by simp [η]
    have hpull : hM.toAlternatingMap.compLinearMap η = (hM.submatrix f).toAlternatingMap := by
      refine Module.Basis.ext_alternating (Pi.basisFun R (Fin (2 * m))) fun idx _ ↦ ?_
      change hM.toAlternatingMap (fun i ↦ η (Pi.basisFun R (Fin (2 * m)) (idx i))) =
        (hM.submatrix f).toAlternatingMap (fun i ↦ Pi.basisFun R (Fin (2 * m)) (idx i))
      simp only [Pi.basisFun_apply, hη_single, toAlternatingMap_apply, e]
      simp [submatrix_apply]
    have hdiv := congr($(dividedPow_compLinearMap hM.toAlternatingMap η m)
      (fun j : Fin (2 * m) ↦ Pi.single j 1))
    rw [hpull, compLinearMap_apply] at hdiv
    rw [pfaffian_def, ← hdiv]
    refine congrArg (dividedPow hM.toAlternatingMap m) (funext fun j ↦ ?_)
    rw [hη_single]; exact congrArg e (Fin.ext rfl)

/-- **Ring-homomorphism naturality (base change) of the Pfaffian**: for any ring homomorphism
`φ : R →+* S` into a commutative ring `S`, `Pf(M.map φ) = φ (Pf(M))`. -/
theorem IsAlternating.map_pfaffian {S : Type*} [CommRing S] (φ : R →+* S) {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating) :
    (hM.map φ).pfaffian = φ hM.pfaffian := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pfaffian_succ, pfaffian_succ, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, map_pow, map_neg, map_one, map_apply]
    exact congrArg _ (ih (hM.submatrix _))

/-- `RingHom.mapMatrix` formulation of `Matrix.IsAlternating.map_pfaffian`. -/
theorem IsAlternating.pfaffian_ringHom_mapMatrix {S : Type*} [CommRing S] (φ : R →+* S) {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating) :
    (hM.ringHom_mapMatrix φ).pfaffian = φ hM.pfaffian :=
  pfaffian_eq_of_eq (hM.ringHom_mapMatrix φ) (hM.map φ) rfl (fun _ _ ↦ rfl) |>.trans
    (hM.map_pfaffian φ)

/-! ### Congruence equivariance, transpose sign, and block-diagonal multiplicativity -/

/-- **Congruence equivariance of the Pfaffian**: `Pf(Pᵀ M P) = det(P) * Pf(M)` for every
`2m × 2m` alternating matrix `M` and arbitrary `2m × 2m` matrix `P` over a commutative ring `R`. -/
theorem IsAlternating.pfaffian_congr {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) (P : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (hM.congr P).pfaffian = P.det * hM.pfaffian := by
  have hpull : (hM.congr P).toAlternatingMap = hM.toAlternatingMap.compLinearMap P.mulVecLin := by
    ext v
    simp only [toAlternatingMap_apply, compLinearMap_apply, mulVecLin_apply,
      ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have htop := AlternatingMap.compLinearMap_eq_det_smul (Pi.basisFun R (Fin (2 * m)))
    (dividedPow hM.toAlternatingMap m) P.mulVecLin
  have hdet : LinearMap.det P.mulVecLin = P.det := LinearMap.det_toLin' P
  rw [pfaffian_def, hpull, ← dividedPow_compLinearMap, htop, hdet, smul_apply, smul_eq_mul,
    ← pfaffian_def]

/-- Conjugate-transpose congruence equivariance `Pf(Pᴴ M P) = det P * Pf(M)`. -/
theorem IsAlternating.pfaffian_conjTranspose_mul [StarRing R] [TrivialStar R] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hM : M.IsAlternating)
    (P : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (hM.conjTranspose_mul P).pfaffian = P.det * hM.pfaffian := by
  have heq : Pᴴ * M * P = Pᵀ * M * P := by rw [conjTranspose_eq_transpose_of_trivial]
  exact (pfaffian_eq_of_eq _ (hM.congr P) rfl fun i j ↦ congrFun (congrFun heq i) j).trans
    (hM.pfaffian_congr P)

/-- Negating a `2m × 2m` alternating matrix scales its Pfaffian by `(-1) ^ m`. -/
theorem IsAlternating.pfaffian_neg {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) : hM.neg.pfaffian = (-1 : R) ^ m * hM.pfaffian := by
  have heq : -M = (-1 : R) • M := (neg_one_smul R M).symm
  exact (pfaffian_eq_of_eq hM.neg (hM.smul (-1 : R)) rfl
    fun i j ↦ congrFun (congrFun heq i) j).trans (hM.pfaffian_smul (-1 : R))

/-- Transposing a `2m × 2m` alternating matrix scales its Pfaffian by `(-1) ^ m`. -/
theorem IsAlternating.pfaffian_transpose {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) : hM.transpose.pfaffian = (-1 : R) ^ m * hM.pfaffian :=
  (pfaffian_eq_of_eq hM.transpose hM.neg rfl
    fun i j ↦ congrFun (congrFun hM.1 i) j).trans hM.pfaffian_neg

end Pfaffian

/-! ### Standard block-diagonal symplectic matrix and even block-diagonal sums -/

section SymplecticAndBlockDiag

/-- The `2m × 2m` **block-diagonal standard symplectic matrix** `J_m^diag`, consisting of `m`
diagonal `2 × 2` blocks `[0, 1; -1, 0]` along `{0, …, 2m - 1}`. -/
def symplecticBlockDiag (m : ℕ) (R : Type*) [AddGroupWithOne R] :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  let J₁ : Matrix (Fin 2) (Fin 2) R := of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let e : Fin 2 × Fin m ≃ Fin (2 * m) :=
    (Equiv.prodComm (Fin 2) (Fin m)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
  reindex e e (blockDiagonal fun _ : Fin m ↦ J₁)

/-- Definitional unfolding of `Matrix.symplecticBlockDiag` via `Matrix.blockDiagonal`. -/
theorem symplecticBlockDiag_def (m : ℕ) (R : Type*) [AddGroupWithOne R] :
    symplecticBlockDiag m R =
      let J₁ : Matrix (Fin 2) (Fin 2) R := of fun i j ↦
        if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
      let e : Fin 2 × Fin m ≃ Fin (2 * m) :=
        (Equiv.prodComm (Fin 2) (Fin m)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2)))
      reindex e e (blockDiagonal fun _ : Fin m ↦ J₁) := by rfl

/-- Entrywise formula for `Matrix.symplecticBlockDiag m R`. -/
@[simp, grind =]
theorem symplecticBlockDiag_apply (m : ℕ) (R : Type*) [AddGroupWithOne R]
    (i j : Fin (2 * m)) :
    symplecticBlockDiag m R i j =
      if (i : ℕ) / 2 = (j : ℕ) / 2 then
        if (i : ℕ) % 2 = 0 ∧ (j : ℕ) % 2 = 1 then 1
        else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) % 2 = 0 then -1
        else 0
      else 0 := by
  simp only [symplecticBlockDiag_def, reindex_apply, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply, Equiv.prodComm_symm,
    Equiv.coe_prodComm, submatrix_apply, blockDiagonal_apply, Prod.fst_swap, Prod.snd_swap,
    of_apply, Fin.divNat, Fin.modNat, Fin.val_cast]
  by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
  · simp only [hdiv, ↓reduceIte, Fin.ext_iff, Fin.val_zero, Fin.val_one]
  · have hdiv_fin : (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ≠ ⟨(j : ℕ) / 2, by omega⟩ :=
      fun h ↦ hdiv (congrArg Fin.val h)
    simp only [hdiv, hdiv_fin, ↓reduceIte]

/-- The block-diagonal standard symplectic matrix `symplecticBlockDiag m R` is alternating. -/
theorem isAlternating_symplecticBlockDiag (m : ℕ) (R : Type*) [AddGroupWithOne R] :
    (symplecticBlockDiag m R).IsAlternating := by
  let J₁ : Matrix (Fin 2) (Fin 2) R := of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hB : (blockDiagonal fun _ : Fin m ↦ J₁).IsAlternating :=
    ⟨by ext ⟨i, r⟩ ⟨j, s⟩
        by_cases hrs : r = s
        · subst hrs; fin_cases i <;> fin_cases j <;> simp [J₁]
        · simp [blockDiagonal_apply, hrs, Ne.symm hrs],
      fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [J₁]⟩
  exact hB.submatrix _

/-- The block-diagonal standard symplectic matrix has determinant `1`. -/
@[simp]
theorem det_symplecticBlockDiag (m : ℕ) (R : Type*) [CommRing R] :
    (symplecticBlockDiag m R).det = 1 := by
  let J₁ : Matrix (Fin 2) (Fin 2) R := of fun i j ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hdet2 : J₁.det = 1 := by simp [J₁, det_fin_two]
  rw [symplecticBlockDiag_def]; dsimp only
  rw [det_reindex_self, det_blockDiagonal, Finset.prod_const, hdet2, one_pow]

/-- The block-diagonal standard symplectic matrix has Pfaffian `1`. -/
@[simp]
theorem pfaffian_symplecticBlockDiag (m : ℕ) (R : Type*) [CommRing R] :
    (isAlternating_symplecticBlockDiag m R).pfaffian = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [IsAlternating.pfaffian_succ, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul]
      have h01 : symplecticBlockDiag (m + 1) R 0
          (Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ) = 1 := by
        rw [symplecticBlockDiag_apply, show ((0 : Fin (2 * (m + 1))) : ℕ) = 0 from rfl,
          show ((Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ : Fin (2 * (m + 1))) : ℕ) = 1
            from rfl]; norm_num
      rw [h01, one_mul]
      refine (IsAlternating.pfaffian_eq_of_eq _ (isAlternating_symplecticBlockDiag m R) rfl
        fun a b ↦ ?_).trans ih
      simp only [submatrix_apply, symplecticBlockDiag_apply, Fin.val_cast, Fin.val_succ,
        Fin.succAbove_zero]
      split_ifs <;> first | rfl | omega
    · intro k _ hk0
      have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have h0k : symplecticBlockDiag (m + 1) R 0 (Fin.cast (by omega) k.succ) = 0 := by
        rw [symplecticBlockDiag_apply, show ((0 : Fin (2 * (m + 1))) : ℕ) = 0 from rfl,
          Fin.val_cast, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      rw [h0k, mul_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ 0)).elim

/-- Block-diagonal direct sum `M₁ ⊕ M₂` of a `2m₁ × 2m₁` matrix `M₁` and a `2m₂ × 2m₂` matrix
`M₂`, indexed on `Fin (2 * (m₁ + m₂))` in order. -/
def blockDiagEven {R : Type*} [Zero R] {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R)
    (M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    Matrix (Fin (2 * (m₁ + m₂))) (Fin (2 * (m₁ + m₂))) R :=
  let e := finSumFinEquiv.trans (finCongr (Nat.mul_add 2 m₁ m₂).symm)
  reindex e e (fromBlocks M₁ 0 0 M₂)

/-- Definitional unfolding of `Matrix.blockDiagEven` via `Matrix.fromBlocks`. -/
theorem blockDiagEven_def {R : Type*} [Zero R] {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R)
    (M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R) :
    blockDiagEven M₁ M₂ =
      reindex (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 m₁ m₂).symm))
        (finSumFinEquiv.trans (finCongr (Nat.mul_add 2 m₁ m₂).symm))
        (fromBlocks M₁ 0 0 M₂) := by rfl

/-- Entrywise formula for the block-diagonal direct sum `Matrix.blockDiagEven M₁ M₂`. -/
@[simp, grind =]
theorem blockDiagEven_apply {R : Type*} [Zero R] {m₁ m₂ : ℕ}
    (M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R)
    (M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R)
    (i j : Fin (2 * (m₁ + m₂))) :
    blockDiagEven M₁ M₂ i j =
      if hi : (i : ℕ) < 2 * m₁ then
        if hj : (j : ℕ) < 2 * m₁ then M₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else
        if hj : (j : ℕ) < 2 * m₁ then 0
        else M₂ ⟨(i : ℕ) - 2 * m₁, by omega⟩ ⟨(j : ℕ) - 2 * m₁, by omega⟩ := by
  let e := finSumFinEquiv.trans (finCongr (Nat.mul_add 2 m₁ m₂).symm)
  obtain ⟨x, rfl⟩ := e.surjective i
  obtain ⟨y, rfl⟩ := e.surjective j
  rw [blockDiagEven_def, reindex_apply, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases x with a | a <;> rcases y with b | b
  · simp [e, a.2, b.2]
  · simp [e, a.2, show ¬ (2 * m₁ + (b : ℕ) < 2 * m₁) by omega]
  · simp [e, show ¬ (2 * m₁ + (a : ℕ) < 2 * m₁) by omega, b.2]
  · simp only [e, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
      Fin.val_natAdd, fromBlocks_apply₂₂, show ¬ (2 * m₁ + (a : ℕ) < 2 * m₁) by omega,
      show ¬ (2 * m₁ + (b : ℕ) < 2 * m₁) by omega, ↓reduceDIte]
    congr 1 <;> exact Fin.ext (by simp)

/-- The block-diagonal direct sum `Matrix.blockDiagEven M₁ M₂` of two alternating matrices is
alternating. -/
theorem IsAlternating.blockDiagEven {R : Type*} [AddGroup R] {m₁ m₂ : ℕ}
    {M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R}
    {M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R}
    (hM₁ : M₁.IsAlternating) (hM₂ : M₂.IsAlternating) :
    (Matrix.blockDiagEven M₁ M₂).IsAlternating :=
  (hM₁.fromBlocks_zero hM₂).submatrix _

/-- **Block-diagonal multiplicativity of the Pfaffian**: `Pf(M₁ ⊕ M₂) = Pf(M₁) * Pf(M₂)` for all
even-sized alternating matrices `M₁` and `M₂`. -/
theorem IsAlternating.pfaffian_blockDiagEven {R : Type*} [CommRing R] {m₁ m₂ : ℕ}
    {M₁ : Matrix (Fin (2 * m₁)) (Fin (2 * m₁)) R}
    {M₂ : Matrix (Fin (2 * m₂)) (Fin (2 * m₂)) R}
    (hM₁ : M₁.IsAlternating) (hM₂ : M₂.IsAlternating) :
    (hM₁.blockDiagEven hM₂).pfaffian = hM₁.pfaffian * hM₂.pfaffian := by
  induction m₁ with
  | zero =>
    rw [hM₁.pfaffian_zero, one_mul]
    refine pfaffian_eq_of_eq _ hM₂ (Nat.zero_add m₂) fun i j ↦ ?_
    rw [Matrix.blockDiagEven_apply]
    have hi0 : ¬ ((i : ℕ) < 2 * 0) := by omega
    have hj0 : ¬ ((j : ℕ) < 2 * 0) := by omega
    simp only [hi0, hj0, ↓reduceDIte]; congr 1
  | succ m₁ ih =>
    have hdeg : m₁ + 1 + m₂ = (m₁ + m₂) + 1 := by omega
    have hdim : 2 * ((m₁ + m₂) + 1) = 2 * (m₁ + 1 + m₂) := by omega
    have hlhs : (hM₁.blockDiagEven hM₂).pfaffian =
        ((hM₁.blockDiagEven hM₂).submatrix (Fin.cast hdim)).pfaffian :=
      pfaffian_eq_of_eq _ _ hdeg fun i j ↦ by simp
    rw [hlhs, pfaffian_succ, hM₁.pfaffian_succ, Finset.sum_mul]
    let emb : Fin (2 * m₁ + 1) → Fin (2 * (m₁ + m₂) + 1) := fun k ↦ ⟨k.1, by omega⟩
    have hemb : Function.Injective emb := fun a b h ↦ Fin.ext (Fin.mk.inj_iff.mp h)
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb)),
      Finset.sum_image fun a _ b _ h ↦ hemb h]
    swap
    · intro x _ hx
      have hge : 2 * m₁ + 1 ≤ (x : ℕ) := by
        by_contra hlt
        exact hx (Finset.mem_image.mpr ⟨⟨x.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      have h0x : ((Matrix.blockDiagEven M₁ M₂).submatrix (Fin.cast hdim) (Fin.cast hdim)) 0
          (Fin.cast (by omega) x.succ) = 0 := by
        simp only [submatrix_apply, Matrix.blockDiagEven_apply, Fin.val_cast, Fin.val_zero,
          Fin.val_succ]
        simp [show 0 < 2 * (m₁ + 1) by omega, show ¬ ((x : ℕ) + 1 < 2 * (m₁ + 1)) by omega]
      rw [h0x, mul_zero, zero_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkval : (emb k : ℕ) = k := rfl
    have h0entry :
        ((Matrix.blockDiagEven M₁ M₂).submatrix (Fin.cast hdim) (Fin.cast hdim)) 0
            (Fin.cast (by omega) (emb k).succ) =
          M₁ 0 (Fin.cast (by omega) k.succ) := by
      simp only [submatrix_apply, Matrix.blockDiagEven_apply, Fin.val_cast, Fin.val_zero,
        Fin.val_succ, hkval]
      have hlt0 : 0 < 2 * (m₁ + 1) := by omega
      have hltk : (k : ℕ) + 1 < 2 * (m₁ + 1) := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt0), dite_eq_left_of_eq_true (eq_true hltk)]
      rfl
    have hsub :
        ((((hM₁.blockDiagEven hM₂).submatrix (Fin.cast hdim)).submatrix
            (fun j : Fin (2 * (m₁ + m₂)) ↦
              Fin.cast (by omega) ((emb k).succAbove j).succ))).pfaffian =
          (hM₁.submatrix (fun j : Fin (2 * m₁) ↦
            Fin.cast (by omega) (k.succAbove j).succ)).pfaffian * hM₂.pfaffian := by
      rw [← ih (hM₁.submatrix (fun j : Fin (2 * m₁) ↦
        Fin.cast (by omega) (k.succAbove j).succ))]
      refine pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      simp only [submatrix_apply, Matrix.blockDiagEven_apply, Fin.val_cast, Fin.val_succ]
      have hsuccAbove (x : Fin (2 * (m₁ + m₂))) :
          (((emb k).succAbove x : ℕ) + 1 < 2 * (m₁ + 1) ↔ (x : ℕ) < 2 * m₁) ∧
            (∀ hx : (x : ℕ) < 2 * m₁,
              ((emb k).succAbove x : ℕ) + 1 = (k.succAbove ⟨x, hx⟩ : ℕ) + 1) ∧
            (∀ hx : ¬ (x : ℕ) < 2 * m₁,
              (((emb k).succAbove x : ℕ) + 1) - 2 * (m₁ + 1) = (x : ℕ) - 2 * m₁) := by
        have hk_lt : (k : ℕ) < 2 * m₁ + 1 := k.2
        have hx_lt : (x : ℕ) < 2 * (m₁ + m₂) := x.2
        have hsa1 : ((emb k).succAbove x : ℕ) =
            if (x : ℕ) < (k : ℕ) then (x : ℕ) else (x : ℕ) + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hkval]
          split_ifs <;> rfl
        refine ⟨by rw [hsa1]; split_ifs <;> omega, fun hx ↦ ?_,
          fun hx ↦ by rw [hsa1]; split_ifs <;> omega⟩
        have hsa2 : (k.succAbove ⟨x, hx⟩ : ℕ) =
            if (x : ℕ) < (k : ℕ) then (x : ℕ) else (x : ℕ) + 1 := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
          split_ifs <;> rfl
        rw [hsa1, hsa2]
      obtain ⟨ha1, ha2, ha3⟩ := hsuccAbove a
      obtain ⟨hb1, hb2, hb3⟩ := hsuccAbove b
      by_cases ha : (a : ℕ) < 2 * m₁ <;> by_cases hb : (b : ℕ) < 2 * m₁
      · simp only [ha1.mpr ha, hb1.mpr hb, ha, hb, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [ha2 ha, hb2 hb])
      · simp [ha1.mpr ha, hb1.not.mpr hb, ha, hb]
      · simp [ha1.not.mpr ha, hb1.mpr hb, ha, hb]
      · simp only [ha1.not.mpr ha, hb1.not.mpr hb, ha, hb, ↓reduceDIte]
        congr 1 <;> exact Fin.ext (by simp [ha3 ha, hb3 hb])
    rw [hkval, h0entry, hsub]; ring

end SymplecticAndBlockDiag

/-! ### Cayley's Pfaffian-squared identity and odd-dimensional vanishing -/

section Cayley

variable {I R : Type*} [CommRing R]

private def sumFinTwoToProd (m : ℕ) : Fin m ⊕ Fin m ≃ Fin 2 × Fin m where
  toFun := Sum.elim (fun r ↦ (1, r)) (fun r ↦ (0, r))
  invFun p := if p.1 = 0 then Sum.inr p.2 else Sum.inl p.2
  left_inv x := by rcases x with r | r <;> simp
  right_inv p := by rcases p with ⟨i, r⟩; fin_cases i <;> simp

private def sumFinTwoPerm (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
  (sumFinTwoToProd m).trans ((Equiv.prodComm (Fin 2) (Fin m)).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))))

private theorem reindex_sumFinTwoPerm_J (m : ℕ) (R₀ : Type*) [CommRing R₀] :
    reindex (sumFinTwoPerm m) (sumFinTwoPerm m) (J (Fin m) R₀) = symplecticBlockDiag m R₀ := by
  have htrans : reindex (sumFinTwoPerm m) (sumFinTwoPerm m) (J (Fin m) R₀) =
      reindex ((Equiv.prodComm (Fin 2) (Fin m)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))))
        ((Equiv.prodComm (Fin 2) (Fin m)).trans
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm m 2))))
        (reindex (sumFinTwoToProd m) (sumFinTwoToProd m) (J (Fin m) R₀)) := by ext i j; rfl
  rw [htrans, symplecticBlockDiag_def]
  congr 1
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;> by_cases hrs : r = s <;>
    simp [sumFinTwoToProd, J, blockDiagonal_apply, hrs]

private theorem map_ofStrictUpper_X {Idx : Type*} [LinearOrder Idx] {R₀ : Type*} [CommRing R₀]
    {M : Matrix Idx Idx R₀} (hM : M.IsAlternating) :
    (ofStrictUpper (MvPolynomial.X : {p : Idx × Idx // p.1 < p.2} →
      MvPolynomial {p : Idx × Idx // p.1 < p.2} ℤ)).map
        (MvPolynomial.eval₂Hom (Int.castRingHom R₀) (fun p ↦ M p.1.1 p.1.2)) = M := by
  calc (ofStrictUpper (MvPolynomial.X : {p : Idx × Idx // p.1 < p.2} → _)).map
        (MvPolynomial.eval₂Hom (Int.castRingHom R₀) (fun p ↦ M p.1.1 p.1.2))
      = ofStrictUpper (fun p : {p : Idx × Idx // p.1 < p.2} ↦ M p.1.1 p.1.2) := by
        ext i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [ofStrictUpper_apply, hij]
        · simp
        · simp [ofStrictUpper_apply, hji, hji.not_gt]
    _ = M := hM.ofStrictUpper_eq

/-- **Cayley's theorem.** Over every commutative ring `R` and for every `m : ℕ`, the square of the
Pfaffian of a `2m × 2m` alternating matrix `M` equals its determinant: `Pf(M) ^ 2 = det M`. -/
theorem IsAlternating.pfaffian_sq_eq_det {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) : hM.pfaffian ^ 2 = M.det := by
  let Idx := {p : Fin (2 * m) × Fin (2 * m) // p.1 < p.2}
  let A := MvPolynomial Idx ℤ
  let U : Matrix (Fin (2 * m)) (Fin (2 * m)) A := ofStrictUpper MvPolynomial.X
  have hU : U.IsAlternating := isAlternating_ofStrictUpper MvPolynomial.X
  let F := FractionRing A
  let ι : A →+* F := algebraMap A F
  let UF : Matrix (Fin (2 * m)) (Fin (2 * m)) F := U.map ι
  have hUF : UF.IsAlternating := hU.map ι
  have hU_det_ne : U.det ≠ 0 := by
    intro h0
    let φZ : A →+* ℤ := MvPolynomial.eval₂Hom (Int.castRingHom ℤ)
      (fun p : Idx ↦ symplecticBlockDiag m ℤ p.1.1 p.1.2)
    have hmapZ : φZ.mapMatrix U = symplecticBlockDiag m ℤ :=
      map_ofStrictUpper_X (isAlternating_symplecticBlockDiag m ℤ)
    have hdetZ := congrArg φZ h0
    rw [_root_.map_zero, φZ.map_det, hmapZ, det_symplecticBlockDiag] at hdetZ
    exact one_ne_zero hdetZ
  have hUF_det_ne : UF.det ≠ 0 := by
    rw [show UF = ι.mapMatrix U from rfl, ← ι.map_det]
    exact fun h ↦ hU_det_ne (IsFractionRing.injective A F (h.trans (_root_.map_zero ι).symm))
  obtain ⟨m', b, hb⟩ := hUF.isAlt_toBilin'.exists_basis_toMatrix_eq_J
    (LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hUF_det_ne)
  have hm' : m' = m := by
    have hcard := Fintype.card_congr (b.indexEquiv (Pi.basisFun F (Fin (2 * m))))
    simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega
  subst hm'
  let c : Module.Basis (Fin (2 * m')) F (Fin (2 * m') → F) := b.reindex (sumFinTwoPerm m')
  have hc : LinearMap.BilinForm.toMatrix c (toBilin' UF) = symplecticBlockDiag m' F := by
    rw [← reindex_sumFinTwoPerm_J, ← hb]
    ext i j
    simp [c]
  let P : Matrix (Fin (2 * m')) (Fin (2 * m')) F := c.toMatrix (Pi.basisFun F (Fin (2 * m')))
  have hUF_eq : UF = Pᵀ * symplecticBlockDiag m' F * P := by
    have hmul := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix c
      (Pi.basisFun F (Fin (2 * m'))) (toBilin' UF)
    rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin', hc] at hmul
    exact hmul.symm
  have hF_sq : hUF.pfaffian ^ 2 = UF.det := by
    let hsymp : (symplecticBlockDiag m' F).IsAlternating := isAlternating_symplecticBlockDiag m' F
    have hpf : hUF.pfaffian = (hsymp.congr P).pfaffian :=
      pfaffian_eq_of_eq hUF (hsymp.congr P) rfl fun i j ↦ congrFun (congrFun hUF_eq i) j
    rw [hpf, hsymp.pfaffian_congr P, pfaffian_symplecticBlockDiag, mul_one, hUF_eq, det_mul,
      det_mul, det_transpose, det_symplecticBlockDiag, mul_one, sq]
  have hA_sq : hU.pfaffian ^ 2 = U.det := by
    apply IsFractionRing.injective A F
    rw [map_pow, ← hU.map_pfaffian ι, ι.map_det]; exact hF_sq
  let ψ : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Idx ↦ M p.1.1 p.1.2)
  have hU_psi : U.map ψ = M := map_ofStrictUpper_X hM
  have hpf_psi : (hU.map ψ).pfaffian = hM.pfaffian :=
    pfaffian_eq_of_eq (hU.map ψ) hM rfl fun i j ↦ congrFun (congrFun hU_psi i) j
  have h := congrArg ψ hA_sq
  rw [map_pow, ← hU.map_pfaffian ψ, hpf_psi, ψ.map_det, RingHom.mapMatrix_apply, hU_psi] at h
  exact h

/-- For any finite index set `I` of even cardinality and any alternating matrix `M : Matrix I I R`
over a commutative ring `R`, `M.det` is a square in `R`. -/
theorem IsAlternating.isSquare_det_of_even [Fintype I] [DecidableEq I] {M : Matrix I I R}
    (hM : M.IsAlternating) (heven : Even (Fintype.card I)) : IsSquare M.det := by
  obtain ⟨m, hm⟩ := heven
  let e : I ≃ Fin (2 * m) := (Fintype.equivFin I).trans (finCongr (by omega))
  have hdet : M.det = (Matrix.reindex e e M).det := (det_reindex_self e M).symm
  have hN : (Matrix.reindex e e M).IsAlternating := hM.reindex e
  exact ⟨hN.pfaffian, by rw [hdet, ← hN.pfaffian_sq_eq_det, sq]⟩

/-- **Odd-dimensional vanishing of alternating determinants.** For any finite index set `I` of odd
cardinality and any alternating matrix `M : Matrix I I R` over an arbitrary commutative ring `R`,
`M.det = 0`. -/
theorem IsAlternating.det_eq_zero_of_odd [Fintype I] [DecidableEq I] {M : Matrix I I R}
    (hM : M.IsAlternating) (hodd : Odd (Fintype.card I)) : M.det = 0 := by
  obtain ⟨m, hm⟩ := hodd
  let e : I ≃ Fin (2 * m + 1) := (Fintype.equivFin I).trans (finCongr hm)
  let N : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) R := Matrix.reindex e e M
  have hN : N.IsAlternating := hM.reindex e
  rw [← det_reindex_self e M]
  let Idx := {p : Fin (2 * m + 1) × Fin (2 * m + 1) // p.1 < p.2}
  let B := MvPolynomial Idx ℤ
  let U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) B := ofStrictUpper MvPolynomial.X
  have hU : U.IsAlternating := isAlternating_ofStrictUpper MvPolynomial.X
  have hU_det : U.det = -U.det := by
    calc U.det = Uᵀ.det := (det_transpose U).symm
      _ = (-U).det := congrArg Matrix.det hU.1
      _ = (-1 : B) ^ (2 * m + 1) * U.det := by rw [det_neg, Fintype.card_fin]
      _ = -U.det := by rw [Odd.neg_one_pow ⟨m, rfl⟩, neg_one_mul]
  have hU_zero : U.det = 0 := by
    have h2 : (2 : B) * U.det = 0 := by rw [two_mul, eq_neg_iff_add_eq_zero.mp hU_det]
    have h2ne : (2 : B) ≠ 0 := by
      intro h0
      have hc := congrArg (MvPolynomial.constantCoeff (R := ℤ) (σ := Idx)) h0
      simp only [map_ofNat, _root_.map_zero] at hc; omega
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  let ψ : B →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p : Idx ↦ N p.1.1 p.1.2)
  have hU_psi : ψ.mapMatrix U = N := map_ofStrictUpper_X hN
  have h := congrArg ψ hU_zero
  rw [_root_.map_zero, ψ.map_det, hU_psi] at h
  exact h

/-- Whenever doubling is injective at zero in `R` (`∀ x : R, x + x = 0 → x = 0`), every
skew-symmetric matrix `M : Matrix I I R` (`Mᵀ = -M`) of odd size satisfies `M.det = 0`. -/
theorem _root_.PaperLib.Matrix.det_eq_zero_of_transpose_eq_neg_of_odd [Fintype I] [DecidableEq I]
    {M : Matrix I I R} (h2 : ∀ x : R, x + x = 0 → x = 0) (hM : Mᵀ = -M)
    (hodd : Odd (Fintype.card I)) : M.det = 0 :=
  ((isAlternating_iff_transpose_eq_neg h2 M).mpr hM).det_eq_zero_of_odd hodd

/-- Positive `[Nontrivial]` Pfaffian witness: over any nontrivial commutative ring `R₀`, the
`4 × 4` block-diagonal standard symplectic matrix `symplecticBlockDiag 2 R₀` is alternating with
nonzero Pfaffian `1 ≠ 0` and nonzero determinant `1 ≠ 0`. -/
theorem exists_pfaffian_ne_zero {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] :
    ∃ (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R₀) (hM : M.IsAlternating),
      hM.pfaffian ≠ 0 ∧ M.det ≠ 0 :=
  ⟨symplecticBlockDiag 2 R₀, isAlternating_symplecticBlockDiag 2 R₀,
    by rw [pfaffian_symplecticBlockDiag]; exact one_ne_zero,
    by rw [det_symplecticBlockDiag]; exact one_ne_zero⟩

/-- Negative `[Nontrivial]` degenerate-Pfaffian witness: over any nontrivial commutative ring
`R₀`, the `4 × 4` block-diagonal sum `blockDiagEven (symplecticBlockDiag 1 R₀) 0` is a nonzero
alternating matrix whose Pfaffian and determinant both vanish. -/
theorem exists_ne_zero_isAlternating_pfaffian_eq_zero {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] :
    ∃ (M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) R₀) (hM : M.IsAlternating),
      M ≠ 0 ∧ hM.pfaffian = 0 ∧ M.det = 0 := by
  let M₁ := symplecticBlockDiag 1 R₀
  let M₂ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R₀ := 0
  let hM₁ := isAlternating_symplecticBlockDiag 1 R₀
  let hM₂ : M₂.IsAlternating := isAlternating_zero
  let M := blockDiagEven M₁ M₂
  let hM := hM₁.blockDiagEven hM₂
  have hpf2 : hM₂.pfaffian = 0 := by
    rw [IsAlternating.pfaffian_one]
    rfl
  have hpf : hM.pfaffian = 0 := by
    rw [hM₁.pfaffian_blockDiagEven hM₂, hpf2, mul_zero]
  have hdet : M.det = 0 := by
    rw [← hM.pfaffian_sq_eq_det, hpf]
    simp
  refine ⟨M, hM, fun h0 ↦ ?_, hpf, hdet⟩
  have h01 : M 0 1 = 0 := by rw [h0]; rfl
  have h1 : (1 : R₀) = 0 := by
    simp [M, M₁, blockDiagEven_apply, symplecticBlockDiag_apply] at h01
  exact one_ne_zero h1

end Cayley

end Matrix
