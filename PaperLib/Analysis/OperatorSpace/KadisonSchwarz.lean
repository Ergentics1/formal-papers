module

public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Rectangular C⋆-Matrix Norms, Two-by-Two Contraction Positivity, and Kadison–Schwarz

Operator-norm identities for rectangular matrices over (possibly non-unital) C⋆-algebras on free
right Hilbert C⋆-modules, $2 \times 2$ block contraction positivity and diagonal block dominance,
the Kadison–Schwarz inequality for $2$-positive and completely positive linear maps, and complete
positivity of C⋆-conditional expectations.

## Main declarations

- `WithCStarModule.unop_pi_inner_mulOpposite`, `WithCStarModule.pi_norm_mulOpposite`,
  `WithCStarModule.norm_sum_star_mul_le`, `WithCStarModule.star_sum_mul_sum_le`: right Hilbert
  $A$-module inner product $\langle \xi, \eta \rangle_A = \sum_j \xi_j^* \eta_j$, Hilbert module
  norm $\|\xi\| = \|\sum_j \xi_j^* \xi_j\|^{1/2}$, and scalar and $A$-valued Cauchy–Schwarz
  inequalities on `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)`.
- `CStarMatrix.norm_conjTranspose`, `CStarMatrix.norm_mul_conjTranspose`,
  `CStarMatrix.norm_conjTranspose_mul`, `CStarMatrix.norm_mul_le`: rectangular C⋆-identities
  $\|M^*\| = \|M\|$ and $\|M M^*\| = \|M^* M\| = \|M\|^2$ on `CStarMatrix m n A`.
- `CStarMatrix.rightModCLM`, `CStarMatrix.norm_rightModCLM`,
  `CStarMatrix.inner_rightModCLM_left`, `CStarMatrix.rightModCLM_mul`: continuous right
  $A$-linear left-multiplication operator $L_M : A^n \to A^m$ with $\|L_M\| = \|M\|$, adjointness
  $\langle L_M \xi, \eta \rangle_A = \langle \xi, L_{M^*} \eta \rangle_A$, and multiplicativity
  $L_{M N} = L_M \circ L_N$.
- `CStarMatrix.twoByTwo`, `CStarMatrix.nonneg_twoByTwo_diag_iff`,
  `CStarMatrix.nonneg_twoByTwo_one_iff_norm_le_one`,
  `CStarMatrix.nonneg_and_norm_le_of_nonneg_twoByTwo`: $2 \times 2$ block matrix constructor,
  contraction characterization $0 \le \bigl(\begin{smallmatrix} 1 & x \\ x^* & 1
  \end{smallmatrix}\bigr) \iff \|x\| \le 1$, and diagonal block dominance $\|y\| \le \|p\|$.
- `LinearMap.map_star_of_cstarMatrix_fin_two`,
  `LinearMap.star_map_mul_map_le_of_cstarMatrix_fin_two`,
  `CompletelyPositiveMap.star_map_mul_map_le`,
  `CompletelyPositiveMap.star_map_mul_map_le_norm_map_one_smul`: adjoint preservation and the
  Kadison–Schwarz inequality $\varphi(a)^* \varphi(a) \le \varphi(a^* a)$ for unital $2$-positive
  and completely positive linear maps, together with unnormalized $\|\varphi(1)\|$-scaled forms.
- `TauCeti.CStarConditionalExpectation.instCompletelyPositiveMapClass`,
  `TauCeti.CStarConditionalExpectation.toCompletelyPositiveMap`,
  `TauCeti.CStarConditionalExpectation.map_cstarMatrix_nonneg`: complete positivity of
  C⋆-conditional expectations onto unital C⋆-subalgebra inclusions.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace WithCStarModule

/-! ### Free right Hilbert C⋆-module inner product, norm, and Cauchy–Schwarz -/

namespace WithCStarModule

section RightPi
variable {A n : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype n]

/-- The $A$-valued inner product on the free right Hilbert $A$-module `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)` is
$\langle \xi, \eta \rangle_A = \sum_j \xi_j^* \eta_j$. -/
@[simp, grind =]
theorem unop_pi_inner_mulOpposite (ξ η : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    MulOpposite.unop ⟪ξ, η⟫_Aᵐᵒᵖ = ∑ j, star (ξ j) * η j := by
  rw [WithCStarModule.pi_inner, Finset.unop_sum]
  rfl

/-- The Hilbert $A$-module norm on `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)` is
$\|\xi\| = \|\sum_j \xi_j^* \xi_j\|^{1/2}$. -/
theorem pi_norm_mulOpposite (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    ‖ξ‖ = √‖∑ j, star (ξ j) * ξ j‖ := by
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := Aᵐᵒᵖ) (x := ξ), ← MulOpposite.norm_unop,
    unop_pi_inner_mulOpposite]

/-- Scalar Cauchy–Schwarz inequality on the free right Hilbert $A$-module `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)`:
$\|\sum_j \xi_j^* \eta_j\| \le \|\xi\| \|\eta\|$. -/
theorem norm_sum_star_mul_le (ξ η : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    ‖∑ j, star (ξ j) * η j‖ ≤ ‖ξ‖ * ‖η‖ := by
  calc ‖∑ j, star (ξ j) * η j‖ = ‖MulOpposite.unop ⟪ξ, η⟫_Aᵐᵒᵖ‖ := by
        rw [unop_pi_inner_mulOpposite]
    _ = ‖⟪ξ, η⟫_Aᵐᵒᵖ‖ := MulOpposite.norm_unop _
    _ ≤ ‖ξ‖ * ‖η‖ := CStarModule.norm_inner_le C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)

/-- $A$-valued Cauchy–Schwarz inequality on `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)`:
$(\sum_j \xi_j^* \eta_j)^* (\sum_j \xi_j^* \eta_j) \le \|\xi\|^2 \sum_j \eta_j^* \eta_j$. -/
theorem star_sum_mul_sum_le (ξ η : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    star (∑ j, star (ξ j) * η j) * (∑ j, star (ξ j) * η j) ≤
      ‖ξ‖ ^ 2 • ∑ j, star (η j) * η j := by
  have hcs := MulOpposite.unop_le_unop.mpr
    (CStarModule.inner_mul_inner_swap_le (A := Aᵐᵒᵖ) (x := ξ) (y := η))
  rw [MulOpposite.unop_mul, ← CStarModule.star_inner, MulOpposite.unop_star,
    unop_pi_inner_mulOpposite, MulOpposite.unop_smul, unop_pi_inner_mulOpposite] at hcs
  exact hcs

end RightPi

end WithCStarModule

/-! ### Rectangular C⋆-matrix norms and right-module left-multiplication operators -/

namespace CStarMatrix

section Algebraic
variable {l m n : Type*}

/-- Conjugate transposition on rectangular C⋆-matrices is involutive. -/
@[simp, grind =]
theorem conjTranspose_conjTranspose {B : Type*} [InvolutiveStar B] (M : CStarMatrix m n B) :
    M.conjTranspose.conjTranspose = M := by
  ext i j
  simp

/-- Conjugate transpose reverses multiplication of rectangular C⋆-matrices:
$(M N)^* = N^* M^*$. -/
@[simp, grind =]
theorem conjTranspose_mul {B : Type*} [Fintype m] [NonUnitalNonAssocSemiring B] [StarRing B]
    (M : CStarMatrix l m B) (N : CStarMatrix m n B) :
    (M * N).conjTranspose = N.conjTranspose * M.conjTranspose := by
  ext k i
  simp [mul_apply]

end Algebraic

section NonUnitalAlgebraic
variable {l m n A : Type*} [NonUnitalCStarAlgebra A]

/-- Right-multiplication operators compose contravariantly on rectangular C⋆-matrices:
`toCLM N ∘L toCLM M = toCLM (M * N)`. -/
theorem toCLM_comp [Fintype l] [Fintype m] (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    (toCLM N).comp (toCLM M) = toCLM (M * N) := by
  ext v k
  simp only [ContinuousLinearMap.comp_apply, toCLM_apply_eq_sum,
    WithCStarModule.equiv_symm_pi_apply, mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

private def starToLeft (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) : C⋆ᵐᵒᵈ(A, n → A) :=
  (WithCStarModule.equiv A (n → A)).symm (fun j ↦ star (ξ j))

private def starToRight (v : C⋆ᵐᵒᵈ(A, n → A)) : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A) :=
  (WithCStarModule.equiv Aᵐᵒᵖ (n → A)).symm (fun j ↦ star (v j))

/-- The underlying $\mathbb{C}$-linear left-multiplication map $L_M : A^n \to A^m$ sending
$\xi \mapsto (i \mapsto \sum_j M_{i,j} \xi_j)$ on `C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)`. -/
def rightModLinearMap [Fintype n] (M : CStarMatrix m n A) :
    C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A) →ₗ[ℂ] C⋆ᵐᵒᵈ(Aᵐᵒᵖ, m → A) where
  toFun ξ := (WithCStarModule.equiv Aᵐᵒᵖ (m → A)).symm (fun i ↦ ∑ j, M i j * ξ j)
  map_add' ξ η := by
    ext i
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ξ := by
    ext i
    simp [mul_smul_comm, Finset.smul_sum]

/-- Explicit function formula for `CStarMatrix.rightModLinearMap`. -/
theorem rightModLinearMap_def [Fintype n] (M : CStarMatrix m n A) (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    M.rightModLinearMap ξ =
      (WithCStarModule.equiv Aᵐᵒᵖ (m → A)).symm (fun i ↦ ∑ j, M i j * ξ j) := rfl

/-- Coordinatewise evaluation of `CStarMatrix.rightModLinearMap`:
$(L_M \xi)_i = \sum_j M_{i,j} \xi_j$. -/
@[simp, grind =]
theorem rightModLinearMap_apply [Fintype n] (M : CStarMatrix m n A)
    (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) (i : m) :
    M.rightModLinearMap ξ i = ∑ j, M i j * ξ j := rfl

private lemma rightModLinearMap_eq_starToRight_toCLM [Fintype n]
    (M : CStarMatrix m n A) (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    M.rightModLinearMap ξ = starToRight (toCLM M.conjTranspose (starToLeft ξ)) := by
  ext i
  simp [rightModLinearMap_apply, starToRight, starToLeft, toCLM_apply_eq_sum]

end NonUnitalAlgebraic

section RectangularNorm
variable {l m n A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Submultiplicativity of the operator norm across rectangular C⋆-matrix multiplication:
$\|M N\| \le \|M\| \|N\|$. -/
theorem norm_mul_le [Fintype l] [Fintype m] [Fintype n]
    (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    ‖M * N‖ ≤ ‖M‖ * ‖N‖ := by
  calc ‖M * N‖ = ‖toCLM (M * N)‖ := rfl
    _ = ‖(toCLM N).comp (toCLM M)‖ := by rw [toCLM_comp]
    _ ≤ ‖toCLM N‖ * ‖toCLM M‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖M‖ * ‖N‖ := mul_comm _ _

private lemma sq_norm_le_norm_mul_conjTranspose [Fintype m] [Fintype n]
    (M : CStarMatrix m n A) :
    ‖M‖ ^ 2 ≤ ‖M * M.conjTranspose‖ := by
  have hbound : ‖toCLM M‖ ≤ √‖M * M.conjTranspose‖ := by
    refine (toCLM M).opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
    have hsq : ‖toCLM M v‖ ^ 2 ≤ ‖M * M.conjTranspose‖ * ‖v‖ ^ 2 := by
      calc ‖toCLM M v‖ ^ 2 = ‖⟪toCLM M v, toCLM M v⟫_A‖ := CStarModule.norm_sq_eq A
        _ = ‖⟪v, toCLM M.conjTranspose (toCLM M v)⟫_A‖ :=
          congrArg norm CStarMatrix.inner_toCLM_conjTranspose_right.symm
        _ = ‖⟪v, toCLM (M * M.conjTranspose) v⟫_A‖ := by
          rw [← ContinuousLinearMap.comp_apply, toCLM_comp]
        _ ≤ ‖v‖ * ‖toCLM (M * M.conjTranspose) v‖ := CStarModule.norm_inner_le _
        _ ≤ ‖v‖ * (‖toCLM (M * M.conjTranspose)‖ * ‖v‖) := by
          gcongr
          exact (toCLM (M * M.conjTranspose)).le_opNorm v
        _ = ‖M * M.conjTranspose‖ * ‖v‖ ^ 2 := by
          rw [← norm_def]
          ring
    have hrhs : 0 ≤ √‖M * M.conjTranspose‖ * ‖v‖ := by positivity
    refine (sq_le_sq₀ (norm_nonneg _) hrhs).mp ?_
    rwa [mul_pow, Real.sq_sqrt (norm_nonneg _)]
  calc ‖M‖ ^ 2 = ‖toCLM M‖ ^ 2 := rfl
    _ ≤ (√‖M * M.conjTranspose‖) ^ 2 :=
      pow_le_pow_left₀ (ContinuousLinearMap.opNorm_nonneg _) hbound 2
    _ = ‖M * M.conjTranspose‖ := Real.sq_sqrt (norm_nonneg _)

private lemma norm_le_norm_conjTranspose [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    ‖M‖ ≤ ‖M.conjTranspose‖ := by
  obtain h0 | hpos := (norm_nonneg M).eq_or_lt
  · rw [← h0]
    exact norm_nonneg _
  · have h1 : ‖M‖ * ‖M‖ ≤ ‖M.conjTranspose‖ * ‖M‖ := calc
      ‖M‖ * ‖M‖ = ‖M‖ ^ 2 := (sq ‖M‖).symm
      _ ≤ ‖M * M.conjTranspose‖ := sq_norm_le_norm_mul_conjTranspose M
      _ ≤ ‖M‖ * ‖M.conjTranspose‖ := norm_mul_le M M.conjTranspose
      _ = ‖M.conjTranspose‖ * ‖M‖ := mul_comm _ _
    exact le_of_mul_le_mul_right h1 hpos

/-- Conjugate transposition is isometric on rectangular C⋆-matrices:
$\|M^*\|_{M_{n,m}(A)} = \|M\|_{M_{m,n}(A)}$. -/
@[simp]
theorem norm_conjTranspose [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    ‖M.conjTranspose‖ = ‖M‖ :=
  le_antisymm
    ((norm_le_norm_conjTranspose M.conjTranspose).trans_eq
      (congrArg Norm.norm (conjTranspose_conjTranspose M)))
    (norm_le_norm_conjTranspose M)

/-- Rectangular C⋆-identity $\|M M^*\|_{M_{m,m}(A)} = \|M\|_{M_{m,n}(A)}^2$. -/
theorem norm_mul_conjTranspose [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    ‖M * M.conjTranspose‖ = ‖M‖ ^ 2 := by
  refine le_antisymm ?_ (sq_norm_le_norm_mul_conjTranspose M)
  calc ‖M * M.conjTranspose‖ ≤ ‖M‖ * ‖M.conjTranspose‖ := norm_mul_le M M.conjTranspose
    _ = ‖M‖ ^ 2 := by rw [norm_conjTranspose, sq]

/-- Rectangular C⋆-identity $\|M^* M\|_{M_{n,n}(A)} = \|M\|_{M_{m,n}(A)}^2$. -/
theorem norm_conjTranspose_mul [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    ‖M.conjTranspose * M‖ = ‖M‖ ^ 2 := by
  have h := norm_mul_conjTranspose M.conjTranspose
  rwa [conjTranspose_conjTranspose, norm_conjTranspose] at h

private lemma norm_starToLeft [Fintype n] (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    ‖starToLeft ξ‖ = ‖ξ‖ := by
  rw [WithCStarModule.pi_norm (starToLeft ξ), WithCStarModule.pi_norm_mulOpposite ξ]
  simp [starToLeft, WithCStarModule.inner_def]

private lemma norm_starToRight [Fintype n] (v : C⋆ᵐᵒᵈ(A, n → A)) :
    ‖starToRight v‖ = ‖v‖ := by
  rw [WithCStarModule.pi_norm_mulOpposite (starToRight v), WithCStarModule.pi_norm v]
  simp [starToRight, WithCStarModule.inner_def]

/-- Continuous $\mathbb{C}$-linear (and right $A$-linear) left-multiplication operator
$L_M : A^n \to A^m$ on free right Hilbert $A$-modules sending
$\xi \mapsto (i \mapsto \sum_j M_{i,j} \xi_j)$. -/
def rightModCLM [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A) →L[ℂ] C⋆ᵐᵒᵈ(Aᵐᵒᵖ, m → A) :=
  M.rightModLinearMap.mkContinuous ‖M‖ fun ξ ↦ by
    rw [rightModLinearMap_eq_starToRight_toCLM, norm_starToRight]
    calc ‖toCLM M.conjTranspose (starToLeft ξ)‖
        ≤ ‖toCLM M.conjTranspose‖ * ‖starToLeft ξ‖ := (toCLM M.conjTranspose).le_opNorm _
      _ = ‖M‖ * ‖ξ‖ := by rw [← norm_def, norm_conjTranspose, norm_starToLeft]

/-- Explicit underlying linear map characterization of `CStarMatrix.rightModCLM`. -/
theorem rightModCLM_def [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    (M.rightModCLM : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A) →ₗ[ℂ] C⋆ᵐᵒᵈ(Aᵐᵒᵖ, m → A)) = M.rightModLinearMap := rfl

/-- Coordinatewise evaluation of `CStarMatrix.rightModCLM`:
$(L_M \xi)_i = \sum_j M_{i,j} \xi_j$. -/
@[simp, grind =]
theorem rightModCLM_apply [Fintype m] [Fintype n] (M : CStarMatrix m n A)
    (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) (i : m) :
    M.rightModCLM ξ i = ∑ j, M i j * ξ j := rfl

/-- Right $A$-linearity of `CStarMatrix.rightModCLM`: $L_M(\xi \cdot a) = (L_M \xi) \cdot a$. -/
@[simp]
theorem rightModCLM_op_smul [Fintype m] [Fintype n] (M : CStarMatrix m n A)
    (a : A) (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) :
    M.rightModCLM (MulOpposite.op a • ξ) = MulOpposite.op a • M.rightModCLM ξ := by
  ext i
  simp [MulOpposite.smul_eq_mul_unop, Finset.sum_mul, mul_assoc]

/-- Left multiplication by the zero rectangular C⋆-matrix is the zero operator. -/
@[simp]
theorem rightModCLM_zero [Fintype m] [Fintype n] :
    (0 : CStarMatrix m n A).rightModCLM = 0 := by
  ext ξ i
  simp

/-- Left multiplication on free right Hilbert C⋆-modules is additive in the matrix:
$L_{M + N} = L_M + L_N$. -/
@[simp]
theorem rightModCLM_add [Fintype m] [Fintype n] (M N : CStarMatrix m n A) :
    (M + N).rightModCLM = M.rightModCLM + N.rightModCLM := by
  ext ξ i
  simp [add_mul, Finset.sum_add_distrib]

/-- Left multiplication on free right Hilbert C⋆-modules is $\mathbb{C}$-homogeneous in the
matrix: $L_{c M} = c L_M$. -/
@[simp]
theorem rightModCLM_smul [Fintype m] [Fintype n] (c : ℂ) (M : CStarMatrix m n A) :
    (c • M).rightModCLM = c • M.rightModCLM := by
  ext ξ i
  simp [smul_mul_assoc, Finset.smul_sum]

/-- Covariant multiplicativity $L_{M N} = L_M \circ L_N$ of `CStarMatrix.rightModCLM`. -/
@[simp]
theorem rightModCLM_mul [Fintype l] [Fintype m] [Fintype n]
    (M : CStarMatrix l m A) (N : CStarMatrix m n A) :
    (M * N).rightModCLM = M.rightModCLM.comp N.rightModCLM := by
  ext ξ i
  simp only [rightModCLM_apply, mul_apply, ContinuousLinearMap.comp_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- Adjointness of $L_M$ and $L_{M^*}$ for the right $A$-valued inner product:
$\langle L_M \xi, \eta \rangle_A = \langle \xi, L_{M^*} \eta \rangle_A$. -/
theorem inner_rightModCLM_left [Fintype m] [Fintype n] (M : CStarMatrix m n A)
    (ξ : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, n → A)) (η : C⋆ᵐᵒᵈ(Aᵐᵒᵖ, m → A)) :
    ⟪M.rightModCLM ξ, η⟫_Aᵐᵒᵖ = ⟪ξ, M.conjTranspose.rightModCLM η⟫_Aᵐᵒᵖ := by
  apply MulOpposite.unop_injective
  simp only [WithCStarModule.unop_pi_inner_mulOpposite, rightModCLM_apply, conjTranspose_apply,
    star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- The operator norm of left multiplication $L_M : A^n \to A^m$ on the free right Hilbert
$A$-modules equals the C⋆-matrix norm $\|M\|$. -/
@[simp]
theorem norm_rightModCLM [Fintype m] [Fintype n] (M : CStarMatrix m n A) :
    ‖M.rightModCLM‖ = ‖M‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg M) _) ?_
  rw [← norm_conjTranspose, norm_def]
  refine (toCLM M.conjTranspose).opNorm_le_bound (ContinuousLinearMap.opNorm_nonneg _) fun v ↦ ?_
  have hv : starToLeft (starToRight v) = v := by
    ext j
    simp [starToLeft, starToRight]
  calc ‖toCLM M.conjTranspose v‖
      = ‖starToRight (toCLM M.conjTranspose (starToLeft (starToRight v)))‖ := by
        rw [hv, norm_starToRight]
    _ = ‖M.rightModCLM (starToRight v)‖ := by
        rw [← rightModLinearMap_eq_starToRight_toCLM]
        rfl
    _ ≤ ‖M.rightModCLM‖ * ‖starToRight v‖ := M.rightModCLM.le_opNorm _
    _ = ‖M.rightModCLM‖ * ‖v‖ := by rw [norm_starToRight]

end RectangularNorm

section UnitalRightMod
variable {n C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
  [Fintype n] [DecidableEq n]

/-- Left multiplication by the identity C⋆-matrix is the identity operator on
`C⋆ᵐᵒᵈ(Cᵐᵒᵖ, n → C)`. -/
@[simp]
theorem rightModCLM_one :
    (1 : CStarMatrix n n C).rightModCLM = ContinuousLinearMap.id ℂ C⋆ᵐᵒᵈ(Cᵐᵒᵖ, n → C) := by
  ext ξ i
  simp only [rightModCLM_apply, one_apply, ite_mul, one_mul, zero_mul,
    ContinuousLinearMap.id_apply]
  exact (Finset.sum_ite_eq Finset.univ i (fun j ↦ ξ j)).trans (by simp)

end UnitalRightMod

/-! ### Two-by-two block matrices, contraction positivity, and block dominance -/

section TwoByTwoBasic
variable {R A B : Type*}

/-- The $2 \times 2$ C⋆-matrix $\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)$
in `CStarMatrix (Fin 2) (Fin 2) A`. -/
def twoByTwo (a b c d : A) : CStarMatrix (Fin 2) (Fin 2) A :=
  ofMatrix (Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d))

/-- Explicit matrix formula for `CStarMatrix.twoByTwo`. -/
theorem twoByTwo_def (a b c d : A) :
    twoByTwo a b c d = ofMatrix (Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)) := rfl

/-- Entrywise evaluation of `CStarMatrix.twoByTwo`. -/
@[simp, grind =]
theorem twoByTwo_apply (a b c d : A) (i j : Fin 2) :
    twoByTwo a b c d i j =
      if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d) := rfl

/-- Entrywise application of a function `f` to `CStarMatrix.twoByTwo`. -/
@[simp, grind =]
theorem map_twoByTwo (a b c d : A) (f : A → B) :
    (twoByTwo a b c d).map f = twoByTwo (f a) (f b) (f c) (f d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugate transpose of a $2 \times 2$ block C⋆-matrix:
$\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)^* =
\bigl(\begin{smallmatrix} a^* & c^* \\ b^* & d^* \end{smallmatrix}\bigr)$. -/
@[simp, grind =]
theorem conjTranspose_twoByTwo [Star A] (a b c d : A) :
    (twoByTwo a b c d).conjTranspose = twoByTwo (star a) (star c) (star b) (star d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Star involution of a $2 \times 2$ block C⋆-matrix:
$\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)^* =
\bigl(\begin{smallmatrix} a^* & c^* \\ b^* & d^* \end{smallmatrix}\bigr)$. -/
@[simp, grind =]
theorem star_twoByTwo [Star A] (a b c d : A) :
    star (twoByTwo a b c d) = twoByTwo (star a) (star c) (star b) (star d) :=
  conjTranspose_twoByTwo a b c d

/-- The $2 \times 2$ C⋆-matrix with all zero entries equals `0`. -/
@[simp, grind =]
theorem twoByTwo_zero [Zero A] : twoByTwo (0 : A) 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The $2 \times 2$ diagonal C⋆-matrix
$\bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 1 \end{smallmatrix}\bigr)$ equals `1`. -/
@[simp, grind =]
theorem twoByTwo_one [Zero A] [One A] : twoByTwo (1 : A) 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise addition of two $2 \times 2$ C⋆-matrices. -/
@[simp, grind =]
theorem twoByTwo_add [Add A] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    twoByTwo a₁ b₁ c₁ d₁ + twoByTwo a₂ b₂ c₂ d₂ =
      twoByTwo (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise subtraction of two $2 \times 2$ C⋆-matrices. -/
@[simp, grind =]
theorem twoByTwo_sub [Sub A] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    twoByTwo a₁ b₁ c₁ d₁ - twoByTwo a₂ b₂ c₂ d₂ =
      twoByTwo (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise negation of a $2 \times 2$ C⋆-matrix. -/
@[simp, grind =]
theorem twoByTwo_neg [Neg A] (a b c d : A) :
    -twoByTwo a b c d = twoByTwo (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise scalar multiplication on a $2 \times 2$ C⋆-matrix. -/
@[simp, grind =]
theorem smul_twoByTwo [SMul R A] (r : R) (a b c d : A) :
    r • twoByTwo a b c d = twoByTwo (r • a) (r • b) (r • c) (r • d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Block matrix product formula for two $2 \times 2$ C⋆-matrices. -/
@[simp, grind =]
theorem twoByTwo_mul [NonUnitalNonAssocSemiring A] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : A) :
    twoByTwo a₁ b₁ c₁ d₁ * twoByTwo a₂ b₂ c₂ d₂ =
      twoByTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]

end TwoByTwoBasic

section TwoByTwoNonUnital
variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Every diagonal entry $M_{i,i}$ of a positive C⋆-matrix $M \ge 0$ is positive in $A$. -/
theorem nonneg_diag_of_nonneg {n : Type*} [Fintype n] {M : CStarMatrix n n A}
    (hM : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [mul_apply]
  exact Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (R r i)

/-- The $(0, 0)$ entry of a positive $2 \times 2$ C⋆-matrix is positive. -/
theorem nonneg_topLeft_of_nonneg_twoByTwo {a b c d : A} (h : 0 ≤ twoByTwo a b c d) :
    0 ≤ a := by
  simpa using nonneg_diag_of_nonneg h 0

/-- The $(1, 1)$ entry of a positive $2 \times 2$ C⋆-matrix is positive. -/
theorem nonneg_botRight_of_nonneg_twoByTwo {a b c d : A} (h : 0 ≤ twoByTwo a b c d) :
    0 ≤ d := by
  simpa using nonneg_diag_of_nonneg h 1

/-- A diagonal $2 \times 2$ C⋆-matrix $\mathrm{diag}(a, d)$ is positive if and only if both
diagonal entries $a$ and $d$ are positive. -/
@[simp]
theorem nonneg_twoByTwo_diag_iff {a d : A} :
    0 ≤ twoByTwo a 0 0 d ↔ 0 ≤ a ∧ 0 ≤ d := by
  refine ⟨fun h ↦ ⟨nonneg_topLeft_of_nonneg_twoByTwo h, nonneg_botRight_of_nonneg_twoByTwo h⟩,
    fun ⟨ha, hd⟩ ↦ ?_⟩
  let r₁ := CFC.sqrt a
  let r₂ := CFC.sqrt d
  have hr₁ : star r₁ = r₁ := (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq
  have hr₂ : star r₂ = r₂ := (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq
  have hmul : star (twoByTwo r₁ 0 0 r₂) * twoByTwo r₁ 0 0 r₂ = twoByTwo a 0 0 d := by
    simp [r₁, r₂, hr₁, hr₂, CFC.sqrt_mul_sqrt_self a ha, CFC.sqrt_mul_sqrt_self d hd]
  rw [← hmul]
  exact star_mul_self_nonneg _

private lemma smul_nonneg_cstarMatrix {n : Type*} [Fintype n] {r : ℝ} (hr : 0 ≤ r)
    {M : CStarMatrix n n A} (hM : 0 ≤ M) : 0 ≤ r • M := by
  rw [nonneg_iff_forall_sum_nonneg]
  intro v
  have hv := nonneg_iff_forall_sum_nonneg.mp hM v
  have hpull : (∑ i, ∑ j, star (v i) * (r • M) i j * v j) =
      r • ∑ i, ∑ j, star (v i) * M i j * v j := by
    simp only [smul_apply, Finset.smul_sum, mul_smul_comm, smul_mul_assoc]
  rw [hpull]
  exact smul_nonneg hr hv

end TwoByTwoNonUnital

section TwoByTwoUnital
variable {C : Type*} [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- **Two-by-two contraction positivity**: in a unital C⋆-algebra $C$, an element $x \in C$
satisfies $\|x\| \le 1$ if and only if
$0 \le \bigl(\begin{smallmatrix} 1 & x \\ x^* & 1 \end{smallmatrix}\bigr)$ in $M_2(C)$. -/
theorem nonneg_twoByTwo_one_iff_norm_le_one (x : C) :
    0 ≤ twoByTwo 1 x (star x) 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hq := nonneg_iff_forall_sum_nonneg.mp h (fun i ↦ if i = 0 then -x else 1)
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, twoByTwo_apply, star_neg,
      mul_one, mul_neg, neg_mul, neg_neg] at hq
    have hle : star x * x ≤ 1 := by
      rw [← sub_nonneg]
      simpa [sub_eq_add_neg, add_comm] using hq
    have hnorm : ‖star x * x‖ ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg (star x * x) (star_mul_self_nonneg x)).mpr hle
    rw [CStarRing.norm_star_mul_self, ← sq] at hnorm
    exact (sq_le_one_iff₀ (norm_nonneg x)).mp hnorm
  · have hnorm : ‖star x * x‖ ≤ 1 := by
      rw [CStarRing.norm_star_mul_self]
      nlinarith [norm_nonneg x]
    have hle : star x * x ≤ 1 :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg (star x * x) (star_mul_self_nonneg x)).mp hnorm
    have hsub : 0 ≤ 1 - star x * x := sub_nonneg.mpr hle
    let d := CFC.sqrt (1 - star x * x)
    have hd_star : star d = d := (CFC.sqrt_nonneg _).isSelfAdjoint.star_eq
    have hd_sq : d * d = 1 - star x * x := CFC.sqrt_mul_sqrt_self _ hsub
    have hR : star (twoByTwo 1 x 0 d) * twoByTwo 1 x 0 d = twoByTwo 1 x (star x) 1 := by
      simp [d, hd_star, hd_sq]
    rw [← hR]
    exact star_mul_self_nonneg _

/-- Scaled two-by-two positivity characterization: for $r > 0$ in $\mathbb{R}$,
$0 \le \bigl(\begin{smallmatrix} r \cdot 1 & x \\ x^* & r \cdot 1 \end{smallmatrix}\bigr)$
if and only if $\|x\| \le r$. -/
theorem nonneg_twoByTwo_smul_one_iff_norm_le {r : ℝ} (hr : 0 < r) (x : C) :
    0 ≤ twoByTwo (r • 1) x (star x) (r • 1) ↔ ‖x‖ ≤ r := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · have hscale : 0 ≤ twoByTwo 1 (r⁻¹ • x) (star (r⁻¹ • x)) 1 := by
      have hsmul := smul_nonneg_cstarMatrix (inv_nonneg.mpr hr.le) h
      simpa [smul_smul, inv_mul_cancel₀ hr.ne', star_smul] using hsmul
    have hnorm : ‖r⁻¹ • x‖ ≤ 1 := (nonneg_twoByTwo_one_iff_norm_le_one (r⁻¹ • x)).mp hscale
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hnorm
    exact (inv_mul_le_one₀ hr).mp hnorm
  · have hnorm : ‖r⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_one₀ hr).mpr hx
    have h1 := (nonneg_twoByTwo_one_iff_norm_le_one (r⁻¹ • x)).mpr hnorm
    have hsmul := smul_nonneg_cstarMatrix hr.le h1
    simpa [smul_smul, mul_inv_cancel₀ hr.ne', star_smul] using hsmul

/-- **Two-by-two block dominance**: in a unital C⋆-algebra $C$, if
$0 \le \bigl(\begin{smallmatrix} p & y \\ y^* & p \end{smallmatrix}\bigr)$ in $M_2(C)$, then
$0 \le p$ in $C$ and $\|y\| \le \|p\|$. -/
theorem nonneg_and_norm_le_of_nonneg_twoByTwo {p y : C}
    (h : 0 ≤ twoByTwo p y (star y) p) :
    0 ≤ p ∧ ‖y‖ ≤ ‖p‖ := by
  have hp : 0 ≤ p := nonneg_topLeft_of_nonneg_twoByTwo h
  refine ⟨hp, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  set r : ℝ := ‖p‖ + ε
  have hr : 0 < r := add_pos_of_nonneg_of_pos (norm_nonneg p) hε
  have hp_le : p ≤ r • (1 : C) := by
    calc p ≤ algebraMap ℝ C ‖p‖ := (IsSelfAdjoint.of_nonneg hp).le_algebraMap_norm_self
      _ = ‖p‖ • (1 : C) := Algebra.algebraMap_eq_smul_one _
      _ ≤ r • (1 : C) := smul_le_smul_of_nonneg_right (by linarith) zero_le_one
  have hdiag : 0 ≤ twoByTwo (r • (1 : C) - p) 0 0 (r • (1 : C) - p) :=
    nonneg_twoByTwo_diag_iff.mpr ⟨sub_nonneg.mpr hp_le, sub_nonneg.mpr hp_le⟩
  have hsum : 0 ≤ twoByTwo (r • (1 : C)) y (star y) (r • (1 : C)) := by
    simpa using add_nonneg h hdiag
  exact (nonneg_twoByTwo_smul_one_iff_norm_le hr y).mp hsum

/-- Off-diagonal norm bound $\|y\| \le \|p\|$ from positivity of
$\bigl(\begin{smallmatrix} p & y \\ y^* & p \end{smallmatrix}\bigr)$. -/
theorem norm_le_of_nonneg_twoByTwo {p y : C} (h : 0 ≤ twoByTwo p y (star y) p) :
    ‖y‖ ≤ ‖p‖ :=
  (nonneg_and_norm_le_of_nonneg_twoByTwo h).2

end TwoByTwoUnital

end CStarMatrix

/-! ### Kadison–Schwarz inequality for 2-positive and completely positive maps -/

namespace LinearMap

section NonUnital
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every $2$-positive $\mathbb{C}$-linear map between (possibly non-unital) C⋆-algebras is
positive. -/
theorem map_nonneg_of_cstarMatrix_fin_two (φ : A →ₗ[ℂ] B)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) {a : A} (ha : 0 ≤ a) :
    0 ≤ φ a := by
  have hM : 0 ≤ CStarMatrix.twoByTwo a 0 0 0 :=
    CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨ha, le_rfl⟩
  have hφ := h2 _ hM
  rw [CStarMatrix.map_twoByTwo, map_zero] at hφ
  exact CStarMatrix.nonneg_topLeft_of_nonneg_twoByTwo hφ

/-- Bundled `PositiveLinearMap` associated to a $2$-positive $\mathbb{C}$-linear map between
(possibly non-unital) C⋆-algebras. -/
def toPositiveLinearMapOfFinTwo (φ : A →ₗ[ℂ] B)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) : A →ₚ[ℂ] B :=
  PositiveLinearMap.mk₀ φ fun _ hx ↦ φ.map_nonneg_of_cstarMatrix_fin_two h2 hx

/-- Explicit coercion characterization of `LinearMap.toPositiveLinearMapOfFinTwo`. -/
theorem toPositiveLinearMapOfFinTwo_def (φ : A →ₗ[ℂ] B)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) :
    (φ.toPositiveLinearMapOfFinTwo h2).toLinearMap = φ := rfl

/-- Evaluation of `LinearMap.toPositiveLinearMapOfFinTwo` agrees with the underlying linear
map. -/
@[simp, grind =]
theorem toPositiveLinearMapOfFinTwo_apply (φ : A →ₗ[ℂ] B)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) (a : A) :
    φ.toPositiveLinearMapOfFinTwo h2 a = φ a := rfl

/-- Every $2$-positive $\mathbb{C}$-linear map between (possibly non-unital) C⋆-algebras preserves
adjoints: $\varphi(a^*) = \varphi(a)^*$. -/
theorem map_star_of_cstarMatrix_fin_two (φ : A →ₗ[ℂ] B)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) (a : A) :
    φ (star a) = star (φ a) :=
  map_star (φ.toPositiveLinearMapOfFinTwo h2) a

end NonUnital

section Unital
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Kadison–Schwarz inequality** (contractive-at-unit form): if $\varphi : A \to B$ is a
$2$-positive $\mathbb{C}$-linear map between unital C⋆-algebras satisfying $\varphi(1) \le 1$, then
$\varphi(a)^* \varphi(a) \le \varphi(a^* a)$ for all $a \in A$. -/
theorem star_map_mul_map_le_of_map_one_le_one_of_cstarMatrix_fin_two (φ : A →ₗ[ℂ] B)
    (h1 : φ 1 ≤ 1) (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) (a : A) :
    star (φ a) * φ a ≤ φ (star a * a) := by
  have hA : 0 ≤ CStarMatrix.twoByTwo 1 a (star a) (star a * a) := by
    have hsq : star (CStarMatrix.twoByTwo (1 : A) a 0 0) * CStarMatrix.twoByTwo 1 a 0 0 =
        CStarMatrix.twoByTwo 1 a (star a) (star a * a) := by simp
    rw [← hsq]
    exact star_mul_self_nonneg _
  have hmap := h2 _ hA
  rw [CStarMatrix.map_twoByTwo, φ.map_star_of_cstarMatrix_fin_two h2 a] at hmap
  have hpad : 0 ≤ CStarMatrix.twoByTwo (1 - φ 1) 0 0 0 :=
    CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨sub_nonneg.mpr h1, le_rfl⟩
  have hB : 0 ≤ CStarMatrix.twoByTwo 1 (φ a) (star (φ a)) (φ (star a * a)) := by
    simpa using add_nonneg hmap hpad
  have hq := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hB
    (fun i ↦ if i = 0 then -φ a else 1)
  simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, CStarMatrix.twoByTwo_apply,
    star_neg, mul_one, mul_neg, neg_mul, neg_neg] at hq
  rw [← sub_nonneg]
  simpa [sub_eq_add_neg, add_comm] using hq

/-- **Kadison–Schwarz inequality**: for any unital $2$-positive $\mathbb{C}$-linear map
$\varphi : A \to B$ between unital C⋆-algebras, $\varphi(a)^* \varphi(a) \le \varphi(a^* a)$ for
all $a \in A$. -/
theorem star_map_mul_map_le_of_cstarMatrix_fin_two (φ : A →ₗ[ℂ] B) (h1 : φ 1 = 1)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) (a : A) :
    star (φ a) * φ a ≤ φ (star a * a) :=
  φ.star_map_mul_map_le_of_map_one_le_one_of_cstarMatrix_fin_two h1.le h2 a

/-- Unnormalized Kadison–Schwarz inequality: for any $2$-positive $\mathbb{C}$-linear map
$\varphi : A \to B$ between unital C⋆-algebras,
$\varphi(a)^* \varphi(a) \le \|\varphi(1)\| \cdot \varphi(a^* a)$. -/
theorem star_map_mul_map_le_norm_map_one_smul_of_cstarMatrix_fin_two (φ : A →ₗ[ℂ] B)
    (h2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map φ) (a : A) :
    star (φ a) * φ a ≤ ‖φ 1‖ • φ (star a * a) := by
  have h1_nonneg : 0 ≤ φ 1 := φ.map_nonneg_of_cstarMatrix_fin_two h2 zero_le_one
  obtain h0 | hpos := (norm_nonneg (φ 1)).eq_or_lt
  · have hφ1 : φ 1 = 0 := norm_eq_zero.mp h0.symm
    have hφa_norm : ‖φ a‖ = 0 := by
      have hA : 0 ≤ CStarMatrix.twoByTwo 1 a (star a) (‖a‖ ^ 2 • (1 : A)) := by
        have hle : star a * a ≤ ‖a‖ ^ 2 • (1 : A) := by
          rw [← Algebra.algebraMap_eq_smul_one]
          exact CStarAlgebra.star_mul_le_algebraMap_norm_sq a
        have hsq : star (CStarMatrix.twoByTwo (1 : A) a 0 0) * CStarMatrix.twoByTwo 1 a 0 0 =
            CStarMatrix.twoByTwo 1 a (star a) (star a * a) := by simp
        have hbase : 0 ≤ CStarMatrix.twoByTwo 1 a (star a) (star a * a) :=
          hsq ▸ star_mul_self_nonneg _
        have hpad : 0 ≤ CStarMatrix.twoByTwo 0 0 0 (‖a‖ ^ 2 • (1 : A) - star a * a) :=
          CStarMatrix.nonneg_twoByTwo_diag_iff.mpr ⟨le_rfl, sub_nonneg.mpr hle⟩
        simpa using add_nonneg hbase hpad
      have hB := h2 _ hA
      have hsmul1 : φ (‖a‖ ^ 2 • (1 : A)) = 0 := by
        rw [← Complex.coe_smul, map_smul, hφ1, smul_zero]
      rw [CStarMatrix.map_twoByTwo, hφ1, φ.map_star_of_cstarMatrix_fin_two h2 a, hsmul1] at hB
      have hdom := CStarMatrix.norm_le_of_nonneg_twoByTwo hB
      exact le_antisymm (by simpa using hdom) (norm_nonneg _)
    have hφa : φ a = 0 := norm_eq_zero.mp hφa_norm
    simp [hφa, ← h0]
  · let ψ : A →ₗ[ℂ] B := ((‖φ 1‖⁻¹ : ℝ) : ℂ) • φ
    have hψ1 : ψ 1 ≤ 1 := by
      have hle : φ 1 ≤ ‖φ 1‖ • (1 : B) := by
        rw [← Algebra.algebraMap_eq_smul_one]
        exact (IsSelfAdjoint.of_nonneg h1_nonneg).le_algebraMap_norm_self
      have hsmul := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      simpa [ψ, Complex.coe_smul, smul_smul, inv_mul_cancel₀ hpos.ne'] using hsmul
    have hψ2 : ∀ M : CStarMatrix (Fin 2) (Fin 2) A, 0 ≤ M → 0 ≤ M.map ψ := by
      intro M hM
      have hmap : M.map ψ = ‖φ 1‖⁻¹ • M.map φ := by
        ext i j
        simp [ψ, Complex.coe_smul]
      rw [hmap]
      exact CStarMatrix.smul_nonneg_cstarMatrix (inv_nonneg.mpr hpos.le) (h2 M hM)
    have hks := ψ.star_map_mul_map_le_of_map_one_le_one_of_cstarMatrix_fin_two hψ1 hψ2 a
    have hmul := smul_le_smul_of_nonneg_left hks (sq_nonneg ‖φ 1‖)
    have hinv_sq : ‖φ 1‖ ^ 2 * (‖φ 1‖⁻¹ * ‖φ 1‖⁻¹) = 1 := by
      field_simp [hpos.ne']
    have hinv_lin : ‖φ 1‖ ^ 2 * ‖φ 1‖⁻¹ = ‖φ 1‖ := by
      field_simp [hpos.ne']
    simpa [ψ, Complex.coe_smul, star_smul, smul_mul_smul_comm, smul_smul, hinv_sq, hinv_lin]
      using hmul

end Unital

end LinearMap

namespace CompletelyPositiveMap

section Unital
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- **Kadison–Schwarz inequality** for a unital completely positive map
$\varphi : A \to_{\mathrm{CP}} B$:
$\varphi(a)^* \varphi(a) \le \varphi(a^* a)$. -/
theorem star_map_mul_map_le (φ : A →CP B) (h1 : φ 1 = 1) (a : A) :
    star (φ a) * φ a ≤ φ (star a * a) :=
  φ.toLinearMap.star_map_mul_map_le_of_cstarMatrix_fin_two h1 (φ.map_cstarMatrix_nonneg' 2) a

/-- Contractive-at-unit Kadison–Schwarz inequality for $\varphi : A \to_{\mathrm{CP}} B$: if
$\varphi(1) \le 1$, then $\varphi(a)^* \varphi(a) \le \varphi(a^* a)$. -/
theorem star_map_mul_map_le_of_map_one_le_one (φ : A →CP B) (h1 : φ 1 ≤ 1) (a : A) :
    star (φ a) * φ a ≤ φ (star a * a) :=
  φ.toLinearMap.star_map_mul_map_le_of_map_one_le_one_of_cstarMatrix_fin_two h1
    (φ.map_cstarMatrix_nonneg' 2) a

/-- Unnormalized Kadison–Schwarz inequality for $\varphi : A \to_{\mathrm{CP}} B$:
$\varphi(a)^* \varphi(a) \le \|\varphi(1)\| \cdot \varphi(a^* a)$. -/
theorem star_map_mul_map_le_norm_map_one_smul (φ : A →CP B) (a : A) :
    star (φ a) * φ a ≤ ‖φ 1‖ • φ (star a * a) :=
  φ.toLinearMap.star_map_mul_map_le_norm_map_one_smul_of_cstarMatrix_fin_two
    (φ.map_cstarMatrix_nonneg' 2) a

end Unital

end CompletelyPositiveMap

/-! ### Complete positivity of C⋆-conditional expectations -/

namespace TauCeti.CStarConditionalExpectation

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] A}

/-- Every C⋆-conditional expectation $E : A \to B$ onto a unital C⋆-subalgebra inclusion
$\iota : B \hookrightarrow A$ is completely positive. -/
instance instCompletelyPositiveMapClass :
    CompletelyPositiveMapClass (TauCeti.CStarConditionalExpectation ι) A B where
  map_cstarMatrix_nonneg' E k M hM := by
    obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro b
    have hentry (i j : Fin k) :
        ((star R * R).map E) i j = ∑ r : Fin k, E (star (R r i) * R r j) := by
      simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, map_sum]
    have hswap :
        (∑ i, ∑ j, star (b i) * ((star R * R).map E) i j * b j) =
          ∑ r : Fin k, ∑ i, ∑ j, star (b i) * E (star (R r i) * R r j) * b j := by
      simp_rw [hentry, Finset.mul_sum, Finset.sum_mul]
      conv_lhs =>
        arg 2
        ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    exact Finset.sum_nonneg fun r _ ↦
      E.sum_star_mul_map_mul_nonneg Finset.univ (fun i ↦ R r i) b

/-- A C⋆-conditional expectation viewed as a bundled `CompletelyPositiveMap`. -/
def toCompletelyPositiveMap (E : TauCeti.CStarConditionalExpectation ι) : A →CP B :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap E

/-- Explicit characterization of `TauCeti.CStarConditionalExpectation.toCompletelyPositiveMap`. -/
theorem toCompletelyPositiveMap_def (E : TauCeti.CStarConditionalExpectation ι) :
    E.toCompletelyPositiveMap = CompletelyPositiveMapClass.toCompletelyPositiveLinearMap E := rfl

/-- Evaluation of `TauCeti.CStarConditionalExpectation.toCompletelyPositiveMap` agrees with the
conditional expectation. -/
@[simp, grind =]
theorem toCompletelyPositiveMap_apply (E : TauCeti.CStarConditionalExpectation ι) (a : A) :
    E.toCompletelyPositiveMap a = E a := rfl

/-- Entrywise application of a C⋆-conditional expectation preserves positivity on `n × n`
C⋆-matrices over any finite index type `n`. -/
theorem map_cstarMatrix_nonneg {n : Type*} [Fintype n]
    (E : TauCeti.CStarConditionalExpectation ι) {M : CStarMatrix n n A} (hM : 0 ≤ M) :
    0 ≤ M.map E :=
  E.toCompletelyPositiveMap.map_cstarMatrix_nonneg M hM

end TauCeti.CStarConditionalExpectation

/-! ### Domain-authentic non-vacuity and non-tautology witnesses -/

namespace CStarMatrix

/-- Positive witness for $2 \times 2$ contraction positivity on $\mathbb{C}$:
$0 \le \bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$ in $M_2(\mathbb{C})$. -/
theorem nonneg_twoByTwo_one_complex :
    0 ≤ twoByTwo (1 : ℂ) 1 1 1 := by
  simpa using (nonneg_twoByTwo_one_iff_norm_le_one (1 : ℂ)).mpr (by norm_num)

/-- Negative witness for $2 \times 2$ contraction positivity on $\mathbb{C}$:
$\bigl(\begin{smallmatrix} 1 & 2 \\ 2 & 1 \end{smallmatrix}\bigr)$ is not positive in
$M_2(\mathbb{C})$ since $\|2\| = 2 > 1$. -/
theorem not_nonneg_twoByTwo_two_complex :
    ¬ 0 ≤ twoByTwo (1 : ℂ) 2 2 1 := by
  have h := nonneg_twoByTwo_one_iff_norm_le_one (2 : ℂ)
  simpa using mt h.mp (by norm_num)

/-- Non-square $1 \times 2$ rectangular C⋆-norm witness on `CStarMatrix (Fin 1) (Fin 2) ℂ`:
the row vector $M = \begin{pmatrix} 3 & 4 \end{pmatrix}$ satisfies $\|M\| = 5$,
$\|M^*\| = 5$, $\|M M^*\| = 25$, and $\|M^* M\| = 25$. -/
theorem norm_oneByTwo_three_four_complex :
    let M : CStarMatrix (Fin 1) (Fin 2) ℂ :=
      ofMatrix (Matrix.of fun _ j ↦ if j = 0 then 3 else 4)
    ‖M‖ = 5 ∧ ‖M.conjTranspose‖ = 5 ∧
      ‖M * M.conjTranspose‖ = 25 ∧ ‖M.conjTranspose * M‖ = 25 := by
  intro M
  have hMM : M * M.conjTranspose = (25 : ℂ) • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [M, mul_apply, Fin.sum_univ_two, Complex.ext_iff]
    norm_num
  have hnorm_MM : ‖M * M.conjTranspose‖ = 25 := by
    rw [hMM, norm_smul, norm_one]
    norm_num
  have hsq : ‖M‖ ^ 2 = 5 ^ 2 := by
    rw [← norm_mul_conjTranspose, hnorm_MM]
    norm_num
  have hM : ‖M‖ = 5 := (sq_eq_sq₀ (norm_nonneg M) (by positivity)).mp hsq
  refine ⟨hM, ?_, hnorm_MM, ?_⟩
  · rw [norm_conjTranspose, hM]
  · rw [norm_conjTranspose_mul, hM]
    norm_num

end CStarMatrix

namespace TauCeti.CStarConditionalExpectation

/-- Strict Kadison–Schwarz witness on the nontrivial C⋆-algebra $\mathbb{C} \times \mathbb{C}$:
for the balanced conditional expectation $E(z_1, z_2) = \frac{1}{2} z_1 + \frac{1}{2} z_2$ and
$a = (2, 0)$, both $0 < E(a)^* E(a) = 1$ and $E(a)^* E(a) = 1 < 2 = E(a^* a)$ hold strictly. -/
theorem strict_star_map_mul_map_lt_prodConvex :
    let E := prodConvex (B := ℂ) (1 / 2) (by norm_num) (by norm_num)
    let a : ℂ × ℂ := (2, 0)
    0 < star (E a) * E a ∧ star (E a) * E a < E (star a * a) := by
  dsimp only
  simp only [prodConvex_apply, Prod.star_def, Prod.mul_def]
  norm_num [Complex.lt_def]

end TauCeti.CStarConditionalExpectation
