/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Virasoro.CoadjointOrbit
public import Mathlib.Algebra.Lie.SemiDirect
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth Matrix Loop Groups, Kac–Moody Coadjoint Orbits, and Virasoro Semidirect Products

Develops the smooth circle realization of matrix loop groups $L\,\mathrm{GL}_m(\mathbb{R})$,
untwisted matrix Kac–Moody central extensions $\widehat{L}\mathfrak{gl}_m(\mathbb{R})$, their
gauge coadjoint representations, and the circle-diffeomorphism semidirect product
$L\mathfrak{gl}_m(\mathbb{R}) \rtimes \mathrm{Vect}(S^1)$ together with the classical Sugawara
quadratic shift decoupling the gauge anomaly:

1. **Smooth matrix loop Lie algebra and group on $S^1$**:
   - `SmoothMatrixLoop m`: smooth $2\pi$-periodic maps $\mathbb{R} \to M_m(\mathbb{R})$ equipped
     with `AddCommGroup`, `Module ℝ`, `LieRing`, and `LieAlgebra ℝ` under pointwise matrix
     commutators, plus spatial differentiation `SmoothMatrixLoop.derivLoop`.
   - `SmoothMatrixLoopGroup m`: smooth $2\pi$-periodic invertible matrix loops
     $\mathbb{R} \to \mathrm{GL}_m(\mathbb{R})$ equipped with its full `Group` structure via
     Cramer's adjugate formula, together with the left Maurer–Cartan current
     `SmoothMatrixLoopGroup.leftMaurerCartan` ($g' g^{-1}$) and its 1-cocycle multiplication law.
2. **Untwisted Kac–Moody central extension and gauge coadjoint action**:
   - `loopTraceCocycle`: $\omega_{\mathrm{KM}}(\Lambda_1, \Lambda_2) = \frac{1}{2\pi}\int_0^{2\pi}
     \mathrm{Tr}(\Lambda_1(\theta)\Lambda'_2(\theta))\,d\theta$, antisymmetry, 2-cocycle Jacobi
     identity, non-vanishing harmonic witness, and the centrally extended Lie algebra
     `SmoothKacMoody m`.
   - `SmoothKacMoodyDual m`, `kacMoodyPairing`, finite gauge coadjoint action
     `kacMoodyCoadjointAct` ($A_g = g A g^{-1} + a g' g^{-1}$), finite adjoint action
     `kacMoodyAdjointAct` (group action by Lie algebra automorphisms), exact finite pairing
     invariance, linearization of `kacMoodyCoadjointAct` to `kacMoodyInfinitesimalCoadjoint`, and
     infinitesimal coadjoint pairing invariance.
3. **Semidirect derivation action and classical Sugawara quadratic shift**:
   - `circleVectToLoopDerivation m`: Lie algebra homomorphism
     $\mathrm{Vect}(S^1) \to \mathrm{Der}_{\mathbb{R}}(L\mathfrak{gl}_m(\mathbb{R}))$ sending
     $\xi \mapsto (\Lambda \mapsto \xi \Lambda')$, realizing the semidirect sum
     `SmoothMatrixLoop m ⋊⁅circleVectToLoopDerivation m⁆ SmoothCircleVect`.
   - `sugawaraShiftedPotential`: quadratic shift
     $\tilde{D}(\theta) = D(\theta) - \frac{1}{2\kappa}\mathrm{Tr}(A(\theta)^2)$ eliminating the
     pure gauge variation and intertwining the coupled semidirect coadjoint variation into the pure
     Virasoro third-order Bol operator `bolOperator3`.

## Main declarations

* `LieAlgebra.Virasoro.SmoothMatrixLoop`, `LieAlgebra.Virasoro.SmoothMatrixLoop.derivLoop`,
  `LieAlgebra.Virasoro.SmoothMatrixLoopGroup`,
  `LieAlgebra.Virasoro.SmoothMatrixLoopGroup.instGroup`,
  `LieAlgebra.Virasoro.SmoothMatrixLoopGroup.leftMaurerCartan`,
  `LieAlgebra.Virasoro.SmoothMatrixLoopGroup.leftMaurerCartan_mul`.
* `LieAlgebra.Virasoro.loopTraceCocycle`, `LieAlgebra.Virasoro.loopTraceCocycle_swap`,
  `LieAlgebra.Virasoro.loopTraceCocycle_jacobi`, `LieAlgebra.Virasoro.loopTraceCocycle_so2_ne_zero`,
  `LieAlgebra.Virasoro.SmoothKacMoody`.
* `LieAlgebra.Virasoro.SmoothKacMoodyDual`, `LieAlgebra.Virasoro.kacMoodyPairing`,
  `LieAlgebra.Virasoro.kacMoodyCoadjointAct`, `LieAlgebra.Virasoro.kacMoodyCoadjointAct_mul`,
  `LieAlgebra.Virasoro.kacMoodyAdjointAct`, `LieAlgebra.Virasoro.kacMoodyAdjointAct_mul`,
  `LieAlgebra.Virasoro.kacMoodyAdjointAct_lie`,
  `LieAlgebra.Virasoro.kacMoodyPairing_coadjointAct_adjointAct`,
  `LieAlgebra.Virasoro.kacMoodyInfinitesimalCoadjoint`,
  `LieAlgebra.Virasoro.hasDerivAt_kacMoodyCoadjointAct`,
  `LieAlgebra.Virasoro.kacMoodyPairing_infinitesimalCoadjoint`.
* `LieAlgebra.Virasoro.circleVectToLoopDerivation`,
  `LieAlgebra.Virasoro.sugawaraShiftedPotential`,
  `LieAlgebra.Virasoro.sugawaraShiftedPotential_coadjoint_decoupling`.
-/

public section

open Function MeasureTheory
open scoped ContDiff BigOperators Matrix

namespace LieAlgebra.Virasoro

private lemma contDiff_deriv_entry {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := by
  refine contDiff_of_differentiable_iteratedDeriv fun k _ ↦ ?_
  rw [iteratedDeriv_eq_iterate, ← iteratedDeriv_one, iteratedDeriv_eq_iterate,
    ← Function.iterate_add_apply, ← iteratedDeriv_eq_iterate]
  exact hf.differentiable_iteratedDeriv (k + 1)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top (k + 1)))

private lemma contDiff_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) =
        fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma contDiff_matrix_det {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j : Fin m, ContDiff ℝ ∞ (fun θ ↦ M θ i j)) :
    ContDiff ℝ ∞ (fun θ ↦ (M θ).det) := by
  have hfun : (fun θ ↦ (M θ).det) = fun θ ↦
      ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin m, M θ (σ k) k := by
    ext θ
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact contDiff_finset_sum Finset.univ fun σ _ ↦
    contDiff_const.mul (contDiff_finset_prod Finset.univ fun k _ ↦ hM (σ k) k)

private lemma contDiff_matrix_adjugate_entry {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j : Fin m, ContDiff ℝ ∞ (fun θ ↦ M θ i j)) (i j : Fin m) :
    ContDiff ℝ ∞ (fun θ ↦ (M θ).adjugate i j) := by
  have hfun : (fun θ ↦ (M θ).adjugate i j) =
      fun θ ↦ ((M θ).updateRow j (Pi.single i 1)).det := by
    ext θ
    rw [Matrix.adjugate_apply]
  rw [hfun]
  refine contDiff_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    have hconst : (fun θ ↦ (M θ).updateRow a (Pi.single i 1) a b) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ) b := by
      ext θ; simp
    rw [hconst]
    exact contDiff_const
  · have hentry : (fun θ ↦ (M θ).updateRow j (Pi.single i 1) a b) = fun θ ↦ M θ a b := by
      ext θ; simp [ha]
    rw [hentry]
    exact hM a b

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_matrix_trace {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hM : ∀ i j : Fin m, Continuous (fun θ ↦ M θ i j)) :
    Continuous (fun θ ↦ (M θ).trace) := by
  have hfun : (fun θ ↦ (M θ).trace) = fun θ ↦ ∑ i : Fin m, M θ i i := by
    ext θ; rfl
  rw [hfun]
  exact continuous_sum_finset Finset.univ fun i _ ↦ hM i i

private lemma continuous_matrix_mul_entry {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j : Fin m, Continuous (fun θ ↦ A θ i j))
    (hB : ∀ i j : Fin m, Continuous (fun θ ↦ B θ i j)) (i j : Fin m) :
    Continuous (fun θ ↦ (A θ * B θ) i j) := by
  have hfun : (fun θ ↦ (A θ * B θ) i j) = fun θ ↦ ∑ k : Fin m, A θ i k * B θ k j := by
    ext θ; exact Matrix.mul_apply
  rw [hfun]
  exact continuous_sum_finset Finset.univ fun k _ ↦ (hA i k).mul (hB k j)

private lemma hasDerivAt_matrix_trace_mul {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ} {θ : ℝ}
    (hA : ∀ i j : Fin m, DifferentiableAt ℝ (fun s ↦ A s i j) θ)
    (hB : ∀ i j : Fin m, DifferentiableAt ℝ (fun s ↦ B s i j) θ) :
    HasDerivAt (fun s ↦ (A s * B s).trace)
      (((Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) θ) * B θ).trace +
        (A θ * Matrix.of fun i j ↦ deriv (fun s ↦ B s i j) θ).trace) θ := by
  have hfun : (fun s ↦ (A s * B s).trace) =
      fun s ↦ ∑ i : Fin m, ∑ k : Fin m, A s i k * B s k i := by
    ext s; rfl
  rw [hfun]
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin m, ∑ k : Fin m, A s i k * B s k i)
      (∑ i : Fin m, ∑ k : Fin m,
        (deriv (fun s ↦ A s i k) θ * B θ k i +
          A θ i k * deriv (fun s ↦ B s k i) θ)) θ :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
      (hA i k).hasDerivAt.fun_mul (hB k i).hasDerivAt
  refine hsum.congr_deriv ?_
  change (∑ i : Fin m, ∑ k : Fin m,
      (deriv (fun s ↦ A s i k) θ * B θ k i + A θ i k * deriv (fun s ↦ B s k i) θ)) =
    (∑ i : Fin m, ∑ k : Fin m, deriv (fun s ↦ A s i k) θ * B θ k i) +
      ∑ i : Fin m, ∑ k : Fin m, A θ i k * deriv (fun s ↦ B s k i) θ
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib

/-! ### 1. Smooth Matrix Loop Lie Algebra and Loop Group on $S^1$ -/

/-- Smooth `2π`-periodic matrix loops $S^1 \to \mathfrak{gl}_m(\mathbb{R})$. -/
@[ext]
structure SmoothMatrixLoop (m : ℕ) where
  /-- Underlying matrix-valued map `ℝ → Matrix (Fin m) (Fin m) ℝ`. -/
  toFun : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Entrywise smoothness (`C^∞`) on `ℝ`. -/
  contDiff_entry : ∀ i j : Fin m, ContDiff ℝ ∞ (fun θ ↦ toFun θ i j)
  /-- `2π`-periodicity `Λ(θ + 2π) = Λ(θ)`. -/
  periodic : Periodic toFun (2 * Real.pi)

namespace SmoothMatrixLoop

instance instCoeFun {m : ℕ} : CoeFun (SmoothMatrixLoop m)
    (fun _ ↦ ℝ → Matrix (Fin m) (Fin m) ℝ) := ⟨toFun⟩

theorem differentiable_entry {m : ℕ} (Λ : SmoothMatrixLoop m) (i j : Fin m) :
    Differentiable ℝ (fun θ ↦ Λ θ i j) :=
  (Λ.contDiff_entry i j).differentiable (by simp)

theorem continuous_entry {m : ℕ} (Λ : SmoothMatrixLoop m) (i j : Fin m) :
    Continuous (fun θ ↦ Λ θ i j) :=
  (Λ.contDiff_entry i j).continuous

theorem periodic_entry {m : ℕ} (Λ : SmoothMatrixLoop m) (i j : Fin m) :
    Periodic (fun θ ↦ Λ θ i j) (2 * Real.pi) := fun θ ↦ by
  simpa using congrFun (congrFun (Λ.periodic θ) i) j

theorem contDiff_deriv_entry' {m : ℕ} (Λ : SmoothMatrixLoop m) (i j : Fin m) :
    ContDiff ℝ ∞ (fun θ ↦ deriv (fun s ↦ Λ s i j) θ) :=
  contDiff_deriv_entry (Λ.contDiff_entry i j)

theorem periodic_deriv_entry {m : ℕ} (Λ : SmoothMatrixLoop m) (i j : Fin m) :
    Periodic (fun θ ↦ deriv (fun s ↦ Λ s i j) θ) (2 * Real.pi) := fun θ ↦ by
  change deriv (fun s ↦ Λ s i j) (θ + 2 * Real.pi) = deriv (fun s ↦ Λ s i j) θ
  have hsh : (fun s ↦ Λ (s + 2 * Real.pi) i j) = fun s ↦ Λ s i j :=
    funext (Λ.periodic_entry i j)
  have h1 : deriv (fun s ↦ Λ (s + 2 * Real.pi) i j) θ =
      deriv (fun s ↦ Λ s i j) (θ + 2 * Real.pi) := by
    simpa using deriv_comp_add_const (fun s ↦ Λ s i j) (2 * Real.pi) θ
  rw [← h1, hsh]

instance instZero {m : ℕ} : Zero (SmoothMatrixLoop m) :=
  ⟨⟨0, fun _ _ ↦ contDiff_const, fun _ ↦ rfl⟩⟩

instance instAdd {m : ℕ} : Add (SmoothMatrixLoop m) :=
  ⟨fun A B ↦
    { toFun := fun θ ↦ A θ + B θ
      contDiff_entry := fun i j ↦ (A.contDiff_entry i j).add (B.contDiff_entry i j)
      periodic := fun θ ↦ by simp [A.periodic θ, B.periodic θ] }⟩

instance instNeg {m : ℕ} : Neg (SmoothMatrixLoop m) :=
  ⟨fun A ↦
    { toFun := fun θ ↦ -A θ
      contDiff_entry := fun i j ↦ (A.contDiff_entry i j).neg
      periodic := fun θ ↦ by simp [A.periodic θ] }⟩

instance instSub {m : ℕ} : Sub (SmoothMatrixLoop m) :=
  ⟨fun A B ↦
    { toFun := fun θ ↦ A θ - B θ
      contDiff_entry := fun i j ↦ (A.contDiff_entry i j).sub (B.contDiff_entry i j)
      periodic := fun θ ↦ by simp [A.periodic θ, B.periodic θ] }⟩

instance instAddCommGroup {m : ℕ} : AddCommGroup (SmoothMatrixLoop m) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ zero_add _)
  add_zero _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ add_zero _)
  neg_add_cancel _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ sub_eq_add_neg _ _)

instance instSMulReal {m : ℕ} : SMul ℝ (SmoothMatrixLoop m) :=
  ⟨fun r A ↦
    { toFun := fun θ ↦ r • A θ
      contDiff_entry := fun i j ↦ contDiff_const.mul (A.contDiff_entry i j)
      periodic := fun θ ↦ by simp [A.periodic θ] }⟩

instance instModule {m : ℕ} : Module ℝ (SmoothMatrixLoop m) where
  one_smul _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ one_smul _ _)
  mul_smul _ _ _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := by exact SmoothMatrixLoop.ext (funext fun _ ↦ zero_smul _ _)

@[simp, grind =] theorem zero_apply {m : ℕ} (θ : ℝ) :
    (0 : SmoothMatrixLoop m) θ = 0 := by rfl

@[simp, grind =] theorem add_apply {m : ℕ} (A B : SmoothMatrixLoop m) (θ : ℝ) :
    (A + B) θ = A θ + B θ := by rfl

@[simp, grind =] theorem neg_apply {m : ℕ} (A : SmoothMatrixLoop m) (θ : ℝ) :
    (-A) θ = -A θ := by rfl

@[simp, grind =] theorem sub_apply {m : ℕ} (A B : SmoothMatrixLoop m) (θ : ℝ) :
    (A - B) θ = A θ - B θ := by rfl

@[simp, grind =] theorem smul_apply {m : ℕ} (r : ℝ) (A : SmoothMatrixLoop m) (θ : ℝ) :
    (r • A) θ = r • A θ := by rfl

/-- Pointwise matrix multiplication of smooth matrix loops on $S^1$. -/
def mulLoop {m : ℕ} (A B : SmoothMatrixLoop m) : SmoothMatrixLoop m where
  toFun θ := A θ * B θ
  contDiff_entry i j := by
    have hfun : (fun θ ↦ (A θ * B θ) i j) = fun θ ↦ ∑ k : Fin m, A θ i k * B θ k j := by
      ext θ; exact Matrix.mul_apply
    rw [hfun]
    exact contDiff_finset_sum Finset.univ fun k _ ↦
      (A.contDiff_entry i k).mul (B.contDiff_entry k j)
  periodic θ := by simp [A.periodic θ, B.periodic θ]

@[simp, grind =]
theorem mulLoop_apply {m : ℕ} (A B : SmoothMatrixLoop m) (θ : ℝ) :
    mulLoop A B θ = A θ * B θ := by rfl

/-- Lie ring structure on `SmoothMatrixLoop m` via the pointwise matrix commutator
`⁅A, B⁆(θ) = A(θ) B(θ) - B(θ) A(θ)`. -/
instance instLieRing {m : ℕ} : LieRing (SmoothMatrixLoop m) where
  bracket A B := mulLoop A B - mulLoop B A
  add_lie A B C := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    change (A θ + B θ) * C θ - C θ * (A θ + B θ) =
      (A θ * C θ - C θ * A θ) + (B θ * C θ - C θ * B θ)
    noncomm_ring
  lie_add A B C := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    change A θ * (B θ + C θ) - (B θ + C θ) * A θ =
      (A θ * B θ - B θ * A θ) + (A θ * C θ - C θ * A θ)
    noncomm_ring
  lie_self A := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    change A θ * A θ - A θ * A θ = 0
    exact sub_self _
  leibniz_lie A B C := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    change A θ * (B θ * C θ - C θ * B θ) - (B θ * C θ - C θ * B θ) * A θ =
      ((A θ * B θ - B θ * A θ) * C θ - C θ * (A θ * B θ - B θ * A θ)) +
      (B θ * (A θ * C θ - C θ * A θ) - (A θ * C θ - C θ * A θ) * B θ)
    noncomm_ring

instance instLieAlgebra {m : ℕ} : LieAlgebra ℝ (SmoothMatrixLoop m) where
  lie_smul r A B := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    change A θ * (r • B θ) - (r • B θ) * A θ = r • (A θ * B θ - B θ * A θ)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

@[simp, grind =]
theorem lie_apply {m : ℕ} (A B : SmoothMatrixLoop m) (θ : ℝ) :
    ⁅A, B⁆ θ = A θ * B θ - B θ * A θ := by rfl

/-- Entrywise spatial differentiation `Λ ↦ Λ'` as an `ℝ`-linear endomorphism of
`SmoothMatrixLoop m`. -/
noncomputable def derivLoop (m : ℕ) : SmoothMatrixLoop m →ₗ[ℝ] SmoothMatrixLoop m where
  toFun Λ :=
    { toFun := fun θ ↦ Matrix.of fun i j ↦ deriv (fun s ↦ Λ s i j) θ
      contDiff_entry := fun i j ↦ Λ.contDiff_deriv_entry' i j
      periodic := fun θ ↦ by
        ext i j; exact Λ.periodic_deriv_entry i j θ }
  map_add' A B := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    ext i j
    exact deriv_add (A.differentiable_entry i j θ) (B.differentiable_entry i j θ)
  map_smul' r A := by
    refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
    ext i j
    exact deriv_const_mul r (A.differentiable_entry i j θ)

@[simp, grind =]
theorem derivLoop_apply {m : ℕ} (Λ : SmoothMatrixLoop m) (θ : ℝ) (i j : Fin m) :
    derivLoop m Λ θ i j = deriv (fun s ↦ Λ s i j) θ := by rfl

/-- Product rule `(A * B)' = A' * B + A * B'` on `SmoothMatrixLoop m`. -/
theorem derivLoop_mulLoop {m : ℕ} (A B : SmoothMatrixLoop m) (θ : ℝ) :
    derivLoop m (mulLoop A B) θ = derivLoop m A θ * B θ + A θ * derivLoop m B θ := by
  ext i j
  have hfun : (fun s ↦ mulLoop A B s i j) = fun s ↦ ∑ k : Fin m, A s i k * B s k j := by
    ext s; exact Matrix.mul_apply
  have hd : HasDerivAt (fun s ↦ ∑ k : Fin m, A s i k * B s k j)
      (∑ k : Fin m, (deriv (fun s ↦ A s i k) θ * B θ k j +
        A θ i k * deriv (fun s ↦ B s k j) θ)) θ :=
    HasDerivAt.fun_sum fun k _ ↦
      (A.differentiable_entry i k θ).hasDerivAt.fun_mul (B.differentiable_entry k j θ).hasDerivAt
  change deriv (fun s ↦ mulLoop A B s i j) θ =
    (∑ k : Fin m, deriv (fun s ↦ A s i k) θ * B θ k j) +
      ∑ k : Fin m, A θ i k * deriv (fun s ↦ B s k j) θ
  rw [hfun, hd.deriv, Finset.sum_add_distrib]

/-- Derivation rule `(⁅A, B⁆)' = ⁅A', B⁆ + ⁅A, B'⁆` for `derivLoop`. -/
theorem derivLoop_lie {m : ℕ} (A B : SmoothMatrixLoop m) (θ : ℝ) :
    derivLoop m ⁅A, B⁆ θ =
      (derivLoop m A θ * B θ - B θ * derivLoop m A θ) +
        (A θ * derivLoop m B θ - derivLoop m B θ * A θ) := by
  have hbr : ⁅A, B⁆ = mulLoop A B - mulLoop B A := rfl
  rw [hbr, map_sub, sub_apply, derivLoop_mulLoop, derivLoop_mulLoop]
  noncomm_ring

end SmoothMatrixLoop

/-- Smooth `2π`-periodic invertible matrix loops $S^1 \to \mathrm{GL}_m(\mathbb{R})$. -/
@[ext]
structure SmoothMatrixLoopGroup (m : ℕ) where
  /-- Underlying matrix-valued map `ℝ → Matrix (Fin m) (Fin m) ℝ`. -/
  toFun : ℝ → Matrix (Fin m) (Fin m) ℝ
  /-- Entrywise smoothness (`C^∞`) on `ℝ`. -/
  contDiff_entry : ∀ i j : Fin m, ContDiff ℝ ∞ (fun θ ↦ toFun θ i j)
  /-- `2π`-periodicity `g(θ + 2π) = g(θ)`. -/
  periodic : Periodic toFun (2 * Real.pi)
  /-- Pointwise invertibility `IsUnit (g(θ)).det` everywhere on `ℝ`. -/
  isUnit_det : ∀ θ : ℝ, IsUnit (toFun θ).det

namespace SmoothMatrixLoopGroup

instance instCoeFun {m : ℕ} : CoeFun (SmoothMatrixLoopGroup m)
    (fun _ ↦ ℝ → Matrix (Fin m) (Fin m) ℝ) := ⟨toFun⟩

/-- Underlying `SmoothMatrixLoop m` of an element of `SmoothMatrixLoopGroup m`. -/
def toLoop {m : ℕ} (g : SmoothMatrixLoopGroup m) : SmoothMatrixLoop m :=
  ⟨g.toFun, g.contDiff_entry, g.periodic⟩

@[simp, grind =]
theorem toLoop_apply {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    g.toLoop θ = g θ := by rfl

theorem det_ne_zero {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    (g θ).det ≠ 0 :=
  isUnit_iff_ne_zero.mp (g.isUnit_det θ)

theorem mul_inv_self_apply {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    g θ * (g θ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (g θ) (g.isUnit_det θ)

theorem inv_mul_self_apply {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    (g θ)⁻¹ * g θ = 1 :=
  Matrix.nonsing_inv_mul (g θ) (g.isUnit_det θ)

theorem contDiff_inv_entry {m : ℕ} (g : SmoothMatrixLoopGroup m) (i j : Fin m) :
    ContDiff ℝ ∞ (fun θ ↦ (g θ)⁻¹ i j) := by
  have hfun : (fun θ ↦ (g θ)⁻¹ i j) = fun θ ↦ (g θ).adjugate i j / (g θ).det := by
    ext θ
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, inv_mul_eq_div]
  rw [hfun]
  exact (contDiff_matrix_adjugate_entry g.contDiff_entry i j).div
    (contDiff_matrix_det g.contDiff_entry) g.det_ne_zero

/-- Group structure on `SmoothMatrixLoopGroup m` under pointwise matrix multiplication. -/
noncomputable instance instGroup {m : ℕ} : Group (SmoothMatrixLoopGroup m) where
  one :=
    { toFun := fun _ ↦ 1
      contDiff_entry := fun i j ↦ by
        have hc : (fun _ : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j) =
            fun _ ↦ if i = j then 1 else 0 := by ext _; simp [Matrix.one_apply]
        rw [hc]; exact contDiff_const
      periodic := fun _ ↦ rfl
      isUnit_det := fun _ ↦ by simp }
  mul g h :=
    { toFun := fun θ ↦ g θ * h θ
      contDiff_entry := fun i j ↦ by
        have heq : (fun θ ↦ (g θ * h θ) i j) =
            fun θ ↦ (SmoothMatrixLoop.mulLoop g.toLoop h.toLoop) θ i j := by
          ext θ; simp
        rw [heq]
        exact (SmoothMatrixLoop.mulLoop g.toLoop h.toLoop).contDiff_entry i j
      periodic := fun θ ↦ by simp [g.periodic θ, h.periodic θ]
      isUnit_det := fun θ ↦ by
        rw [Matrix.det_mul]
        exact (g.isUnit_det θ).mul (h.isUnit_det θ) }
  inv g :=
    { toFun := fun θ ↦ (g θ)⁻¹
      contDiff_entry := g.contDiff_inv_entry
      periodic := fun θ ↦ by simp [g.periodic θ]
      isUnit_det := fun θ ↦ by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact isUnit_iff_ne_zero.mpr (inv_ne_zero (g.det_ne_zero θ)) }
  one_mul _ := by exact SmoothMatrixLoopGroup.ext (funext fun _ ↦ Matrix.one_mul _)
  mul_one _ := by exact SmoothMatrixLoopGroup.ext (funext fun _ ↦ Matrix.mul_one _)
  mul_assoc _ _ _ := by exact SmoothMatrixLoopGroup.ext (funext fun _ ↦ Matrix.mul_assoc _ _ _)
  inv_mul_cancel g := by exact SmoothMatrixLoopGroup.ext (funext g.inv_mul_self_apply)

@[simp, grind =] theorem one_apply {m : ℕ} (θ : ℝ) :
    (1 : SmoothMatrixLoopGroup m) θ = 1 := by rfl

@[simp, grind =] theorem mul_apply {m : ℕ} (g h : SmoothMatrixLoopGroup m) (θ : ℝ) :
    (g * h) θ = g θ * h θ := by rfl

@[simp, grind =] theorem inv_apply {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    g⁻¹ θ = (g θ)⁻¹ := by rfl

/-- Left Maurer–Cartan current `(L(g))(θ) = g'(θ) * (g(θ))⁻¹` in `SmoothMatrixLoop m`. -/
noncomputable def leftMaurerCartan {m : ℕ} (g : SmoothMatrixLoopGroup m) :
    SmoothMatrixLoop m :=
  SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.derivLoop m g.toLoop) g⁻¹.toLoop

@[simp, grind =]
theorem leftMaurerCartan_apply {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    leftMaurerCartan g θ = SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹ := by rfl

@[simp, grind =]
theorem leftMaurerCartan_one {m : ℕ} :
    leftMaurerCartan (1 : SmoothMatrixLoopGroup m) = 0 := by
  apply SmoothMatrixLoop.ext; ext θ i j
  have h0 : SmoothMatrixLoop.derivLoop m (1 : SmoothMatrixLoopGroup m).toLoop θ = 0 := by
    ext a b
    change deriv (fun _ : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) a b) θ = 0
    exact deriv_const θ _
  simp [leftMaurerCartan_apply, h0]

/-- **1-cocycle multiplication law for `leftMaurerCartan`**:
`leftMaurerCartan (g * h) θ = leftMaurerCartan g θ + g θ * leftMaurerCartan h θ * (g θ)⁻¹`. -/
theorem leftMaurerCartan_mul {m : ℕ} (g h : SmoothMatrixLoopGroup m) (θ : ℝ) :
    leftMaurerCartan (g * h) θ =
      leftMaurerCartan g θ + g θ * leftMaurerCartan h θ * (g θ)⁻¹ := by
  have hloop : (g * h).toLoop = SmoothMatrixLoop.mulLoop g.toLoop h.toLoop := rfl
  have hinv : (g θ * h θ)⁻¹ = (h θ)⁻¹ * (g θ)⁻¹ :=
    Matrix.mul_inv_rev (g θ) (h θ)
  rw [leftMaurerCartan_apply, hloop, SmoothMatrixLoop.derivLoop_mulLoop, mul_apply, hinv,
    leftMaurerCartan_apply, leftMaurerCartan_apply, toLoop_apply, toLoop_apply, add_mul]
  have h1 : SmoothMatrixLoop.derivLoop m g.toLoop θ * h θ * ((h θ)⁻¹ * (g θ)⁻¹) =
      SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h θ) (h θ)⁻¹, h.mul_inv_self_apply θ, Matrix.one_mul]
  have h2 : g θ * SmoothMatrixLoop.derivLoop m h.toLoop θ * ((h θ)⁻¹ * (g θ)⁻¹) =
      g θ * (SmoothMatrixLoop.derivLoop m h.toLoop θ * (h θ)⁻¹) * (g θ)⁻¹ := by
    simp only [Matrix.mul_assoc]
  rw [h1, h2]

end SmoothMatrixLoopGroup

/-! ### 2. Kac–Moody Trace 2-Cocycle, Smooth Kac–Moody Algebra, and Gauge Coadjoint Action -/

/-- The untwisted Kac–Moody trace 2-cocycle on `SmoothMatrixLoop m`:
`ω_KM(Λ₁, Λ₂) = (1 / 2π) ∫_0^{2π} Tr(Λ₁(θ) Λ₂'(θ)) dθ`. -/
noncomputable def loopTraceCocycle {m : ℕ} (Λ₁ Λ₂ : SmoothMatrixLoop m) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Matrix.trace (Λ₁ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ)

theorem loopTraceCocycle_def {m : ℕ} (Λ₁ Λ₂ : SmoothMatrixLoop m) :
    loopTraceCocycle Λ₁ Λ₂ = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace (Λ₁ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ) := by rfl

private lemma intervalIntegrable_trace_loop_mul {m : ℕ}
    (A B : SmoothMatrixLoop m) :
    IntervalIntegrable (fun θ ↦ (A θ * B θ).trace) volume 0 (2 * Real.pi) :=
  (continuous_matrix_trace (continuous_matrix_mul_entry
    A.continuous_entry B.continuous_entry)).intervalIntegrable _ _

/-- Antisymmetry of `loopTraceCocycle`:
`loopTraceCocycle Λ₂ Λ₁ = -loopTraceCocycle Λ₁ Λ₂`. -/
theorem loopTraceCocycle_swap {m : ℕ} (Λ₁ Λ₂ : SmoothMatrixLoop m) :
    loopTraceCocycle Λ₂ Λ₁ = -loopTraceCocycle Λ₁ Λ₂ := by
  rw [loopTraceCocycle_def, loopTraceCocycle_def]
  have htr_deriv : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ Matrix.trace (Λ₁ s * Λ₂ s))
        (Matrix.trace (SmoothMatrixLoop.derivLoop m Λ₁ θ * Λ₂ θ) +
          Matrix.trace (Λ₁ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ)) θ := fun θ ↦
    hasDerivAt_matrix_trace_mul (fun i j ↦ Λ₁.differentiable_entry i j θ)
      (fun i j ↦ Λ₂.differentiable_entry i j θ)
  have hper : Periodic (fun s ↦ Matrix.trace (Λ₁ s * Λ₂ s)) (2 * Real.pi) := fun θ ↦ by
    simp [Λ₁.periodic θ, Λ₂.periodic θ]
  have hi1 := intervalIntegrable_trace_loop_mul (SmoothMatrixLoop.derivLoop m Λ₁) Λ₂
  have hi2 := intervalIntegrable_trace_loop_mul Λ₁ (SmoothMatrixLoop.derivLoop m Λ₂)
  have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Matrix.trace (SmoothMatrixLoop.derivLoop m Λ₁ θ * Λ₂ θ) +
        Matrix.trace (Λ₁ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ htr_deriv x) (hi1.add hi2)]
    have hp0 := hper 0
    simp only [zero_add] at hp0
    rw [hp0, sub_self]
  rw [intervalIntegral.integral_add hi1 hi2] at hzero
  have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace (Λ₂ θ * SmoothMatrixLoop.derivLoop m Λ₁ θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (SmoothMatrixLoop.derivLoop m Λ₁ θ * Λ₂ θ) :=
    intervalIntegral.integral_congr fun _ _ ↦ Matrix.trace_mul_comm _ _
  rw [hcomm]
  linear_combination (1 / (2 * Real.pi)) * hzero

@[simp, grind =]
theorem loopTraceCocycle_self {m : ℕ} (Λ : SmoothMatrixLoop m) :
    loopTraceCocycle Λ Λ = 0 := by
  linarith [loopTraceCocycle_swap Λ Λ]

/-- **2-cocycle Jacobi identity** for `loopTraceCocycle` on `SmoothMatrixLoop m`. -/
theorem loopTraceCocycle_jacobi {m : ℕ} (Λ₁ Λ₂ Λ₃ : SmoothMatrixLoop m) :
    loopTraceCocycle ⁅Λ₁, Λ₂⁆ Λ₃ + loopTraceCocycle ⁅Λ₂, Λ₃⁆ Λ₁ +
      loopTraceCocycle ⁅Λ₃, Λ₁⁆ Λ₂ = 0 := by
  rw [loopTraceCocycle_def, loopTraceCocycle_def, loopTraceCocycle_def]
  have hint (A B : SmoothMatrixLoop m) :
      IntervalIntegrable (fun θ ↦ Matrix.trace (A θ * SmoothMatrixLoop.derivLoop m B θ))
        volume 0 (2 * Real.pi) :=
    intervalIntegrable_trace_loop_mul A (SmoothMatrixLoop.derivLoop m B)
  have hsum_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (⁅Λ₁, Λ₂⁆ θ * SmoothMatrixLoop.derivLoop m Λ₃ θ)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (⁅Λ₂, Λ₃⁆ θ * SmoothMatrixLoop.derivLoop m Λ₁ θ)) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (⁅Λ₃, Λ₁⁆ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Matrix.trace (SmoothMatrixLoop.derivLoop m ⁅Λ₁, Λ₂⁆ θ * Λ₃ θ) +
          Matrix.trace (⁅Λ₁, Λ₂⁆ θ * SmoothMatrixLoop.derivLoop m Λ₃ θ)) := by
    rw [← intervalIntegral.integral_add (hint ⁅Λ₁, Λ₂⁆ Λ₃) (hint ⁅Λ₂, Λ₃⁆ Λ₁),
      ← intervalIntegral.integral_add ((hint ⁅Λ₁, Λ₂⁆ Λ₃).add (hint ⁅Λ₂, Λ₃⁆ Λ₁))
        (hint ⁅Λ₃, Λ₁⁆ Λ₂)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [SmoothMatrixLoop.derivLoop_lie Λ₁ Λ₂ θ]
    simp only [SmoothMatrixLoop.lie_apply, add_mul, sub_mul, Matrix.trace_add, Matrix.trace_sub]
    have hc1 : Matrix.trace (Λ₂ θ * Λ₃ θ * SmoothMatrixLoop.derivLoop m Λ₁ θ) =
        Matrix.trace (SmoothMatrixLoop.derivLoop m Λ₁ θ * Λ₂ θ * Λ₃ θ) := by
      rw [Matrix.trace_mul_comm (Λ₂ θ * Λ₃ θ), Matrix.mul_assoc]
    have hc2 : Matrix.trace (Λ₃ θ * Λ₂ θ * SmoothMatrixLoop.derivLoop m Λ₁ θ) =
        Matrix.trace (Λ₂ θ * SmoothMatrixLoop.derivLoop m Λ₁ θ * Λ₃ θ) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Λ₃ θ)]
    have hc3 : Matrix.trace (Λ₃ θ * Λ₁ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ) =
        Matrix.trace (Λ₁ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ * Λ₃ θ) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Λ₃ θ)]
    have hc4 : Matrix.trace (Λ₁ θ * Λ₃ θ * SmoothMatrixLoop.derivLoop m Λ₂ θ) =
        Matrix.trace (SmoothMatrixLoop.derivLoop m Λ₂ θ * Λ₁ θ * Λ₃ θ) := by
      rw [Matrix.trace_mul_comm (Λ₁ θ * Λ₃ θ), Matrix.mul_assoc]
    linarith
  have hd_tot : ∀ θ : ℝ,
      HasDerivAt (fun s ↦ Matrix.trace (⁅Λ₁, Λ₂⁆ s * Λ₃ s))
        (Matrix.trace (SmoothMatrixLoop.derivLoop m ⁅Λ₁, Λ₂⁆ θ * Λ₃ θ) +
          Matrix.trace (⁅Λ₁, Λ₂⁆ θ * SmoothMatrixLoop.derivLoop m Λ₃ θ)) θ := fun θ ↦
    hasDerivAt_matrix_trace_mul (fun i j ↦ ⁅Λ₁, Λ₂⁆.differentiable_entry i j θ)
      (fun i j ↦ Λ₃.differentiable_entry i j θ)
  have hi_tot :=
    (intervalIntegrable_trace_loop_mul (SmoothMatrixLoop.derivLoop m ⁅Λ₁, Λ₂⁆) Λ₃).add
      (hint ⁅Λ₁, Λ₂⁆ Λ₃)
  have htot_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (Matrix.trace (SmoothMatrixLoop.derivLoop m ⁅Λ₁, Λ₂⁆ θ * Λ₃ θ) +
        Matrix.trace (⁅Λ₁, Λ₂⁆ θ * SmoothMatrixLoop.derivLoop m Λ₃ θ))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd_tot x) hi_tot]
    have hp0 : ⁅Λ₁, Λ₂⁆ (2 * Real.pi) * Λ₃ (2 * Real.pi) = ⁅Λ₁, Λ₂⁆ 0 * Λ₃ 0 := by
      simpa using congrArg₂ (· * ·) (⁅Λ₁, Λ₂⁆.periodic 0) (Λ₃.periodic 0)
    rw [hp0, sub_self]
  rw [htot_zero] at hsum_int
  linear_combination (1 / (2 * Real.pi)) * hsum_int

/-- Non-vanishing witness for `loopTraceCocycle` on fundamental `so(2)` cosine/sine loops:
`loopTraceCocycle (cos • J) (sin • J) = -1` where `J = [[0, 1], [-1, 0]]`. -/
theorem loopTraceCocycle_so2_ne_zero :
    ∃ Λ₁ Λ₂ : SmoothMatrixLoop 2, loopTraceCocycle Λ₁ Λ₂ = -1 := by
  let Lcos : SmoothMatrixLoop 2 :=
    { toFun := fun θ ↦ !![0, Real.cos θ; -Real.cos θ, 0]
      contDiff_entry := fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact contDiff_const
        · exact Real.contDiff_cos
        · exact Real.contDiff_cos.neg
        · exact contDiff_const
      periodic := fun θ ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_periodic θ] }
  let Lsin : SmoothMatrixLoop 2 :=
    { toFun := fun θ ↦ !![0, Real.sin θ; -Real.sin θ, 0]
      contDiff_entry := fun i j ↦ by
        fin_cases i <;> fin_cases j
        · exact contDiff_const
        · exact Real.contDiff_sin
        · exact Real.contDiff_sin.neg
        · exact contDiff_const
      periodic := fun θ ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Real.sin_periodic θ] }
  refine ⟨Lcos, Lsin, ?_⟩
  rw [loopTraceCocycle_def]
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace (Lcos θ * SmoothMatrixLoop.derivLoop 2 Lsin θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (-2 : ℝ) * Real.cos θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hd01 : deriv (fun s ↦ Lsin s 0 1) θ = Real.cos θ := congrFun Real.deriv_sin θ
    have hd10 : deriv (fun s ↦ Lsin s 1 0) θ = -Real.cos θ := by
      change deriv (fun s ↦ -Real.sin s) θ = -Real.cos θ
      exact (Real.hasDerivAt_sin θ).neg.deriv
    have hd00 : deriv (fun s ↦ Lsin s 0 0) θ = 0 := deriv_const θ 0
    have hd11 : deriv (fun s ↦ Lsin s 1 1) θ = 0 := deriv_const θ 0
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
      SmoothMatrixLoop.derivLoop_apply, hd00, hd01, hd10, hd11]
    change (0 * 0 + Real.cos θ * -Real.cos θ) + (-Real.cos θ * Real.cos θ + 0 * 0) =
      (-2 : ℝ) * Real.cos θ ^ 2
    ring
  rw [hint_eq, intervalIntegral.integral_const_mul]
  have hcos_sq : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
    have htrig : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((1 : ℝ) - Real.sin θ ^ 2) :=
      intervalIntegral.integral_congr fun θ _ ↦ by linarith [Real.sin_sq_add_cos_sq θ]
    have hi_sin : IntervalIntegrable (fun θ ↦ Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
      (Continuous.pow Real.continuous_sin 2).intervalIntegrable _ _
    rw [htrig, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) hi_sin,
      integral_sin_sq]
    simp [Real.sin_zero]
    ring
  rw [hcos_sq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

/-- Smooth centrally extended matrix Kac–Moody Lie algebra
$L\mathfrak{gl}_m(\mathbb{R}) \oplus \mathbb{R}$. -/
@[ext]
structure SmoothKacMoody (m : ℕ) where
  /-- Matrix-loop component in $L\mathfrak{gl}_m(\mathbb{R})$. -/
  loop : SmoothMatrixLoop m
  /-- Central scalar component in $\mathbb{R}$. -/
  central : ℝ

namespace SmoothKacMoody

instance instZero {m : ℕ} : Zero (SmoothKacMoody m) := ⟨⟨0, 0⟩⟩

instance instAdd {m : ℕ} : Add (SmoothKacMoody m) :=
  ⟨fun x y ↦ ⟨x.loop + y.loop, x.central + y.central⟩⟩

instance instNeg {m : ℕ} : Neg (SmoothKacMoody m) :=
  ⟨fun x ↦ ⟨-x.loop, -x.central⟩⟩

instance instSub {m : ℕ} : Sub (SmoothKacMoody m) :=
  ⟨fun x y ↦ ⟨x.loop - y.loop, x.central - y.central⟩⟩

instance instAddCommGroup {m : ℕ} : AddCommGroup (SmoothKacMoody m) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := by exact SmoothKacMoody.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := by exact SmoothKacMoody.ext (zero_add _) (zero_add _)
  add_zero _ := by exact SmoothKacMoody.ext (add_zero _) (add_zero _)
  neg_add_cancel _ := by exact SmoothKacMoody.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := by exact SmoothKacMoody.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := by exact SmoothKacMoody.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance instSMulReal {m : ℕ} : SMul ℝ (SmoothKacMoody m) :=
  ⟨fun r x ↦ ⟨r • x.loop, r * x.central⟩⟩

instance instModule {m : ℕ} : Module ℝ (SmoothKacMoody m) where
  one_smul _ := by exact SmoothKacMoody.ext (one_smul _ _) (one_mul _)
  mul_smul _ _ _ := by exact SmoothKacMoody.ext (mul_smul _ _ _) (mul_assoc _ _ _)
  smul_zero _ := by exact SmoothKacMoody.ext (smul_zero _) (mul_zero _)
  smul_add _ _ _ := by exact SmoothKacMoody.ext (smul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := by exact SmoothKacMoody.ext (add_smul _ _ _) (add_mul _ _ _)
  zero_smul _ := by exact SmoothKacMoody.ext (zero_smul _ _) (zero_mul _)

private lemma loopTraceCocycle_add_left {m : ℕ} (A₁ A₂ B : SmoothMatrixLoop m) :
    loopTraceCocycle (A₁ + A₂) B = loopTraceCocycle A₁ B + loopTraceCocycle A₂ B := by
  rw [loopTraceCocycle_def, loopTraceCocycle_def, loopTraceCocycle_def]
  have hint (X : SmoothMatrixLoop m) :=
    intervalIntegrable_trace_loop_mul X (SmoothMatrixLoop.derivLoop m B)
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace ((A₁ + A₂) θ * SmoothMatrixLoop.derivLoop m B θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Matrix.trace (A₁ θ * SmoothMatrixLoop.derivLoop m B θ) +
          Matrix.trace (A₂ θ * SmoothMatrixLoop.derivLoop m B θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      simp [add_mul, Matrix.trace_add]
  rw [hcongr, intervalIntegral.integral_add (hint A₁) (hint A₂), mul_add]

private lemma loopTraceCocycle_add_right {m : ℕ} (A B₁ B₂ : SmoothMatrixLoop m) :
    loopTraceCocycle A (B₁ + B₂) = loopTraceCocycle A B₁ + loopTraceCocycle A B₂ := by
  rw [← neg_neg (loopTraceCocycle A (B₁ + B₂)), ← loopTraceCocycle_swap,
    loopTraceCocycle_add_left, loopTraceCocycle_swap B₁ A, loopTraceCocycle_swap B₂ A]
  ring

private lemma loopTraceCocycle_smul_left {m : ℕ} (r : ℝ) (A B : SmoothMatrixLoop m) :
    loopTraceCocycle (r • A) B = r * loopTraceCocycle A B := by
  rw [loopTraceCocycle_def, loopTraceCocycle_def]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace ((r • A) θ * SmoothMatrixLoop.derivLoop m B θ)) =
      r * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (A θ * SmoothMatrixLoop.derivLoop m B θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp [Matrix.trace_smul]
  rw [hcongr]; ring

private lemma loopTraceCocycle_smul_right {m : ℕ} (r : ℝ) (A B : SmoothMatrixLoop m) :
    loopTraceCocycle A (r • B) = r * loopTraceCocycle A B := by
  rw [← neg_neg (loopTraceCocycle A (r • B)), ← loopTraceCocycle_swap,
    loopTraceCocycle_smul_left, loopTraceCocycle_swap]
  ring

/-- Lie ring structure on `SmoothKacMoody m` via
`⁅(Λ₁, α₁), (Λ₂, α₂)⁆ = (⁅Λ₁, Λ₂⁆, loopTraceCocycle Λ₁ Λ₂)`. -/
noncomputable instance instLieRing {m : ℕ} : LieRing (SmoothKacMoody m) where
  bracket x y := ⟨⁅x.loop, y.loop⁆, loopTraceCocycle x.loop y.loop⟩
  add_lie x y z := by exact SmoothKacMoody.ext (add_lie _ _ _) (loopTraceCocycle_add_left _ _ _)
  lie_add x y z := by exact SmoothKacMoody.ext (lie_add _ _ _) (loopTraceCocycle_add_right _ _ _)
  lie_self x := by exact SmoothKacMoody.ext (lie_self _) (loopTraceCocycle_self _)
  leibniz_lie x y z := by
    refine SmoothKacMoody.ext (leibniz_lie _ _ _) ?_
    change loopTraceCocycle x.loop ⁅y.loop, z.loop⁆ =
      loopTraceCocycle ⁅x.loop, y.loop⁆ z.loop + loopTraceCocycle y.loop ⁅x.loop, z.loop⁆
    have hj := loopTraceCocycle_jacobi x.loop y.loop z.loop
    have hs1 := loopTraceCocycle_swap ⁅y.loop, z.loop⁆ x.loop
    have hzx : ⁅z.loop, x.loop⁆ = (-1 : ℝ) • ⁅x.loop, z.loop⁆ := by
      rw [← lie_skew]
      apply SmoothMatrixLoop.ext; ext θ; simp
    have hs3 : loopTraceCocycle ⁅z.loop, x.loop⁆ y.loop =
        loopTraceCocycle y.loop ⁅x.loop, z.loop⁆ := by
      rw [hzx, loopTraceCocycle_smul_left, loopTraceCocycle_swap y.loop]
      ring
    linarith

noncomputable instance instLieAlgebra {m : ℕ} : LieAlgebra ℝ (SmoothKacMoody m) where
  lie_smul r x y := by
    exact SmoothKacMoody.ext (lie_smul r x.loop y.loop)
      (loopTraceCocycle_smul_right r x.loop y.loop)

@[simp, grind =]
theorem lie_loop {m : ℕ} (x y : SmoothKacMoody m) : ⁅x, y⁆.loop = ⁅x.loop, y.loop⁆ := by rfl

@[simp, grind =]
theorem lie_central {m : ℕ} (x y : SmoothKacMoody m) :
    ⁅x, y⁆.central = loopTraceCocycle x.loop y.loop := by rfl

end SmoothKacMoody

/-- Smooth dual $\widehat{L}\mathfrak{gl}_m(\mathbb{R})^*$ consisting of a smooth `2π`-periodic
1D gauge connection `conn : SmoothMatrixLoop m` and a central dual level `central : ℝ`. -/
@[ext]
structure SmoothKacMoodyDual (m : ℕ) where
  /-- Smooth `2π`-periodic 1D gauge connection $A(\theta)$. -/
  conn : SmoothMatrixLoop m
  /-- Central dual scalar $a \in \mathbb{R}$. -/
  central : ℝ

/-- Invariant trace pairing
$\langle (A, a) \mid (\Lambda, \alpha) \rangle = a \alpha + \frac{1}{2\pi}\int_0^{2\pi}
\mathrm{Tr}(A(\theta)\Lambda(\theta))\,d\theta$ between `SmoothKacMoodyDual m` and
`SmoothKacMoody m`. -/
noncomputable def kacMoodyPairing {m : ℕ} (w : SmoothKacMoodyDual m)
    (v : SmoothKacMoody m) : ℝ :=
  w.central * v.central +
    (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Matrix.trace (w.conn θ * v.loop θ)

theorem kacMoodyPairing_def {m : ℕ} (w : SmoothKacMoodyDual m) (v : SmoothKacMoody m) :
    kacMoodyPairing w v = w.central * v.central +
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (w.conn θ * v.loop θ) := by rfl

/-- Finite loop-group gauge coadjoint action on `SmoothKacMoodyDual m`:
`kacMoodyCoadjointAct g (A, a) = (g A g⁻¹ + a g' g⁻¹, a)`. -/
noncomputable def kacMoodyCoadjointAct {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (w : SmoothKacMoodyDual m) : SmoothKacMoodyDual m where
  conn := SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.mulLoop g.toLoop w.conn) g⁻¹.toLoop +
    w.central • g.leftMaurerCartan
  central := w.central

@[simp, grind =]
theorem kacMoodyCoadjointAct_conn_apply {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (w : SmoothKacMoodyDual m) (θ : ℝ) :
    (kacMoodyCoadjointAct g w).conn θ =
      g θ * w.conn θ * (g θ)⁻¹ +
        w.central • (SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹) := by rfl

@[simp, grind =]
theorem kacMoodyCoadjointAct_central {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (w : SmoothKacMoodyDual m) :
    (kacMoodyCoadjointAct g w).central = w.central := by rfl

@[simp, grind =]
theorem kacMoodyCoadjointAct_one {m : ℕ} (w : SmoothKacMoodyDual m) :
    kacMoodyCoadjointAct 1 w = w := by
  refine SmoothKacMoodyDual.ext (SmoothMatrixLoop.ext <| funext fun θ ↦ ?_) rfl
  have hmc := congrArg (fun L : SmoothMatrixLoop m ↦ L θ)
    (SmoothMatrixLoopGroup.leftMaurerCartan_one (m := m))
  simp only [SmoothMatrixLoopGroup.leftMaurerCartan_apply, SmoothMatrixLoop.zero_apply] at hmc
  rw [kacMoodyCoadjointAct_conn_apply, hmc]
  simp

/-- **Left group action law for `kacMoodyCoadjointAct`**:
`kacMoodyCoadjointAct g (kacMoodyCoadjointAct h w) = kacMoodyCoadjointAct (g * h) w`. -/
theorem kacMoodyCoadjointAct_mul {m : ℕ} (g h : SmoothMatrixLoopGroup m)
    (w : SmoothKacMoodyDual m) :
    kacMoodyCoadjointAct g (kacMoodyCoadjointAct h w) = kacMoodyCoadjointAct (g * h) w := by
  refine SmoothKacMoodyDual.ext (SmoothMatrixLoop.ext <| funext fun θ ↦ ?_) rfl
  have hmc := g.leftMaurerCartan_mul h θ
  simp only [SmoothMatrixLoopGroup.leftMaurerCartan_apply,
    SmoothMatrixLoopGroup.mul_apply] at hmc
  have hinv : (g θ * h θ)⁻¹ = (h θ)⁻¹ * (g θ)⁻¹ := Matrix.mul_inv_rev (g θ) (h θ)
  rw [kacMoodyCoadjointAct_conn_apply, kacMoodyCoadjointAct_conn_apply,
    kacMoodyCoadjointAct_conn_apply, kacMoodyCoadjointAct_central,
    SmoothMatrixLoopGroup.mul_apply, hmc, hinv]
  simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, Matrix.mul_assoc]
  abel

/-- Finite loop-group adjoint action on `SmoothKacMoody m`:
`kacMoodyAdjointAct g (Λ, α) = (g Λ g⁻¹, α - (1 / 2π) ∫_0^{2π} Tr(g' Λ g⁻¹) dθ)`. -/
noncomputable def kacMoodyAdjointAct {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (v : SmoothKacMoody m) : SmoothKacMoody m where
  loop := SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.mulLoop g.toLoop v.loop) g⁻¹.toLoop
  central := v.central - (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ * v.loop θ * (g θ)⁻¹)

@[simp, grind =]
theorem kacMoodyAdjointAct_loop_apply {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (v : SmoothKacMoody m) (θ : ℝ) :
    (kacMoodyAdjointAct g v).loop θ = g θ * v.loop θ * (g θ)⁻¹ := by rfl

@[simp, grind =]
theorem kacMoodyAdjointAct_central {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (v : SmoothKacMoody m) :
    (kacMoodyAdjointAct g v).central = v.central -
      (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ * v.loop θ * (g θ)⁻¹) := by rfl

@[simp, grind =]
theorem kacMoodyAdjointAct_one {m : ℕ} (v : SmoothKacMoody m) :
    kacMoodyAdjointAct 1 v = v := by
  refine SmoothKacMoody.ext (SmoothMatrixLoop.ext <| funext fun θ ↦ ?_) ?_
  · simp
  · rw [kacMoodyAdjointAct_central]
    have h0 : ∀ θ : ℝ,
        SmoothMatrixLoop.derivLoop m (1 : SmoothMatrixLoopGroup m).toLoop θ = 0 := by
      intro θ; ext a b
      change deriv (fun _ : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) a b) θ = 0
      exact deriv_const θ _
    simp [h0]

/-- **Left group action law for `kacMoodyAdjointAct`**:
`kacMoodyAdjointAct g (kacMoodyAdjointAct h v) = kacMoodyAdjointAct (g * h) v`. -/
theorem kacMoodyAdjointAct_mul {m : ℕ} (g h : SmoothMatrixLoopGroup m)
    (v : SmoothKacMoody m) :
    kacMoodyAdjointAct g (kacMoodyAdjointAct h v) = kacMoodyAdjointAct (g * h) v := by
  refine SmoothKacMoody.ext (SmoothMatrixLoop.ext <| funext fun θ ↦ ?_) ?_
  · rw [kacMoodyAdjointAct_loop_apply, kacMoodyAdjointAct_loop_apply,
      kacMoodyAdjointAct_loop_apply, SmoothMatrixLoopGroup.mul_apply, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
  · rw [kacMoodyAdjointAct_central, kacMoodyAdjointAct_central, kacMoodyAdjointAct_central]
    have hpt : ∀ θ : ℝ,
        Matrix.trace (SmoothMatrixLoop.derivLoop m (g * h).toLoop θ * v.loop θ * ((g * h) θ)⁻¹) =
          Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
            (kacMoodyAdjointAct h v).loop θ * (g θ)⁻¹) +
          Matrix.trace (SmoothMatrixLoop.derivLoop m h.toLoop θ * v.loop θ * (h θ)⁻¹) := fun θ ↦ by
      have hloop : (g * h).toLoop = SmoothMatrixLoop.mulLoop g.toLoop h.toLoop := rfl
      rw [hloop, SmoothMatrixLoop.derivLoop_mulLoop, SmoothMatrixLoopGroup.mul_apply,
        Matrix.mul_inv_rev, SmoothMatrixLoopGroup.toLoop_apply, SmoothMatrixLoopGroup.toLoop_apply,
        kacMoodyAdjointAct_loop_apply, add_mul, add_mul, Matrix.trace_add]
      congr 1
      · congr 1; simp only [Matrix.mul_assoc]
      · have h1 : g θ * SmoothMatrixLoop.derivLoop m h.toLoop θ * v.loop θ *
            ((h θ)⁻¹ * (g θ)⁻¹) =
            g θ * (SmoothMatrixLoop.derivLoop m h.toLoop θ * v.loop θ * (h θ)⁻¹) * (g θ)⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_mul_self_apply θ, Matrix.one_mul]
    have hi1 : IntervalIntegrable (fun θ ↦ Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
        (kacMoodyAdjointAct h v).loop θ * (g θ)⁻¹)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_trace_loop_mul
        (SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.derivLoop m g.toLoop)
          (kacMoodyAdjointAct h v).loop)
        g⁻¹.toLoop
    have hi2 : IntervalIntegrable (fun θ ↦ Matrix.trace (SmoothMatrixLoop.derivLoop m h.toLoop θ *
        v.loop θ * (h θ)⁻¹)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_trace_loop_mul
        (SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.derivLoop m h.toLoop) v.loop) h⁻¹.toLoop
    rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_add hi1 hi2]
    ring

private lemma derivLoop_group_inv {m : ℕ} (g : SmoothMatrixLoopGroup m) (θ : ℝ) :
    SmoothMatrixLoop.derivLoop m g⁻¹.toLoop θ =
      -((g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹) := by
  have hone : SmoothMatrixLoop.mulLoop g.toLoop g⁻¹.toLoop =
      (1 : SmoothMatrixLoopGroup m).toLoop :=
    SmoothMatrixLoop.ext (funext g.mul_inv_self_apply)
  have h0 : SmoothMatrixLoop.derivLoop m (SmoothMatrixLoop.mulLoop g.toLoop g⁻¹.toLoop) θ = 0 := by
    rw [hone]
    ext a b
    change deriv (fun _ : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) a b) θ = 0
    exact deriv_const θ _
  rw [SmoothMatrixLoop.derivLoop_mulLoop] at h0
  have hmul := congrArg (fun M ↦ (g θ)⁻¹ * M) h0
  simp only [mul_add, mul_zero, SmoothMatrixLoopGroup.toLoop_apply,
    SmoothMatrixLoopGroup.inv_apply] at hmul
  rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul] at hmul
  exact eq_neg_of_add_eq_zero_right (by simpa [Matrix.mul_assoc] using hmul)

/-- **Lie algebra automorphism property of `kacMoodyAdjointAct`**:
`kacMoodyAdjointAct g ⁅v₁, v₂⁆ = ⁅kacMoodyAdjointAct g v₁, kacMoodyAdjointAct g v₂⁆`. -/
theorem kacMoodyAdjointAct_lie {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (v₁ v₂ : SmoothKacMoody m) :
    kacMoodyAdjointAct g ⁅v₁, v₂⁆ =
      ⁅kacMoodyAdjointAct g v₁, kacMoodyAdjointAct g v₂⁆ := by
  refine SmoothKacMoody.ext (SmoothMatrixLoop.ext <| funext fun θ ↦ ?_) ?_
  · rw [kacMoodyAdjointAct_loop_apply, SmoothKacMoody.lie_loop, SmoothKacMoody.lie_loop,
      SmoothMatrixLoop.lie_apply, SmoothMatrixLoop.lie_apply,
      kacMoodyAdjointAct_loop_apply, kacMoodyAdjointAct_loop_apply]
    have h12 : (g θ * v₁.loop θ * (g θ)⁻¹) * (g θ * v₂.loop θ * (g θ)⁻¹) =
        g θ * (v₁.loop θ * v₂.loop θ) * (g θ)⁻¹ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul]
    have h21 : (g θ * v₂.loop θ * (g θ)⁻¹) * (g θ * v₁.loop θ * (g θ)⁻¹) =
        g θ * (v₂.loop θ * v₁.loop θ) * (g θ)⁻¹ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul]
    rw [h12, h21, mul_sub, sub_mul]
  · rw [kacMoodyAdjointAct_central, SmoothKacMoody.lie_central, SmoothKacMoody.lie_central,
      SmoothKacMoody.lie_loop, loopTraceCocycle_def, loopTraceCocycle_def]
    have hpt : ∀ θ : ℝ,
        Matrix.trace ((kacMoodyAdjointAct g v₁).loop θ *
          SmoothMatrixLoop.derivLoop m (kacMoodyAdjointAct g v₂).loop θ) =
          Matrix.trace (v₁.loop θ * SmoothMatrixLoop.derivLoop m v₂.loop θ) -
          Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
            ⁅v₁.loop, v₂.loop⁆ θ * (g θ)⁻¹) := fun θ ↦ by
      have hloop2 : (kacMoodyAdjointAct g v₂).loop =
          SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.mulLoop g.toLoop v₂.loop) g⁻¹.toLoop := rfl
      rw [hloop2, SmoothMatrixLoop.derivLoop_mulLoop, SmoothMatrixLoop.derivLoop_mulLoop,
        derivLoop_group_inv, kacMoodyAdjointAct_loop_apply]
      simp only [SmoothMatrixLoop.mulLoop_apply, SmoothMatrixLoopGroup.toLoop_apply,
        SmoothMatrixLoopGroup.inv_apply, SmoothMatrixLoop.lie_apply]
      have hconj : ∀ X : Matrix (Fin m) (Fin m) ℝ,
          Matrix.trace (g θ * X * (g θ)⁻¹) = Matrix.trace X := fun X ↦ by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_mul_self_apply θ, Matrix.one_mul]
      have hd : (SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ +
            g θ * SmoothMatrixLoop.derivLoop m v₂.loop θ) * (g θ)⁻¹ +
          g θ * v₂.loop θ * -((g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹) =
          SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ * (g θ)⁻¹ +
          g θ * SmoothMatrixLoop.derivLoop m v₂.loop θ * (g θ)⁻¹ -
          g θ * v₂.loop θ * (g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹ := by
        rw [add_mul, mul_neg, ← sub_eq_add_neg]
        simp only [Matrix.mul_assoc]
      rw [hd, mul_sub, mul_add, Matrix.trace_sub, Matrix.trace_add]
      have ht1 : Matrix.trace (g θ * v₁.loop θ * (g θ)⁻¹ *
          (SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ * (g θ)⁻¹)) =
          Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
            (v₂.loop θ * v₁.loop θ) * (g θ)⁻¹) := by
        have hm : g θ * v₁.loop θ * (g θ)⁻¹ *
            (SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ * (g θ)⁻¹) =
            g θ * (v₁.loop θ * (g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ) *
              (g θ)⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [hm, hconj]
        have hm2 : v₁.loop θ * (g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ =
            (v₁.loop θ * (g θ)⁻¹) * (SmoothMatrixLoop.derivLoop m g.toLoop θ * v₂.loop θ) := by
          simp only [Matrix.mul_assoc]
        rw [hm2, Matrix.trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
      have ht2 : Matrix.trace (g θ * v₁.loop θ * (g θ)⁻¹ *
          (g θ * SmoothMatrixLoop.derivLoop m v₂.loop θ * (g θ)⁻¹)) =
          Matrix.trace (v₁.loop θ * SmoothMatrixLoop.derivLoop m v₂.loop θ) := by
        have hm : g θ * v₁.loop θ * (g θ)⁻¹ *
            (g θ * SmoothMatrixLoop.derivLoop m v₂.loop θ * (g θ)⁻¹) =
            g θ * (v₁.loop θ * SmoothMatrixLoop.derivLoop m v₂.loop θ) * (g θ)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul]
        rw [hm, hconj]
      have ht3 : Matrix.trace (g θ * v₁.loop θ * (g θ)⁻¹ *
          (g θ * v₂.loop θ * (g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹)) =
          Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
            (v₁.loop θ * v₂.loop θ) * (g θ)⁻¹) := by
        have hm : g θ * v₁.loop θ * (g θ)⁻¹ *
            (g θ * v₂.loop θ * (g θ)⁻¹ * SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹) =
            g θ * ((v₁.loop θ * v₂.loop θ * (g θ)⁻¹) *
              SmoothMatrixLoop.derivLoop m g.toLoop θ) * (g θ)⁻¹ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul]
        rw [hm, hconj, Matrix.trace_mul_comm]
        congr 1
        simp only [Matrix.mul_assoc]
      have hdiff : Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
          (v₁.loop θ * v₂.loop θ - v₂.loop θ * v₁.loop θ) * (g θ)⁻¹) =
          Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
            (v₁.loop θ * v₂.loop θ) * (g θ)⁻¹) -
          Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
            (v₂.loop θ * v₁.loop θ) * (g θ)⁻¹) := by
        rw [mul_sub, sub_mul, Matrix.trace_sub]
      rw [ht1, ht2, ht3, hdiff]
      ring
    have hi1 := intervalIntegrable_trace_loop_mul v₁.loop (SmoothMatrixLoop.derivLoop m v₂.loop)
    have hi2 : IntervalIntegrable (fun θ ↦ Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ *
        ⁅v₁.loop, v₂.loop⁆ θ * (g θ)⁻¹)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_trace_loop_mul
        (SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.derivLoop m g.toLoop) ⁅v₁.loop, v₂.loop⁆)
        g⁻¹.toLoop
    rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ, intervalIntegral.integral_sub hi1 hi2]
    ring

/-- **Exact finite gauge invariance of `kacMoodyPairing`**:
`kacMoodyPairing (kacMoodyCoadjointAct g w) (kacMoodyAdjointAct g v) = kacMoodyPairing w v`. -/
theorem kacMoodyPairing_coadjointAct_adjointAct {m : ℕ} (g : SmoothMatrixLoopGroup m)
    (w : SmoothKacMoodyDual m) (v : SmoothKacMoody m) :
    kacMoodyPairing (kacMoodyCoadjointAct g w) (kacMoodyAdjointAct g v) =
      kacMoodyPairing w v := by
  rw [kacMoodyPairing_def, kacMoodyPairing_def, kacMoodyCoadjointAct_central,
    kacMoodyAdjointAct_central]
  have hpt : ∀ θ : ℝ,
      Matrix.trace ((kacMoodyCoadjointAct g w).conn θ * (kacMoodyAdjointAct g v).loop θ) =
        Matrix.trace (w.conn θ * v.loop θ) +
          w.central * Matrix.trace
            (SmoothMatrixLoop.derivLoop m g.toLoop θ * v.loop θ * (g θ)⁻¹) := fun θ ↦ by
    rw [kacMoodyCoadjointAct_conn_apply, kacMoodyAdjointAct_loop_apply, add_mul,
      Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have h1 : Matrix.trace (g θ * w.conn θ * (g θ)⁻¹ * (g θ * v.loop θ * (g θ)⁻¹)) =
        Matrix.trace (w.conn θ * v.loop θ) := by
      have hm : g θ * w.conn θ * (g θ)⁻¹ * (g θ * v.loop θ * (g θ)⁻¹) =
          g θ * (w.conn θ * v.loop θ) * (g θ)⁻¹ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul]
      rw [hm, Matrix.trace_mul_comm, ← Matrix.mul_assoc, g.inv_mul_self_apply θ, Matrix.one_mul]
    have h2 : Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ * (g θ)⁻¹ *
        (g θ * v.loop θ * (g θ)⁻¹)) =
        Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ * v.loop θ * (g θ)⁻¹) := by
      congr 1
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (g θ)⁻¹ (g θ), g.inv_mul_self_apply θ, Matrix.one_mul]
    rw [h1, h2]
  have hi1 := intervalIntegrable_trace_loop_mul w.conn v.loop
  have hi2 : IntervalIntegrable (fun θ ↦ w.central *
      Matrix.trace (SmoothMatrixLoop.derivLoop m g.toLoop θ * v.loop θ * (g θ)⁻¹))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_trace_loop_mul
      (SmoothMatrixLoop.mulLoop (SmoothMatrixLoop.derivLoop m g.toLoop) v.loop)
      g⁻¹.toLoop).const_mul w.central
  rw [intervalIntegral.integral_congr fun θ _ ↦ hpt θ,
    intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  ring

/-- Infinitesimal Kac–Moody coadjoint operator `(A, a) ↦ ([Λ, A] + a Λ', 0)`. -/
noncomputable def kacMoodyInfinitesimalCoadjoint {m : ℕ} (Λ : SmoothMatrixLoop m)
    (w : SmoothKacMoodyDual m) : SmoothKacMoodyDual m where
  conn := ⁅Λ, w.conn⁆ + w.central • SmoothMatrixLoop.derivLoop m Λ
  central := 0

@[simp, grind =]
theorem kacMoodyInfinitesimalCoadjoint_conn_apply {m : ℕ} (Λ : SmoothMatrixLoop m)
    (w : SmoothKacMoodyDual m) (θ : ℝ) :
    (kacMoodyInfinitesimalCoadjoint Λ w).conn θ =
      (Λ θ * w.conn θ - w.conn θ * Λ θ) +
        w.central • SmoothMatrixLoop.derivLoop m Λ θ := by rfl

@[simp, grind =]
theorem kacMoodyInfinitesimalCoadjoint_central {m : ℕ} (Λ : SmoothMatrixLoop m)
    (w : SmoothKacMoodyDual m) :
    (kacMoodyInfinitesimalCoadjoint Λ w).central = 0 := by rfl

private lemma differentiableAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    DifferentiableAt ℝ (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {t : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    DifferentiableAt ℝ (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun x ↦ ∏ i ∈ insert a s, f i x) = fun x ↦ f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_matrix_det {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (hM : ∀ i j : Fin m, DifferentiableAt ℝ (fun s ↦ M s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (M s).det) t := by
  have hfun : (fun s ↦ (M s).det) = fun s ↦
      ∑ σ : Equiv.Perm (Fin m),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ k : Fin m, M s (σ k) k := by
    ext s; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact differentiableAt_finset_sum Finset.univ fun σ _ ↦
    (differentiableAt_const _).mul (differentiableAt_finset_prod Finset.univ fun k _ ↦ hM (σ k) k)

private lemma differentiableAt_matrix_adjugate_entry {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {t : ℝ} (hM : ∀ i j : Fin m, DifferentiableAt ℝ (fun s ↦ M s i j) t) (i j : Fin m) :
    DifferentiableAt ℝ (fun s ↦ (M s).adjugate i j) t := by
  have hfun : (fun s ↦ (M s).adjugate i j) =
      fun s ↦ ((M s).updateRow j (Pi.single i 1)).det := by
    ext s; rw [Matrix.adjugate_apply]
  rw [hfun]
  refine differentiableAt_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    have hconst : (fun s ↦ (M s).updateRow a (Pi.single i 1) a b) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin m → ℝ) b := by ext s; simp
    rw [hconst]; exact differentiableAt_const _
  · have hentry : (fun s ↦ (M s).updateRow j (Pi.single i 1) a b) = fun s ↦ M s a b := by
      ext s; simp [ha]
    rw [hentry]; exact hM a b

private lemma hasDerivAt_matrix_mul_entry {m : ℕ} {A B : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {A' B' : Matrix (Fin m) (Fin m) ℝ} {t : ℝ}
    (hA : ∀ i j : Fin m, HasDerivAt (fun s ↦ A s i j) (A' i j) t)
    (hB : ∀ i j : Fin m, HasDerivAt (fun s ↦ B s i j) (B' i j) t) (i j : Fin m) :
    HasDerivAt (fun s ↦ (A s * B s) i j) ((A' * B t + A t * B') i j) t := by
  have hfun : (fun s ↦ (A s * B s) i j) = fun s ↦ ∑ k : Fin m, A s i k * B s k j := by
    ext s; exact Matrix.mul_apply
  rw [hfun]
  refine (HasDerivAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]

/-- **Linearization of `kacMoodyCoadjointAct` to `kacMoodyInfinitesimalCoadjoint`**:
along any differentiable 1-parameter family `g : ℝ → SmoothMatrixLoopGroup m` through `g 0 = 1`
with velocity `Λ` and spatial-derivative velocity `Λ'` at `t = 0`, the derivative of
`kacMoodyCoadjointAct (g t) w` at `t = 0` equals `kacMoodyInfinitesimalCoadjoint Λ w`. -/
theorem hasDerivAt_kacMoodyCoadjointAct {m : ℕ} (g : ℝ → SmoothMatrixLoopGroup m)
    (Λ : SmoothMatrixLoop m) (w : SmoothKacMoodyDual m) (θ : ℝ)
    (hg0 : g 0 = 1)
    (hg : ∀ i j : Fin m, HasDerivAt (fun t ↦ g t θ i j) (Λ θ i j) 0)
    (hg' : ∀ i j : Fin m,
      HasDerivAt (fun t ↦ SmoothMatrixLoop.derivLoop m (g t).toLoop θ i j)
        (SmoothMatrixLoop.derivLoop m Λ θ i j) 0) (i j : Fin m) :
    HasDerivAt (fun t ↦ (kacMoodyCoadjointAct (g t) w).conn θ i j)
      ((kacMoodyInfinitesimalCoadjoint Λ w).conn θ i j) 0 := by
  have hone_inv : (1 : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 := by simp
  have hinv_diff : ∀ a b : Fin m, DifferentiableAt ℝ (fun t ↦ (g t θ)⁻¹ a b) 0 := fun a b ↦ by
    have hfun : (fun t ↦ (g t θ)⁻¹ a b) = fun t ↦ (g t θ).adjugate a b / (g t θ).det := by
      ext t
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul, inv_mul_eq_div]
    rw [hfun]
    exact (differentiableAt_matrix_adjugate_entry (fun c d ↦ (hg c d).differentiableAt) a b).div
      (differentiableAt_matrix_det (fun c d ↦ (hg c d).differentiableAt)) ((g 0).det_ne_zero θ)
  have hinv : ∀ a b : Fin m, HasDerivAt (fun t ↦ (g t θ)⁻¹ a b) ((-Λ θ) a b) 0 := fun a b ↦ by
    have hprod := hasDerivAt_matrix_mul_entry hg
      (B' := Matrix.of fun c d ↦ deriv (fun t ↦ (g t θ)⁻¹ c d) 0)
      (fun c d ↦ (hinv_diff c d).hasDerivAt) a b
    have hconst : (fun t ↦ (g t θ * (g t θ)⁻¹) a b) =
        fun _ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) a b := by
      ext t; rw [(g t).mul_inv_self_apply θ]
    have hzero : HasDerivAt (fun t ↦ (g t θ * (g t θ)⁻¹) a b) 0 0 := by
      rw [hconst]; exact hasDerivAt_const 0 _
    have heq := hprod.unique hzero
    rw [hg0, SmoothMatrixLoopGroup.one_apply, hone_inv, Matrix.mul_one, Matrix.one_mul,
      Matrix.add_apply] at heq
    have hdval : deriv (fun t ↦ (g t θ)⁻¹ a b) 0 = (-Λ θ) a b := by
      change Λ θ a b + deriv (fun t ↦ (g t θ)⁻¹ a b) 0 = 0 at heq
      change deriv (fun t ↦ (g t θ)⁻¹ a b) 0 = -(Λ θ a b)
      linarith
    rw [← hdval]
    exact (hinv_diff a b).hasDerivAt
  have hA : ∀ a b : Fin m, HasDerivAt (fun _ : ℝ ↦ w.conn θ a b) ((0 : Matrix _ _ _) a b) 0 :=
    fun a b ↦ hasDerivAt_const 0 (w.conn θ a b)
  have hgA := hasDerivAt_matrix_mul_entry hg hA
  have hconj := hasDerivAt_matrix_mul_entry hgA (B' := -Λ θ) hinv i j
  have hmc := (hasDerivAt_matrix_mul_entry hg' (B' := -Λ θ) hinv i j).const_mul w.central
  have hdg0 : SmoothMatrixLoop.derivLoop m (g 0).toLoop θ = 0 := by
    rw [hg0]; ext a b
    change deriv (fun _ : ℝ ↦ (1 : Matrix (Fin m) (Fin m) ℝ) a b) θ = 0
    exact deriv_const θ _
  have hfun : (fun t ↦ (kacMoodyCoadjointAct (g t) w).conn θ i j) =
      fun t ↦ (g t θ * w.conn θ * (g t θ)⁻¹) i j +
        w.central * (SmoothMatrixLoop.derivLoop m (g t).toLoop θ * (g t θ)⁻¹) i j := by
    ext t
    rw [kacMoodyCoadjointAct_conn_apply]
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  refine (hconj.add hmc).congr_deriv ?_
  rw [kacMoodyInfinitesimalCoadjoint_conn_apply, hdg0, hg0, SmoothMatrixLoopGroup.one_apply,
    hone_inv]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Infinitesimal pairing invariance** for `SmoothKacMoody`:
`kacMoodyPairing (kacMoodyInfinitesimalCoadjoint v₁.loop w) v₂ +
 kacMoodyPairing w ⁅v₁, v₂⁆ = 0`. -/
theorem kacMoodyPairing_infinitesimalCoadjoint {m : ℕ} (w : SmoothKacMoodyDual m)
    (v₁ v₂ : SmoothKacMoody m) :
    kacMoodyPairing (kacMoodyInfinitesimalCoadjoint v₁.loop w) v₂ +
      kacMoodyPairing w ⁅v₁, v₂⁆ = 0 := by
  rw [kacMoodyPairing_def, kacMoodyPairing_def, kacMoodyInfinitesimalCoadjoint_central,
    zero_mul, zero_add, SmoothKacMoody.lie_central, SmoothKacMoody.lie_loop]
  have hsw := loopTraceCocycle_swap v₁.loop v₂.loop
  rw [loopTraceCocycle_def] at hsw
  have hi_comm : IntervalIntegrable
      (fun θ ↦ Matrix.trace ((v₁.loop θ * w.conn θ - w.conn θ * v₁.loop θ) * v₂.loop θ))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_trace_loop_mul ⁅v₁.loop, w.conn⁆ v₂.loop
  have hi_der : IntervalIntegrable
      (fun θ ↦ w.central * Matrix.trace (SmoothMatrixLoop.derivLoop m v₁.loop θ * v₂.loop θ))
      volume 0 (2 * Real.pi) :=
    (intervalIntegrable_trace_loop_mul (SmoothMatrixLoop.derivLoop m v₁.loop) v₂.loop).const_mul
      w.central
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace ((kacMoodyInfinitesimalCoadjoint v₁.loop w).conn θ * v₂.loop θ)) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace ((v₁.loop θ * w.conn θ - w.conn θ * v₁.loop θ) * v₂.loop θ)) +
      w.central * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (SmoothMatrixLoop.derivLoop m v₁.loop θ * v₂.loop θ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_comm hi_der]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [kacMoodyInfinitesimalCoadjoint_conn_apply, add_mul, Matrix.trace_add,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hcomm_cancel : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace ((v₁.loop θ * w.conn θ - w.conn θ * v₁.loop θ) * v₂.loop θ)) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi), Matrix.trace (w.conn θ * ⁅v₁.loop, v₂.loop⁆ θ)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [SmoothMatrixLoop.lie_apply, sub_mul, mul_sub, Matrix.trace_sub]
    have ht1 : Matrix.trace (v₁.loop θ * w.conn θ * v₂.loop θ) =
        Matrix.trace (w.conn θ * (v₂.loop θ * v₁.loop θ)) := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (v₁.loop θ), Matrix.mul_assoc]
    have ht2 : Matrix.trace (w.conn θ * v₁.loop θ * v₂.loop θ) =
        Matrix.trace (w.conn θ * (v₁.loop θ * v₂.loop θ)) := by
      rw [Matrix.mul_assoc]
    linarith
  have hder_comm : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Matrix.trace (SmoothMatrixLoop.derivLoop m v₁.loop θ * v₂.loop θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Matrix.trace (v₂.loop θ * SmoothMatrixLoop.derivLoop m v₁.loop θ) :=
    intervalIntegral.integral_congr fun _ _ ↦ Matrix.trace_mul_comm _ _
  rw [hsplit, hcomm_cancel, hder_comm]
  linear_combination w.central * hsw

/-! ### 3. Circle-Diffeomorphism Derivation on Matrix Loops and Sugawara Quadratic Shift -/

/-- Directional derivative `ξ • Λ = ξ(θ) Λ'(θ)` of a matrix loop along a smooth circle vector
field. -/
noncomputable def vectDerivLoop {m : ℕ} (ξ : SmoothCircleVect) (Λ : SmoothMatrixLoop m) :
    SmoothMatrixLoop m where
  toFun θ := ξ θ • SmoothMatrixLoop.derivLoop m Λ θ
  contDiff_entry i j := ξ.contDiff.mul (Λ.contDiff_deriv_entry' i j)
  periodic θ := by
    ext i j
    simp [ξ.periodic θ, Λ.periodic_deriv_entry i j θ]

@[simp, grind =]
theorem vectDerivLoop_apply {m : ℕ} (ξ : SmoothCircleVect) (Λ : SmoothMatrixLoop m) (θ : ℝ) :
    vectDerivLoop ξ Λ θ = ξ θ • SmoothMatrixLoop.derivLoop m Λ θ := by rfl

/-- Lie algebra homomorphism sending each smooth circle vector field `ξ ∈ SmoothCircleVect` to the
Lie derivation `Λ ↦ ξ Λ'` of `SmoothMatrixLoop m`, inducing the canonical semidirect sum
`SmoothMatrixLoop m ⋊⁅circleVectToLoopDerivation m⁆ SmoothCircleVect`. -/
noncomputable def circleVectToLoopDerivation (m : ℕ) :
    SmoothCircleVect →ₗ⁅ℝ⁆ LieDerivation ℝ (SmoothMatrixLoop m) (SmoothMatrixLoop m) where
  toFun ξ :=
    { toFun := vectDerivLoop ξ
      map_add' := fun A B ↦ by
        refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
        simp [vectDerivLoop_apply, map_add, smul_add]
      map_smul' := fun r A ↦ by
        refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
        ext i j
        simp only [vectDerivLoop_apply, SmoothMatrixLoop.smul_apply, map_smul,
          Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      leibniz' := fun A B ↦ by
        refine SmoothMatrixLoop.ext (funext fun θ ↦ ?_)
        change ξ θ • SmoothMatrixLoop.derivLoop m ⁅A, B⁆ θ =
          (A θ * (ξ θ • SmoothMatrixLoop.derivLoop m B θ) -
            (ξ θ • SmoothMatrixLoop.derivLoop m B θ) * A θ) -
          (B θ * (ξ θ • SmoothMatrixLoop.derivLoop m A θ) -
            (ξ θ • SmoothMatrixLoop.derivLoop m A θ) * B θ)
        rw [SmoothMatrixLoop.derivLoop_lie A B θ]
        ext i j
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_smul,
          Matrix.smul_mul, smul_eq_mul]
        ring }
  map_add' ξ η := by
    ext Λ θ i j
    change ((ξ + η) θ) * deriv (fun s ↦ Λ s i j) θ =
      ξ θ * deriv (fun s ↦ Λ s i j) θ + η θ * deriv (fun s ↦ Λ s i j) θ
    exact add_mul _ _ _
  map_smul' r ξ := by
    ext Λ θ i j
    change (r * ξ θ) * deriv (fun s ↦ Λ s i j) θ = r * (ξ θ * deriv (fun s ↦ Λ s i j) θ)
    exact mul_assoc _ _ _
  map_lie' {ξ η} := by
    ext Λ θ i j
    rw [LieDerivation.lie_apply]
    have hd1 : HasDerivAt (fun s ↦ ξ s * deriv (fun u ↦ Λ u i j) s)
        (deriv ξ θ * deriv (fun u ↦ Λ u i j) θ +
          ξ θ * deriv (deriv (fun u ↦ Λ u i j)) θ) θ :=
      (ξ.differentiable θ).hasDerivAt.fun_mul
        ((Λ.contDiff_deriv_entry' i j).differentiable (by simp) θ).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ η s * deriv (fun u ↦ Λ u i j) s)
        (deriv η θ * deriv (fun u ↦ Λ u i j) θ +
          η θ * deriv (deriv (fun u ↦ Λ u i j)) θ) θ :=
      (η.differentiable θ).hasDerivAt.fun_mul
        ((Λ.contDiff_deriv_entry' i j).differentiable (by simp) θ).hasDerivAt
    simp only [LieDerivation.mk_coe, LinearMap.coe_mk, AddHom.coe_mk, vectDerivLoop_apply,
      SmoothMatrixLoop.sub_apply, SmoothMatrixLoop.derivLoop_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, SmoothCircleVect.lie_apply]
    rw [hd2.deriv, hd1.deriv]
    ring

@[simp, grind =]
theorem circleVectToLoopDerivation_apply {m : ℕ} (ξ : SmoothCircleVect)
    (Λ : SmoothMatrixLoop m) (θ : ℝ) :
    circleVectToLoopDerivation m ξ Λ θ = ξ θ • SmoothMatrixLoop.derivLoop m Λ θ := by rfl

/-- Quadratically shifted Sugawara potential
`sugawaraShiftedPotential κ D A (θ) = D(θ) - (1 / (2 * κ)) * Tr(A(θ)²)` associated to a Virasoro
potential `D : ℝ → ℝ` and matrix gauge field `A : ℝ → Matrix (Fin m) (Fin m) ℝ`. -/
noncomputable def sugawaraShiftedPotential {m : ℕ} (κ : ℝ) (D : ℝ → ℝ)
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) : ℝ :=
  D θ - (1 / (2 * κ)) * Matrix.trace (A θ * A θ)

theorem sugawaraShiftedPotential_def {m : ℕ} (κ : ℝ) (D : ℝ → ℝ)
    (A : ℝ → Matrix (Fin m) (Fin m) ℝ) (θ : ℝ) :
    sugawaraShiftedPotential κ D A θ = D θ - (1 / (2 * κ)) * Matrix.trace (A θ * A θ) := by rfl

/-- **Classical Sugawara quadratic shift theorem**: for any nonzero Kac–Moody central level
`κ ≠ 0`, smooth Virasoro potential `D`, smooth matrix field `A`, and variation pair `(ξ, Λ)`,
combining the coupled Virasoro variation `bolOperator3 D q ξ + Tr(A Λ')` with the coupled
Kac–Moody variation `ξ A' + ξ' A + [Λ, A] + κ Λ'` cancels all `Λ`-dependent gauge terms in the
variation of `sugawaraShiftedPotential κ D A`, leaving the pure Virasoro Bol operator
`bolOperator3 (sugawaraShiftedPotential κ D A) q ξ`. -/
theorem sugawaraShiftedPotential_coadjoint_decoupling {m : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    (q : ℝ) {D ξ : ℝ → ℝ} {A Λ : ℝ → Matrix (Fin m) (Fin m) ℝ} {θ : ℝ}
    (hD : DifferentiableAt ℝ D θ)
    (hA : ∀ i j : Fin m, DifferentiableAt ℝ (fun s ↦ A s i j) θ) :
    let δA : Matrix (Fin m) (Fin m) ℝ :=
      ξ θ • (Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) θ) +
        deriv ξ θ • A θ + (Λ θ * A θ - A θ * Λ θ) +
        κ • Matrix.of fun i j ↦ deriv (fun s ↦ Λ s i j) θ
    let δD : ℝ :=
      bolOperator3 D q ξ θ +
        Matrix.trace (A θ * Matrix.of fun i j ↦ deriv (fun s ↦ Λ s i j) θ)
    (δD - (1 / κ) * Matrix.trace (A θ * δA)) =
      bolOperator3 (sugawaraShiftedPotential κ D A) q ξ θ := by
  intro δA δD
  let A' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) θ
  let Λ' : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ deriv (fun s ↦ Λ s i j) θ
  have hd_trA2 : HasDerivAt (fun s ↦ Matrix.trace (A s * A s))
      (2 * Matrix.trace (A θ * A')) θ := by
    refine (hasDerivAt_matrix_trace_mul hA hA).congr_deriv ?_
    have hcomm : (A' * A θ).trace = (A θ * A').trace := Matrix.trace_mul_comm A' (A θ)
    linarith
  have hd_sug : deriv (sugawaraShiftedPotential κ D A) θ =
      deriv D θ - (1 / κ) * Matrix.trace (A θ * A') := by
    have heq : sugawaraShiftedPotential κ D A =
        fun s ↦ D s - (1 / (2 * κ)) * Matrix.trace (A s * A s) :=
      funext (sugawaraShiftedPotential_def κ D A)
    rw [heq, (hD.hasDerivAt.fun_sub (hd_trA2.const_mul (1 / (2 * κ)))).deriv]
    ring
  have hcomm_tr : Matrix.trace (A θ * (Λ θ * A θ - A θ * Λ θ)) = 0 := by
    rw [mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (A θ * Λ θ) (A θ), sub_self]
  dsimp only [δD, δA]
  change (bolOperator3 D q ξ θ + Matrix.trace (A θ * Λ')) -
      (1 / κ) * Matrix.trace
        (A θ * (ξ θ • A' + deriv ξ θ • A θ + (Λ θ * A θ - A θ * Λ θ) + κ • Λ')) =
    bolOperator3 (sugawaraShiftedPotential κ D A) q ξ θ
  simp only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hcomm_tr]
  rw [bolOperator3_def, bolOperator3_def, hd_sug, sugawaraShiftedPotential_def]
  field_simp
  ring

end LieAlgebra.Virasoro
