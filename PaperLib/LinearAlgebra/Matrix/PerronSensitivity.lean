module

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Induced Matrix Norms, Spectral-Radius Bounds, and Wilkinson Perron-Root Sensitivity

This module develops real vector and matrix `ℓ¹` and `ℓ_∞` norms, unconditional spectral-radius
domination bounds (`Matrix.perronRoot`), unique unit-norm positive left and right Perron
eigenvectors, Wilkinson's first-order eigenvalue perturbation derivative for irreducible real
matrices via the Implicit Function Theorem, and concrete `Fin 2` asymmetric sensitivity witnesses:

1. **Vector and matrix `ℓ¹` / `ℓ_∞` norms**: `Matrix.l1VecNorm`, `Matrix.linftyVecNorm`,
   and supremum row/column-sum evaluations for `Matrix.linftyOpNorm` and `Matrix.l1OpNorm`
   (imported from `PaperLib.Probability.Queueing.HypoexponentialRate`) on entrywise nonnegative
   matrices.
2. **Spectral-radius norm bounds**: `Matrix.perronRoot_le_linftyOpNorm`,
   `Matrix.perronRoot_le_l1OpNorm`, and `Matrix.perronRoot_le_max_l1OpNorm_linftyOpNorm` for any
   real square matrix `A`.
3. **Left and right unit Perron eigenvectors and Wilkinson matrix**: `Matrix.perronVec Aᵀ` as the
   unique L2-unit nonnegative left Perron eigenvector, and
   `Matrix.wilkinsonMatrix A = vecMulVec (perronVec Aᵀ) (perronVec A)`.
4. **Wilkinson first-order Perron-root sensitivity**: for any irreducible real matrix `A` and
   perturbation `E`, existence of a local differentiable eigenpair branch `(lam, vec)` with
   `HasDerivAt lam ((perronVec Aᵀ ⬝ᵥ (E *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)) 0`,
   two-sided `HasDerivAt` of `t ↦ perronRoot (A + t • E)` when `E` is supported inside the
   positive entries of `A`, right-sided `HasDerivWithinAt` when `0 ≤ E`, and entrywise
   Wilkinson optimality equivalence over arbitrary nonempty edge-support finsets.
5. **Concrete `Fin 2` witnesses**: an asymmetric irreducible `2 × 2` matrix witnessing strict
   norm-Perron inequalities, non-symmetric Wilkinson matrix `Wᵀ ≠ W`, and exact right-derivative
   sensitivity.

## Main declarations

* `Matrix.l1VecNorm`, `Matrix.linftyVecNorm`, `Matrix.linftyOpNorm_eq_norm`,
  `Matrix.linftyOpNorm_eq_sup'_rowSum`, `Matrix.l1OpNorm_eq_sup'_colSum`,
  `Matrix.perronRoot_le_linftyOpNorm`, `Matrix.perronRoot_le_l1OpNorm`,
  `Matrix.perronRoot_le_max_l1OpNorm_linftyOpNorm`
* `Matrix.vecMul_perronVec_transpose`, `Matrix.existsUnique_unit_left_perronVec`,
  `Matrix.existsUnique_unit_right_perronVec`, `Matrix.dotProduct_perronVec_transpose_pos`,
  `Matrix.wilkinsonMatrix`
* `Matrix.IsIrreducible.exists_perronBranch_hasDerivAt`,
  `Matrix.IsIrreducible.hasDerivWithinAt_perronRoot`,
  `Matrix.IsIrreducible.hasDerivAt_perronRoot_of_support`,
  `Matrix.IsIrreducible.hasDerivWithinAt_perronRoot_single`,
  `Matrix.IsIrreducible.perronSensitivityRate_le_iff_wilkinsonMatrix_le`
* `Matrix.finTwoAsymmIrred`, `Matrix.finTwoAsymmIrred_properties`
-/

@[expose] public section

open Filter
open scoped Matrix NNReal Topology

namespace Matrix

/-! ### 1. Induced `ℓ¹` and `ℓ_∞` vector and matrix norms and spectral-radius bounds -/

section InducedNorms

variable {m n ι : Type*}

/-- The real vector `ℓ¹` norm `∑ i, |v i|` on `n → ℝ`. -/
def l1VecNorm [Fintype n] (v : n → ℝ) : ℝ := ∑ i : n, |v i|

theorem l1VecNorm_def [Fintype n] (v : n → ℝ) : l1VecNorm v = ∑ i : n, |v i| := rfl

@[simp]
theorem l1VecNorm_nonneg [Fintype n] (v : n → ℝ) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1VecNorm_eq_sum_of_nonneg [Fintype n] {v : n → ℝ} (hv : ∀ i, 0 ≤ v i) :
    l1VecNorm v = ∑ i : n, v i :=
  Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)

/-- The real vector `ℓ_∞` norm `max_i |v i|` on `n → ℝ`. -/
noncomputable def linftyVecNorm [Fintype n] (v : n → ℝ) : ℝ :=
  (((Finset.univ.sup fun i : n ↦ ‖v i‖₊) : ℝ≥0) : ℝ)

theorem linftyVecNorm_def [Fintype n] (v : n → ℝ) :
    linftyVecNorm v = (((Finset.univ.sup fun i : n ↦ ‖v i‖₊) : ℝ≥0) : ℝ) := rfl

@[simp]
theorem linftyVecNorm_nonneg [Fintype n] (v : n → ℝ) : 0 ≤ linftyVecNorm v := by
  rw [linftyVecNorm_def]
  exact NNReal.coe_nonneg _

theorem linftyVecNorm_eq_sup'_of_nonempty [Fintype n] [Nonempty n] (v : n → ℝ) :
    linftyVecNorm v = Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ |v i|) := by
  rw [linftyVecNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe : ((Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ ‖v i‖₊) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : n ↦ (‖v i‖₊ : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp (f := fun i : n ↦ ‖v i‖₊)
        (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs]

theorem linftyVecNorm_le_l1VecNorm [Fintype n] (v : n → ℝ) :
    linftyVecNorm v ≤ l1VecNorm v := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp [linftyVecNorm_def, l1VecNorm_def]
  · rw [linftyVecNorm_eq_sup'_of_nonempty, l1VecNorm_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (v j)) (Finset.mem_univ i)

theorem linftyOpNorm_eq_norm [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    let _ := Matrix.linftyOpNormedAddCommGroup (m := m) (n := n) (α := ℝ)
    linftyOpNorm A = ‖A‖ := rfl

theorem linftyOpNorm_eq_sup'_rowSum [Fintype m] [Fintype n] [Nonempty m] (A : Matrix m n ℝ) :
    linftyOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ∑ j : n, |A i j|) := by
  rw [linftyOpNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  have hcoe : ((Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ∑ j : n, ‖A i j‖₊) : ℝ≥0) : ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : m ↦ ((∑ j : n, ‖A i j‖₊ : ℝ≥0) : ℝ)) := by
    simpa only [Function.comp_def] using
      Finset.apply_sup'_eq_sup'_comp (f := fun i : m ↦ ∑ j : n, ‖A i j‖₊)
        (g := ((↑) : ℝ≥0 → ℝ)) Finset.univ_nonempty (fun _ _ ↦ rfl)
  rw [hcoe]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [NNReal.coe_sum, Real.norm_eq_abs]

theorem linftyOpNorm_eq_linftyVecNorm_rowSum [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    linftyOpNorm A = linftyVecNorm (fun i : m ↦ ∑ j : n, A i j) := by
  rcases isEmpty_or_nonempty m with _ | _
  · simp [linftyOpNorm_def, linftyVecNorm_def]
  · rw [linftyOpNorm_eq_sup'_rowSum, linftyVecNorm_eq_sup'_of_nonempty]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
    have hsum_nn : 0 ≤ ∑ j : n, A i j := Finset.sum_nonneg fun j _ ↦ hA i j
    rw [abs_of_nonneg hsum_nn]
    exact Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hA i j)

theorem l1OpNorm_eq_sup'_colSum [Fintype m] [Fintype n] [Nonempty n] (A : Matrix m n ℝ) :
    l1OpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ ∑ i : m, |A i j|) := by
  rw [l1OpNorm_def, linftyOpNorm_eq_sup'_rowSum]
  rfl

theorem l1OpNorm_eq_linftyVecNorm_colSum [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    l1OpNorm A = linftyVecNorm (fun j : n ↦ ∑ i : m, A i j) := by
  rw [l1OpNorm_def, linftyOpNorm_eq_linftyVecNorm_rowSum (A := Aᵀ) (fun j i ↦ hA i j)]
  rfl

/-- For any real square matrix `A`, `perronRoot A ≤ linftyOpNorm A`. -/
theorem perronRoot_le_linftyOpNorm [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot A ≤ linftyOpNorm A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [perronRoot_eq_gelfandRadius]
  refine (gelfandRadius_le_norm (A.map Complex.ofReal)).trans_eq ?_
  rw [Matrix.linfty_opNorm_def, linftyOpNorm_def, NNReal.coe_inj]
  refine congrArg Finset.univ.sup (funext fun i ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [Complex.nnNorm_real]

/-- For any real square matrix `A`, `perronRoot A ≤ l1OpNorm A`. -/
theorem perronRoot_le_l1OpNorm [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot A ≤ l1OpNorm A := by
  rw [← perronRoot_transpose, l1OpNorm_def]
  exact perronRoot_le_linftyOpNorm Aᵀ

/-- For any real square matrix `A`, `perronRoot A ≤ max (l1OpNorm A) (linftyOpNorm A)`. -/
theorem perronRoot_le_max_l1OpNorm_linftyOpNorm [Fintype ι] (A : Matrix ι ι ℝ) :
    perronRoot A ≤ max (l1OpNorm A) (linftyOpNorm A) :=
  (perronRoot_le_l1OpNorm A).trans (le_max_left _ _)

end InducedNorms

/-! ### 2. Left and right unit Perron eigenvectors and the Wilkinson matrix -/

section WilkinsonMatrix

variable {ι : Type*} [Fintype ι]

/-- For an irreducible real matrix `A`, `perronVec Aᵀ` is a strictly positive L2-unit left
Perron eigenvector: `perronVec Aᵀ ᵥ* A = perronRoot A • perronVec Aᵀ`. -/
theorem vecMul_perronVec_transpose {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    perronVec Aᵀ ᵥ* A = perronRoot A • perronVec Aᵀ := by
  rw [← mulVec_transpose, ← perronRoot_transpose]
  exact mulVec_perronVec hA.transpose

/-- Strict positivity of the inner product `perronVec Aᵀ ⬝ᵥ perronVec A` for irreducible `A`. -/
theorem dotProduct_perronVec_transpose_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    0 < perronVec Aᵀ ⬝ᵥ perronVec A :=
  Finset.sum_pos (fun i _ ↦ mul_pos (perronVec_pos hA.transpose i) (perronVec_pos hA i))
    Finset.univ_nonempty

/-- Uniqueness of the L2-unit nonnegative right Perron eigenvector of an irreducible matrix `A`. -/
theorem existsUnique_unit_right_perronVec [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃! x : ι → ℝ, (∀ i, 0 < x i) ∧ x ⬝ᵥ x = 1 ∧ ∃ r : ℝ, A *ᵥ x = r • x :=
  ⟨perronVec A, ⟨perronVec_pos hA, perronVec_dotProduct_self hA, perronRoot A, mulVec_perronVec hA⟩,
    fun x ⟨hx_pos, hx_norm, _, hx_eig⟩ ↦
      eq_perronVec_of_mulVec_eq_of_nonneg_norm (v := x) hA
        (fun i ↦ (hx_pos i).le) hx_norm hx_eig⟩

/-- Uniqueness of the L2-unit nonnegative left Perron eigenvector of an irreducible matrix `A`. -/
theorem existsUnique_unit_left_perronVec [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    ∃! y : ι → ℝ, (∀ i, 0 < y i) ∧ y ⬝ᵥ y = 1 ∧ ∃ r : ℝ, y ᵥ* A = r • y :=
  ⟨perronVec Aᵀ, ⟨perronVec_pos hA.transpose, perronVec_dotProduct_self hA.transpose,
      perronRoot A, vecMul_perronVec_transpose hA⟩,
    fun y ⟨hy_pos, hy_norm, _, hy_eig⟩ ↦ by
      rw [← mulVec_transpose] at hy_eig
      exact eq_perronVec_of_mulVec_eq_of_nonneg_norm hA.transpose
        (fun i ↦ (hy_pos i).le) hy_norm hy_eig⟩

/-- The Wilkinson perturbation matrix `W = y xᵀ` formed from the L2-unit left and right Perron
eigenvectors `y = perronVec Aᵀ` and `x = perronVec A`. -/
noncomputable def wilkinsonMatrix (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  vecMulVec (perronVec Aᵀ) (perronVec A)

theorem wilkinsonMatrix_def (A : Matrix ι ι ℝ) :
    wilkinsonMatrix A = vecMulVec (perronVec Aᵀ) (perronVec A) := rfl

@[simp, grind =]
theorem wilkinsonMatrix_apply (A : Matrix ι ι ℝ) (i j : ι) :
    wilkinsonMatrix A i j = perronVec Aᵀ i * perronVec A j := rfl

theorem wilkinsonMatrix_pos {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (i j : ι) :
    0 < wilkinsonMatrix A i j :=
  mul_pos (perronVec_pos hA.transpose i) (perronVec_pos hA j)

theorem wilkinsonMatrix_nonneg (A : Matrix ι ι ℝ) (i j : ι) :
    0 ≤ wilkinsonMatrix A i j :=
  mul_nonneg (perronVec_nonneg Aᵀ i) (perronVec_nonneg A j)

end WilkinsonMatrix

/-! ### 3. Wilkinson first-order Perron-root sensitivity via the Implicit Function Theorem -/

section PerronSensitivity

variable {ι : Type*} [Fintype ι]

private noncomputable def perronSystemMap (A B : Matrix ι ι ℝ) (y x : ι → ℝ) :
    ℝ × ℝ × (ι → ℝ) → ℝ × ℝ × (ι → ℝ) :=
  fun p ↦ (p.1, y ⬝ᵥ p.2.2 - y ⬝ᵥ x, A *ᵥ p.2.2 + p.1 • (B *ᵥ p.2.2) - p.2.1 • p.2.2)

private noncomputable def perronSystemDeriv (A B : Matrix ι ι ℝ) (y x : ι → ℝ) (r : ℝ) :
    ℝ × ℝ × (ι → ℝ) →ₗ[ℝ] ℝ × ℝ × (ι → ℝ) where
  toFun q := (q.1, y ⬝ᵥ q.2.2, A *ᵥ q.2.2 + q.1 • (B *ᵥ x) - (r • q.2.2 + q.2.1 • x))
  map_add' q₁ q₂ := by
    refine Prod.ext rfl (Prod.ext (dotProduct_add y q₁.2.2 q₂.2.2) ?_)
    simp only [Prod.fst_add, Prod.snd_add, mulVec_add, add_smul, smul_add]
    abel
  map_smul' c q := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp [dotProduct_smul, smul_eq_mul]
    · simp only [Prod.smul_fst, Prod.smul_snd, mulVec_smul, smul_assoc, smul_add, smul_sub,
        RingHom.id_apply]
      rw [smul_comm r c q.2.2]

private noncomputable def dotLinearMap (y : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun v := y ⬝ᵥ v
  map_add' := dotProduct_add y
  map_smul' c v := by simp [dotProduct_smul, smul_eq_mul]

private lemma hasStrictFDerivAt_perronSystemMap (A B : Matrix ι ι ℝ) (y x : ι → ℝ) (r : ℝ) :
    HasStrictFDerivAt (perronSystemMap A B y x)
      (perronSystemDeriv A B y x r).toContinuousLinearMap (0, r, x) := by
  let fst_t : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × (ι → ℝ))
  let snd_l : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ)))
  let snd_v : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ)))
  let L_A : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin A).toContinuousLinearMap.comp snd_v
  let L_B : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) :=
    (Matrix.mulVecLin B).toContinuousLinearMap.comp snd_v
  let L_y : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
    (dotLinearMap y).toContinuousLinearMap.comp snd_v
  have h1 : HasStrictFDerivAt (fun p : ℝ × ℝ × (ι → ℝ) ↦ p.1) fst_t (0, r, x) :=
    fst_t.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun p : ℝ × ℝ × (ι → ℝ) ↦ y ⬝ᵥ p.2.2 - y ⬝ᵥ x)
      L_y (0, r, x) :=
    L_y.hasStrictFDerivAt.sub_const (y ⬝ᵥ x)
  have hA_d : HasStrictFDerivAt (fun p : ℝ × ℝ × (ι → ℝ) ↦ A *ᵥ p.2.2) L_A (0, r, x) :=
    L_A.hasStrictFDerivAt
  have hB_d := h1.smul L_B.hasStrictFDerivAt
  have hL_d :=
    (snd_l.hasStrictFDerivAt (x := (0, r, x))).smul (snd_v.hasStrictFDerivAt (x := (0, r, x)))
  have h3 := (hA_d.add hB_d).sub hL_d
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q ↦ ?_
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [perronSystemDeriv, L_y, dotLinearMap, snd_v]
  · simp [perronSystemDeriv, L_A, L_B, fst_t, snd_l, snd_v, ContinuousLinearMap.smulRight_apply]

variable [Nonempty ι]

private lemma injective_perronSystemDeriv {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (B : Matrix ι ι ℝ) :
    Function.Injective (perronSystemDeriv A B (perronVec Aᵀ) (perronVec A) (perronRoot A)) := by
  let x := perronVec A
  let y := perronVec Aᵀ
  let r := perronRoot A
  have hyx_pos : 0 < y ⬝ᵥ x := dotProduct_perronVec_transpose_pos hA
  have hyA : y ᵥ* A = r • y := vecMul_perronVec_transpose hA
  have hAx : A *ᵥ x = r • x := mulVec_perronVec hA
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨dt, dl, dv⟩ hq
  have hdt : dt = 0 := congrArg Prod.fst hq
  have hnorm : y ⬝ᵥ dv = 0 := congrArg (fun z ↦ z.2.1) hq
  have hvec : A *ᵥ dv + dt • (B *ᵥ x) - (r • dv + dl • x) = 0 :=
    congrArg (fun z ↦ z.2.2) hq
  subst hdt
  rw [zero_smul, add_zero, sub_eq_zero] at hvec
  have hdot : y ⬝ᵥ (A *ᵥ dv) = y ⬝ᵥ (r • dv + dl • x) := congrArg (y ⬝ᵥ ·) hvec
  rw [dotProduct_mulVec, hyA, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul,
    hnorm, smul_zero, zero_add, smul_eq_mul] at hdot
  have hdl : dl = 0 := (mul_eq_zero.mp hdot.symm).resolve_right hyx_pos.ne'
  subst hdl
  rw [zero_smul, add_zero] at hvec
  obtain ⟨c, hdv⟩ := hA.exists_eq_smul_of_mulVec_eq_smul (perronVec_pos hA) hAx hvec
  have hcdv : c * (y ⬝ᵥ x) = 0 := by
    simpa [hdv, dotProduct_smul, smul_eq_mul] using hnorm
  have hc : c = 0 := (mul_eq_zero.mp hcdv).resolve_right hyx_pos.ne'
  simp [hdv, hc]

/-- **Wilkinson differentiable eigenpair branch**: for an irreducible real matrix `A` on a
nonempty finite index type and any perturbation matrix `B`, there exist `δ > 0` and functions
`lam : ℝ → ℝ`, `vec : ℝ → (ι → ℝ)` on `(-δ, δ)` such that `(lam t, vec t)` is a strictly
positive right eigenpair of `A + t • B` with `(lam 0, vec 0) = (perronRoot A, perronVec A)`,
normalized by `perronVec Aᵀ ⬝ᵥ vec t = perronVec Aᵀ ⬝ᵥ perronVec A`, and `lam` has derivative
`(perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)` at `0`. -/
theorem IsIrreducible.exists_perronBranch_hasDerivAt {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (B : Matrix ι ι ℝ) :
    ∃ δ > 0, ∃ (lam : ℝ → ℝ) (vec : ℝ → (ι → ℝ)),
      lam 0 = perronRoot A ∧ vec 0 = perronVec A ∧
      (∀ t ∈ Set.Ioo (-δ) δ,
        (A + t • B) *ᵥ vec t = lam t • vec t ∧
        (∀ i, 0 < vec t i) ∧
        perronVec Aᵀ ⬝ᵥ vec t = perronVec Aᵀ ⬝ᵥ perronVec A) ∧
      HasDerivAt lam
        ((perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)) 0 := by
  let x := perronVec A
  let y := perronVec Aᵀ
  let r := perronRoot A
  let F := perronSystemMap A B y x
  let DF := perronSystemDeriv A B y x r
  let DF_equiv : (ℝ × ℝ × (ι → ℝ)) ≃L[ℝ] (ℝ × ℝ × (ι → ℝ)) :=
    (LinearEquiv.ofInjectiveEndo DF (injective_perronSystemDeriv hA B)).toContinuousLinearEquiv
  have hDF_eq : (DF_equiv : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ))) =
      DF.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hF_deriv : HasStrictFDerivAt F (DF_equiv : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ)))
      (0, r, x) := by
    rw [hDF_eq]
    exact hasStrictFDerivAt_perronSystemMap A B y x r
  have hF0 : F (0, r, x) = (0, 0, 0) := by
    simp [F, perronSystemMap, x, r, mulVec_perronVec hA]
  let g := hF_deriv.localInverse F DF_equiv (0, r, x)
  have hg_right : ∀ᶠ q in 𝓝 (0, 0, 0), F (g q) = q := by
    simpa [hF0] using hF_deriv.eventually_right_inverse
  have hg_deriv : HasStrictFDerivAt g (DF_equiv.symm : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ)))
      (0, 0, 0) := by
    simpa [hF0] using hF_deriv.to_localInverse
  let lam : ℝ → ℝ := fun t ↦ (g (t, 0, 0)).2.1
  let vec : ℝ → (ι → ℝ) := fun t ↦ (g (t, 0, 0)).2.2
  have hg0 : g (0, 0, 0) = (0, r, x) := by
    simpa [hF0] using hF_deriv.localInverse_apply_image
  have hlam0 : lam 0 = r := by simp [lam, hg0]
  have hvec0 : vec 0 = x := by simp [vec, hg0]
  let line : ℝ → ℝ × ℝ × (ι → ℝ) := fun t ↦ (t, 0, 0)
  have hline_cont : ContinuousAt line 0 :=
    continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)
  have hg_line_cont : ContinuousAt (fun t ↦ g (line t)) 0 :=
    hg_deriv.continuousAt.comp_of_eq hline_cont rfl
  have hcont_vec : ContinuousAt vec 0 :=
    (continuous_snd.comp continuous_snd).continuousAt.comp hg_line_cont
  have hpos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < vec t i := by
    refine eventually_all.mpr fun i ↦ ?_
    have hi : ContinuousAt (fun t ↦ vec t i) 0 := (continuous_apply i).continuousAt.comp hcont_vec
    exact hi.eventually (lt_mem_nhds (by simpa [hvec0] using perronVec_pos hA i))
  have hright_ev : ∀ᶠ t in 𝓝 (0 : ℝ), F (g (line t)) = line t :=
    hline_cont.tendsto.eventually hg_right
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hright_ev.and hpos_ev)
  refine ⟨δ, hδ, lam, vec, hlam0, hvec0, fun t ht ↦ ?_, ?_⟩
  · have hmem : dist t 0 < δ := by
      simpa [Real.dist_eq, abs_lt] using ht
    obtain ⟨hFt, hpos⟩ := hball hmem
    have ht1 : (g (line t)).1 = t := congrArg Prod.fst hFt
    have hnorm_eq : y ⬝ᵥ vec t - y ⬝ᵥ x = 0 := congrArg (fun z ↦ z.2.1) hFt
    have hvec_eq : A *ᵥ vec t + (g (line t)).1 • (B *ᵥ vec t) - lam t • vec t = 0 :=
      congrArg (fun z ↦ z.2.2) hFt
    rw [ht1, sub_eq_zero, ← smul_mulVec, ← add_mulVec] at hvec_eq
    exact ⟨hvec_eq, hpos, sub_eq_zero.mp hnorm_eq⟩
  · have hline_deriv : HasDerivAt line (1, (0 : ℝ), (0 : ι → ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        (hasDerivAt_const (0 : ℝ) (0 : ι → ℝ)))
    have hg_fderiv : HasFDerivAt g
        (DF_equiv.symm : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] (ℝ × ℝ × (ι → ℝ))) (line 0) :=
      hg_deriv.hasFDerivAt
    have hg_comp : HasDerivAt (fun t ↦ g (line t)) (DF_equiv.symm (1, 0, 0)) 0 :=
      hg_fderiv.comp_hasDerivAt (0 : ℝ) hline_deriv
    let proj_l : (ℝ × ℝ × (ι → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × (ι → ℝ)))
    have hlam_deriv : HasDerivAt lam (proj_l (DF_equiv.symm (1, 0, 0))) 0 :=
      proj_l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg_comp
    have heq : DF (DF_equiv.symm (1, 0, 0)) = (1, 0, 0) :=
      DF_equiv.apply_symm_apply (1, 0, 0)
    have hdt : (DF_equiv.symm (1, 0, 0)).1 = 1 := congrArg Prod.fst heq
    have hv_eq : A *ᵥ (DF_equiv.symm (1, 0, 0)).2.2 +
        (DF_equiv.symm (1, 0, 0)).1 • (B *ᵥ x) -
        (r • (DF_equiv.symm (1, 0, 0)).2.2 + (DF_equiv.symm (1, 0, 0)).2.1 • x) = 0 :=
      congrArg (fun z ↦ z.2.2) heq
    rw [hdt, one_smul, sub_eq_zero] at hv_eq
    have hdot := congrArg (y ⬝ᵥ ·) hv_eq
    have hyA : y ᵥ* A = r • y := vecMul_perronVec_transpose hA
    have hyx_pos : 0 < y ⬝ᵥ x := dotProduct_perronVec_transpose_pos hA
    rw [dotProduct_add, dotProduct_mulVec, hyA, smul_dotProduct, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hdot
    have hval : proj_l (DF_equiv.symm (1, 0, 0)) = (y ⬝ᵥ (B *ᵥ x)) / (y ⬝ᵥ x) := by
      have hlin : proj_l (DF_equiv.symm (1, 0, 0)) * (y ⬝ᵥ x) = y ⬝ᵥ (B *ᵥ x) := by
        change (DF_equiv.symm (1, 0, 0)).2.1 * (y ⬝ᵥ x) = _
        linarith
      exact (eq_div_iff hyx_pos.ne').mpr hlin
    rwa [hval] at hlam_deriv

/-- **Wilkinson right-sided derivative of the Perron root**: for an irreducible real matrix `A` and
any perturbation `B` such that `A + t • B` remains entrywise nonnegative for small `t ≥ 0` (in
particular whenever `0 ≤ B` entrywise), the Perron root `t ↦ perronRoot (A + t • B)` has right
derivative `(perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)` at `0`. -/
theorem IsIrreducible.hasDerivWithinAt_perronRoot {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {B : Matrix ι ι ℝ} (hnn : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i j, 0 ≤ (A + t • B) i j) :
    HasDerivWithinAt (fun t : ℝ ↦ perronRoot (A + t • B))
      ((perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)) (Set.Ici 0) 0 := by
  obtain ⟨δ, hδ, lam, vec, hlam0, _, hbr, hderiv⟩ := hA.exists_perronBranch_hasDerivAt B
  have hioo : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hev : (fun t : ℝ ↦ perronRoot (A + t • B)) =ᶠ[𝓝[≥] (0 : ℝ)] lam := by
    filter_upwards [hnn, nhdsWithin_le_nhds hioo] with t ht_nn ht_ioo
    obtain ⟨heig, hpos, _⟩ := hbr t ht_ioo
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul ht_nn hpos heig
    have hlam_nn : 0 ≤ lam t := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hmul : 0 ≤ ((A + t • B) *ᵥ vec t) i₀ :=
        mulVec_nonneg ht_nn (fun j ↦ (hpos j).le) i₀
      rw [heig, Pi.smul_apply, smul_eq_mul] at hmul
      exact nonneg_of_mul_nonneg_left hmul (hpos i₀)
    rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hlam_nn]
  have heq0 : perronRoot (A + (0 : ℝ) • B) = lam 0 := by simp [hlam0]
  exact hderiv.hasDerivWithinAt.congr_of_eventuallyEq hev heq0

/-- **Wilkinson two-sided derivative of the Perron root**: for an irreducible real matrix `A` and
any perturbation `B` supported on the positive entries of `A` (`A i j = 0 → B i j = 0`), the Perron
root `t ↦ perronRoot (A + t • B)` is differentiable at `0` with derivative
`(perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)`. -/
theorem IsIrreducible.hasDerivAt_perronRoot_of_support {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {B : Matrix ι ι ℝ} (hsupp : ∀ i j, A i j = 0 → B i j = 0) :
    HasDerivAt (fun t : ℝ ↦ perronRoot (A + t • B))
      ((perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)) 0 := by
  obtain ⟨δ, hδ, lam, vec, hlam0, _, hbr, hderiv⟩ := hA.exists_perronBranch_hasDerivAt B
  have hnn_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, 0 ≤ (A + t • B) i j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    rcases (hA.nonneg i j).lt_or_eq with hpos | hzero
    · have hc : ContinuousAt (fun t : ℝ ↦ A i j + t * B i j) 0 :=
        continuousAt_const.add (continuousAt_id.mul continuousAt_const)
      have hpos0 : 0 < A i j + (0 : ℝ) * B i j := by simpa using hpos
      exact hc.eventually (le_mem_nhds hpos0)
    · have hB0 := hsupp i j hzero.symm
      exact Eventually.of_forall fun t ↦ by simp [← hzero, hB0]
  have hev : (fun t : ℝ ↦ perronRoot (A + t • B)) =ᶠ[𝓝 (0 : ℝ)] lam := by
    filter_upwards [hnn_ev, Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht_nn ht_ioo
    obtain ⟨heig, hpos, _⟩ := hbr t ht_ioo
    have hspec := Matrix.spectralRadius_eq_of_mulVec_eq_smul ht_nn hpos heig
    have hlam_nn : 0 ≤ lam t := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hmul : 0 ≤ ((A + t • B) *ᵥ vec t) i₀ :=
        mulVec_nonneg ht_nn (fun j ↦ (hpos j).le) i₀
      rw [heig, Pi.smul_apply, smul_eq_mul] at hmul
      exact nonneg_of_mul_nonneg_left hmul (hpos i₀)
    rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hlam_nn]
  exact hderiv.congr_of_eventuallyEq hev

/-- **Single-entry Wilkinson sensitivity rate**: perturbing entry `(h, k)` of an irreducible real
matrix `A` by `t ≥ 0` gives right derivative
`(wilkinsonMatrix A h k) / (perronVec Aᵀ ⬝ᵥ perronVec A)` at `0`. -/
theorem IsIrreducible.hasDerivWithinAt_perronRoot_single [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (h k : ι) :
    HasDerivWithinAt (fun t : ℝ ↦ perronRoot (A + t • Matrix.single h k (1 : ℝ)))
      (wilkinsonMatrix A h k / (perronVec Aᵀ ⬝ᵥ perronVec A)) (Set.Ici 0) 0 := by
  have hnn : ∀ᶠ t in 𝓝[≥] (0 : ℝ), ∀ i j,
      0 ≤ (A + t • Matrix.single h k (1 : ℝ)) i j := by
    filter_upwards [self_mem_nhdsWithin] with t ht i j
    have hB : 0 ≤ Matrix.single h k (1 : ℝ) i j := by
      simp only [Matrix.single_apply]
      split_ifs <;> norm_num
    exact add_nonneg (hA.nonneg i j) (mul_nonneg ht hB)
  have hdot : perronVec Aᵀ ⬝ᵥ (Matrix.single h k (1 : ℝ) *ᵥ perronVec A) =
      wilkinsonMatrix A h k := by
    rw [wilkinsonMatrix_apply, dotProduct, Finset.sum_eq_single h]
    · simp [mulVec, dotProduct, Matrix.single]
    · intro i _ hih
      have hmul : (Matrix.single h k (1 : ℝ) *ᵥ perronVec A) i = 0 := by
        simp [mulVec, dotProduct, Matrix.single, hih.symm]
      simp [hmul]
    · intro hh; exact (hh (Finset.mem_univ h)).elim
  simpa only [hdot] using hA.hasDerivWithinAt_perronRoot hnn

/-- Maximizing the first-order Perron-root sensitivity `(wilkinsonMatrix A i j) / (y ⬝ᵥ x)` over
an index pair is equivalent to maximizing the Wilkinson perturbation entry `wilkinsonMatrix A i j`.
-/
theorem IsIrreducible.perronSensitivityRate_le_iff_wilkinsonMatrix_le {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (i₁ j₁ i₂ j₂ : ι) :
    wilkinsonMatrix A i₁ j₁ / (perronVec Aᵀ ⬝ᵥ perronVec A) ≤
        wilkinsonMatrix A i₂ j₂ / (perronVec Aᵀ ⬝ᵥ perronVec A) ↔
      wilkinsonMatrix A i₁ j₁ ≤ wilkinsonMatrix A i₂ j₂ :=
  div_le_div_iff_of_pos_right (dotProduct_perronVec_transpose_pos hA)

end PerronSensitivity

/-! ### 4. Concrete `Fin 2` witnesses -/

section Witnesses

/-- Asymmetric irreducible `2 × 2` matrix `[[0, 2], [1/2, 1]]` for norm-bound and Wilkinson
sensitivity separation witnesses. -/
noncomputable def finTwoAsymmIrred : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 2], ![1 / 2, 1]]

private lemma finTwoAsymmIrred_nonneg (i j : Fin 2) : 0 ≤ finTwoAsymmIrred i j := by
  fin_cases i <;> fin_cases j <;> norm_num [finTwoAsymmIrred]

private lemma finTwoAsymmIrred_isIrreducible : finTwoAsymmIrred.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos finTwoAsymmIrred_nonneg]
  intro i j
  refine ⟨2, by omega, ?_⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [finTwoAsymmIrred, sq, Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwoAsymmIrred_mulVec (v : Fin 2 → ℝ) (i : Fin 2) :
    (finTwoAsymmIrred *ᵥ v) i = match i with | 0 => 2 * v 1 | 1 => (1 / 2 : ℝ) * v 0 + v 1 := by
  fin_cases i <;> simp [finTwoAsymmIrred, mulVec, dotProduct, Fin.sum_univ_two]

private lemma finTwoAsymmIrred_vecMul (v : Fin 2 → ℝ) (j : Fin 2) :
    (v ᵥ* finTwoAsymmIrred) j =
      match j with | 0 => (1 / 2 : ℝ) * v 1 | 1 => 2 * v 0 + v 1 := by
  fin_cases j <;> simp [vecMul, dotProduct, finTwoAsymmIrred, Fin.sum_univ_two] <;> ring

/-- Properties of `Matrix.finTwoAsymmIrred`: irreducibility, exact Perron root `(1 + √5) / 2`
strictly below `max (l1OpNorm A) (linftyOpNorm A) = 3`, non-symmetric Wilkinson matrix
(`(wilkinsonMatrix A) 0 1 ≠ (wilkinsonMatrix A) 1 0`), and strict sensitivity positivity. -/
theorem finTwoAsymmIrred_properties :
    finTwoAsymmIrred.IsIrreducible ∧
    perronRoot finTwoAsymmIrred = (1 + Real.sqrt 5) / 2 ∧
    l1OpNorm finTwoAsymmIrred = 3 ∧
    linftyOpNorm finTwoAsymmIrred = 2 ∧
    perronRoot finTwoAsymmIrred <
      max (l1OpNorm finTwoAsymmIrred) (linftyOpNorm finTwoAsymmIrred) ∧
    wilkinsonMatrix finTwoAsymmIrred 0 1 ≠ wilkinsonMatrix finTwoAsymmIrred 1 0 ∧
    0 < wilkinsonMatrix finTwoAsymmIrred 1 1 /
      (perronVec finTwoAsymmIrredᵀ ⬝ᵥ perronVec finTwoAsymmIrred) := by
  have hirr := finTwoAsymmIrred_isIrreducible
  set φ : ℝ := (1 + Real.sqrt 5) / 2
  have hφ_pos : 0 < φ := by positivity
  have hφ_sq : φ ^ 2 = φ + 1 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h2φ : 2 * φ - 1 = Real.sqrt 5 := by simp [φ]; ring
    nlinarith [h5, h2φ]
  let x0 : Fin 2 → ℝ := ![2, φ]
  let y0 : Fin 2 → ℝ := ![1 / 2, φ]
  have hx0_pos : ∀ i, 0 < x0 i := fun i ↦ by fin_cases i <;> simp [x0, hφ_pos]
  have hy0_pos : ∀ i, 0 < y0 i := fun i ↦ by fin_cases i <;> simp [y0, hφ_pos]
  have hAx0 : finTwoAsymmIrred *ᵥ x0 = φ • x0 := by
    ext i
    rw [finTwoAsymmIrred_mulVec]
    fin_cases i
    · simp [x0]; ring
    · simp [x0, Pi.smul_apply, smul_eq_mul]; linarith [hφ_sq]
  have hy0A : y0 ᵥ* finTwoAsymmIrred = φ • y0 := by
    ext j
    rw [finTwoAsymmIrred_vecMul]
    fin_cases j
    · simp [y0]; ring
    · simp [y0, Pi.smul_apply, smul_eq_mul]; linarith [hφ_sq]
  have hρ : perronRoot finTwoAsymmIrred = φ :=
    perronRoot_eq_of_isIrreducible_mulVec hirr hφ_pos.le hx0_pos hAx0
  have hl1 : l1OpNorm finTwoAsymmIrred = 3 := by
    rw [l1OpNorm_eq_sup'_colSum]
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j <;> norm_num [Fin.sum_univ_two, finTwoAsymmIrred]
    · refine le_trans (by norm_num [Fin.sum_univ_two, finTwoAsymmIrred])
        (Finset.le_sup' (fun j : Fin 2 ↦ ∑ i : Fin 2, |finTwoAsymmIrred i j|) (Finset.mem_univ 1))
  have hlinf : linftyOpNorm finTwoAsymmIrred = 2 := by
    rw [linftyOpNorm_eq_sup'_rowSum]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [Fin.sum_univ_two, finTwoAsymmIrred]
    · refine le_trans (by norm_num [Fin.sum_univ_two, finTwoAsymmIrred])
        (Finset.le_sup' (fun i : Fin 2 ↦ ∑ j : Fin 2, |finTwoAsymmIrred i j|) (Finset.mem_univ 0))
  have hlt : perronRoot finTwoAsymmIrred <
      max (l1OpNorm finTwoAsymmIrred) (linftyOpNorm finTwoAsymmIrred) := by
    rw [hρ, hl1, hlinf]
    have hsqrt : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hφ_lt : φ < 2 := by dsimp [φ]; linarith
    exact lt_of_lt_of_le (by linarith) (le_max_left (3 : ℝ) 2)
  obtain ⟨cx, hcx_pos, hcx⟩ := hirr.exists_pos_eq_smul_of_mulVec_eq_smul
    (perronVec_pos hirr) (mulVec_perronVec hirr) (fun i ↦ (hx0_pos i).le)
    (fun h ↦ (hx0_pos 0).ne' (congrFun h 0)) hAx0
  obtain ⟨cy, hcy_pos, hcy⟩ := hirr.transpose.exists_pos_eq_smul_of_mulVec_eq_smul
    (perronVec_pos hirr.transpose) (mulVec_perronVec hirr.transpose)
    (fun i ↦ (hy0_pos i).le) (fun h ↦ (hy0_pos 0).ne' (congrFun h 0))
    (by rwa [mulVec_transpose])
  have hx_ratio : perronVec finTwoAsymmIrred 1 / perronVec finTwoAsymmIrred 0 = φ / 2 := by
    have h0 : x0 0 = cx * perronVec finTwoAsymmIrred 0 := congrFun hcx 0
    have h1 : x0 1 = cx * perronVec finTwoAsymmIrred 1 := congrFun hcx 1
    simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [div_eq_div_iff (perronVec_pos hirr 0).ne' (by norm_num)]
    nlinarith [h0, h1, hcx_pos]
  have hy_ratio : perronVec finTwoAsymmIrredᵀ 1 / perronVec finTwoAsymmIrredᵀ 0 = 2 * φ := by
    have h0 : y0 0 = cy * perronVec finTwoAsymmIrredᵀ 0 := congrFun hcy 0
    have h1 : y0 1 = cy * perronVec finTwoAsymmIrredᵀ 1 := congrFun hcy 1
    simp only [y0, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [div_eq_iff (perronVec_pos hirr.transpose 0).ne']
    nlinarith [h0, h1, hcy_pos]
  have hneq : wilkinsonMatrix finTwoAsymmIrred 0 1 ≠ wilkinsonMatrix finTwoAsymmIrred 1 0 := by
    intro heq
    have heq' : perronVec finTwoAsymmIrredᵀ 0 * perronVec finTwoAsymmIrred 1 =
        perronVec finTwoAsymmIrredᵀ 1 * perronVec finTwoAsymmIrred 0 := heq
    have hratio : perronVec finTwoAsymmIrred 1 / perronVec finTwoAsymmIrred 0 =
        perronVec finTwoAsymmIrredᵀ 1 / perronVec finTwoAsymmIrredᵀ 0 := by
      rw [div_eq_div_iff (perronVec_pos hirr 0).ne' (perronVec_pos hirr.transpose 0).ne']
      linarith
    rw [hx_ratio, hy_ratio] at hratio
    linarith [hφ_pos]
  have hrate_pos : 0 < wilkinsonMatrix finTwoAsymmIrred 1 1 /
      (perronVec finTwoAsymmIrredᵀ ⬝ᵥ perronVec finTwoAsymmIrred) :=
    div_pos (wilkinsonMatrix_pos hirr 1 1) (dotProduct_perronVec_transpose_pos hirr)
  exact ⟨hirr, hρ, hl1, hlinf, hlt, hneq, hrate_pos⟩

end Witnesses

end Matrix
