module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Discrete-Time Unknown Input Observers: Pseudoinverses and Synthesis LMIs

Foundational matrix pseudoinverse constructions and linear matrix inequality (LMI) synthesis theory
for discrete-time linear dynamical systems subject to unknown exogenous inputs:

$$x_{k+1} = A x_k + B w_k, \qquad y_k = C x_k + D w_k, \qquad z_k = H (\hat{x}_k - x_k).$$

This module develops:
1. **Full-column-rank Moore--Penrose pseudoinverses (`namespace PaperLib.Matrix`)**:
   - Real left Moore--Penrose pseudoinverse `PaperLib.Matrix.leftMoorePenrose` (`(Gᵀ * G)⁻¹ * Gᵀ`),
     complex right Moore--Penrose pseudoinverse `PaperLib.Matrix.rightMoorePenrose` of `Mᴴ`
     (`(Mᴴ)⁺ = M * (Mᴴ * M)⁻¹`), and conjugate-right pseudoinverse
     `PaperLib.Matrix.conjRightMoorePenrose` of `Mᵀ`
     (`(Mᵀ)⁺ = rightMoorePenrose (M.map star) = M.map star * (Mᵀ * M.map star)⁻¹`).
   - Positive definiteness of Gram matrices, left/right inverse identities, Penrose equations
     `PaperLib.Matrix.isMoorePenroseInverse_leftMoorePenrose`, and agreement with the
     singular-system Moore--Penrose inverse `PaperLib.Matrix.leftMoorePenrose_toEuclideanLin_eq`.
   - Block zero-row reduction (`PaperLib.Matrix.injective_toEuclideanLin_fromRows_zero_iff` and
     `PaperLib.Matrix.leftMoorePenrose_fromRows_zero`) and index-equivalence compatibility
     (`PaperLib.Matrix.leftMoorePenrose_reindex` and `PaperLib.Matrix.l2_opNorm_reindex'`).
2. **Observer synthesis LMIs (`namespace PaperLib.Dynamics`)**:
   - Block LMI matrices `PaperLib.Dynamics.observerLmiMatrix` and `PaperLib.Dynamics.perfLmiMatrix`,
     and the $\ell_\infty$-gain observer LMI solution predicate
     `PaperLib.Dynamics.IsObserverLmiSolution`.
   - Symmetry (`PaperLib.Dynamics.isHermitian_observerLmiMatrix`,
     `PaperLib.Dynamics.isHermitian_perfLmiMatrix`) and block quadratic form evaluations
     (`PaperLib.Dynamics.inner_toEuclideanLin_observerLmiMatrix`,
     `PaperLib.Dynamics.inner_toEuclideanLin_perfLmiMatrix`).
   - One-step quadratic Lyapunov dissipation (`PaperLib.Dynamics.observer_lyapunov_step`) and
     performance output bound (`PaperLib.Dynamics.observer_perf_sq_le`).
   - Constructive LMI feasibility under left-invertible output `C`
     (`PaperLib.Dynamics.observerFeasibleP`, `PaperLib.Dynamics.observerFeasibleZ`,
     `PaperLib.Dynamics.observerFeasibleMu`, `PaperLib.Dynamics.isObserverLmiSolution_feasible`,
     `PaperLib.Dynamics.exists_observerLmiSolution_of_leftInverse`), including exact $\sqrt{\mu}$
     proportionality to `‖H‖` when `H ≠ 0` and the general affine bound in `‖H‖ + 1`.

## Main definitions

- `PaperLib.Matrix.leftMoorePenrose`, `PaperLib.Matrix.rightMoorePenrose`,
  `PaperLib.Matrix.conjRightMoorePenrose`: full-column-rank real left and complex
  right / conjugate-right Moore--Penrose pseudoinverses.
- `PaperLib.Dynamics.observerLmiMatrix`, `PaperLib.Dynamics.perfLmiMatrix`: block Lyapunov and
  performance LMI matrices for discrete-time unknown input observers.
- `PaperLib.Dynamics.IsObserverLmiSolution`: $\ell_\infty$-gain observer LMI solution predicate.
- `PaperLib.Dynamics.observerFeasibleP`, `PaperLib.Dynamics.observerFeasibleZ`,
  `PaperLib.Dynamics.observerFeasibleMu`: constructive LMI synthesis triple under left-invertible
  output `C`.

## Main results

- `PaperLib.Matrix.leftMoorePenrose_def`, `PaperLib.Matrix.rightMoorePenrose_def`,
  `PaperLib.Matrix.conjRightMoorePenrose_def`,
  `PaperLib.Matrix.posDef_transpose_mul_self_of_injective`,
  `PaperLib.Matrix.leftMoorePenrose_mul_self`,
  `PaperLib.Matrix.isMoorePenroseInverse_leftMoorePenrose`,
  `PaperLib.Matrix.leftMoorePenrose_toEuclideanLin_eq`,
  `PaperLib.Matrix.posDef_conjTranspose_mul_self_of_injective`,
  `PaperLib.Matrix.posDef_transpose_mul_conj_of_injective`,
  `PaperLib.Matrix.conjTranspose_mul_rightMoorePenrose`,
  `PaperLib.Matrix.transpose_mul_conjRightMoorePenrose`,
  `PaperLib.Matrix.conjTranspose_mul_conj_conjRightMoorePenrose`,
  `PaperLib.Matrix.injective_toEuclideanLin_fromRows_zero_iff`,
  `PaperLib.Matrix.leftMoorePenrose_fromRows_zero`,
  `PaperLib.Matrix.leftMoorePenrose_reindex`, `PaperLib.Matrix.l2_opNorm_reindex'`.
- `PaperLib.Dynamics.observerLmiMatrix_def`, `PaperLib.Dynamics.perfLmiMatrix_def`,
  `PaperLib.Dynamics.isObserverLmiSolution_def`, `PaperLib.Dynamics.isObserverLmiSolution_iff`,
  `PaperLib.Dynamics.IsObserverLmiSolution.posDef`,
  `PaperLib.Dynamics.IsObserverLmiSolution.mu_pos`,
  `PaperLib.Dynamics.IsObserverLmiSolution.obs_posSemidef`,
  `PaperLib.Dynamics.IsObserverLmiSolution.perf_posSemidef`,
  `PaperLib.Dynamics.isHermitian_observerLmiMatrix`,
  `PaperLib.Dynamics.isHermitian_perfLmiMatrix`,
  `PaperLib.Dynamics.inner_toEuclideanLin_observerLmiMatrix`,
  `PaperLib.Dynamics.inner_toEuclideanLin_perfLmiMatrix`,
  `PaperLib.Dynamics.observer_lyapunov_step`, `PaperLib.Dynamics.observer_perf_sq_le`,
  `PaperLib.Dynamics.observerFeasibleP_def`, `PaperLib.Dynamics.observerFeasibleZ_def`,
  `PaperLib.Dynamics.observerFeasibleMu_def`,
  `PaperLib.Dynamics.isObserverLmiSolution_feasible`,
  `PaperLib.Dynamics.exists_observerLmiSolution_of_leftInverse`.

## References

- R. Penrose, *A generalized inverse for matrices*,
  Mathematical Proceedings of the Cambridge Philosophical Society, 1955,
  DOI `10.1017/s0305004100030401`.
- M. Darouach, *Complements to full order observer design for linear systems with unknown inputs*,
  Applied Mathematics Letters, 2009, DOI `10.1016/j.aml.2008.11.004`.
- M. C. Nguyen and H. Trinh, *Observer Design for One-Sided Lipschitz Discrete-Time Systems
  Subject to Delays and Unknown Inputs*, SIAM Journal on Control and Optimization, 2016,
  DOI `10.1137/15m1030182`.
- S. Boyd, L. El Ghaoui, E. Feron, and V. Balakrishnan,
  *Linear Matrix Inequalities in System and Control Theory*,
  SIAM Studies in Applied Mathematics, Society for Industrial and Applied Mathematics, 1994,
  DOI `10.1137/1.9781611970777`.
-/

public section

open scoped InnerProductSpace Matrix ComplexOrder

/-! ### 1. Full-Column-Rank Moore--Penrose Pseudoinverses and Reindexing -/

namespace PaperLib.Matrix

open _root_.Matrix

section PseudoinverseDefs

/-- The left Moore--Penrose pseudoinverse `(Gᵀ * G)⁻¹ * Gᵀ` of a real matrix `G : Matrix r c ℝ`
with injective column action. -/
@[expose] noncomputable def leftMoorePenrose {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (G : Matrix r c ℝ) : Matrix c r ℝ :=
  (Gᵀ * G)⁻¹ * Gᵀ

/-- Defining formula for `PaperLib.Matrix.leftMoorePenrose`. -/
theorem leftMoorePenrose_def {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (G : Matrix r c ℝ) :
    leftMoorePenrose G = (Gᵀ * G)⁻¹ * Gᵀ :=
  rfl

/-- The right Moore--Penrose pseudoinverse `(Mᴴ)⁺ = M * (Mᴴ * M)⁻¹` of the conjugate transpose
`Mᴴ` for a complex matrix `M : Matrix r c ℂ` with injective column action (note that this is a
right inverse of `Mᴴ`, not of `M`). -/
@[expose] noncomputable def rightMoorePenrose {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (M : Matrix r c ℂ) : Matrix r c ℂ :=
  M * (Mᴴ * M)⁻¹

/-- Defining formula for `PaperLib.Matrix.rightMoorePenrose`. -/
theorem rightMoorePenrose_def {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (M : Matrix r c ℂ) :
    rightMoorePenrose M = M * (Mᴴ * M)⁻¹ :=
  rfl

/-- The right Moore--Penrose pseudoinverse `(Mᵀ)⁺ = M.map star * (Mᵀ * M.map star)⁻¹` of the
transpose `Mᵀ` for a complex matrix `M : Matrix r c ℂ` with injective column action, equal to
`rightMoorePenrose (M.map star)`. -/
@[expose] noncomputable def conjRightMoorePenrose {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (M : Matrix r c ℂ) : Matrix r c ℂ :=
  M.map star * (Mᵀ * M.map star)⁻¹

/-- Defining formula for `PaperLib.Matrix.conjRightMoorePenrose`. -/
theorem conjRightMoorePenrose_def {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (M : Matrix r c ℂ) :
    conjRightMoorePenrose M = M.map star * (Mᵀ * M.map star)⁻¹ :=
  rfl

end PseudoinverseDefs

section PseudoinverseTheory

private lemma mulVec_injective_of_toEuclideanLin {𝕜 r c : Type*} [RCLike 𝕜]
    [Fintype c] [DecidableEq c] {M : Matrix r c 𝕜}
    (hM : Function.Injective M.toEuclideanLin) :
    Function.Injective M.mulVec := by
  intro x y hxy
  have h : M.toEuclideanLin (WithLp.toLp 2 x) = M.toEuclideanLin (WithLp.toLp 2 y) := by
    simp only [toEuclideanLin, toLpLin_toLp, toLin'_apply, hxy]
  exact congrArg WithLp.ofLp (hM h)

private lemma mulVec_conj_injective_of_toEuclideanLin {r c : Type*}
    [Fintype c] [DecidableEq c] {M : Matrix r c ℂ}
    (hM : Function.Injective M.toEuclideanLin) :
    Function.Injective (M.map star).mulVec := by
  intro x y hxy
  have hconj : M *ᵥ star x = M *ᵥ star y := by
    ext i
    have hi := congrArg star (congrFun hxy i)
    simpa [mulVec, dotProduct] using hi
  have hstar : star x = star y := mulVec_injective_of_toEuclideanLin hM hconj
  simpa only [star_star] using congrArg star hstar

/-- If `G : Matrix r c ℝ` has injective action on `EuclideanSpace ℝ c`, then its Gram matrix
`Gᵀ * G` is symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_injective {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {G : Matrix r c ℝ}
    (hG : Function.Injective G.toEuclideanLin) :
    (Gᵀ * G).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self G (mulVec_injective_of_toEuclideanLin hG)

/-- If `G : Matrix r c ℝ` has injective action on `EuclideanSpace ℝ c`, then
`leftMoorePenrose G` is a left inverse of `G`: `leftMoorePenrose G * G = 1`. -/
theorem leftMoorePenrose_mul_self {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {G : Matrix r c ℝ}
    (hG : Function.Injective G.toEuclideanLin) :
    leftMoorePenrose G * G = 1 := by
  classical
  rw [leftMoorePenrose_def, _root_.Matrix.mul_assoc]
  exact nonsing_inv_mul _
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_transpose_mul_self_of_injective hG).isUnit)

/-- If `G : Matrix r c ℝ` has injective action on `EuclideanSpace ℝ c`, then
`(leftMoorePenrose G).toEuclideanLin` satisfies all four Moore--Penrose equations for
`G.toEuclideanLin`. -/
theorem isMoorePenroseInverse_leftMoorePenrose {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] {G : Matrix r c ℝ}
    (hG : Function.Injective G.toEuclideanLin) :
    LinearMap.IsMoorePenroseInverse G.toEuclideanLin (leftMoorePenrose G).toEuclideanLin := by
  have hDG : leftMoorePenrose G * G = 1 := leftMoorePenrose_mul_self hG
  refine isMoorePenroseInverse_toEuclideanLin_of_penrose ?_ ?_ ?_ ?_
  · rw [_root_.Matrix.mul_assoc, hDG, _root_.Matrix.mul_one]
  · rw [hDG, _root_.Matrix.one_mul]
  · rw [_root_.Matrix.IsHermitian, leftMoorePenrose_def, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_mul, transpose_nonsing_inv, transpose_mul, transpose_transpose,
      _root_.Matrix.mul_assoc]
  · rw [hDG]
    exact isHermitian_one

/-- If `G : Matrix r c ℝ` has injective action on `EuclideanSpace ℝ c`, then
`(leftMoorePenrose G).toEuclideanLin` coincides with `G.toEuclideanLin.moorePenroseInverse`. -/
theorem leftMoorePenrose_toEuclideanLin_eq {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] [DecidableEq c] {G : Matrix r c ℝ}
    (hG : Function.Injective G.toEuclideanLin) :
    (leftMoorePenrose G).toEuclideanLin = G.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse G.toEuclideanLin).mp
    (isMoorePenroseInverse_leftMoorePenrose hG)

/-- If `M : Matrix r c ℂ` has injective action on `EuclideanSpace ℂ c`, then `Mᴴ * M` is
Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_self_of_injective {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {M : Matrix r c ℂ}
    (hM : Function.Injective M.toEuclideanLin) :
    (Mᴴ * M).PosDef :=
  PosDef.conjTranspose_mul_self M (mulVec_injective_of_toEuclideanLin hM)

/-- If `M : Matrix r c ℂ` has injective action on `EuclideanSpace ℂ c`, then `Mᵀ * M.map star`
is Hermitian positive definite. -/
theorem posDef_transpose_mul_conj_of_injective {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {M : Matrix r c ℂ}
    (hM : Function.Injective M.toEuclideanLin) :
    (Mᵀ * M.map star).PosDef := by
  have hconj : (M.map star)ᴴ = Mᵀ := by
    ext i j
    simp
  have hpos := PosDef.conjTranspose_mul_self (M.map star)
    (mulVec_conj_injective_of_toEuclideanLin hM)
  rwa [hconj] at hpos

/-- If `M : Matrix r c ℂ` has injective action on `EuclideanSpace ℂ c`, then
`Mᴴ * rightMoorePenrose M = 1`. -/
theorem conjTranspose_mul_rightMoorePenrose {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {M : Matrix r c ℂ}
    (hM : Function.Injective M.toEuclideanLin) :
    Mᴴ * rightMoorePenrose M = 1 := by
  classical
  rw [rightMoorePenrose_def, ← _root_.Matrix.mul_assoc]
  exact mul_nonsing_inv _
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_conjTranspose_mul_self_of_injective hM).isUnit)

/-- If `M : Matrix r c ℂ` has injective action on `EuclideanSpace ℂ c`, then
`Mᵀ * conjRightMoorePenrose M = 1`. -/
theorem transpose_mul_conjRightMoorePenrose {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {M : Matrix r c ℂ}
    (hM : Function.Injective M.toEuclideanLin) :
    Mᵀ * conjRightMoorePenrose M = 1 := by
  classical
  rw [conjRightMoorePenrose_def, ← _root_.Matrix.mul_assoc]
  exact mul_nonsing_inv _
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_transpose_mul_conj_of_injective hM).isUnit)

/-- If `M : Matrix r c ℂ` has injective action on `EuclideanSpace ℂ c`, then
`Mᴴ * (conjRightMoorePenrose M).map star = 1`. -/
theorem conjTranspose_mul_conj_conjRightMoorePenrose {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] {M : Matrix r c ℂ}
    (hM : Function.Injective M.toEuclideanLin) :
    Mᴴ * (conjRightMoorePenrose M).map star = 1 := by
  classical
  have h := transpose_mul_conjRightMoorePenrose hM
  ext i j
  have hij := congrArg star (congrFun (congrFun h i) j)
  simpa [_root_.Matrix.mul_apply, _root_.Matrix.one_apply, apply_ite] using hij

end PseudoinverseTheory

section BlockAndReindex

/-- Appending a zero block row `0 : Matrix p m ℝ` below `B : Matrix n m ℝ` preserves
injectivity of the induced Euclidean linear map. -/
theorem injective_toEuclideanLin_fromRows_zero_iff
    {n m p : Type*} [Fintype m] [DecidableEq m] (B : Matrix n m ℝ) :
    Function.Injective (_root_.Matrix.fromRows B (0 : Matrix p m ℝ)).toEuclideanLin ↔
      Function.Injective B.toEuclideanLin := by
  rw [injective_iff_map_eq_zero, injective_iff_map_eq_zero]
  refine forall_congr' fun v ↦ imp_congr_left ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · ext i
    have hi := congrArg (fun u : EuclideanSpace ℝ (n ⊕ p) ↦ u (.inl i)) hv
    simpa [toEuclideanLin, toLpLin_apply, fromRows_mulVec] using hi
  · ext (i | j)
    · have hi := congrArg (fun u : EuclideanSpace ℝ n ↦ u i) hv
      simpa [toEuclideanLin, toLpLin_apply, fromRows_mulVec] using hi
    · simp [toEuclideanLin, toLpLin_apply, fromRows_mulVec]

/-- When `B : Matrix n m ℝ` has injective column action, the left Moore--Penrose pseudoinverse
of the zero-padded block matrix `Matrix.fromRows B (0 : Matrix p m ℝ)` is
`Matrix.fromCols (leftMoorePenrose B) 0`. -/
theorem leftMoorePenrose_fromRows_zero
    {n m p : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    [Fintype p] {B : Matrix n m ℝ}
    (hB : Function.Injective B.toEuclideanLin) :
    leftMoorePenrose (_root_.Matrix.fromRows B (0 : Matrix p m ℝ)) =
      _root_.Matrix.fromCols (leftMoorePenrose B) (0 : Matrix m p ℝ) := by
  classical
  have hBL : leftMoorePenrose B * B = 1 := leftMoorePenrose_mul_self hB
  have hBD_symm : (B * leftMoorePenrose B).IsHermitian := by
    have hsymm := (isMoorePenroseInverse_leftMoorePenrose hB).isSymmetric_comp
    rw [← toLpLin_mul_same] at hsymm
    exact isSymmetric_toEuclideanLin_iff.mp hsymm
  have hG₀ : Function.Injective (_root_.Matrix.fromRows B (0 : Matrix p m ℝ)).toEuclideanLin :=
    (injective_toEuclideanLin_fromRows_zero_iff B).mpr hB
  generalize leftMoorePenrose B = X at hBL hBD_symm ⊢
  have hDG :
      _root_.Matrix.fromCols X (0 : Matrix m p ℝ) * _root_.Matrix.fromRows B (0 : Matrix p m ℝ) =
        1 := by
    rw [fromCols_mul_fromRows, hBL, _root_.Matrix.zero_mul, add_zero]
  have h₁ :
      _root_.Matrix.fromRows B (0 : Matrix p m ℝ) * _root_.Matrix.fromCols X (0 : Matrix m p ℝ) *
        _root_.Matrix.fromRows B (0 : Matrix p m ℝ) =
        _root_.Matrix.fromRows B (0 : Matrix p m ℝ) := by
    rw [_root_.Matrix.mul_assoc, hDG, _root_.Matrix.mul_one]
  have h₂ :
      _root_.Matrix.fromCols X (0 : Matrix m p ℝ) * _root_.Matrix.fromRows B (0 : Matrix p m ℝ) *
        _root_.Matrix.fromCols X (0 : Matrix m p ℝ) =
        _root_.Matrix.fromCols X (0 : Matrix m p ℝ) := by
    rw [hDG, _root_.Matrix.one_mul]
  have h₃ : (_root_.Matrix.fromRows B (0 : Matrix p m ℝ) *
      _root_.Matrix.fromCols X (0 : Matrix m p ℝ)).IsHermitian := by
    have hprod :
        _root_.Matrix.fromRows B (0 : Matrix p m ℝ) * _root_.Matrix.fromCols X (0 : Matrix m p ℝ) =
          _root_.Matrix.fromBlocks (B * X) 0 0 0 := by
      ext (i | i) (j | j) <;> simp
    rw [hprod]
    exact IsHermitian.fromBlocks hBD_symm conjTranspose_zero isHermitian_zero
  have h₄ : (_root_.Matrix.fromCols X (0 : Matrix m p ℝ) *
      _root_.Matrix.fromRows B (0 : Matrix p m ℝ)).IsHermitian := by
    rw [hDG]
    exact isHermitian_one
  have hmp : (_root_.Matrix.fromRows B (0 : Matrix p m ℝ)).toEuclideanLin.IsMoorePenroseInverse
      (_root_.Matrix.fromCols X (0 : Matrix m p ℝ)).toEuclideanLin :=
    isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄
  exact toEuclideanLin.injective
    ((isMoorePenroseInverse_leftMoorePenrose hG₀).unique hmp)

/-- Reindexing rows and columns by equivalences `e₁ : r₁ ≃ r₂` and `e₂ : c₁ ≃ c₂` commutes with
taking the left Moore--Penrose pseudoinverse. -/
theorem leftMoorePenrose_reindex {r₁ r₂ c₁ c₂ : Type*}
    [Fintype r₁] [Fintype r₂]
    [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
    (e₁ : r₁ ≃ r₂) (e₂ : c₁ ≃ c₂) (G : Matrix r₁ c₁ ℝ) :
    leftMoorePenrose (G.reindex e₁ e₂) = (leftMoorePenrose G).reindex e₂ e₁ := by
  classical
  have hgram : (G.reindex e₁ e₂)ᵀ * G.reindex e₁ e₂ = (Gᵀ * G).reindex e₂ e₂ := by
    rw [transpose_reindex, reindex_apply, reindex_apply]
    simp [reindex_apply]
  rw [leftMoorePenrose_def, hgram, inv_reindex, transpose_reindex, reindex_apply, reindex_apply]
  simp [reindex_apply, leftMoorePenrose_def]

open scoped _root_.Matrix.Norms.L2Operator in
/-- Reindexing rows and columns by equivalences `e₁ : r₁ ≃ r₂` and `e₂ : c₁ ≃ c₂` preserves the
induced $\ell^2$ operator norm. -/
theorem l2_opNorm_reindex' {𝕜 r₁ r₂ c₁ c₂ : Type*} [RCLike 𝕜]
    [Fintype r₁] [Fintype r₂] [Fintype c₁] [DecidableEq c₁] [Fintype c₂] [DecidableEq c₂]
    (e₁ : r₁ ≃ r₂) (e₂ : c₁ ≃ c₂) (M : Matrix r₁ c₁ 𝕜) :
    ‖M.reindex e₁ e₂‖ = ‖M‖ := by
  classical
  rw [l2_opNorm_def, l2_opNorm_def]
  set T₁ := (toEuclideanLin (𝕜 := 𝕜) (m := r₂) (n := c₂)).trans LinearMap.toContinuousLinearMap
    (M.reindex e₁ e₂)
  set T₀ := (toEuclideanLin (𝕜 := 𝕜) (m := r₁) (n := c₁)).trans LinearMap.toContinuousLinearMap M
  set E₁ : EuclideanSpace 𝕜 r₁ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 r₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₁
  set E₂ : EuclideanSpace 𝕜 c₁ ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 c₂ :=
    LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 e₂
  have hact : ∀ x : EuclideanSpace 𝕜 c₂, T₁ x = E₁ (T₀ (E₂.symm x)) := by
    intro x
    ext i₂
    simp only [T₁, T₀, E₁, E₂, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
      toEuclideanLin, toLpLin_apply, reindex_apply, submatrix_apply, mulVec, dotProduct,
      LinearIsometryEquiv.piLpCongrLeft_apply, LinearIsometryEquiv.piLpCongrLeft_symm,
      Equiv.piCongrLeft'_apply]
    exact Fintype.sum_equiv e₂.symm _ (fun j₁ ↦ M (e₁.symm i₂) j₁ * x (e₂ j₁))
      fun j₂ ↦ by simp
  refine le_antisymm ?_ ?_
  · refine T₁.opNorm_le_bound (norm_nonneg T₀) fun x ↦ ?_
    rw [hact x, E₁.norm_map]
    calc ‖T₀ (E₂.symm x)‖ ≤ ‖T₀‖ * ‖E₂.symm x‖ := T₀.le_opNorm _
      _ = ‖T₀‖ * ‖x‖ := by rw [E₂.symm.norm_map]
  · refine T₀.opNorm_le_bound (norm_nonneg T₁) fun y ↦ ?_
    have hy : T₀ y = E₁.symm (T₁ (E₂ y)) := by
      rw [hact (E₂ y), E₂.symm_apply_apply, E₁.symm_apply_apply]
    rw [hy, E₁.symm.norm_map]
    calc ‖T₁ (E₂ y)‖ ≤ ‖T₁‖ * ‖E₂ y‖ := T₁.le_opNorm _
      _ = ‖T₁‖ * ‖y‖ := by rw [E₂.norm_map]

end BlockAndReindex

end PaperLib.Matrix

/-! ### 2. Observer Synthesis Linear Matrix Inequalities -/

namespace PaperLib.Dynamics

open _root_.Matrix

section ObserverLmiDefs

/-- The block symmetric matrix
`[[(α - 1) P, 0, (P A - Z C)ᵀ], [0, -α I_m, (Z D - P B)ᵀ], [P A - Z C, Z D - P B, -P]]`
governing quadratic Lyapunov dissipation for a discrete-time unknown input observer. -/
@[expose] def observerLmiMatrix {n m p : Type*} [Fintype n]
    [DecidableEq m] [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (P : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    Matrix ((n ⊕ m) ⊕ n) ((n ⊕ m) ⊕ n) ℝ :=
  _root_.Matrix.fromBlocks
    (_root_.Matrix.fromBlocks ((α - 1) • P) 0 0 (-α • 1))
    (_root_.Matrix.fromRows (P * A - Z * C)ᵀ (Z * D - P * B)ᵀ)
    (_root_.Matrix.fromCols (P * A - Z * C) (Z * D - P * B))
    (-P)

/-- Defining formula for `PaperLib.Dynamics.observerLmiMatrix`. -/
theorem observerLmiMatrix_def {n m p : Type*} [Fintype n]
    [DecidableEq m] [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (P : Matrix n n ℝ) (Z : Matrix n p ℝ) :
    observerLmiMatrix α A B C D P Z =
      _root_.Matrix.fromBlocks
        (_root_.Matrix.fromBlocks ((α - 1) • P) 0 0 (-α • 1))
        (_root_.Matrix.fromRows (P * A - Z * C)ᵀ (Z * D - P * B)ᵀ)
        (_root_.Matrix.fromCols (P * A - Z * C) (Z * D - P * B))
        (-P) :=
  rfl

/-- The block symmetric matrix `[[P, Hᵀ], [H, μ I_q]]` bounding the performance output
`z = H e` in terms of the Lyapunov energy `⟨e, P e⟩`. -/
@[expose] def perfLmiMatrix {n q : Type*} [DecidableEq q]
    (P : Matrix n n ℝ) (H : Matrix q n ℝ) (μ : ℝ) : Matrix (n ⊕ q) (n ⊕ q) ℝ :=
  _root_.Matrix.fromBlocks P Hᵀ H (μ • 1)

/-- Defining formula for `PaperLib.Dynamics.perfLmiMatrix`. -/
theorem perfLmiMatrix_def {n q : Type*} [DecidableEq q]
    (P : Matrix n n ℝ) (H : Matrix q n ℝ) (μ : ℝ) :
    perfLmiMatrix P H μ = _root_.Matrix.fromBlocks P Hᵀ H (μ • 1) :=
  rfl

/-- Predicate that `(P, Z, μ)` is an $\ell_\infty$-gain observer LMI solution of level
`√μ > 0` for decay parameter `α` and plant-performance matrices `(A, B, C, D, H)`. -/
@[expose] def IsObserverLmiSolution {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (H : Matrix q n ℝ) (P : Matrix n n ℝ) (Z : Matrix n p ℝ) (μ : ℝ) : Prop :=
  P.PosDef ∧ 0 < μ ∧ (-observerLmiMatrix α A B C D P Z).PosSemidef ∧
    (perfLmiMatrix P H μ).PosSemidef

/-- Definitional equality for `PaperLib.Dynamics.IsObserverLmiSolution`. -/
theorem isObserverLmiSolution_def {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (H : Matrix q n ℝ) (P : Matrix n n ℝ) (Z : Matrix n p ℝ) (μ : ℝ) :
    IsObserverLmiSolution α A B C D H P Z μ =
      (P.PosDef ∧ 0 < μ ∧ (-observerLmiMatrix α A B C D P Z).PosSemidef ∧
        (perfLmiMatrix P H μ).PosSemidef) :=
  rfl

/-- Characterization of `PaperLib.Dynamics.IsObserverLmiSolution`. -/
@[grind =]
theorem isObserverLmiSolution_iff {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ} :
    IsObserverLmiSolution α A B C D H P Z μ ↔
      P.PosDef ∧ 0 < μ ∧ (-observerLmiMatrix α A B C D P Z).PosSemidef ∧
        (perfLmiMatrix P H μ).PosSemidef :=
  Iff.rfl

/-- Positive definiteness of `P` for an observer LMI solution. -/
theorem IsObserverLmiSolution.posDef {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (h : IsObserverLmiSolution α A B C D H P Z μ) :
    P.PosDef :=
  h.1

/-- Strict positivity of the gain level `μ` for an observer LMI solution. -/
theorem IsObserverLmiSolution.mu_pos {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (h : IsObserverLmiSolution α A B C D H P Z μ) :
    0 < μ :=
  h.2.1

/-- Positive semidefiniteness of `-observerLmiMatrix α A B C D P Z` for an observer LMI
solution. -/
theorem IsObserverLmiSolution.obs_posSemidef {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (h : IsObserverLmiSolution α A B C D H P Z μ) :
    (-observerLmiMatrix α A B C D P Z).PosSemidef :=
  h.2.2.1

/-- Positive semidefiniteness of `perfLmiMatrix P H μ` for an observer LMI solution. -/
theorem IsObserverLmiSolution.perf_posSemidef {n m p q : Type*} [Fintype n]
    [DecidableEq m] [Fintype p] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (h : IsObserverLmiSolution α A B C D H P Z μ) :
    (perfLmiMatrix P H μ).PosSemidef :=
  h.2.2.2

end ObserverLmiDefs

section SymmetryAndQuadraticForms

/-- Whenever `P` is real symmetric (`P.IsHermitian`), `observerLmiMatrix α A B C D P Z` is
symmetric (`IsHermitian`). -/
theorem isHermitian_observerLmiMatrix {n m p : Type*} [Fintype n]
    [DecidableEq m] [Fintype p]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {P : Matrix n n ℝ} (hP : P.IsHermitian) {Z : Matrix n p ℝ} :
    (observerLmiMatrix α A B C D P Z).IsHermitian := by
  classical
  rw [observerLmiMatrix_def]
  have h11 : (_root_.Matrix.fromBlocks ((α - 1) • P) (0 : Matrix n m ℝ)
      (0 : Matrix m n ℝ) (-α • (1 : Matrix m m ℝ))).IsHermitian := by
    refine _root_.Matrix.IsHermitian.fromBlocks ?_ _root_.Matrix.conjTranspose_zero ?_
    · exact IsSelfAdjoint.smul (star_trivial (α - 1) : IsSelfAdjoint (α - 1)) hP
    · exact IsSelfAdjoint.smul (star_trivial (-α) : IsSelfAdjoint (-α))
        _root_.Matrix.isHermitian_one
  have h12 : (_root_.Matrix.fromRows (P * A - Z * C)ᵀ (Z * D - P * B)ᵀ)ᴴ =
      _root_.Matrix.fromCols (P * A - Z * C) (Z * D - P * B) := by
    rw [_root_.Matrix.conjTranspose_eq_transpose_of_trivial, _root_.Matrix.transpose_fromRows,
      _root_.Matrix.transpose_transpose, _root_.Matrix.transpose_transpose]
  exact _root_.Matrix.IsHermitian.fromBlocks h11 h12 hP.neg

/-- Whenever `P` is real symmetric (`P.IsHermitian`), `perfLmiMatrix P H μ` is symmetric
(`IsHermitian`). -/
theorem isHermitian_perfLmiMatrix {n q : Type*} [DecidableEq q]
    {P : Matrix n n ℝ} (hP : P.IsHermitian) (H : Matrix q n ℝ) (μ : ℝ) :
    (perfLmiMatrix P H μ).IsHermitian := by
  classical
  rw [perfLmiMatrix_def]
  have h12 : (Hᵀ)ᴴ = H := by
    rw [_root_.Matrix.conjTranspose_eq_transpose_of_trivial, _root_.Matrix.transpose_transpose]
  have h22 : (μ • (1 : Matrix q q ℝ)).IsHermitian :=
    IsSelfAdjoint.smul (star_trivial μ : IsSelfAdjoint μ) _root_.Matrix.isHermitian_one
  exact _root_.Matrix.IsHermitian.fromBlocks hP h12 h22

private lemma inner_toEuclideanLin_fromBlocks
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M₁₁ : Matrix ι ι ℝ) (M₁₂ : Matrix ι κ ℝ) (M₂₁ : Matrix κ ι ℝ) (M₂₂ : Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    let v : EuclideanSpace ℝ (ι ⊕ κ) := WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)
    ⟪v, (_root_.Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin v⟫_ℝ =
      ⟪x, M₁₁.toEuclideanLin x⟫_ℝ + ⟪x, M₁₂.toEuclideanLin y⟫_ℝ +
        ⟪y, M₂₁.toEuclideanLin x⟫_ℝ + ⟪y, M₂₂.toEuclideanLin y⟫_ℝ := by
  intro v
  have hmul_inl : ∀ i : ι,
      ((_root_.Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin v) (.inl i) =
        (M₁₁.toEuclideanLin x) i + (M₁₂.toEuclideanLin y) i := fun i ↦ by
    simp [v, _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply,
      _root_.Matrix.fromBlocks_mulVec]
  have hmul_inr : ∀ j : κ,
      ((_root_.Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin v) (.inr j) =
        (M₂₁.toEuclideanLin x) j + (M₂₂.toEuclideanLin y) j := fun j ↦ by
    simp [v, _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply,
      _root_.Matrix.fromBlocks_mulVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_sum_type]
  have hsum₁ : (∑ i : ι, ((_root_.Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin v) (.inl i) *
      v (.inl i)) =
      (∑ i : ι, (M₁₁.toEuclideanLin x) i * x i) +
        (∑ i : ι, (M₁₂.toEuclideanLin y) i * x i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmul_inl i]
    have hvi : v (.inl i) = x i := rfl
    rw [hvi, add_mul]
  have hsum₂ : (∑ j : κ, ((_root_.Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂).toEuclideanLin v) (.inr j) *
      v (.inr j)) =
      (∑ j : κ, (M₂₁.toEuclideanLin x) j * y j) +
        (∑ j : κ, (M₂₂.toEuclideanLin y) j * y j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hmul_inr j]
    have hvj : v (.inr j) = y j := rfl
    rw [hvj, add_mul]
  rw [hsum₁, hsum₂]
  ring

private lemma inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix κ ι ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← _root_.Matrix.conjTranspose_eq_transpose_of_trivial,
    _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    real_inner_comm]

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    star v ⬝ᵥ (M *ᵥ v) = ⟪WithLp.toLp 2 v, M.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, star_trivial, dotProduct,
    _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Evaluation of the quadratic form of `observerLmiMatrix α A B C D P Z` on a block vector
`(x, w, z) ∈ ℝⁿ × ℝᵐ × ℝⁿ`. -/
theorem inner_toEuclideanLin_observerLmiMatrix
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (P : Matrix n n ℝ) (Z : Matrix n p ℝ)
    (x : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n) :
    let v : EuclideanSpace ℝ ((n ⊕ m) ⊕ n) :=
      WithLp.toLp 2 (Sum.elim (Sum.elim x.ofLp w.ofLp) z.ofLp)
    ⟪v, (observerLmiMatrix α A B C D P Z).toEuclideanLin v⟫_ℝ =
      (α - 1) * ⟪x, P.toEuclideanLin x⟫_ℝ - α * ‖w‖ ^ 2 +
        2 * ⟪z, (P * A - Z * C).toEuclideanLin x + (Z * D - P * B).toEuclideanLin w⟫_ℝ -
        ⟪z, P.toEuclideanLin z⟫_ℝ := by
  classical
  intro v
  set u : EuclideanSpace ℝ (n ⊕ m) := WithLp.toLp 2 (Sum.elim x.ofLp w.ofLp)
  have hv_eq : v = WithLp.toLp 2 (Sum.elim u.ofLp z.ofLp) := rfl
  rw [observerLmiMatrix_def, hv_eq, inner_toEuclideanLin_fromBlocks]
  have h11 : ⟪u, (_root_.Matrix.fromBlocks ((α - 1) • P) (0 : Matrix n m ℝ)
      (0 : Matrix m n ℝ) (-α • (1 : Matrix m m ℝ))).toEuclideanLin u⟫_ℝ =
      (α - 1) * ⟪x, P.toEuclideanLin x⟫_ℝ - α * ‖w‖ ^ 2 := by
    have hu_eq : u = WithLp.toLp 2 (Sum.elim x.ofLp w.ofLp) := rfl
    rw [hu_eq, inner_toEuclideanLin_fromBlocks]
    simp only [_root_.Matrix.toEuclideanLin, map_zero, LinearMap.zero_apply, inner_zero_right,
      add_zero, map_smul, LinearMap.smul_apply, real_inner_smul_right, _root_.Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
    ring
  have h12 : ⟪u, (_root_.Matrix.fromRows (P * A - Z * C)ᵀ (Z * D - P * B)ᵀ).toEuclideanLin z⟫_ℝ =
      ⟪z, (P * A - Z * C).toEuclideanLin x + (Z * D - P * B).toEuclideanLin w⟫_ℝ := by
    have hsplit : (_root_.Matrix.fromRows (P * A - Z * C)ᵀ (Z * D - P * B)ᵀ).toEuclideanLin z =
        WithLp.toLp 2 (Sum.elim ((P * A - Z * C)ᵀ.toEuclideanLin z).ofLp
          ((Z * D - P * B)ᵀ.toEuclideanLin z).ofLp) := by
      ext (i | j) <;> simp [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply,
        _root_.Matrix.fromRows_mulVec, _root_.Matrix.sub_mulVec]
    rw [hsplit]
    have hsum : ⟪u, WithLp.toLp 2 (Sum.elim ((P * A - Z * C)ᵀ.toEuclideanLin z).ofLp
        ((Z * D - P * B)ᵀ.toEuclideanLin z).ofLp)⟫_ℝ =
        ⟪x, (P * A - Z * C)ᵀ.toEuclideanLin z⟫_ℝ +
          ⟪w, (Z * D - P * B)ᵀ.toEuclideanLin z⟫_ℝ := by
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Fintype.sum_sum_type]
      rfl
    rw [hsum, inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose, inner_add_right]
  have h21 : ⟪z, (_root_.Matrix.fromCols (P * A - Z * C) (Z * D - P * B)).toEuclideanLin u⟫_ℝ =
      ⟪z, (P * A - Z * C).toEuclideanLin x + (Z * D - P * B).toEuclideanLin w⟫_ℝ := by
    have hsplit : (_root_.Matrix.fromCols (P * A - Z * C) (Z * D - P * B)).toEuclideanLin u =
        (P * A - Z * C).toEuclideanLin x + (Z * D - P * B).toEuclideanLin w := by
      ext i
      simp [u, _root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply,
        _root_.Matrix.sub_mulVec]
    rw [hsplit]
  have h22 : ⟪z, (-P).toEuclideanLin z⟫_ℝ = -⟪z, P.toEuclideanLin z⟫_ℝ := by
    simp [_root_.Matrix.toEuclideanLin]
  rw [h11, h12, h21, h22]
  ring

/-- Evaluation of the quadratic form of `perfLmiMatrix P H μ` on a block vector
`(x, y) ∈ ℝⁿ × ℝ^q`. -/
theorem inner_toEuclideanLin_perfLmiMatrix
    {n q : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    (P : Matrix n n ℝ) (H : Matrix q n ℝ) (μ : ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ q) :
    let v : EuclideanSpace ℝ (n ⊕ q) := WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)
    ⟪v, (perfLmiMatrix P H μ).toEuclideanLin v⟫_ℝ =
      ⟪x, P.toEuclideanLin x⟫_ℝ + 2 * ⟪y, H.toEuclideanLin x⟫_ℝ + μ * ‖y‖ ^ 2 := by
  intro v
  rw [perfLmiMatrix_def, inner_toEuclideanLin_fromBlocks, inner_toEuclideanLin_transpose]
  have h22 : ⟪y, (μ • (1 : Matrix q q ℝ)).toEuclideanLin y⟫_ℝ = μ * ‖y‖ ^ 2 := by
    simp only [_root_.Matrix.toEuclideanLin, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      _root_.Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [h22]
  ring

end SymmetryAndQuadraticForms

section LyapunovDissipation

/-- **One-step quadratic Lyapunov dissipation**: if `(P, Z, μ)` is an $\ell_\infty$-gain observer
LMI solution with observer gain `L = P⁻¹ * Z` and error state matrix `Q = A - L * C`, then for all
`e₀` and `w₀`, setting `e₁ = Q e₀ + (L D - B) w₀`, the Lyapunov energy `V(e) = ⟨e, P e⟩` satisfies
`V(e₁) ≤ (1 - α) V(e₀) + α ‖w₀‖ ^ 2`. -/
theorem observer_lyapunov_step
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ)
    (e₀ : EuclideanSpace ℝ n) (w₀ : EuclideanSpace ℝ m) :
    let L : Matrix n p ℝ := P⁻¹ * Z
    let Q : Matrix n n ℝ := A - L * C
    let e₁ : EuclideanSpace ℝ n := Q.toEuclideanLin e₀ + (L * D - B).toEuclideanLin w₀
    ⟪e₁, P.toEuclideanLin e₁⟫_ℝ ≤ (1 - α) * ⟪e₀, P.toEuclideanLin e₀⟫_ℝ + α * ‖w₀‖ ^ 2 := by
  classical
  obtain ⟨hP, _, hobs, _⟩ := hsol
  set L : Matrix n p ℝ := P⁻¹ * Z
  set Q : Matrix n n ℝ := A - L * C
  set e₁ : EuclideanSpace ℝ n := Q.toEuclideanLin e₀ + (L * D - B).toEuclideanLin w₀
  have hPPinv : P * P⁻¹ = 1 :=
    _root_.Matrix.mul_nonsing_inv P ((_root_.Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hPQ : P * Q = P * A - Z * C := by
    calc P * Q = P * (A - P⁻¹ * Z * C) := rfl
      _ = P * A - (P * P⁻¹) * Z * C := by
          simp only [_root_.Matrix.mul_sub, _root_.Matrix.mul_assoc]
      _ = P * A - Z * C := by rw [hPPinv, _root_.Matrix.one_mul]
  have hPLDB : P * (L * D - B) = Z * D - P * B := by
    calc P * (L * D - B) = P * (P⁻¹ * Z * D - B) := rfl
      _ = (P * P⁻¹) * Z * D - P * B := by
          simp only [_root_.Matrix.mul_sub, _root_.Matrix.mul_assoc]
      _ = Z * D - P * B := by rw [hPPinv, _root_.Matrix.one_mul]
  have hPe₁ : (P * A - Z * C).toEuclideanLin e₀ + (Z * D - P * B).toEuclideanLin w₀ =
      P.toEuclideanLin e₁ := by
    rw [← hPQ, ← hPLDB, map_add]
    simp only [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  set v : EuclideanSpace ℝ ((n ⊕ m) ⊕ n) :=
    WithLp.toLp 2 (Sum.elim (Sum.elim e₀.ofLp w₀.ofLp) e₁.ofLp)
  have hv_nonneg : 0 ≤ -⟪v, (observerLmiMatrix α A B C D P Z).toEuclideanLin v⟫_ℝ := by
    have hdot := hobs.dotProduct_mulVec_nonneg v.ofLp
    rwa [_root_.Matrix.neg_mulVec, dotProduct_neg,
      dotProduct_mulVec_eq_inner_toEuclideanLin] at hdot
  rw [inner_toEuclideanLin_observerLmiMatrix, hPe₁] at hv_nonneg
  linarith

/-- **Quadratic performance output bound**: if `(P, Z, μ)` is an $\ell_\infty$-gain observer LMI
solution, then for every `e ∈ ℝⁿ`, `‖H e‖ ^ 2 ≤ μ ⟨e, P e⟩`. -/
theorem observer_perf_sq_le
    {n m p q : Type*} [Fintype n] [DecidableEq n] [DecidableEq m]
    [Fintype p] [Fintype q] [DecidableEq q]
    {α : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
    {H : Matrix q n ℝ} {P : Matrix n n ℝ} {Z : Matrix n p ℝ} {μ : ℝ}
    (hsol : IsObserverLmiSolution α A B C D H P Z μ) (e : EuclideanSpace ℝ n) :
    ‖H.toEuclideanLin e‖ ^ 2 ≤ μ * ⟪e, P.toEuclideanLin e⟫_ℝ := by
  classical
  obtain ⟨_, hμ, _, hperf⟩ := hsol
  set y : EuclideanSpace ℝ q := (-μ⁻¹) • H.toEuclideanLin e
  set v : EuclideanSpace ℝ (n ⊕ q) := WithLp.toLp 2 (Sum.elim e.ofLp y.ofLp)
  have hv_nonneg : 0 ≤ ⟪v, (perfLmiMatrix P H μ).toEuclideanLin v⟫_ℝ := by
    have hdot := hperf.dotProduct_mulVec_nonneg v.ofLp
    rwa [dotProduct_mulVec_eq_inner_toEuclideanLin] at hdot
  rw [inner_toEuclideanLin_perfLmiMatrix] at hv_nonneg
  have hy_inner : ⟪y, H.toEuclideanLin e⟫_ℝ = -μ⁻¹ * ‖H.toEuclideanLin e‖ ^ 2 := by
    simp only [y, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hy_norm : μ * ‖y‖ ^ 2 = μ⁻¹ * ‖H.toEuclideanLin e‖ ^ 2 := by
    simp only [y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hμ.ne']
  rw [hy_inner, hy_norm] at hv_nonneg
  have hmul : μ⁻¹ * ‖H.toEuclideanLin e‖ ^ 2 ≤ ⟪e, P.toEuclideanLin e⟫_ℝ := by linarith
  calc ‖H.toEuclideanLin e‖ ^ 2
      = μ * (μ⁻¹ * ‖H.toEuclideanLin e‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
    _ ≤ μ * ⟪e, P.toEuclideanLin e⟫_ℝ := mul_le_mul_of_nonneg_left hmul hμ.le

end LyapunovDissipation

section LmiFeasibility

open scoped _root_.Matrix.Norms.L2Operator

/-- Explicit constructive Lyapunov matrix `P = p₀ I_n` with `p₀ = α / (‖A K D - B‖ ^ 2 + 1)`
for a left inverse `K` of `C`. -/
@[expose] noncomputable def observerFeasibleP {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ) (K : Matrix n p ℝ) :
    Matrix n n ℝ :=
  (α / (‖A * K * D - B‖ ^ 2 + 1)) • (1 : Matrix n n ℝ)

/-- Defining formula for `PaperLib.Dynamics.observerFeasibleP`. -/
theorem observerFeasibleP_def {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ) (K : Matrix n p ℝ) :
    observerFeasibleP α A B D K =
      (α / (‖A * K * D - B‖ ^ 2 + 1)) • (1 : Matrix n n ℝ) :=
  rfl

/-- Explicit constructive observer coupling matrix `Z = p₀ A K` with
`p₀ = α / (‖A K D - B‖ ^ 2 + 1)` for a left inverse `K` of `C`. -/
@[expose] noncomputable def observerFeasibleZ {n m p : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ) (K : Matrix n p ℝ) :
    Matrix n p ℝ :=
  (α / (‖A * K * D - B‖ ^ 2 + 1)) • (A * K)

/-- Defining formula for `PaperLib.Dynamics.observerFeasibleZ`. -/
theorem observerFeasibleZ_def {n m p : Type*} [Fintype n]
    [Fintype m] [DecidableEq m] [Fintype p]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ) (K : Matrix n p ℝ) :
    observerFeasibleZ α A B D K =
      (α / (‖A * K * D - B‖ ^ 2 + 1)) • (A * K) :=
  rfl

/-- Explicit constructive squared $\ell_\infty$ gain level `μ = ‖H‖ ^ 2 / p₀` (or `1 / p₀` when
`H = 0`) with `p₀ = α / (‖A K D - B‖ ^ 2 + 1)`. -/
@[expose] noncomputable def observerFeasibleMu {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [Fintype q]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ)
    (H : Matrix q n ℝ) (K : Matrix n p ℝ) : ℝ :=
  let p₀ : ℝ := α / (‖A * K * D - B‖ ^ 2 + 1)
  if H = 0 then 1 / p₀ else ‖H‖ ^ 2 / p₀

/-- Defining formula for `PaperLib.Dynamics.observerFeasibleMu`. -/
theorem observerFeasibleMu_def {n m p q : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] [Fintype q]
    (α : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix p m ℝ)
    (H : Matrix q n ℝ) (K : Matrix n p ℝ) :
    observerFeasibleMu α A B D H K =
      let p₀ : ℝ := α / (‖A * K * D - B‖ ^ 2 + 1)
      if H = 0 then 1 / p₀ else ‖H‖ ^ 2 / p₀ :=
  rfl

private lemma norm_toEuclideanLin_le_l2_opNorm {r c : Type*} [Fintype r]
    [Fintype c] [DecidableEq c] (M : Matrix r c ℝ) (x : EuclideanSpace ℝ c) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  simpa [_root_.Matrix.toEuclideanLin, _root_.Matrix.toLpLin_apply] using M.l2_opNorm_mulVec x

/-- **Constructive LMI feasibility for any left inverse `K` of `C`**: when `0 < α < 1` and
`K * C = 1`, the explicit triple `(observerFeasibleP α A B D K, observerFeasibleZ α A B D K,
observerFeasibleMu α A B D H K)` is an $\ell_\infty$-gain observer LMI solution. -/
theorem isObserverLmiSolution_feasible
    {n m p q : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype p] [Fintype q] [DecidableEq q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (H : Matrix q n ℝ) {K : Matrix n p ℝ} (hKC : K * C = 1) :
    IsObserverLmiSolution α A B C D H
      (observerFeasibleP α A B D K)
      (observerFeasibleZ α A B D K)
      (observerFeasibleMu α A B D H K) := by
  classical
  let E : Matrix n m ℝ := A * K * D - B
  let p₀ : ℝ := α / (‖E‖ ^ 2 + 1)
  let P : Matrix n n ℝ := observerFeasibleP α A B D K
  let Z : Matrix n p ℝ := observerFeasibleZ α A B D K
  let μ : ℝ := observerFeasibleMu α A B D H K
  have hden_pos : 0 < ‖E‖ ^ 2 + 1 := by positivity
  have hp₀ : 0 < p₀ := div_pos hα₀ hden_pos
  have hP_pos : P.PosDef := _root_.Matrix.PosDef.one.smul hp₀
  have hμ_pos : 0 < μ := by
    simp only [μ, observerFeasibleMu_def]
    split_ifs with hH
    · exact one_div_pos.mpr hp₀
    · exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hH)) hp₀
  have hPAZC : P * A - Z * C = 0 := by
    calc P * A - Z * C
        = (p₀ • (1 : Matrix n n ℝ)) * A - (p₀ • (A * K)) * C := rfl
      _ = p₀ • A - p₀ • (A * (K * C)) := by
          simp only [_root_.Matrix.smul_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc]
      _ = p₀ • A - p₀ • A := by rw [hKC, _root_.Matrix.mul_one]
      _ = 0 := sub_self _
  have hZDPB : Z * D - P * B = p₀ • E := by
    calc Z * D - P * B
        = (p₀ • (A * K)) * D - (p₀ • (1 : Matrix n n ℝ)) * B := rfl
      _ = p₀ • (A * K * D - B) := by
          simp only [_root_.Matrix.smul_mul, _root_.Matrix.one_mul, _root_.Matrix.mul_assoc,
            smul_sub]
      _ = p₀ • E := rfl
  have hobs : (-observerLmiMatrix α A B C D P Z).PosSemidef := by
    refine _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(isHermitian_observerLmiMatrix hP_pos.isHermitian).neg, fun v ↦ ?_⟩
    set x : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inl ∘ Sum.inl)
    set w : EuclideanSpace ℝ m := WithLp.toLp 2 (v ∘ Sum.inl ∘ Sum.inr)
    set z : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inr)
    have hv_eq : WithLp.toLp 2 v =
        WithLp.toLp 2 (Sum.elim (Sum.elim x.ofLp w.ofLp) z.ofLp) := by
      ext ((i | j) | k) <;> rfl
    have hdot : star v ⬝ᵥ ((-observerLmiMatrix α A B C D P Z) *ᵥ v) =
        -⟪WithLp.toLp 2 v, (observerLmiMatrix α A B C D P Z).toEuclideanLin
          (WithLp.toLp 2 v)⟫_ℝ := by
      rw [_root_.Matrix.neg_mulVec, dotProduct_neg, dotProduct_mulVec_eq_inner_toEuclideanLin]
    rw [hdot, hv_eq, inner_toEuclideanLin_observerLmiMatrix, hPAZC, hZDPB]
    have hxPx : ⟪x, P.toEuclideanLin x⟫_ℝ = p₀ * ‖x‖ ^ 2 := by
      simp [P, observerFeasibleP_def, _root_.Matrix.toEuclideanLin, real_inner_smul_right, p₀, E]
    have hzPz : ⟪z, P.toEuclideanLin z⟫_ℝ = p₀ * ‖z‖ ^ 2 := by
      simp [P, observerFeasibleP_def, _root_.Matrix.toEuclideanLin, real_inner_smul_right, p₀, E]
    have hcross : ⟪z, (0 : Matrix n n ℝ).toEuclideanLin x + (p₀ • E).toEuclideanLin w⟫_ℝ =
        p₀ * ⟪z, E.toEuclideanLin w⟫_ℝ := by
      simp [_root_.Matrix.toEuclideanLin, real_inner_smul_right]
    rw [hxPx, hzPz, hcross]
    have hsq_compl : ‖z - E.toEuclideanLin w‖ ^ 2 =
        ‖z‖ ^ 2 - 2 * ⟪z, E.toEuclideanLin w⟫_ℝ + ‖E.toEuclideanLin w‖ ^ 2 :=
      norm_sub_sq_real z (E.toEuclideanLin w)
    have hEw_norm : p₀ * ‖E.toEuclideanLin w‖ ^ 2 ≤ α * ‖w‖ ^ 2 := by
      have h1 : ‖E.toEuclideanLin w‖ ^ 2 ≤ (‖E‖ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_l2_opNorm E w) 2
      have h2 : p₀ * ‖E‖ ^ 2 ≤ α := by
        rw [show p₀ * ‖E‖ ^ 2 = α * (‖E‖ ^ 2 / (‖E‖ ^ 2 + 1)) by ring]
        exact mul_le_of_le_one_right hα₀.le ((div_le_one hden_pos).mpr (by linarith))
      calc p₀ * ‖E.toEuclideanLin w‖ ^ 2
          ≤ p₀ * (‖E‖ * ‖w‖) ^ 2 := mul_le_mul_of_nonneg_left h1 hp₀.le
        _ = (p₀ * ‖E‖ ^ 2) * ‖w‖ ^ 2 := by ring
        _ ≤ α * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have hterm1 : 0 ≤ (1 - α) * p₀ * ‖x‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα₁.le) hp₀.le) (sq_nonneg _)
    have hterm2 : 0 ≤ α * ‖w‖ ^ 2 - p₀ * ‖E.toEuclideanLin w‖ ^ 2 := sub_nonneg.mpr hEw_norm
    have hterm3 : 0 ≤ p₀ * ‖z - E.toEuclideanLin w‖ ^ 2 := mul_nonneg hp₀.le (sq_nonneg _)
    nlinarith [hterm1, hterm2, hterm3]
  have hperf : (perfLmiMatrix P H μ).PosSemidef := by
    refine _root_.Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_perfLmiMatrix hP_pos.isHermitian H μ, fun v ↦ ?_⟩
    set x : EuclideanSpace ℝ n := WithLp.toLp 2 (v ∘ Sum.inl)
    set y : EuclideanSpace ℝ q := WithLp.toLp 2 (v ∘ Sum.inr)
    have hv_eq : WithLp.toLp 2 v = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by
      ext (i | j) <;> rfl
    have hdot : star v ⬝ᵥ ((perfLmiMatrix P H μ) *ᵥ v) =
        ⟪WithLp.toLp 2 v, (perfLmiMatrix P H μ).toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ :=
      dotProduct_mulVec_eq_inner_toEuclideanLin (perfLmiMatrix P H μ) v
    rw [hdot, hv_eq, inner_toEuclideanLin_perfLmiMatrix]
    have hxPx : ⟪x, P.toEuclideanLin x⟫_ℝ = p₀ * ‖x‖ ^ 2 := by
      simp [P, observerFeasibleP_def, _root_.Matrix.toEuclideanLin, real_inner_smul_right, p₀, E]
    rw [hxPx]
    have hH_le_mu : ‖H‖ ^ 2 / p₀ ≤ μ := by
      simp only [μ, observerFeasibleMu_def]
      split_ifs with hH
      · simp only [hH, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div]
        exact div_nonneg zero_le_one hp₀.le
      · exact le_rfl
    have hcs : -(‖y‖ * (‖H‖ * ‖x‖)) ≤ ⟪y, H.toEuclideanLin x⟫_ℝ := by
      have h1 : -⟪y, H.toEuclideanLin x⟫_ℝ ≤ ‖y‖ * ‖H.toEuclideanLin x‖ := by
        simpa only [inner_neg_left, norm_neg] using real_inner_le_norm (-y) (H.toEuclideanLin x)
      have h2 : ‖y‖ * ‖H.toEuclideanLin x‖ ≤ ‖y‖ * (‖H‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_l2_opNorm H x) (norm_nonneg y)
      linarith
    have hsq_id : (Real.sqrt p₀ * ‖x‖ - (‖H‖ / Real.sqrt p₀) * ‖y‖) ^ 2 =
        p₀ * ‖x‖ ^ 2 - 2 * (‖y‖ * (‖H‖ * ‖x‖)) + (‖H‖ ^ 2 / p₀) * ‖y‖ ^ 2 := by
      have hsqp₀ : Real.sqrt p₀ ^ 2 = p₀ := Real.sq_sqrt hp₀.le
      have hsqrt_ne : Real.sqrt p₀ ≠ 0 := (Real.sqrt_pos.mpr hp₀).ne'
      field_simp [hsqrt_ne, hp₀.ne']
      rw [hsqp₀]
      ring
    have hmu_y : (‖H‖ ^ 2 / p₀) * ‖y‖ ^ 2 ≤ μ * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hH_le_mu (sq_nonneg _)
    nlinarith [sq_nonneg (Real.sqrt p₀ * ‖x‖ - (‖H‖ / Real.sqrt p₀) * ‖y‖)]
  exact ⟨hP_pos, hμ_pos, hobs, hperf⟩

/-- **Existence and uniform gain scaling of observer LMI solutions under left-invertible output**:
when `0 < α < 1` and `C` admits a left inverse `K` (`K * C = 1`), there exist `p₀ > 0` and
matrices `(P, Z)` (independent of `q` and `H`) such that for every finite index type `q` and every
performance matrix `H : Matrix q n ℝ`, there exists `μ` making `(P, Z, μ)` an $\ell_\infty$-gain
observer LMI solution with `√μ = (1 / √p₀) * ‖H‖` whenever `H ≠ 0`, and
`√μ ≤ (1 / √p₀) * (‖H‖ + 1)` in general. -/
theorem exists_observerLmiSolution_of_leftInverse
    {n m p : Type*} [Fintype n] [DecidableEq n] [Finite m] [DecidableEq m] [Fintype p]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (hC : ∃ K : Matrix n p ℝ, K * C = 1) :
    ∃ p₀ > 0, ∃ P Z, ∀ {q : Type*} [Fintype q] [DecidableEq q] (H : Matrix q n ℝ), ∃ μ,
      IsObserverLmiSolution α A B C D H P Z μ ∧
      (H ≠ 0 → Real.sqrt μ = (1 / Real.sqrt p₀) * ‖H‖) ∧
      Real.sqrt μ ≤ (1 / Real.sqrt p₀) * (‖H‖ + 1) := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨K, hKC⟩ := hC
  let p₀ : ℝ := α / (‖A * K * D - B‖ ^ 2 + 1)
  have hden_pos : 0 < ‖A * K * D - B‖ ^ 2 + 1 := by positivity
  have hp₀ : 0 < p₀ := div_pos hα₀ hden_pos
  refine ⟨p₀, hp₀, observerFeasibleP α A B D K, observerFeasibleZ α A B D K,
    fun {q} _ _ H ↦ ?_⟩
  have hexact : H ≠ 0 →
      Real.sqrt (observerFeasibleMu α A B D H K) = (1 / Real.sqrt p₀) * ‖H‖ := fun hH ↦ by
    simp only [observerFeasibleMu_def, ite_eq_right hH]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    ring
  refine ⟨observerFeasibleMu α A B D H K, isObserverLmiSolution_feasible hα₀ hα₁ A B C D H hKC,
    hexact, ?_⟩
  by_cases hH : H = 0
  · have hmu0 : observerFeasibleMu α A B D H K = 1 / p₀ := by
      rw [observerFeasibleMu_def]
      exact ite_eq_left hH
    have hnorm0 : ‖H‖ = 0 := by simp [hH]
    rw [hmu0, hnorm0, zero_add, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]
  · rw [hexact hH]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end LmiFeasibility

end PaperLib.Dynamics
